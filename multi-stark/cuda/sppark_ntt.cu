// Goldilocks transforms on the caller's stream, with immutable panel plans.
#include <ff/goldilocks.hpp>
#include <ntt/ntt.cuh>
#include "goldilocks.cuh"
#include "ntt.cuh"

#include <condition_variable>
#include <cstdint>
#include <cstring>
#include <limits>
#include <memory>
#include <mutex>
#include <new>

namespace {

int caught_cuda_status(int device) noexcept {
    int status = static_cast<int>(cudaErrorUnknown);
    try {
        throw;
    } catch (const cuda_error& error) {
        status = error.code() < 0 ? -error.code() : error.code();
    } catch (const std::bad_alloc&) {
        status = static_cast<int>(cudaErrorMemoryAllocation);
    } catch (...) {
    }
    // Rust can release host buffers as soon as the C entry point returns.
    // A failed launch may leave earlier transfers queued on another stream.
    if (cudaSetDevice(device) == cudaSuccess) (void)cudaDeviceSynchronize();
    return status;
}

bool valid_arguments(const void* d_inout, uint32_t lg, int order, int direction, int coset) {
    return d_inout && lg > 0 && lg <= MAX_LG_DOMAIN_SIZE && order >= 0 && order <= 3 &&
           direction >= 0 && direction <= 1 && coset >= 0 && coset <= 1;
}

const gpu_t& device_gpu(int device) {
    // sppark's logical indices exclude unsupported CUDA devices.
    const gpu_t* found = nullptr;
    for (const gpu_t* candidate : all_gpus())
        if (candidate->cid() == device) found = candidate;
    if (!found) CUDA_OK(cudaErrorInvalidDevice);
    return select_gpu(found->id());
}

constexpr size_t HOST_COPY_GRAIN = size_t(2) << 20;

struct HostCopyState {
    unsigned char* destination;
    const unsigned char* source;
    size_t bytes, pending;
    std::mutex mutex;
    std::condition_variable completed;

    HostCopyState(void* output, const void* input, size_t count, size_t parts)
        : destination(static_cast<unsigned char*>(output)),
          source(static_cast<const unsigned char*>(input)), bytes(count), pending(parts) {}

    void finish(size_t count) {
        std::lock_guard<std::mutex> lock(mutex);
        pending -= count;
        if (pending == 0) completed.notify_all();
    }

    void wait() {
        std::unique_lock<std::mutex> lock(mutex);
        completed.wait(lock, [&] { return pending == 0; });
    }
};

}  // namespace

extern "C" int multi_stark_sppark_max_lg_domain() noexcept { return MAX_LG_DOMAIN_SIZE; }

extern "C" int multi_stark_sppark_parallel_memcpy(int device, void* destination,
                                                 const void* source, size_t bytes) noexcept try {
    if (bytes == 0) return static_cast<int>(cudaSuccess);
    if (!destination || !source) return static_cast<int>(cudaErrorInvalidValue);
    const cudaError_t status = cudaSetDevice(device);
    if (status != cudaSuccess) return static_cast<int>(status);
    const gpu_t& gpu = device_gpu(device);
    // A serial copy into pinned memory can bottleneck the staging ring.
    // Reuse the device's workers across chunks and concurrent transfers.
    if (bytes <= HOST_COPY_GRAIN || gpu.ncpus() == 0) {
        std::memcpy(destination, source, bytes);
    } else {
        const size_t parts = 1 + (bytes - 1) / HOST_COPY_GRAIN;
        auto state = std::make_shared<HostCopyState>(destination, source, bytes, parts);
        size_t submitted = 0;
        try {
            for (; submitted < parts; ++submitted) {
                gpu.spawn([state, part = submitted] {
                    const size_t offset = part * HOST_COPY_GRAIN;
                    std::memcpy(state->destination + offset, state->source + offset,
                                std::min(HOST_COPY_GRAIN, state->bytes - offset));
                    state->finish(1);
                });
            }
        } catch (...) {
            // A failed enqueue must drain submitted jobs before Rust can
            // release either buffer. Jobs retain the state through notify.
            state->finish(parts - submitted);
            state->wait();
            throw;
        }
        state->wait();
    }
    return static_cast<int>(cudaSuccess);
} catch (...) {
    return caught_cuda_status(device);
}

// `batch` in-place transforms of 2^lg field elements each, `stride`
// elements apart from `d_inout` on `device`, in one launch sequence.
// `order` is NTT::InputOutputOrder (NN, NR, RN, RR), `direction` 0 forward
// or 1 inverse, `coset` 1 for the multiplicative coset by the field
// generator. Inverse transforms are normalized by 1/2^lg upstream.
static int ntt_batch_on_stream(int device, uint64_t* d_inout, uint32_t lg,
                                                    int order, int direction, int coset,
                                                    uint32_t batch, size_t stride, cudaStream_t caller) noexcept try {
    // Upstream indexes with index_t, 32 bits at this domain limit.
    if (!valid_arguments(d_inout, lg, order, direction, coset) || batch == 0 || batch > 65535 ||
        (batch > 1 && stride < (size_t(1) << lg)) || stride > size_t(std::numeric_limits<index_t>::max()))
        return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status = cudaSetDevice(device);
    if (status != cudaSuccess) return static_cast<int>(status);
    const gpu_t& gpu = device_gpu(device);
    stream_t stream(gpu.id(), caller);
    NTT::Base_dev_ptr_batch(stream, reinterpret_cast<fr_t*>(d_inout), lg,
                            static_cast<NTT::InputOutputOrder>(order),
                            static_cast<NTT::Direction>(direction),
                            static_cast<NTT::Type>(coset), batch, stride);
    return static_cast<int>(cudaSuccess);
} catch (...) {
    // Allocation owners can still release their buffers and streams after
    // an NTT failure because exceptions stop at this launch boundary.
    return caught_cuda_status(device);
}

static int ntt_batch_device(int device, uint64_t* data, uint32_t lg, int order, int direction,
                            int coset, uint32_t batch, size_t stride) {
    return ntt_batch_on_stream(device, data, lg, order, direction, coset, batch, stride, cudaStreamPerThread);
}

// A fresh caller-owned stream carrying producer, transforms and consumer.
// Reusing it after each borrowed wrapper is dropped checks its ownership.
extern "C" int multi_stark_sppark_borrowed_round_trip(int device, uint64_t* values, uint32_t lg) noexcept try {
    if (!valid_arguments(values, lg, 1, 0, 0)) return static_cast<int>(cudaErrorInvalidValue);
    cudaError_t status = cudaSetDevice(device);
    if (status != cudaSuccess) return static_cast<int>(status);
    cudaStream_t caller = nullptr;
    status = cudaStreamCreateWithFlags(&caller, cudaStreamNonBlocking);
    if (status != cudaSuccess) return static_cast<int>(status);
    uint64_t* data = nullptr;
    const size_t count = size_t(1) << lg, bytes = count * sizeof(uint64_t);
    status = cudaMallocAsync(reinterpret_cast<void**>(&data), bytes, caller);
    if (status == cudaSuccess) status = cudaMemcpyAsync(data, values, bytes, cudaMemcpyHostToDevice, caller);
    int result = static_cast<int>(status);
    if (result == 0) result = ntt_batch_on_stream(device, data, lg, 1, 0, 0, 1, count, caller);
    if (result == 0) result = ntt_batch_on_stream(device, data, lg, 2, 1, 0, 1, count, caller);
    if (result == 0) result = static_cast<int>(cudaMemcpyAsync(values, data, bytes, cudaMemcpyDeviceToHost, caller));
    if (data) cudaFreeAsync(data, caller);
    const auto synced = cudaStreamSynchronize(caller);
    if (result == 0) result = static_cast<int>(synced);
    cudaStreamDestroy(caller);
    return result;
} catch (...) {
    return caught_cuda_status(device);
}

// The batched transform on host memory: `batch * stride` words uploaded,
// transformed, downloaded and synchronized. For contract checks and small
// inputs, not the prover.
extern "C" int multi_stark_sppark_ntt_batch_host(int device, uint64_t* inout, uint32_t lg, int order,
                                                  int direction, int coset, uint32_t batch,
                                                  size_t stride) noexcept try {
    if (!valid_arguments(inout, lg, order, direction, coset) || batch == 0 || batch > 65535 ||
        stride < (size_t(1) << lg) || stride > size_t(std::numeric_limits<index_t>::max()))
        return static_cast<int>(cudaErrorInvalidValue);
    const size_t bytes = batch * stride * sizeof(uint64_t);
    cudaError_t status = cudaSetDevice(device);
    if (status != cudaSuccess) return static_cast<int>(status);
    uint64_t* d_inout = nullptr;
    status = cudaMalloc(reinterpret_cast<void**>(&d_inout), bytes);
    if (status != cudaSuccess) return static_cast<int>(status);
    status = cudaMemcpyAsync(d_inout, inout, bytes, cudaMemcpyHostToDevice, cudaStreamPerThread);
    int result = static_cast<int>(status);
    if (result == 0)
        result = ntt_batch_device(device, d_inout, lg, order, direction, coset, batch, stride);
    if (result == 0)
        result = static_cast<int>(
            cudaMemcpyAsync(inout, d_inout, bytes, cudaMemcpyDeviceToHost, cudaStreamPerThread));
    const cudaError_t synced = cudaStreamSynchronize(cudaStreamPerThread);
    if (result == 0) result = static_cast<int>(synced);
    cudaFree(d_inout);
    return result;
} catch (...) {
    return caught_cuda_status(device);
}

// One transform on host memory: the batch entry with a single vector.
extern "C" int multi_stark_sppark_ntt_host(int device, uint64_t* inout, uint32_t lg, int order,
                                            int direction, int coset) noexcept try {
    if (!valid_arguments(inout, lg, order, direction, coset)) return static_cast<int>(cudaErrorInvalidValue);
    return multi_stark_sppark_ntt_batch_host(device, inout, lg, order, direction, coset, 1, size_t(1) << lg);
} catch (...) {
    return caught_cuda_status(device);
}

// Row-major matrices are gathered into contiguous column panels for the
// inverse NTT, coefficient-order restoration with coset shift and expansion,
// and forward NR transform. Scatter preserves the bit-reversed row storage
// consumed by commitments. Gather canonicalizes lazy field representatives.

namespace {

constexpr unsigned PANEL_THREADS = 256;
constexpr size_t MAX_BLOCKS = 65535;
constexpr unsigned TILE = 32;
constexpr unsigned TILE_ROWS = 8;
// Matrices narrower than this take the row-per-thread gather and scatter,
// whose per-thread row segments are then a few contiguous words; from here
// up the tiled transposes win.
constexpr size_t NARROW_MATRIX = 8;
// Pad large power-of-two column strides by 80 u64 elements (640 bytes =
// 5 * 128B cache lines): 128-byte aligned for coalesced/vectorized accesses
// and coprime (in cache lines) to powers of two so adjacent columns spread
// evenly across L2 slices and DRAM channels in _GS_NTT, gather, scatter, and
// shift kernels. Must match `sppark::padded_column_stride` in Rust.
constexpr size_t COLUMN_STRIDE_PAD_MIN_ROWS = 2048;
constexpr size_t COLUMN_STRIDE_PAD_ELEMS = 80;

inline size_t padded_column_stride(size_t rows) {
    if (rows >= COLUMN_STRIDE_PAD_MIN_ROWS &&
        rows <= static_cast<size_t>(std::numeric_limits<index_t>::max()) - COLUMN_STRIDE_PAD_ELEMS) {
        return rows + COLUMN_STRIDE_PAD_ELEMS;
    }
    return rows;
}

unsigned blocks_for_total(size_t total) {
    const size_t blocks = (total + PANEL_THREADS - 1) / PANEL_THREADS;
    return static_cast<unsigned>(blocks < MAX_BLOCKS ? blocks : MAX_BLOCKS);
}

// Row-major tile launch order with multi-strip row blocking: col_tile varies
// fastest along blockIdx.x so concurrent SMs read/write full contiguous rows of
// the row-major matrix, while each block processes up to 4 consecutive 32-row
// strips (128 rows = 1,024B contiguous burst per column) along the same 32
// columns to cut GDDR7 row-buffer/TLB thrashing and group binary searches by 4x.
constexpr unsigned TILE_ROW_STRIPS_LARGE = 4;
constexpr size_t TILE_MULTI_STRIP_MIN_ROWS = 2048;

struct SwizzledTileGrid {
    dim3 grid;
    uint32_t col_tiles;
    size_t row_blocks;
    unsigned row_strips;
};

SwizzledTileGrid make_tile_grid(size_t rows, size_t columns) {
    const unsigned row_strips = rows >= TILE_MULTI_STRIP_MIN_ROWS ? TILE_ROW_STRIPS_LARGE : 1U;
    const size_t rows_per_block = static_cast<size_t>(TILE) * row_strips;
    const size_t row_blocks = (rows + rows_per_block - 1) / rows_per_block;
    const size_t col_tiles = (columns + TILE - 1) / TILE;
    const size_t max_rows_per_slice = (size_t(1) << 30) / (col_tiles ? col_tiles : 1);
    const size_t rows_per_slice = row_blocks < max_rows_per_slice ? row_blocks : max_rows_per_slice;
    const size_t y_slices = (row_blocks + rows_per_slice - 1) / rows_per_slice;
    return {
        dim3(static_cast<unsigned>(rows_per_slice * col_tiles),
             static_cast<unsigned>(y_slices)),
        static_cast<uint32_t>(col_tiles),
        row_blocks,
        row_strips,
    };
}

__device__ __forceinline__ size_t reverse_bits(size_t index, unsigned log) {
    return log == 0 ? 0 : static_cast<size_t>(__brev(static_cast<unsigned>(index)) >> (32 - log));
}

__device__ __forceinline__ unsigned reverse5(unsigned x) {
    return __brev(x) >> 27;
}

// Row-major rows [0, height) of columns [first, first + count) into the
// column-major panel (columns `column_stride` apart), canonical, through
// a shared-memory tile so both sides are coalesced.
__global__ void gather_tiles(const uint64_t* __restrict__ source, size_t height, size_t width, size_t first,
                             size_t count, size_t column_stride, uint64_t* __restrict__ panel,
                             uint32_t col_tiles, size_t row_blocks, unsigned row_strips) {
    __shared__ uint64_t tile[TILE][TILE + 1];
    const size_t linear = static_cast<size_t>(blockIdx.y) * gridDim.x + blockIdx.x;
    const size_t row_block = linear / col_tiles;
    if (row_block >= row_blocks) return;
    const size_t col_tile = linear - row_block * col_tiles;
    const size_t col0 = col_tile * TILE;
    const size_t base_row = row_block * (static_cast<size_t>(TILE) * row_strips);
    const bool full_cols = (col0 + TILE <= count);
    for (unsigned s = 0; s < row_strips; ++s) {
        const size_t row0 = base_row + static_cast<size_t>(s) * TILE;
        if (row0 >= height) break;
        if (s > 0) __syncthreads();
        if (row0 + TILE <= height && full_cols) {
            const size_t col = col0 + threadIdx.x;
            #pragma unroll
            for (unsigned r = 0; r < TILE; r += TILE_ROWS) {
                const unsigned rr = r + threadIdx.y;
                tile[rr][threadIdx.x] =
                    multi_stark_cuda::canonicalize(__ldg(source + (row0 + rr) * width + first + col));
            }
            __syncthreads();
            const size_t row = row0 + threadIdx.x;
            #pragma unroll
            for (unsigned c = 0; c < TILE; c += TILE_ROWS) {
                const unsigned cc = c + threadIdx.y;
                panel[(col0 + cc) * column_stride + row] = tile[threadIdx.x][cc];
            }
        } else {
            for (unsigned r = threadIdx.y; r < TILE; r += TILE_ROWS) {
                const size_t row = row0 + r, col = col0 + threadIdx.x;
                if (row < height && col < count)
                    tile[r][threadIdx.x] =
                        multi_stark_cuda::canonicalize(__ldg(source + row * width + first + col));
            }
            __syncthreads();
            for (unsigned c = threadIdx.y; c < TILE; c += TILE_ROWS) {
                const size_t col = col0 + c, row = row0 + threadIdx.x;
                if (row < height && col < count) panel[col * column_stride + row] = tile[threadIdx.x][c];
            }
        }
    }
}

// The column panel back into row-major storage without a row permutation.
__global__ void scatter_tiles(const uint64_t* __restrict__ panel, size_t rows, size_t column_stride, size_t width,
                              size_t first, size_t count,
                              uint64_t* __restrict__ values,
                              uint32_t col_tiles, size_t row_blocks, unsigned row_strips) {
    __shared__ uint64_t tile[TILE][TILE + 1];
    const size_t linear = static_cast<size_t>(blockIdx.y) * gridDim.x + blockIdx.x;
    const size_t row_block = linear / col_tiles;
    if (row_block >= row_blocks) return;
    const size_t col_tile = linear - row_block * col_tiles;
    const size_t col0 = col_tile * TILE;
    const size_t base_row = row_block * (static_cast<size_t>(TILE) * row_strips);
    const bool full_cols = (col0 + TILE <= count);
    for (unsigned s = 0; s < row_strips; ++s) {
        const size_t row0 = base_row + static_cast<size_t>(s) * TILE;
        if (row0 >= rows) break;
        if (s > 0) __syncthreads();
        if (row0 + TILE <= rows && full_cols) {
            const size_t row = row0 + threadIdx.x;
            #pragma unroll
            for (unsigned c = 0; c < TILE; c += TILE_ROWS) {
                const unsigned cc = c + threadIdx.y;
                tile[cc][threadIdx.x] = __ldg(panel + (col0 + cc) * column_stride + row);
            }
            __syncthreads();
            const size_t col = col0 + threadIdx.x;
            #pragma unroll
            for (unsigned r = 0; r < TILE; r += TILE_ROWS) {
                const unsigned rr = r + threadIdx.y;
                values[(row0 + rr) * width + first + col] = tile[threadIdx.x][rr];
            }
        } else {
            for (unsigned c = threadIdx.y; c < TILE; c += TILE_ROWS) {
                const size_t col = col0 + c, row = row0 + threadIdx.x;
                if (row < rows && col < count) tile[c][threadIdx.x] = __ldg(panel + col * column_stride + row);
            }
            __syncthreads();
            for (unsigned r = threadIdx.y; r < TILE; r += TILE_ROWS) {
                const size_t row = row0 + r, col = col0 + threadIdx.x;
                if (row < rows && col < count) {
                    values[row * width + first + col] = tile[threadIdx.x][r];
                }
            }
        }
    }
}

// Fallback expansion with coefficient-order restoration for small domains
// (log_height < 10).
__global__ void shift_columns(const uint64_t* __restrict__ coefficients, size_t coeff_stride,
                              const uint64_t* __restrict__ shift_powers,
                              size_t height, unsigned log_height, size_t extended_height,
                              size_t panel_stride, uint64_t* __restrict__ panel) {
    const size_t column = blockIdx.y;
    const size_t stride = static_cast<size_t>(blockDim.x) * gridDim.x;
    for (size_t i = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x; i < extended_height; i += stride) {
        uint64_t value = 0;
        if (i < height)
            value = multi_stark_cuda::goldilocks_mul(
                __ldg(coefficients + column * coeff_stride + reverse_bits(i, log_height)),
                __ldg(shift_powers + i));
        panel[column * panel_stride + i] = value;
    }
}

// Coalesced shared-memory-tiled bit-reversal + coset shift + 128-bit vectorized
// zero-fill for log_height >= 10 (height >= 1024).
// Splits each log_height-bit index into (hi[5] | mid[L-10] | lo[5]):
//   rev(hi | mid | lo) = rev5(lo) | rev(mid) | rev5(hi).
// Holding `mid` fixed lets both the input read and output write run as 32-wide
// coalesced cache-line transfers through a 32x33 bank-conflict-free tile.
__global__ void shift_columns_tiled(const uint64_t* __restrict__ coefficients, size_t coeff_stride,
                                    const uint64_t* __restrict__ shift_powers,
                                    size_t height, unsigned log_height, size_t extended_height,
                                    size_t panel_stride, uint64_t* __restrict__ panel,
                                    bool col_on_x) {
    __shared__ uint64_t tile[32][33];
    const size_t column = col_on_x ? static_cast<size_t>(blockIdx.x)
                                   : static_cast<size_t>(blockIdx.y);
    const size_t mid = col_on_x ? static_cast<size_t>(blockIdx.y)
                                : static_cast<size_t>(blockIdx.x);
    const unsigned mid_bits = log_height - 10;
    const size_t mid_rev = reverse_bits(mid, mid_bits);
    const unsigned hi_shift = log_height - 5;
    const unsigned tx = threadIdx.x;
    const unsigned ty = threadIdx.y;

    const uint64_t* __restrict__ src_col = coefficients + column * coeff_stride;
    uint64_t* __restrict__ dst_col = panel + column * panel_stride;

    const size_t src_mid = (mid_rev << 5) | tx;
    #pragma unroll
    for (unsigned r = 0; r < 32; r += 8) {
        const unsigned rr = r + ty;
        // Storing at row `reverse5(rr)` (constant per warp) keeps loads
        // conflict-free and makes the transposed read `tile[tx][reverse5(rr)]`
        // bank-conflict-free across every half-warp as well.
        tile[reverse5(rr)][tx] = __ldg(src_col + ((static_cast<size_t>(rr) << hi_shift) | src_mid));
    }
    __syncthreads();

    const size_t dst_mid = (mid << 5) | tx;
    #pragma unroll
    for (unsigned r = 0; r < 32; r += 8) {
        const unsigned rr = r + ty;
        const size_t dst = (static_cast<size_t>(rr) << hi_shift) | dst_mid;
        const uint64_t coeff = tile[tx][reverse5(rr)];
        const uint64_t power = __ldg(shift_powers + dst);
        dst_col[dst] = multi_stark_cuda::goldilocks_mul(coeff, power);
    }

    // Vectorized 128-bit zero-fill of [height, extended_height). Both `dst_col`
    // (128B-aligned padded stride) and `height` (>= 1024) are 16-byte aligned.
    const unsigned tid = ty * 32 + tx;
    const ulonglong2 zero2 = make_ulonglong2(0ULL, 0ULL);
    for (size_t base = height + (mid << 10); base < extended_height; base += height) {
        ulonglong2* __restrict__ dst2 = reinterpret_cast<ulonglong2*>(dst_col + base);
        dst2[tid] = zero2;
        dst2[tid + 256] = zero2;
    }
}

cudaError_t launch_shift_columns(const uint64_t* coefficients, size_t coeff_stride,
                                 const uint64_t* shift_powers, size_t height,
                                 unsigned log_height, size_t extended_height,
                                 size_t panel_stride, uint64_t* panel, size_t count) {
    if (log_height >= 10) {
        const size_t mid_count = height >> 10;
        const bool col_on_x = (mid_count <= 65535);
        const dim3 grid = col_on_x
            ? dim3(static_cast<unsigned>(count), static_cast<unsigned>(mid_count))
            : dim3(static_cast<unsigned>(mid_count), static_cast<unsigned>(count));
        shift_columns_tiled<<<grid, dim3(32, 8), 0, cudaStreamPerThread>>>(
            coefficients, coeff_stride, shift_powers, height, log_height,
            extended_height, panel_stride, panel, col_on_x);
    } else {
        const dim3 column_grid(blocks_for_total(extended_height), static_cast<unsigned>(count));
        shift_columns<<<column_grid, PANEL_THREADS, 0, cudaStreamPerThread>>>(
            coefficients, coeff_stride, shift_powers, height, log_height,
            extended_height, panel_stride, panel);
    }
    return cudaGetLastError();
}

// The gather and scatter for a narrow panel: one thread per row moves its
// few words, the panel side coalesced across the block; the tiled
// transpose would leave most of its block idle on such panels.
__global__ void gather_rows(const uint64_t* __restrict__ source, size_t height, size_t width, size_t first,
                            unsigned count, size_t column_stride, uint64_t* __restrict__ panel) {
    const size_t stride = static_cast<size_t>(blockDim.x) * gridDim.x;
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x; row < height; row += stride) {
        const uint64_t* in = source + row * width + first;
        for (unsigned c = 0; c < count; ++c) panel[c * column_stride + row] = multi_stark_cuda::canonicalize(in[c]);
    }
}

__global__ void scatter_rows(const uint64_t* __restrict__ panel, size_t rows, size_t column_stride, size_t width,
                             size_t first, unsigned count,
                             uint64_t* __restrict__ values) {
    const size_t stride = static_cast<size_t>(blockDim.x) * gridDim.x;
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x; row < rows; row += stride) {
        uint64_t* out = values + row * width + first;
        for (unsigned c = 0; c < count; ++c) out[c] = panel[c * column_stride + row];
    }
}

// The panel's gather and scatter by the matrix width.
cudaError_t gather_panel(const uint64_t* source, size_t height, size_t width, size_t first, size_t count,
                         size_t column_stride, uint64_t* panel) {
    if (width < NARROW_MATRIX) {
        gather_rows<<<blocks_for_total(height), PANEL_THREADS, 0, cudaStreamPerThread>>>(
            source, height, width, first, static_cast<unsigned>(count), column_stride, panel);
    } else {
        const SwizzledTileGrid tg = make_tile_grid(height, count);
        gather_tiles<<<tg.grid, dim3(TILE, TILE_ROWS), 0, cudaStreamPerThread>>>(
            source, height, width, first, count, column_stride, panel,
            tg.col_tiles, tg.row_blocks, tg.row_strips);
    }
    return cudaGetLastError();
}

cudaError_t scatter_panel(const uint64_t* panel, size_t rows, size_t column_stride, size_t width, size_t first,
                          size_t count,  uint64_t* values) {
    if (width < NARROW_MATRIX) {
        scatter_rows<<<blocks_for_total(rows), PANEL_THREADS, 0, cudaStreamPerThread>>>(
            panel, rows, column_stride, width, first, static_cast<unsigned>(count), values);
    } else {
        const SwizzledTileGrid tg = make_tile_grid(rows, count);
        scatter_tiles<<<tg.grid, dim3(TILE, TILE_ROWS), 0, cudaStreamPerThread>>>(
            panel, rows, column_stride, width, first, count, values,
            tg.col_tiles, tg.row_blocks, tg.row_strips);
    }
    return cudaGetLastError();
}

constexpr size_t INLINE_LDE_GROUP_ITEMS = 64;

__device__ __forceinline__ const MultiStarkLdeGroupItem& find_lde_group_item(
    const MultiStarkLdeGroupItem* items, uint32_t count, uint32_t global_col) {
    uint32_t lo = 0;
    uint32_t hi = count;
    while (lo + 1 < hi) {
        const uint32_t mid = lo + ((hi - lo) >> 1);
        if (items[mid].col_prefix <= global_col) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return items[lo];
}

struct InlineLdeGroupSource {
    MultiStarkLdeGroupItem items[INLINE_LDE_GROUP_ITEMS];
    uint32_t count;

    __device__ __forceinline__ const MultiStarkLdeGroupItem& find(uint32_t global_col) const {
        return find_lde_group_item(items, count, global_col);
    }
};

struct PtrLdeGroupSource {
    const MultiStarkLdeGroupItem* items;
    uint32_t count;

    __device__ __forceinline__ const MultiStarkLdeGroupItem& find(uint32_t global_col) const {
        return find_lde_group_item(items, count, global_col);
    }
};

// Gather a panel of columns spanning multiple same-height row-major matrices
// into a contiguous column-major panel through a shared-memory transpose tile.
// Each thread resolves its matrix descriptor once and reuses it across all row strips.
template <typename GroupSource>
__global__ void gather_group_tiles(GroupSource source, size_t height, size_t first, size_t count,
                                   size_t column_stride, uint64_t* __restrict__ panel,
                                   uint32_t col_tiles, size_t row_blocks, unsigned row_strips) {
    __shared__ uint64_t tile[TILE][TILE + 1];
    const size_t linear = static_cast<size_t>(blockIdx.y) * gridDim.x + blockIdx.x;
    const size_t row_block = linear / col_tiles;
    if (row_block >= row_blocks) return;
    const size_t col_tile = linear - row_block * col_tiles;
    const size_t col0 = col_tile * TILE;
    const size_t base_row = row_block * (static_cast<size_t>(TILE) * row_strips);
    const bool full_cols = (col0 + TILE <= count);
    const size_t col_in_panel = col0 + threadIdx.x;
    const uint64_t* m_trace = nullptr;
    size_t m_width = 0;
    size_t local_col = 0;
    if (col_in_panel < count) {
        const uint32_t global_col = static_cast<uint32_t>(first + col_in_panel);
        const MultiStarkLdeGroupItem& item = source.find(global_col);
        m_trace = item.trace;
        m_width = item.width;
        local_col = global_col - item.col_prefix;
    }
    for (unsigned s = 0; s < row_strips; ++s) {
        const size_t row0 = base_row + static_cast<size_t>(s) * TILE;
        if (row0 >= height) break;
        if (s > 0) __syncthreads();
        if (row0 + TILE <= height && full_cols) {
            #pragma unroll
            for (unsigned r = 0; r < TILE; r += TILE_ROWS) {
                const unsigned rr = r + threadIdx.y;
                tile[rr][threadIdx.x] =
                    multi_stark_cuda::canonicalize(__ldg(m_trace + (row0 + rr) * m_width + local_col));
            }
            __syncthreads();
            const size_t row = row0 + threadIdx.x;
            #pragma unroll
            for (unsigned c = 0; c < TILE; c += TILE_ROWS) {
                const unsigned cc = c + threadIdx.y;
                panel[(col0 + cc) * column_stride + row] = tile[threadIdx.x][cc];
            }
        } else {
            for (unsigned r = threadIdx.y; r < TILE; r += TILE_ROWS) {
                const size_t row = row0 + r;
                if (row < height && col_in_panel < count) {
                    tile[r][threadIdx.x] =
                        multi_stark_cuda::canonicalize(__ldg(m_trace + row * m_width + local_col));
                }
            }
            __syncthreads();
            for (unsigned c = threadIdx.y; c < TILE; c += TILE_ROWS) {
                const size_t col = col0 + c, row = row0 + threadIdx.x;
                if (row < height && col < count) panel[col * column_stride + row] = tile[threadIdx.x][c];
            }
        }
    }
}

// Scatter a column-major LDE panel back into each matrix's row-major storage.
template <typename GroupSource>
__global__ void scatter_group_tiles(const uint64_t* __restrict__ panel, size_t rows, size_t column_stride,
                                    GroupSource source, size_t first, size_t count,
                                    uint32_t col_tiles, size_t row_blocks, unsigned row_strips) {
    __shared__ uint64_t tile[TILE][TILE + 1];
    const size_t linear = static_cast<size_t>(blockIdx.y) * gridDim.x + blockIdx.x;
    const size_t row_block = linear / col_tiles;
    if (row_block >= row_blocks) return;
    const size_t col_tile = linear - row_block * col_tiles;
    const size_t col0 = col_tile * TILE;
    const size_t base_row = row_block * (static_cast<size_t>(TILE) * row_strips);
    const bool full_cols = (col0 + TILE <= count);
    const size_t col_in_panel = col0 + threadIdx.x;
    uint64_t* m_values = nullptr;
    size_t m_width = 0;
    size_t local_col = 0;
    if (col_in_panel < count) {
        const uint32_t global_col = static_cast<uint32_t>(first + col_in_panel);
        const MultiStarkLdeGroupItem& item = source.find(global_col);
        m_values = item.values;
        m_width = item.width;
        local_col = global_col - item.col_prefix;
    }
    for (unsigned s = 0; s < row_strips; ++s) {
        const size_t row0 = base_row + static_cast<size_t>(s) * TILE;
        if (row0 >= rows) break;
        if (s > 0) __syncthreads();
        if (row0 + TILE <= rows && full_cols) {
            const size_t row = row0 + threadIdx.x;
            #pragma unroll
            for (unsigned c = 0; c < TILE; c += TILE_ROWS) {
                const unsigned cc = c + threadIdx.y;
                tile[cc][threadIdx.x] = __ldg(panel + (col0 + cc) * column_stride + row);
            }
            __syncthreads();
            #pragma unroll
            for (unsigned r = 0; r < TILE; r += TILE_ROWS) {
                const unsigned rr = r + threadIdx.y;
                m_values[(row0 + rr) * m_width + local_col] = tile[threadIdx.x][rr];
            }
        } else {
            for (unsigned c = threadIdx.y; c < TILE; c += TILE_ROWS) {
                const size_t col = col0 + c, row = row0 + threadIdx.x;
                if (row < rows && col < count) tile[c][threadIdx.x] = __ldg(panel + col * column_stride + row);
            }
            __syncthreads();
            for (unsigned r = threadIdx.y; r < TILE; r += TILE_ROWS) {
                const size_t row = row0 + r;
                if (row < rows && col_in_panel < count) {
                    m_values[row * m_width + local_col] = tile[threadIdx.x][r];
                }
            }
        }
    }
}

unsigned log2_exact(size_t value) {
    unsigned log = 0;
    while ((size_t(1) << log) < value) ++log;
    return log;
}

// The `count` columns of a panel, `stride` elements apart, through batched
// launch sequences of as many columns as the group budget holds.
int transform_columns(int device, uint64_t* panel, uint32_t lg, int order, int direction, size_t count,
                      size_t stride, size_t group) {
    if (lg == 0) return 0;
    int result = 0;
    for (size_t first = 0; result == 0 && first < count; first += group) {
        const size_t batch = count - first < group ? count - first : group;
        result = ntt_batch_device(device, panel + first * stride, lg, order, direction, 0,
                                  static_cast<uint32_t>(batch), stride);
    }
    return result;
}

template <typename GroupSource>
int run_coset_lde_group(int device, GroupSource source, const MultiStarkNttPlan* plan,
                        const uint64_t* shift_powers) {
    const size_t height = plan->height, width = plan->width;
    const size_t extended_height = plan->extended_height, columns = plan->columns;
    const size_t a_stride = padded_column_stride(height);
    const size_t b_stride = padded_column_stride(extended_height);
    if (columns == 0 || plan->scratch_bytes < columns * (a_stride + b_stride) * sizeof(uint64_t)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const unsigned log_height = log2_exact(height), log_extended = log2_exact(extended_height);
    uint64_t* scratch = nullptr;
    cudaError_t status = cudaMallocAsync(reinterpret_cast<void**>(&scratch), plan->scratch_bytes,
                                         cudaStreamPerThread);
    if (status != cudaSuccess) return static_cast<int>(status);
    uint64_t* a = scratch;
    uint64_t* b = scratch + columns * a_stride;
    int result = 0;
    for (size_t first = 0; result == 0 && first < width; first += columns) {
        const size_t count = width - first < columns ? width - first : columns;
        const SwizzledTileGrid gather_tg = make_tile_grid(height, count);
        gather_group_tiles<<<gather_tg.grid, dim3(TILE, TILE_ROWS), 0, cudaStreamPerThread>>>(
            source, height, first, count, a_stride, a,
            gather_tg.col_tiles, gather_tg.row_blocks, gather_tg.row_strips);
        result = static_cast<int>(cudaGetLastError());
        if (result == 0) result = transform_columns(device, a, log_height, 1, 1, count, a_stride, plan->inverse_group);
        if (result == 0) {
            result = static_cast<int>(launch_shift_columns(
                a, a_stride, shift_powers, height, log_height, extended_height, b_stride, b, count));
        }
        if (result == 0) {
            result = transform_columns(device, b, log_extended, 1, 0, count, b_stride, plan->forward_group);
        }
        if (result == 0) {
            const SwizzledTileGrid scatter_tg = make_tile_grid(extended_height, count);
            scatter_group_tiles<<<scatter_tg.grid, dim3(TILE, TILE_ROWS), 0, cudaStreamPerThread>>>(
                b, extended_height, b_stride, source, first, count,
                scatter_tg.col_tiles, scatter_tg.row_blocks, scatter_tg.row_strips);
            result = static_cast<int>(cudaGetLastError());
        }
    }
    const cudaError_t freed = cudaFreeAsync(scratch, cudaStreamPerThread);
    if (result == 0) result = static_cast<int>(freed);
    return result;
}

template <typename GroupSource>
int run_forward_group(int device, GroupSource source, const MultiStarkNttPlan* plan) {
    const size_t height = plan->height, width = plan->width, columns = plan->columns;
    const size_t p_stride = padded_column_stride(height);
    if (columns == 0 || plan->scratch_bytes < columns * p_stride * sizeof(uint64_t)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const unsigned log_height = log2_exact(height);
    uint64_t* panel = nullptr;
    cudaError_t status =
        cudaMallocAsync(reinterpret_cast<void**>(&panel), plan->scratch_bytes, cudaStreamPerThread);
    if (status != cudaSuccess) return static_cast<int>(status);
    int result = 0;
    for (size_t first = 0; result == 0 && first < width; first += columns) {
        const size_t count = width - first < columns ? width - first : columns;
        const SwizzledTileGrid tg = make_tile_grid(height, count);
        gather_group_tiles<<<tg.grid, dim3(TILE, TILE_ROWS), 0, cudaStreamPerThread>>>(
            source, height, first, count, p_stride, panel,
            tg.col_tiles, tg.row_blocks, tg.row_strips);
        result = static_cast<int>(cudaGetLastError());
        if (result == 0) {
            result = transform_columns(device, panel, log_height, 1, 0, count, p_stride, plan->forward_group);
        }
        if (result == 0) {
            scatter_group_tiles<<<tg.grid, dim3(TILE, TILE_ROWS), 0, cudaStreamPerThread>>>(
                panel, height, p_stride, source, first, count,
                tg.col_tiles, tg.row_blocks, tg.row_strips);
            result = static_cast<int>(cudaGetLastError());
        }
    }
    const cudaError_t freed = cudaFreeAsync(panel, cudaStreamPerThread);
    if (result == 0) result = static_cast<int>(freed);
    return result;
}

}  // namespace

extern "C" int multi_stark_sppark_l2_bytes(int device, size_t* bytes) noexcept try {
    if (!bytes) return static_cast<int>(cudaErrorInvalidValue);
    int l2 = 0;
    const cudaError_t status = cudaDeviceGetAttribute(&l2, cudaDevAttrL2CacheSize, device);
    if (status == cudaSuccess) *bytes = l2 > 0 ? size_t(l2) : size_t(64) << 20;
    return static_cast<int>(status);
} catch (...) {
    return caught_cuda_status(device);
}

extern "C" int multi_stark_sppark_coset_lde(int device, const uint64_t* trace, uint64_t* values,
                                            const MultiStarkNttPlan* plan,
                                            const uint64_t* shift_powers) noexcept try {
    const size_t height = plan->height, width = plan->width;
    const size_t extended_height = plan->extended_height, columns = plan->columns;
    const size_t a_stride = padded_column_stride(height);
    const size_t b_stride = padded_column_stride(extended_height);
    if (columns == 0 || plan->scratch_bytes < columns * (a_stride + b_stride) * sizeof(uint64_t)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const unsigned log_height = log2_exact(height), log_extended = log2_exact(extended_height);
    cudaError_t status = cudaSetDevice(device);
    if (status != cudaSuccess) return static_cast<int>(status);
    // Pool allocation and freeing follow all panel kernels on the same stream.
    // CUPTI 2026.2.1 faults when tracing an async free of non-pool memory.
    uint64_t* scratch = nullptr;
    status = cudaMallocAsync(reinterpret_cast<void**>(&scratch), plan->scratch_bytes, cudaStreamPerThread);
    if (status != cudaSuccess) return static_cast<int>(status);
    uint64_t* a = scratch;
    uint64_t* b = scratch + columns * a_stride;
    int result = 0;
    for (size_t first = 0; result == 0 && first < width; first += columns) {
        const size_t count = width - first < columns ? width - first : columns;
        result = static_cast<int>(gather_panel(trace, height, width, first, count, a_stride, a));
        if (result == 0) result = transform_columns(device, a, log_height, 1, 1, count, a_stride, plan->inverse_group);
        if (result == 0) {
            result = static_cast<int>(launch_shift_columns(
                a, a_stride, shift_powers, height, log_height, extended_height, b_stride, b, count));
        }
        if (result == 0) result = transform_columns(device, b, log_extended, 1, 0, count, b_stride, plan->forward_group);
        if (result == 0)
            result = static_cast<int>(scatter_panel(b, extended_height, b_stride, width, first, count, values));
    }
    const cudaError_t freed = cudaFreeAsync(scratch, cudaStreamPerThread);
    if (result == 0) result = static_cast<int>(freed);
    return result;
} catch (...) {
    return caught_cuda_status(device);
}

extern "C" int multi_stark_sppark_coset_lde_group(int device,
                                                  const MultiStarkLdeGroupItem* host_items,
                                                  size_t item_count,
                                                  const MultiStarkNttPlan* plan,
                                                  const uint64_t* shift_powers) noexcept try {
    if (!host_items || item_count == 0 || !plan || !shift_powers) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    if (item_count == 1) {
        return multi_stark_sppark_coset_lde(device, host_items[0].trace, host_items[0].values,
                                            plan, shift_powers);
    }
    if (plan->width > std::numeric_limits<uint32_t>::max() ||
        item_count > std::numeric_limits<uint32_t>::max()) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device);
    if (status != cudaSuccess) return static_cast<int>(status);
    if (item_count <= INLINE_LDE_GROUP_ITEMS) {
        InlineLdeGroupSource source{};
        source.count = static_cast<uint32_t>(item_count);
        for (size_t i = 0; i < item_count; ++i) {
            source.items[i] = host_items[i];
        }
        return run_coset_lde_group(device, source, plan, shift_powers);
    }
    MultiStarkLdeGroupItem* d_items = nullptr;
    const size_t bytes = item_count * sizeof(MultiStarkLdeGroupItem);
    status = cudaMallocAsync(reinterpret_cast<void**>(&d_items), bytes, cudaStreamPerThread);
    if (status != cudaSuccess) return static_cast<int>(status);
    status = cudaMemcpyAsync(d_items, host_items, bytes, cudaMemcpyHostToDevice,
                             cudaStreamPerThread);
    int result = static_cast<int>(status);
    if (result == 0) {
        PtrLdeGroupSource source{d_items, static_cast<uint32_t>(item_count)};
        result = run_coset_lde_group(device, source, plan, shift_powers);
    }
    const cudaError_t freed = cudaFreeAsync(d_items, cudaStreamPerThread);
    if (result == 0) result = static_cast<int>(freed);
    return result;
} catch (...) {
    return caught_cuda_status(device);
}

extern "C" int multi_stark_sppark_forward(int device, uint64_t* values, const MultiStarkNttPlan* plan) noexcept try {
    const size_t height = plan->height, width = plan->width, columns = plan->columns;
    const size_t p_stride = padded_column_stride(height);
    if (columns == 0 || plan->scratch_bytes < columns * p_stride * sizeof(uint64_t)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const unsigned log_height = log2_exact(height);
    cudaError_t status = cudaSetDevice(device);
    if (status != cudaSuccess) return static_cast<int>(status);
    uint64_t* panel = nullptr;
    status = cudaMallocAsync(reinterpret_cast<void**>(&panel), plan->scratch_bytes, cudaStreamPerThread);
    if (status != cudaSuccess) return static_cast<int>(status);
    int result = 0;
    for (size_t first = 0; result == 0 && first < width; first += columns) {
        const size_t count = width - first < columns ? width - first : columns;
        result = static_cast<int>(gather_panel(values, height, width, first, count, p_stride, panel));
        if (result == 0) result = transform_columns(device, panel, log_height, 1, 0, count, p_stride, plan->forward_group);
        if (result == 0)
            result = static_cast<int>(scatter_panel(panel, height, p_stride, width, first, count, values));
    }
    const cudaError_t freed = cudaFreeAsync(panel, cudaStreamPerThread);
    if (result == 0) result = static_cast<int>(freed);
    return result;
} catch (...) {
    return caught_cuda_status(device);
}

// Row-major shifted coefficients `[0, coeff_height)` of columns
// `[first, first + count)` gathered into column-major `panel` (stride
// `column_stride`, total rows `lde_height`), optionally scaled by `row_powers[row]`,
// and zero-filled on `[coeff_height, lde_height)` in one fused pass.
__global__ void gather_scale_zero_tiles(
    const uint64_t* __restrict__ source, size_t coeff_height, size_t source_width,
    size_t first, size_t count, size_t lde_height, size_t column_stride,
    const uint64_t* __restrict__ row_powers, uint64_t* __restrict__ panel,
    uint32_t col_tiles, size_t row_blocks, unsigned row_strips) {
    __shared__ uint64_t tile[TILE][TILE + 1];
    const size_t linear = static_cast<size_t>(blockIdx.y) * gridDim.x + blockIdx.x;
    const size_t row_block = linear / col_tiles;
    if (row_block >= row_blocks) return;
    const size_t col_tile = linear - row_block * col_tiles;
    const size_t col0 = col_tile * TILE;
    const size_t base_row = row_block * (static_cast<size_t>(TILE) * row_strips);
    const bool full_cols = (col0 + TILE <= count);
    for (unsigned s = 0; s < row_strips; ++s) {
        const size_t row0 = base_row + static_cast<size_t>(s) * TILE;
        if (row0 >= coeff_height) break;
        if (s > 0) __syncthreads();
        if (row0 + TILE <= coeff_height && full_cols) {
            const size_t col = col0 + threadIdx.x;
            #pragma unroll
            for (unsigned r = 0; r < TILE; r += TILE_ROWS) {
                const unsigned rr = r + threadIdx.y;
                uint64_t v = multi_stark_cuda::canonicalize(
                    __ldg(source + (row0 + rr) * source_width + first + col));
                if (row_powers != nullptr) {
                    v = multi_stark_cuda::goldilocks_mul(v, __ldg(row_powers + row0 + rr));
                }
                tile[rr][threadIdx.x] = v;
            }
            __syncthreads();
            const size_t row = row0 + threadIdx.x;
            #pragma unroll
            for (unsigned c = 0; c < TILE; c += TILE_ROWS) {
                const unsigned cc = c + threadIdx.y;
                panel[(col0 + cc) * column_stride + row] = tile[threadIdx.x][cc];
            }
        } else {
            for (unsigned r = threadIdx.y; r < TILE; r += TILE_ROWS) {
                const size_t row = row0 + r, col = col0 + threadIdx.x;
                if (row < coeff_height && col < count) {
                    uint64_t v = multi_stark_cuda::canonicalize(
                        __ldg(source + row * source_width + first + col));
                    if (row_powers != nullptr) {
                        v = multi_stark_cuda::goldilocks_mul(v, __ldg(row_powers + row));
                    }
                    tile[r][threadIdx.x] = v;
                }
            }
            __syncthreads();
            for (unsigned c = threadIdx.y; c < TILE; c += TILE_ROWS) {
                const size_t col = col0 + c, row = row0 + threadIdx.x;
                if (row < coeff_height && col < count) {
                    panel[col * column_stride + row] = tile[threadIdx.x][c];
                }
            }
        }
    }
}

__global__ void gather_scale_rows(
    const uint64_t* __restrict__ source, size_t coeff_height, size_t source_width,
    size_t first, unsigned count, size_t column_stride,
    const uint64_t* __restrict__ row_powers, uint64_t* __restrict__ panel) {
    const size_t stride = static_cast<size_t>(blockDim.x) * gridDim.x;
    for (size_t row = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
         row < coeff_height; row += stride) {
        const uint64_t* in = source + row * source_width + first;
        const uint64_t p = row_powers != nullptr ? __ldg(row_powers + row) : 1ULL;
        for (unsigned c = 0; c < count; ++c) {
            uint64_t v = multi_stark_cuda::canonicalize(in[c]);
            if (row_powers != nullptr) v = multi_stark_cuda::goldilocks_mul(v, p);
            panel[c * column_stride + row] = v;
        }
    }
}

__global__ void zero_panel_tail_2d(uint64_t* __restrict__ panel, size_t coeff_height,
                                   size_t lde_height, size_t column_stride,
                                   bool col_on_x) {
    const size_t col = col_on_x ? static_cast<size_t>(blockIdx.x)
                                : static_cast<size_t>(blockIdx.y);
    const size_t rblk = col_on_x ? static_cast<size_t>(blockIdx.y)
                                 : static_cast<size_t>(blockIdx.x);
    const size_t tail = lde_height - coeff_height;
    uint64_t* __restrict__ dst = panel + col * column_stride + coeff_height;
    // Fast 128-bit vectorized stores when aligned (`tail >= 2` and 16-byte aligned).
    const bool aligned16 = ((reinterpret_cast<uintptr_t>(dst) & 15U) == 0U) && ((tail & 1U) == 0U);
    if (aligned16) {
        const size_t pairs = tail >> 1;
        const size_t stride = static_cast<size_t>(blockDim.x) * (col_on_x ? gridDim.y : gridDim.x);
        ulonglong2* __restrict__ dst2 = reinterpret_cast<ulonglong2*>(dst);
        const ulonglong2 z = make_ulonglong2(0ULL, 0ULL);
        for (size_t i = rblk * blockDim.x + threadIdx.x; i < pairs; i += stride) {
            dst2[i] = z;
        }
    } else {
        const size_t stride = static_cast<size_t>(blockDim.x) * (col_on_x ? gridDim.y : gridDim.x);
        for (size_t i = rblk * blockDim.x + threadIdx.x; i < tail; i += stride) {
            dst[i] = 0ULL;
        }
    }
}

cudaError_t launch_zero_panel_tail(uint64_t* panel, size_t coeff_height,
                                   size_t lde_height, size_t column_stride,
                                   size_t count) {
    if (coeff_height >= lde_height || count == 0) return cudaSuccess;
    const size_t tail = lde_height - coeff_height;
    const size_t work = (tail >= 2 && (tail & 1U) == 0U) ? (tail >> 1) : tail;
    size_t rblks = (work + PANEL_THREADS - 1) / PANEL_THREADS;
    if (rblks == 0) rblks = 1;
    if (rblks > 4096) rblks = 4096;
    const bool col_on_x = (count > 65535);
    const dim3 grid = col_on_x
        ? dim3(static_cast<unsigned>(count), static_cast<unsigned>(rblks))
        : dim3(static_cast<unsigned>(rblks), static_cast<unsigned>(count));
    zero_panel_tail_2d<<<grid, PANEL_THREADS, 0, cudaStreamPerThread>>>(
        panel, coeff_height, lde_height, column_stride, col_on_x);
    return cudaGetLastError();
}

// Fused 1D coalesced copy + optional `row_powers[r]` scaling + tail zero-fill
// from column-major `source[col * src_stride + r]` directly into column-major
// `panel[col * dst_stride + r]` (zero SMEM transpose, 128-bit vectorized when
// aligned!).
__global__ void copy_scale_zero_cols_2d(
    const uint64_t* __restrict__ source, size_t src_stride, size_t first_col,
    size_t coeff_height, size_t lde_height, size_t dst_stride,
    const uint64_t* __restrict__ row_powers, uint64_t* __restrict__ panel,
    bool col_on_x) {
    const size_t c = col_on_x ? static_cast<size_t>(blockIdx.x)
                              : static_cast<size_t>(blockIdx.y);
    const size_t rblk = col_on_x ? static_cast<size_t>(blockIdx.y)
                                 : static_cast<size_t>(blockIdx.x);
    const size_t rstride = static_cast<size_t>(blockDim.x) * (col_on_x ? gridDim.y : gridDim.x);
    const uint64_t* __restrict__ src = source + (first_col + c) * src_stride;
    uint64_t* __restrict__ dst = panel + c * dst_stride;

    const bool vec_ok =
        ((reinterpret_cast<uintptr_t>(src) & 15U) == 0U) &&
        ((reinterpret_cast<uintptr_t>(dst) & 15U) == 0U) &&
        ((coeff_height & 1U) == 0U) && ((lde_height & 1U) == 0U);
    if (vec_ok) {
        const size_t coeff_pairs = coeff_height >> 1;
        const size_t lde_pairs = lde_height >> 1;
        const ulonglong2* __restrict__ src2 = reinterpret_cast<const ulonglong2*>(src);
        ulonglong2* __restrict__ dst2 = reinterpret_cast<ulonglong2*>(dst);
        const ulonglong2* __restrict__ pow2 =
            row_powers != nullptr ? reinterpret_cast<const ulonglong2*>(row_powers) : nullptr;
        const ulonglong2 zero2 = make_ulonglong2(0ULL, 0ULL);
        for (size_t i = rblk * blockDim.x + threadIdx.x; i < lde_pairs; i += rstride) {
            if (i < coeff_pairs) {
                ulonglong2 v = __ldg(src2 + i);
                v.x = multi_stark_cuda::canonicalize(v.x);
                v.y = multi_stark_cuda::canonicalize(v.y);
                if (pow2 != nullptr) {
                    const ulonglong2 p = __ldg(pow2 + i);
                    v.x = multi_stark_cuda::goldilocks_mul(v.x, p.x);
                    v.y = multi_stark_cuda::goldilocks_mul(v.y, p.y);
                }
                dst2[i] = v;
            } else {
                dst2[i] = zero2;
            }
        }
    } else {
        for (size_t r = rblk * blockDim.x + threadIdx.x; r < lde_height; r += rstride) {
            if (r < coeff_height) {
                uint64_t v = multi_stark_cuda::canonicalize(__ldg(src + r));
                if (row_powers != nullptr) {
                    v = multi_stark_cuda::goldilocks_mul(v, __ldg(row_powers + r));
                }
                dst[r] = v;
            } else {
                dst[r] = 0ULL;
            }
        }
    }
}

cudaError_t launch_copy_scale_zero_cols(
    const uint64_t* source, size_t src_stride, size_t first_col,
    size_t coeff_height, size_t lde_height, size_t dst_stride,
    const uint64_t* row_powers, uint64_t* panel, size_t count) {
    if (count == 0 || lde_height == 0) return cudaSuccess;
    const size_t work = (lde_height >= 2 && (lde_height & 1U) == 0U && (coeff_height & 1U) == 0U)
                            ? (lde_height >> 1)
                            : lde_height;
    size_t rblks = (work + PANEL_THREADS - 1) / PANEL_THREADS;
    if (rblks == 0) rblks = 1;
    if (rblks > 4096) rblks = 4096;
    const bool col_on_x = (count > 65535);
    const dim3 grid = col_on_x
        ? dim3(static_cast<unsigned>(count), static_cast<unsigned>(rblks))
        : dim3(static_cast<unsigned>(rblks), static_cast<unsigned>(count));
    copy_scale_zero_cols_2d<<<grid, PANEL_THREADS, 0, cudaStreamPerThread>>>(
        source, src_stride, first_col, coeff_height, lde_height, dst_stride,
        row_powers, panel, col_on_x);
    return cudaGetLastError();
}

extern "C" size_t multi_stark_sppark_padded_column_stride(size_t rows) noexcept {
    return padded_column_stride(rows);
}

extern "C" int multi_stark_sppark_idft_shift(int device, const uint64_t* trace,
                                             uint64_t* out, const MultiStarkNttPlan* plan,
                                             const uint64_t* shift_powers) noexcept try {
    if (!trace || !out || !plan || !shift_powers || plan->height != plan->extended_height) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t height = plan->height, width = plan->width, columns = plan->columns;
    const size_t a_stride = padded_column_stride(height);
    if (columns == 0 || plan->scratch_bytes < columns * 2U * a_stride * sizeof(uint64_t)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const unsigned log_height = log2_exact(height);
    cudaError_t status = cudaSetDevice(device);
    if (status != cudaSuccess) return static_cast<int>(status);
    uint64_t* scratch = nullptr;
    status = cudaMallocAsync(reinterpret_cast<void**>(&scratch), plan->scratch_bytes,
                             cudaStreamPerThread);
    if (status != cudaSuccess) return static_cast<int>(status);
    uint64_t* a = scratch;
    uint64_t* b = scratch + columns * a_stride;
    int result = 0;
    for (size_t first = 0; result == 0 && first < width; first += columns) {
        const size_t count = width - first < columns ? width - first : columns;
        result = static_cast<int>(gather_panel(trace, height, width, first, count, a_stride, a));
        if (result == 0) {
            result = transform_columns(device, a, log_height, 1, 1, count, a_stride,
                                       plan->inverse_group);
        }
        if (result == 0) {
            result = static_cast<int>(launch_shift_columns(
                a, a_stride, shift_powers, height, log_height, height, a_stride, b, count));
        }
        if (result == 0) {
            result = static_cast<int>(scatter_panel(b, height, a_stride, width, first, count, out));
        }
    }
    const cudaError_t freed = cudaFreeAsync(scratch, cudaStreamPerThread);
    if (result == 0) result = static_cast<int>(freed);
    return result;
} catch (...) {
    return caught_cuda_status(device);
}

extern "C" int multi_stark_sppark_idft_shift_colmajor(int device, const uint64_t* trace,
                                                      uint64_t* out, const MultiStarkNttPlan* plan,
                                                      const uint64_t* shift_powers) noexcept try {
    if (!trace || !out || trace == out || !plan || !shift_powers ||
        plan->height != plan->extended_height) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t height = plan->height, width = plan->width, columns = plan->columns;
    const size_t a_stride = padded_column_stride(height);
    if (columns == 0 || plan->scratch_bytes < columns * a_stride * sizeof(uint64_t)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const unsigned log_height = log2_exact(height);
    cudaError_t status = cudaSetDevice(device);
    if (status != cudaSuccess) return static_cast<int>(status);
    // Only need `1x` panel `a`: `launch_shift_columns` writes directly into
    // column-major `out + first * height` (zero `b` buffer, zero `scatter_panel`!).
    const size_t a_bytes = columns * a_stride * sizeof(uint64_t);
    uint64_t* a = nullptr;
    status = cudaMallocAsync(reinterpret_cast<void**>(&a), a_bytes, cudaStreamPerThread);
    if (status != cudaSuccess) return static_cast<int>(status);
    int result = 0;
    for (size_t first = 0; result == 0 && first < width; first += columns) {
        const size_t count = width - first < columns ? width - first : columns;
        result = static_cast<int>(gather_panel(trace, height, width, first, count, a_stride, a));
        if (result == 0) {
            result = transform_columns(device, a, log_height, 1, 1, count, a_stride,
                                       plan->inverse_group);
        }
        if (result == 0) {
            result = static_cast<int>(launch_shift_columns(
                a, a_stride, shift_powers, height, log_height, height, height,
                out + first * height, count));
        }
    }
    const cudaError_t freed = cudaFreeAsync(a, cudaStreamPerThread);
    if (result == 0) result = static_cast<int>(freed);
    return result;
} catch (...) {
    return caught_cuda_status(device);
}

extern "C" int multi_stark_sppark_shifted_forward_ex(
    int device, const uint64_t* source, size_t coeff_height, size_t source_width,
    size_t source_col_stride, size_t column_start, uint64_t* values,
    const MultiStarkNttPlan* lde_plan, const uint64_t* row_powers) noexcept try {
    if (!source || !values || !lde_plan || coeff_height == 0 ||
        lde_plan->height != lde_plan->extended_height || coeff_height > lde_plan->height ||
        column_start > source_width || lde_plan->width > source_width - column_start ||
        (source_col_stride != 0 && source_col_stride < coeff_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t lde_height = lde_plan->height;
    const size_t width = lde_plan->width;
    const size_t columns = lde_plan->columns;
    const size_t p_stride = padded_column_stride(lde_height);
    if (columns == 0 || lde_plan->scratch_bytes < columns * p_stride * sizeof(uint64_t)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const unsigned log_lde = log2_exact(lde_height);
    cudaError_t status = cudaSetDevice(device);
    if (status != cudaSuccess) return static_cast<int>(status);
    uint64_t* panel = nullptr;
    status = cudaMallocAsync(reinterpret_cast<void**>(&panel), lde_plan->scratch_bytes,
                             cudaStreamPerThread);
    if (status != cudaSuccess) return static_cast<int>(status);
    int result = 0;
    for (size_t first = 0; result == 0 && first < width; first += columns) {
        const size_t count = width - first < columns ? width - first : columns;
        if (source_col_stride != 0) {
            result = static_cast<int>(launch_copy_scale_zero_cols(
                source, source_col_stride, column_start + first, coeff_height,
                lde_height, p_stride, row_powers, panel, count));
        } else {
            if (source_width < NARROW_MATRIX || count < NARROW_MATRIX) {
                gather_scale_rows<<<blocks_for_total(coeff_height), PANEL_THREADS, 0,
                                    cudaStreamPerThread>>>(
                    source, coeff_height, source_width, column_start + first,
                    static_cast<unsigned>(count), p_stride, row_powers, panel);
            } else {
                const SwizzledTileGrid tg = make_tile_grid(coeff_height, count);
                gather_scale_zero_tiles<<<tg.grid, dim3(TILE, TILE_ROWS), 0, cudaStreamPerThread>>>(
                    source, coeff_height, source_width, column_start + first, count, lde_height,
                    p_stride, row_powers, panel, tg.col_tiles, tg.row_blocks, tg.row_strips);
            }
            result = static_cast<int>(cudaGetLastError());
            if (result == 0 && coeff_height < lde_height) {
                result = static_cast<int>(
                    launch_zero_panel_tail(panel, coeff_height, lde_height, p_stride, count));
            }
        }
        if (result == 0) {
            result = transform_columns(device, panel, log_lde, 1, 0, count, p_stride,
                                       lde_plan->forward_group);
        }
        if (result == 0) {
            result = static_cast<int>(
                scatter_panel(panel, lde_height, p_stride, width, first, count, values));
        }
    }
    const cudaError_t freed = cudaFreeAsync(panel, cudaStreamPerThread);
    if (result == 0) result = static_cast<int>(freed);
    return result;
} catch (...) {
    return caught_cuda_status(device);
}

extern "C" int multi_stark_sppark_shifted_forward(
    int device, const uint64_t* source, size_t coeff_height, size_t source_width,
    size_t column_start, uint64_t* values, const MultiStarkNttPlan* lde_plan,
    const uint64_t* row_powers) noexcept {
    return multi_stark_sppark_shifted_forward_ex(
        device, source, coeff_height, source_width, 0, column_start, values,
        lde_plan, row_powers);
}

extern "C" int multi_stark_sppark_shifted_forward_colmajor(
    int device, const uint64_t* source, size_t coeff_height, size_t source_width,
    size_t source_col_stride, size_t column_start, uint64_t* values,
    const MultiStarkNttPlan* lde_plan, const uint64_t* row_powers) noexcept try {
    if (!source || !values || !lde_plan || coeff_height == 0 ||
        lde_plan->height != lde_plan->extended_height || coeff_height > lde_plan->height ||
        column_start > source_width || lde_plan->width > source_width - column_start ||
        (source_col_stride != 0 && source_col_stride < coeff_height)) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const size_t lde_height = lde_plan->height;
    const size_t width = lde_plan->width;
    const size_t columns = lde_plan->columns;
    const size_t p_stride = padded_column_stride(lde_height);
    if (columns == 0) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    const unsigned log_lde = log2_exact(lde_height);
    cudaError_t status = cudaSetDevice(device);
    if (status != cudaSuccess) return static_cast<int>(status);
    // Transform directly inside column-major `values` (`width * p_stride`
    // elements): ZERO `panel` scratch allocation AND ZERO `scatter_tiles`!
    int result = 0;
    for (size_t first = 0; result == 0 && first < width; first += columns) {
        const size_t count = width - first < columns ? width - first : columns;
        uint64_t* dst_panel = values + first * p_stride;
        if (source_col_stride != 0) {
            result = static_cast<int>(launch_copy_scale_zero_cols(
                source, source_col_stride, column_start + first, coeff_height,
                lde_height, p_stride, row_powers, dst_panel, count));
        } else {
            if (source_width < NARROW_MATRIX || count < NARROW_MATRIX) {
                gather_scale_rows<<<blocks_for_total(coeff_height), PANEL_THREADS, 0,
                                    cudaStreamPerThread>>>(
                    source, coeff_height, source_width, column_start + first,
                    static_cast<unsigned>(count), p_stride, row_powers, dst_panel);
            } else {
                const SwizzledTileGrid tg = make_tile_grid(coeff_height, count);
                gather_scale_zero_tiles<<<tg.grid, dim3(TILE, TILE_ROWS), 0, cudaStreamPerThread>>>(
                    source, coeff_height, source_width, column_start + first, count, lde_height,
                    p_stride, row_powers, dst_panel, tg.col_tiles, tg.row_blocks, tg.row_strips);
            }
            result = static_cast<int>(cudaGetLastError());
            if (result == 0 && coeff_height < lde_height) {
                result = static_cast<int>(
                    launch_zero_panel_tail(dst_panel, coeff_height, lde_height, p_stride, count));
            }
        }
        if (result == 0) {
            result = transform_columns(device, dst_panel, log_lde, 1, 0, count, p_stride,
                                       lde_plan->forward_group);
        }
    }
    return result;
} catch (...) {
    return caught_cuda_status(device);
}

extern "C" int multi_stark_sppark_forward_group(int device,
                                                const MultiStarkLdeGroupItem* host_items,
                                                size_t item_count,
                                                const MultiStarkNttPlan* plan) noexcept try {
    if (!host_items || item_count == 0 || !plan || plan->height != plan->extended_height ||
        plan->shift_powers != nullptr) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    if (item_count == 1) {
        return multi_stark_sppark_forward(device, host_items[0].values, plan);
    }
    if (plan->width > std::numeric_limits<uint32_t>::max() ||
        item_count > std::numeric_limits<uint32_t>::max()) {
        return static_cast<int>(cudaErrorInvalidValue);
    }
    cudaError_t status = cudaSetDevice(device);
    if (status != cudaSuccess) return static_cast<int>(status);
    if (item_count <= INLINE_LDE_GROUP_ITEMS) {
        InlineLdeGroupSource source{};
        source.count = static_cast<uint32_t>(item_count);
        for (size_t i = 0; i < item_count; ++i) {
            source.items[i] = host_items[i];
        }
        return run_forward_group(device, source, plan);
    }
    MultiStarkLdeGroupItem* d_items = nullptr;
    const size_t bytes = item_count * sizeof(MultiStarkLdeGroupItem);
    status = cudaMallocAsync(reinterpret_cast<void**>(&d_items), bytes, cudaStreamPerThread);
    if (status != cudaSuccess) return static_cast<int>(status);
    status = cudaMemcpyAsync(d_items, host_items, bytes, cudaMemcpyHostToDevice,
                             cudaStreamPerThread);
    int result = static_cast<int>(status);
    if (result == 0) {
        PtrLdeGroupSource source{d_items, static_cast<uint32_t>(item_count)};
        result = run_forward_group(device, source, plan);
    }
    const cudaError_t freed = cudaFreeAsync(d_items, cudaStreamPerThread);
    if (result == 0) result = static_cast<int>(freed);
    return result;
} catch (...) {
    return caught_cuda_status(device);
}
