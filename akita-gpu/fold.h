#ifndef CERTIAKITA_GPU_FOLD_H
#define CERTIAKITA_GPU_FOLD_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* A single unchunked challenge fold. All buffers are on the host.
 * A non-null retained handle borrows the dense digit planes from
 * akita_commit_stage for the same shape and source, replacing the src copy.
 * src is a prefix of blocks*positions*d canonical little-endian fp128
 * values, or signed bytes when (bits,planes)=(0,1). Missing suffix is zero.
 * Supported dense (d,bits,planes) are (512,10,13), (512,9,15),
 * and (1024,16,8). The tight layout supports powers of two from 64 to 2048.
 *
 * offsets has blocks+1 entries, starts at 0, and ends at the length of
 * terms. Each block's nonzero challenge terms have distinct positions in
 * [0,d). A term stores position | ((coefficient+128)<<16).
 * out receives positions*planes*d signed integers, coefficient first,
 * then plane, then position. Buffer extents are the caller's responsibility.
 * A zero status means the synchronous call succeeded. Negative codes
 * report bad parameters (-1) or an excessive accumulator bound (-2).
 * Positive codes are CUDA errors. elapsed_ms excludes host transfers.
 */
int akita_fold_fp128(const void *src, size_t scalars, uint32_t d, uint32_t positions,
                     uint32_t planes, uint32_t bits, const uint32_t *offsets,
                     const uint32_t *terms, uint32_t blocks, int32_t *out, float *elapsed_ms,
                     const void *retained);

#ifdef __cplusplus
}
#endif
#endif
