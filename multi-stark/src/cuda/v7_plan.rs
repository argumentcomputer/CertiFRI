//! CPU-checkable Protocol `v7` (`F9 00`) & `v7-zk` (`F9 02`) CUDA specification,
//! ABI layouts, domain-separation tables, `Fp^5 = Fp[X]/(X^5 - 3)` constants,
//! and VRAM / pinned-host-window memory planner.
//!
//! This module compiles unconditionally (with or without `--features cuda`) so
//! every domain tag, FFI struct size/alignment, `Fp^5` constant, and memory
//! admission decision is unit-tested on CPU without requiring `nvcc` or a GPU.

use core::ffi::c_void;
use core::mem::{align_of, offset_of, size_of};

use p3_matrix::Dimensions;

use crate::p3_adapter::domain_blake2b::{Blake2bDomain, Digest64};
use crate::p3_adapter::v7_zk::V7_ZK_LEAF_SALT_BYTES;

/// Goldilocks prime `p = 2^64 - 2^32 + 1`.
pub const V7_GOLDILOCKS_P: u64 = 0xffff_ffff_0000_0001;
/// `2^64 mod p = 2^32 - 1`.
pub const V7_GOLDILOCKS_EPSILON: u64 = 0x0000_0000_ffff_ffff;
/// `2^-1 mod p = (p + 1) / 2`.
pub const V7_GOLDILOCKS_TWO_INV: u64 = 0x7fff_ffff_8000_0001;

/// Quintic binomial extension `Fp^5 = Fp[X]/(X^5 - 3)` non-residue `W = 3`.
pub const V7_EXT5_W: u64 = 3;
/// Extension degree `D = 5`.
pub const V7_EXT5_DEGREE: usize = 5;
/// Serialized / device byte size of one `Ext5` element (`5 * 8 = 40 B`).
pub const V7_EXT5_BYTES: usize = V7_EXT5_DEGREE * size_of::<u64>();
/// Primitive 5th root of unity `ζ = 3^((p - 1) / 5) mod p` matching
/// `Cryptix/CertiFRI/P3/GoldilocksExt5.lean` and `cuda/goldilocks_ext5.cuh`.
pub const V7_EXT5_ZETA1: u64 = 1_041_288_259_238_279_555;
/// `ζ^2 mod p`.
pub const V7_EXT5_ZETA2: u64 = 15_820_824_984_080_659_046;
/// `ζ^3 mod p`.
pub const V7_EXT5_ZETA3: u64 = 211_587_555_138_949_697;
/// `ζ^4 mod p`.
pub const V7_EXT5_ZETA4: u64 = 1_373_043_270_956_696_022;

/// `BLAKE2b-512` Merkle digest width in 64-bit little-endian words (`8`).
pub const V7_DIGEST_WORDS: usize = 8;
/// `BLAKE2b-512` Merkle digest width in bytes (`64`).
pub const V7_DIGEST_BYTES: usize = V7_DIGEST_WORDS * size_of::<u64>();
/// Per-leaf salt length in bytes for `v7-zk` (`64`, matching `V7_ZK_LEAF_SALT_BYTES`).
pub const V7_CUDA_ZK_LEAF_SALT_BYTES: usize = V7_ZK_LEAF_SALT_BYTES;
/// Exact 16-byte RFC 7693 `personal` tag for keyed `v7-zk` leaf-salt derivation.
pub const V7_CUDA_ZK_SALT_PERSONAL: [u8; 16] = *b"ix/v7zk/salt\0\0\0\0";

/// Default pinned host streaming window cap (`32 MiB`) for hybrid GPU hashing
/// and chunked FRI opening reduction.
pub const V7_DEFAULT_HOST_WINDOW_BYTES: usize = 32 << 20;
/// Short-row threshold (in Goldilocks words) separating 1-thread/row from
/// coalesced warp/row `BLAKE2b-512` leaf hashing (`128 words = 1024 B`).
pub const V7_SHORT_ROW_WORD_LIMIT: usize = 128;

/// RFC 7693 §2.6 `BLAKE2b-512` initialization vector `IV[0..7]`.
pub const BLAKE2B_IV: [u64; 8] = [
    0x6a09_e667_f3bc_c908,
    0xbb67_ae85_84ca_a73b,
    0x3c6e_f372_fe94_f82b,
    0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1,
    0x9b05_688c_2b3e_6c1f,
    0x1f83_d9ab_fb41_bd6b,
    0x5be0_cd19_137e_2179,
];

/// C-ABI domain identifier matching `multi_stark_cuda::v7::V7Blake2bDomain` in
/// `cuda/blake2b512.cuh` and [`Blake2bDomain`] in `p3_adapter/domain_blake2b.rs`.
#[repr(u32)]
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum V7CudaDomain {
    Plain = 0,
    V7MerkleLeaf = 1,
    V7MerkleCompress = 2,
    V7TranscriptAbsorbSingle = 3,
    V7TranscriptSqueezeSingle = 4,
    V7TranscriptAbsorbBatch = 5,
    V7TranscriptSqueezeBatch = 6,
    V7VerifyingKey = 7,
    V7ZkMerkleLeaf = 8,
    V7ZkMerkleCompress = 9,
    V7ZkTranscriptAbsorbSingle = 10,
    V7ZkTranscriptSqueezeSingle = 11,
    V7ZkTranscriptAbsorbBatch = 12,
    V7ZkTranscriptSqueezeBatch = 13,
    V7ZkVerifyingKey = 14,
    V7Claim = 15,
}

impl V7CudaDomain {
    /// All 16 domain tags in exact C-ABI numeric order (`0..16`).
    pub const ALL: [Self; 16] = [
        Self::Plain,
        Self::V7MerkleLeaf,
        Self::V7MerkleCompress,
        Self::V7TranscriptAbsorbSingle,
        Self::V7TranscriptSqueezeSingle,
        Self::V7TranscriptAbsorbBatch,
        Self::V7TranscriptSqueezeBatch,
        Self::V7VerifyingKey,
        Self::V7ZkMerkleLeaf,
        Self::V7ZkMerkleCompress,
        Self::V7ZkTranscriptAbsorbSingle,
        Self::V7ZkTranscriptSqueezeSingle,
        Self::V7ZkTranscriptAbsorbBatch,
        Self::V7ZkTranscriptSqueezeBatch,
        Self::V7ZkVerifyingKey,
        Self::V7Claim,
    ];

    /// Converts a canonical Rust [`Blake2bDomain`] to its C-ABI enum value.
    #[inline]
    #[must_use]
    pub const fn from_blake2b(domain: Blake2bDomain) -> Self {
        match domain {
            Blake2bDomain::Plain => Self::Plain,
            Blake2bDomain::V7MerkleLeaf => Self::V7MerkleLeaf,
            Blake2bDomain::V7MerkleCompress => Self::V7MerkleCompress,
            Blake2bDomain::V7TranscriptAbsorbSingle => Self::V7TranscriptAbsorbSingle,
            Blake2bDomain::V7TranscriptSqueezeSingle => Self::V7TranscriptSqueezeSingle,
            Blake2bDomain::V7TranscriptAbsorbBatch => Self::V7TranscriptAbsorbBatch,
            Blake2bDomain::V7TranscriptSqueezeBatch => Self::V7TranscriptSqueezeBatch,
            Blake2bDomain::V7VerifyingKey => Self::V7VerifyingKey,
            Blake2bDomain::V7ZkMerkleLeaf => Self::V7ZkMerkleLeaf,
            Blake2bDomain::V7ZkMerkleCompress => Self::V7ZkMerkleCompress,
            Blake2bDomain::V7ZkTranscriptAbsorbSingle => Self::V7ZkTranscriptAbsorbSingle,
            Blake2bDomain::V7ZkTranscriptSqueezeSingle => Self::V7ZkTranscriptSqueezeSingle,
            Blake2bDomain::V7ZkTranscriptAbsorbBatch => Self::V7ZkTranscriptAbsorbBatch,
            Blake2bDomain::V7ZkTranscriptSqueezeBatch => Self::V7ZkTranscriptSqueezeBatch,
            Blake2bDomain::V7ZkVerifyingKey => Self::V7ZkVerifyingKey,
            Blake2bDomain::V7Claim => Self::V7Claim,
        }
    }

    /// Converts back to [`Blake2bDomain`].
    #[inline]
    #[must_use]
    pub const fn to_blake2b(self) -> Blake2bDomain {
        match self {
            Self::Plain => Blake2bDomain::Plain,
            Self::V7MerkleLeaf => Blake2bDomain::V7MerkleLeaf,
            Self::V7MerkleCompress => Blake2bDomain::V7MerkleCompress,
            Self::V7TranscriptAbsorbSingle => Blake2bDomain::V7TranscriptAbsorbSingle,
            Self::V7TranscriptSqueezeSingle => Blake2bDomain::V7TranscriptSqueezeSingle,
            Self::V7TranscriptAbsorbBatch => Blake2bDomain::V7TranscriptAbsorbBatch,
            Self::V7TranscriptSqueezeBatch => Blake2bDomain::V7TranscriptSqueezeBatch,
            Self::V7VerifyingKey => Blake2bDomain::V7VerifyingKey,
            Self::V7ZkMerkleLeaf => Blake2bDomain::V7ZkMerkleLeaf,
            Self::V7ZkMerkleCompress => Blake2bDomain::V7ZkMerkleCompress,
            Self::V7ZkTranscriptAbsorbSingle => Blake2bDomain::V7ZkTranscriptAbsorbSingle,
            Self::V7ZkTranscriptSqueezeSingle => Blake2bDomain::V7ZkTranscriptSqueezeSingle,
            Self::V7ZkTranscriptAbsorbBatch => Blake2bDomain::V7ZkTranscriptAbsorbBatch,
            Self::V7ZkTranscriptSqueezeBatch => Blake2bDomain::V7ZkTranscriptSqueezeBatch,
            Self::V7ZkVerifyingKey => Blake2bDomain::V7ZkVerifyingKey,
            Self::V7Claim => Blake2bDomain::V7Claim,
        }
    }

    /// C-ABI `uint32_t` discriminant passed across FFI to `v7_kernels.cu`.
    #[inline]
    #[must_use]
    pub const fn id(self) -> u32 {
        self as u32
    }

    /// Exact 16-byte RFC 7693 `personal` tag matching `V7_DOMAIN_PERSONAL` in
    /// `cuda/blake2b512.cuh`.
    #[inline]
    #[must_use]
    pub const fn personal(self) -> [u8; 16] {
        self.to_blake2b().personal()
    }

    /// Exact RFC 7693 §2.5 initial chaining state `h[0..8]` (unkeyed, 64-byte
    /// digest) XORed with this domain's 16-byte `personal` block.
    #[inline]
    #[must_use]
    pub const fn init_state_words(self) -> Digest64 {
        let personal = self.personal();
        let p6 = u64::from_le_bytes([
            personal[0],
            personal[1],
            personal[2],
            personal[3],
            personal[4],
            personal[5],
            personal[6],
            personal[7],
        ]);
        let p7 = u64::from_le_bytes([
            personal[8],
            personal[9],
            personal[10],
            personal[11],
            personal[12],
            personal[13],
            personal[14],
            personal[15],
        ]);
        [
            BLAKE2B_IV[0] ^ 0x0101_0040,
            BLAKE2B_IV[1],
            BLAKE2B_IV[2],
            BLAKE2B_IV[3],
            BLAKE2B_IV[4],
            BLAKE2B_IV[5],
            BLAKE2B_IV[6] ^ p6,
            BLAKE2B_IV[7] ^ p7,
        ]
    }
}

/// Exact C-ABI interpolation task matching `V7InterpolationTask` in
/// `cuda/v7_kernels.cu` (`sizeof == 72`, `alignof == 8`).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct V7InterpolationTask {
    pub lde: *const c_void,
    pub height: usize,
    pub inv_offset: usize,
    pub output_offset: usize,
    pub scale: [u64; 5],
}

/// Exact C-ABI opening-reduction task matching `V7ReductionTask` in
/// `cuda/v7_kernels.cu` (`sizeof == 120`, `alignof == 8`).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct V7ReductionTask {
    pub reduced: *mut c_void,
    pub lde: *const c_void,
    pub height: usize,
    pub inv_offset: usize,
    pub y: [u64; 5],
    pub offset: [u64; 5],
    pub row_start: usize,
}

// Compile-time ABI layout verification against `v7_kernels.cu` on 64-bit targets.
#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<V7InterpolationTask>() == 72);
    assert!(align_of::<V7InterpolationTask>() == 8);
    assert!(offset_of!(V7InterpolationTask, lde) == 0);
    assert!(offset_of!(V7InterpolationTask, height) == 8);
    assert!(offset_of!(V7InterpolationTask, inv_offset) == 16);
    assert!(offset_of!(V7InterpolationTask, output_offset) == 24);
    assert!(offset_of!(V7InterpolationTask, scale) == 32);

    assert!(size_of::<V7ReductionTask>() == 120);
    assert!(align_of::<V7ReductionTask>() == 8);
    assert!(offset_of!(V7ReductionTask, reduced) == 0);
    assert!(offset_of!(V7ReductionTask, lde) == 8);
    assert!(offset_of!(V7ReductionTask, height) == 16);
    assert!(offset_of!(V7ReductionTask, inv_offset) == 24);
    assert!(offset_of!(V7ReductionTask, y) == 32);
    assert!(offset_of!(V7ReductionTask, offset) == 72);
    assert!(offset_of!(V7ReductionTask, row_start) == 112);
};

/// Placement decision for a `v7` / `v7-zk` commitment under a given device
/// memory budget (respecting `DeviceMemoryReservation` and `min_free_bytes`).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum V7CommitPlacement {
    /// Keep all LDEs and the `64 B`-digest Merkle tree resident on the GPU.
    Resident,
    /// Keep the Merkle tree on the GPU and stream host LDEs via bounded pinned windows.
    HybridWindowed,
    /// Fall back to the CPU `v7` / `v7-zk` backend (zero GPU allocation).
    CpuFallback,
}

/// Memory budget breakdown for a `v7` / `v7-zk` MMCS commitment.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct V7MemoryPlan {
    pub lde_bytes: usize,
    pub merkle_tree_bytes: usize,
    pub injected_scratch_bytes: usize,
    pub total_resident_bytes: usize,
    pub available_after_reserve: usize,
    pub placement: V7CommitPlacement,
}

impl V7MemoryPlan {
    /// Computes the exact VRAM requirements for a `BLAKE2b-512` (`64 B` digest)
    /// mixed-height Merkle commitment and selects [`V7CommitPlacement`].
    #[must_use]
    pub fn plan_commit(
        dimensions: &[Dimensions],
        free_bytes: usize,
        reserved_bytes: usize,
        min_free_bytes: usize,
        transform_scratch_bytes: usize,
    ) -> Self {
        let available_after_reserve = free_bytes
            .saturating_sub(reserved_bytes)
            .saturating_sub(min_free_bytes);
        if dimensions.is_empty() {
            return Self {
                lde_bytes: 0,
                merkle_tree_bytes: 0,
                injected_scratch_bytes: 0,
                total_resident_bytes: 0,
                available_after_reserve,
                placement: V7CommitPlacement::CpuFallback,
            };
        }
        let max_height = dimensions.iter().map(|d| d.height).max().unwrap_or(0);
        let max_injected_height = dimensions
            .iter()
            .filter(|d| d.height < max_height)
            .map(|d| d.height)
            .max()
            .unwrap_or(0);
        let lde_bytes: usize = dimensions.iter().fold(0usize, |acc, d| {
            acc.saturating_add(
                d.height
                    .saturating_mul(d.width)
                    .saturating_mul(size_of::<u64>()),
            )
        });
        // Full binary tree with 64-byte digests: `2 * max_height * 64` bytes.
        let merkle_tree_bytes = max_height.saturating_mul(2 * V7_DIGEST_BYTES);
        let injected_scratch_bytes = max_injected_height.saturating_mul(V7_DIGEST_BYTES);
        let tree_peak = merkle_tree_bytes.saturating_add(injected_scratch_bytes);
        let total_resident_bytes = lde_bytes
            .saturating_add(tree_peak.max(transform_scratch_bytes));
        let placement = if max_height > 0 && total_resident_bytes <= available_after_reserve {
            V7CommitPlacement::Resident
        } else if max_height > 0
            && tree_peak.saturating_add(V7_DEFAULT_HOST_WINDOW_BYTES) <= available_after_reserve
        {
            V7CommitPlacement::HybridWindowed
        } else {
            V7CommitPlacement::CpuFallback
        };
        Self {
            lde_bytes,
            merkle_tree_bytes,
            injected_scratch_bytes,
            total_resident_bytes,
            available_after_reserve,
            placement,
        }
    }
}

/// Bounded pinned-host-window streaming schedule for host/spilled matrices.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct V7HostWindowPlan {
    pub window_rows: usize,
    pub num_windows: usize,
    pub window_bytes: usize,
    pub uses_warp_hasher: bool,
}

impl V7HostWindowPlan {
    /// Plans row-window chunks bounded by `min(max_window_bytes, available_bytes)`.
    #[must_use]
    pub fn plan(
        height: usize,
        row_words: usize,
        max_window_bytes: usize,
        available_bytes: usize,
    ) -> Self {
        let row_bytes = row_words.max(1).saturating_mul(size_of::<u64>());
        let budget = max_window_bytes.min(available_bytes).max(row_bytes);
        let window_rows = (budget / row_bytes).clamp(1, height.max(1));
        let num_windows = if height == 0 {
            0
        } else {
            height.div_ceil(window_rows)
        };
        Self {
            window_rows,
            num_windows,
            window_bytes: window_rows.saturating_mul(row_bytes),
            uses_warp_hasher: row_words > V7_SHORT_ROW_WORD_LIMIT,
        }
    }
}

/// VRAM sizing for an `Fp^5` resident FRI opening & folding session.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct V7FriWorkspacePlan {
    pub inv_denom_bytes: usize,
    pub coset_bytes: usize,
    pub reduced_bytes: usize,
    pub fold_and_tree_bytes: usize,
    pub total_bytes: usize,
    pub fits_resident: bool,
}

impl V7FriWorkspacePlan {
    /// Computes conservative peak VRAM bytes for resident `Fp^5` FRI opening and folding:
    /// - `reduced_openings`: `<= 2 * max_height * 40 B` across distinct heights (live across both phases)
    /// - Phase 1 (interpolation + opening reduction): `inv_denoms` (`40 B` per `(point, row)`) + `coset` (`8 B` per row)
    /// - Phase 2 (after `workspace` is dropped): folding scratch + `64 B`-digest binary FRI tree (`<= max_height / 2` leaves -> `max_height * 64 B`)
    #[must_use]
    pub fn plan(
        max_height: usize,
        total_inv_elems: usize,
        distinct_reduced_rows: usize,
        free_bytes: usize,
        reserved_bytes: usize,
        min_free_bytes: usize,
    ) -> Self {
        let inv_denom_bytes = total_inv_elems.saturating_mul(V7_EXT5_BYTES);
        let coset_bytes = max_height.saturating_mul(size_of::<u64>());
        let reduced_bytes = distinct_reduced_rows.saturating_mul(V7_EXT5_BYTES);
        // Folding scratch + all simultaneously live folded codewords (`<= max_height * 40 B`)
        // plus the geometric series of simultaneously live 64 B-digest binary FRI commit
        // trees (`2 * sum_{r>=0} (max_height / 2^(r+1)) * 64 <= max_height * 128 B`).
        let fold_and_tree_bytes = max_height.saturating_mul(V7_EXT5_BYTES + 2 * V7_DIGEST_BYTES);
        // `inv_denoms` + `coset` are freed (`drop(workspace)`) before FRI folding/trees allocate.
        let phase_peak = inv_denom_bytes
            .saturating_add(coset_bytes)
            .max(fold_and_tree_bytes);
        let total_bytes = reduced_bytes.saturating_add(phase_peak);
        let available = free_bytes
            .saturating_sub(reserved_bytes)
            .saturating_sub(min_free_bytes);
        Self {
            inv_denom_bytes,
            coset_bytes,
            reduced_bytes,
            fold_and_tree_bytes,
            total_bytes,
            fits_resident: max_height > 0 && total_bytes <= available,
        }
    }
}

/// Pure-Rust reference implementation of the exact `cuda/goldilocks_ext5.cuh`
/// `Fp^5 = Fp[X] / (X^5 - 3)` formulas (for CPU parity verification).
pub mod ext5_ref {
    use super::{
        V7_EXT5_ZETA1, V7_EXT5_ZETA2, V7_EXT5_ZETA3, V7_EXT5_ZETA4, V7_GOLDILOCKS_EPSILON,
        V7_GOLDILOCKS_P, V7_GOLDILOCKS_TWO_INV,
    };

    #[inline]
    #[must_use]
    pub const fn gl_canon(x: u64) -> u64 {
        if x >= V7_GOLDILOCKS_P {
            x - V7_GOLDILOCKS_P
        } else {
            x
        }
    }

    #[inline]
    #[must_use]
    pub const fn gl_add(a: u64, b: u64) -> u64 {
        let a = gl_canon(a);
        let b = gl_canon(b);
        let (sum, carry) = a.overflowing_add(b);
        if carry {
            sum + V7_GOLDILOCKS_EPSILON
        } else {
            gl_canon(sum)
        }
    }

    #[inline]
    #[must_use]
    pub const fn gl_sub(a: u64, b: u64) -> u64 {
        let a = gl_canon(a);
        let b = gl_canon(b);
        if a >= b {
            a - b
        } else {
            V7_GOLDILOCKS_P - (b - a)
        }
    }

    #[inline]
    #[must_use]
    pub const fn gl_mul(a: u64, b: u64) -> u64 {
        let prod = (a as u128) * (b as u128);
        #[allow(clippy::cast_possible_truncation)]
        let low = prod as u64;
        let high = (prod >> 64) as u64;
        let high_high = high >> 32;
        let (mut reduced_low, borrow) = low.overflowing_sub(high_high);
        if borrow {
            reduced_low = reduced_low.wrapping_sub(V7_GOLDILOCKS_EPSILON);
        }
        let reduced_high = (high & V7_GOLDILOCKS_EPSILON) * V7_GOLDILOCKS_EPSILON;
        let (sum, carry) = reduced_low.overflowing_add(reduced_high);
        if carry {
            sum + V7_GOLDILOCKS_EPSILON
        } else {
            gl_canon(sum)
        }
    }

    #[inline]
    #[must_use]
    pub const fn gl_mul3(x: u64) -> u64 {
        gl_add(gl_add(x, x), x)
    }

    #[inline]
    #[must_use]
    pub const fn gl_pow(mut base: u64, mut exp: u64) -> u64 {
        let mut res = 1u64;
        base = gl_canon(base);
        while exp != 0 {
            if (exp & 1) != 0 {
                res = gl_mul(res, base);
            }
            base = gl_mul(base, base);
            exp >>= 1;
        }
        res
    }

    #[inline]
    #[must_use]
    pub const fn gl_inv(x: u64) -> u64 {
        let x = gl_canon(x);
        if x == 0 {
            0
        } else {
            gl_pow(x, V7_GOLDILOCKS_P - 2)
        }
    }

    #[inline]
    #[must_use]
    pub const fn ext5_add(a: [u64; 5], b: [u64; 5]) -> [u64; 5] {
        [
            gl_add(a[0], b[0]),
            gl_add(a[1], b[1]),
            gl_add(a[2], b[2]),
            gl_add(a[3], b[3]),
            gl_add(a[4], b[4]),
        ]
    }

    #[inline]
    #[must_use]
    pub const fn ext5_sub(a: [u64; 5], b: [u64; 5]) -> [u64; 5] {
        [
            gl_sub(a[0], b[0]),
            gl_sub(a[1], b[1]),
            gl_sub(a[2], b[2]),
            gl_sub(a[3], b[3]),
            gl_sub(a[4], b[4]),
        ]
    }

    #[inline]
    #[must_use]
    pub const fn ext5_mul_base(a: [u64; 5], s: u64) -> [u64; 5] {
        [
            gl_mul(a[0], s),
            gl_mul(a[1], s),
            gl_mul(a[2], s),
            gl_mul(a[3], s),
            gl_mul(a[4], s),
        ]
    }

    #[inline]
    #[must_use]
    pub const fn ext5_mul(a: [u64; 5], b: [u64; 5]) -> [u64; 5] {
        let s0 = gl_mul(a[0], b[0]);
        let s1 = gl_add(gl_mul(a[0], b[1]), gl_mul(a[1], b[0]));
        let s2 = gl_add(
            gl_add(gl_mul(a[0], b[2]), gl_mul(a[1], b[1])),
            gl_mul(a[2], b[0]),
        );
        let s3 = gl_add(
            gl_add(gl_mul(a[0], b[3]), gl_mul(a[1], b[2])),
            gl_add(gl_mul(a[2], b[1]), gl_mul(a[3], b[0])),
        );
        let s4 = gl_add(
            gl_add(
                gl_add(gl_mul(a[0], b[4]), gl_mul(a[1], b[3])),
                gl_add(gl_mul(a[2], b[2]), gl_mul(a[3], b[1])),
            ),
            gl_mul(a[4], b[0]),
        );
        let s5 = gl_add(
            gl_add(gl_mul(a[1], b[4]), gl_mul(a[2], b[3])),
            gl_add(gl_mul(a[3], b[2]), gl_mul(a[4], b[1])),
        );
        let s6 = gl_add(
            gl_add(gl_mul(a[2], b[4]), gl_mul(a[3], b[3])),
            gl_mul(a[4], b[2]),
        );
        let s7 = gl_add(gl_mul(a[3], b[4]), gl_mul(a[4], b[3]));
        let s8 = gl_mul(a[4], b[4]);
        [
            gl_add(s0, gl_mul3(s5)),
            gl_add(s1, gl_mul3(s6)),
            gl_add(s2, gl_mul3(s7)),
            gl_add(s3, gl_mul3(s8)),
            s4,
        ]
    }

    #[inline]
    #[must_use]
    pub const fn ext5_inv(a: [u64; 5]) -> [u64; 5] {
        let f1 = [
            gl_canon(a[0]),
            gl_mul(a[1], V7_EXT5_ZETA1),
            gl_mul(a[2], V7_EXT5_ZETA2),
            gl_mul(a[3], V7_EXT5_ZETA3),
            gl_mul(a[4], V7_EXT5_ZETA4),
        ];
        let f2 = [
            gl_canon(a[0]),
            gl_mul(a[1], V7_EXT5_ZETA2),
            gl_mul(a[2], V7_EXT5_ZETA4),
            gl_mul(a[3], V7_EXT5_ZETA1),
            gl_mul(a[4], V7_EXT5_ZETA3),
        ];
        let f3 = [
            gl_canon(a[0]),
            gl_mul(a[1], V7_EXT5_ZETA3),
            gl_mul(a[2], V7_EXT5_ZETA1),
            gl_mul(a[3], V7_EXT5_ZETA4),
            gl_mul(a[4], V7_EXT5_ZETA2),
        ];
        let f4 = [
            gl_canon(a[0]),
            gl_mul(a[1], V7_EXT5_ZETA4),
            gl_mul(a[2], V7_EXT5_ZETA3),
            gl_mul(a[3], V7_EXT5_ZETA2),
            gl_mul(a[4], V7_EXT5_ZETA1),
        ];
        let adj = ext5_mul(ext5_mul(f1, f2), ext5_mul(f3, f4));
        let prod = ext5_mul(a, adj);
        let norm = prod[0];
        if norm == 0 {
            [0; 5]
        } else {
            ext5_mul_base(adj, gl_inv(norm))
        }
    }

    #[inline]
    #[must_use]
    pub const fn ext5_fri_fold_even_odd(
        lo: [u64; 5],
        hi: [u64; 5],
        beta: [u64; 5],
        power: u64,
    ) -> [u64; 5] {
        let even = ext5_mul_base(ext5_add(lo, hi), V7_GOLDILOCKS_TWO_INV);
        let odd = ext5_mul_base(ext5_mul(ext5_sub(lo, hi), beta), power);
        ext5_add(even, odd)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{ExtVal5, Val};
    use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64};

    #[test]
    fn v7_cuda_domain_table_bijection_and_uniqueness() {
        for (idx, dom) in V7CudaDomain::ALL.iter().copied().enumerate() {
            assert_eq!(dom.id(), u32::try_from(idx).unwrap());
            let back = V7CudaDomain::from_blake2b(dom.to_blake2b());
            assert_eq!(back, dom);
            assert_eq!(dom.personal(), dom.to_blake2b().personal());
        }
        // All 15 personal tags must be pairwise distinct.
        for i in 0..V7CudaDomain::ALL.len() {
            for j in (i + 1)..V7CudaDomain::ALL.len() {
                assert_ne!(
                    V7CudaDomain::ALL[i].personal(),
                    V7CudaDomain::ALL[j].personal()
                );
                assert_ne!(
                    V7CudaDomain::ALL[i].init_state_words(),
                    V7CudaDomain::ALL[j].init_state_words()
                );
            }
        }
    }

    #[test]
    fn v7_ext5_constants_and_frobenius_roots_are_exact() {
        // 2 * 2^-1 == 1 mod p
        assert_eq!(ext5_ref::gl_mul(2, V7_GOLDILOCKS_TWO_INV), 1);
        // ζ = 3^((p - 1) / 5) mod p and ζ^5 == 1, ζ != 1.
        assert_eq!(
            ext5_ref::gl_pow(V7_EXT5_W, (V7_GOLDILOCKS_P - 1) / 5),
            V7_EXT5_ZETA1
        );
        assert_ne!(V7_EXT5_ZETA1, 1);
        assert_eq!(
            ext5_ref::gl_mul(V7_EXT5_ZETA1, V7_EXT5_ZETA1),
            V7_EXT5_ZETA2
        );
        assert_eq!(
            ext5_ref::gl_mul(V7_EXT5_ZETA2, V7_EXT5_ZETA1),
            V7_EXT5_ZETA3
        );
        assert_eq!(
            ext5_ref::gl_mul(V7_EXT5_ZETA3, V7_EXT5_ZETA1),
            V7_EXT5_ZETA4
        );
        assert_eq!(ext5_ref::gl_mul(V7_EXT5_ZETA4, V7_EXT5_ZETA1), 1);

        // X^5 == 3 in ExtVal5.
        let x = ExtVal5::from_basis_coefficients_slice(&[
            Val::ZERO,
            Val::ONE,
            Val::ZERO,
            Val::ZERO,
            Val::ZERO,
        ])
        .unwrap();
        let x5 = x * x * x * x * x;
        assert_eq!(
            <ExtVal5 as BasedVectorSpace<Val>>::as_basis_coefficients_slice(&x5)
                .iter()
                .map(PrimeField64::as_canonical_u64)
                .collect::<Vec<_>>(),
            vec![V7_EXT5_W, 0, 0, 0, 0]
        );
    }

    #[test]
    fn v7_ext5_ref_matches_p3_extval5() {
        let a_words = [
            123_456_789_u64,
            V7_GOLDILOCKS_P - 1,
            0xdead_beef_cafe_babe % V7_GOLDILOCKS_P,
            42,
            1_000_000_007,
        ];
        let b_words = [
            V7_GOLDILOCKS_P - 7,
            987_654_321_u64,
            0x1234_5678_9abc_def0,
            V7_GOLDILOCKS_P - 1,
            3,
        ];
        let to_ext = |w: [u64; 5]| {
            ExtVal5::from_basis_coefficients_slice(&w.map(Val::from_u64)).unwrap()
        };
        let to_words = |e: ExtVal5| -> [u64; 5] {
            let s = <ExtVal5 as BasedVectorSpace<Val>>::as_basis_coefficients_slice(&e);
            core::array::from_fn(|i| s[i].as_canonical_u64())
        };
        let a = to_ext(a_words);
        let b = to_ext(b_words);
        assert_eq!(ext5_ref::ext5_add(a_words, b_words), to_words(a + b));
        assert_eq!(ext5_ref::ext5_sub(a_words, b_words), to_words(a - b));
        assert_eq!(ext5_ref::ext5_mul(a_words, b_words), to_words(a * b));
        assert_eq!(ext5_ref::ext5_inv(a_words), to_words(a.inverse()));
        assert_eq!(
            ext5_ref::ext5_mul(a_words, ext5_ref::ext5_inv(a_words)),
            [1, 0, 0, 0, 0]
        );
        assert_eq!(ext5_ref::ext5_inv([0; 5]), [0; 5]);
    }

    #[test]
    fn v7_memory_and_window_planner_respects_reservations() {
        let dims = [
            Dimensions {
                width: 64,
                height: 1 << 16,
            },
            Dimensions {
                width: 16,
                height: 1 << 14,
            },
        ];
        // Ample budget -> Resident.
        let ample = V7MemoryPlan::plan_commit(&dims, 8 << 30, 0, 128 << 20, 64 << 20);
        assert_eq!(ample.placement, V7CommitPlacement::Resident);
        assert_eq!(ample.merkle_tree_bytes, (1 << 16) * 2 * V7_DIGEST_BYTES);
        assert_eq!(ample.injected_scratch_bytes, (1 << 14) * V7_DIGEST_BYTES);

        // Reservation reduces free memory below full LDE + scratch, leaving room for tree + window -> HybridWindowed.
        let hybrid = V7MemoryPlan::plan_commit(
            &dims,
            4 << 30,
            (4 << 30) - (64 << 20),
            0,
            128 << 20,
        );
        assert_eq!(hybrid.placement, V7CommitPlacement::HybridWindowed);

        // Extremely tight reservation -> CpuFallback.
        let tight = V7MemoryPlan::plan_commit(&dims, 4 << 30, (4 << 30) - (1 << 20), 0, 0);
        assert_eq!(tight.placement, V7CommitPlacement::CpuFallback);

        // Window planner selects warp hasher for wide rows (> 128 cols) and thread hasher for short rows.
        let short_win = V7HostWindowPlan::plan(1 << 16, 64, V7_DEFAULT_HOST_WINDOW_BYTES, 1 << 30);
        assert!(!short_win.uses_warp_hasher);
        assert_eq!(short_win.window_rows, 1 << 16);
        assert_eq!(short_win.num_windows, 1);

        let wide_win = V7HostWindowPlan::plan(1 << 18, 512, V7_DEFAULT_HOST_WINDOW_BYTES, 1 << 30);
        assert!(wide_win.uses_warp_hasher);
        assert_eq!(wide_win.window_rows, V7_DEFAULT_HOST_WINDOW_BYTES / (512 * 8));
        assert_eq!(wide_win.num_windows, (1 << 18) / wide_win.window_rows);
    }
}
