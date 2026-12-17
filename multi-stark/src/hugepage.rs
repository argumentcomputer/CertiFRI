//! Transparent Huge Page (`MADV_HUGEPAGE`) allocation hints for large host
//! buffers (`>= 2 MiB`) on Linux.
//!
//! Linux kernels booted with `transparent_hugepage=madvise` (the default on
//! Ubuntu 26.04 and many server distributions) back large anonymous allocations
//! with 4 KiB pages unless the allocator or caller explicitly requests
//! `MADV_HUGEPAGE`. Multi-GiB LDE slabs, trace buffers, quotient evaluations,
//! and Merkle digest layers then incur up to 512x more minor page faults,
//! elevated kernel system time, and extra dTLB/DMA page-table walks.
//!
//! Calling `madvise(MADV_HUGEPAGE)` on the strictly inner 2 MiB-aligned region
//! of an allocation *before* its pages are first written allows the kernel to
//! fault 2 MiB huge pages directly on first touch without touching neighboring
//! allocator metadata or bloating small (`< 2 MiB`) allocations.
//!
//! Hints are enabled only on Linux hosts whose
//! `/sys/kernel/mm/transparent_hugepage/enabled` reports `[madvise]` and may be
//! disabled at runtime via `MULTI_STARK_MADV_HUGEPAGE=0` (matching the CUDA
//! backend). On `[always]`, `[never]`, non-Linux targets, or if the kernel
//! rejects the hint, all helpers are zero-overhead no-ops.

use p3_field::PrimeCharacteristicRing;
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;

/// Standard Transparent Huge Page size (2 MiB) used as the minimum threshold
/// and strict inner alignment boundary for `MADV_HUGEPAGE` hints.
pub(crate) const HUGE_PAGE_BYTES: usize = 2 << 20;

/// Parse `/sys/kernel/mm/transparent_hugepage/enabled` contents and report
/// whether Linux THP is configured in `[madvise]` mode.
#[cfg(any(target_os = "linux", test))]
fn is_thp_madvise_mode(contents: &str) -> bool {
    contents
        .split_whitespace()
        .any(|token| token == "[madvise]")
}

/// Parse `MULTI_STARK_MADV_HUGEPAGE` (default enabled; disabled for values
/// starting with `0`, `n`/`N`, or `f`/`F`, matching `cuda/kernels.cu`).
#[cfg(any(target_os = "linux", test))]
fn is_env_enabled(value: Option<&str>) -> bool {
    match value {
        None => true,
        Some(v) => !matches!(
            v.trim().as_bytes().first().copied(),
            Some(b'0' | b'n' | b'N' | b'f' | b'F')
        ),
    }
}

/// Cached check for whether `MADV_HUGEPAGE` hints should be issued on Linux.
///
/// On `[always]` hosts every anonymous allocation already receives huge pages;
/// on `[never]` hosts `MADV_HUGEPAGE` is a no-op. Skipping the syscall outside
/// `[madvise]` mode avoids unnecessary VMA splits and overhead.
#[cfg(target_os = "linux")]
fn hugepage_hints_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| {
        let env_val = std::env::var("MULTI_STARK_MADV_HUGEPAGE").ok();
        if !is_env_enabled(env_val.as_deref()) {
            return false;
        }
        std::fs::read_to_string("/sys/kernel/mm/transparent_hugepage/enabled")
            .is_ok_and(|contents| is_thp_madvise_mode(&contents))
    })
}

/// Compute the strictly inner `HUGE_PAGE_BYTES`-aligned subrange
/// `(start, len)` contained within `[addr, addr + byte_len)`.
#[cfg(any(target_os = "linux", test))]
fn inner_aligned_range(addr: usize, byte_len: usize) -> Option<(usize, usize)> {
    if byte_len < HUGE_PAGE_BYTES {
        return None;
    }
    let end_raw = addr.checked_add(byte_len)?;
    let start = addr.checked_add(HUGE_PAGE_BYTES - 1)? & !(HUGE_PAGE_BYTES - 1);
    let end = end_raw & !(HUGE_PAGE_BYTES - 1);
    (end > start).then(|| (start, end - start))
}

/// Apply `madvise(MADV_HUGEPAGE)` to the strictly inner 2 MiB-aligned portion
/// of `slice` on Linux when THP is in `[madvise]` mode.
///
/// Aligning `[start, end)` strictly inside `[ptr, ptr + byte_len)` guarantees
/// we never touch neighboring allocator blocks or inflate RSS with page
/// rounding, and allocations smaller than 2 MiB return immediately without
/// issuing a syscall.
#[inline]
pub(crate) fn advise_hugepage_slice<T>(slice: &[T]) {
    #[cfg(target_os = "linux")]
    {
        let byte_len = size_of_val(slice);
        if byte_len < HUGE_PAGE_BYTES || !hugepage_hints_enabled() {
            return;
        }
        let ptr = slice.as_ptr().cast::<u8>();
        let addr = ptr.addr();
        let Some((start, len)) = inner_aligned_range(addr, byte_len) else {
            return;
        };
        let offset = start - addr;
        // SAFETY: `[start, start + len)` lies strictly within the live
        // allocation `slice` and both `start` and `len` are multiples of
        // `HUGE_PAGE_BYTES` (2 MiB, hence page-aligned). `MADV_HUGEPAGE` is an
        // advisory kernel hint that does not alter memory contents; kernel
        // errors are intentionally ignored.
        unsafe {
            let target = ptr.wrapping_add(offset).cast_mut().cast::<libc::c_void>();
            let _ = libc::madvise(target, len, libc::MADV_HUGEPAGE);
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = slice;
}

/// Allocate an empty `Vec<T>` with at least `capacity` elements and advise
/// `MADV_HUGEPAGE` on its backing buffer before any pages are touched.
#[inline]
pub(crate) fn alloc_hugepage_vec_with_capacity<T>(capacity: usize) -> Vec<T> {
    let mut vec = Vec::with_capacity(capacity);
    advise_hugepage_slice(vec.spare_capacity_mut());
    vec
}

/// Allocate a `Vec<T>` of length `len` initialized to `elem`, advising
/// `MADV_HUGEPAGE` on the backing allocation *before* filling it so initial
/// writes fault 2 MiB huge pages directly.
#[inline]
pub(crate) fn alloc_hugepage_vec<T: Clone>(elem: T, len: usize) -> Vec<T> {
    let mut vec = alloc_hugepage_vec_with_capacity(len);
    vec.resize(len, elem);
    vec
}

/// Allocate a zero-initialized `Vec<u8>` via demand-zero OS pages and advise
/// `MADV_HUGEPAGE` before first write.
#[inline]
pub(crate) fn alloc_hugepage_zeroed_u8(len: usize) -> Vec<u8> {
    let vec = vec![0u8; len];
    advise_hugepage_slice(&vec);
    vec
}

/// Allocate a zero-initialized `Vec<u64>` via demand-zero OS pages and advise
/// `MADV_HUGEPAGE` before first write.
#[cfg(any(feature = "cuda", test))]
#[inline]
pub(crate) fn alloc_hugepage_zeroed_u64(len: usize) -> Vec<u64> {
    let vec = vec![0u64; len];
    advise_hugepage_slice(&vec);
    vec
}

/// Allocate a zero-initialized `Vec<[u8; 32]>` via demand-zero OS pages and
/// advise `MADV_HUGEPAGE` before first write.
#[inline]
pub(crate) fn alloc_hugepage_zeroed_digests(len: usize) -> Vec<[u8; 32]> {
    let vec = vec![[0u8; 32]; len];
    advise_hugepage_slice(&vec);
    vec
}

/// Allocate a zero-initialized Plonky3 ring vector (`Goldilocks`, extension
/// fields, etc.) via `PrimeCharacteristicRing::zero_vec` (demand-zero
/// `alloc_zeroed` for p3 fields) and advise `MADV_HUGEPAGE` before first write.
#[inline]
pub(crate) fn alloc_hugepage_p3_zero_vec<R: PrimeCharacteristicRing>(len: usize) -> Vec<R> {
    let vec = R::zero_vec(len);
    advise_hugepage_slice(&vec);
    vec
}

/// Pad a [`RowMajorMatrix`] up to `new_height` rows with `fill`, advising
/// `MADV_HUGEPAGE` on the newly reserved tail capacity before filling it.
pub(crate) fn pad_matrix_to_height<T: Clone + Send + Sync>(
    mat: &mut RowMajorMatrix<T>,
    new_height: usize,
    fill: T,
) {
    assert!(new_height >= mat.height());
    let new_len = new_height
        .checked_mul(mat.width())
        .expect("padded matrix length overflow");
    if new_len > mat.values.len() {
        mat.values.reserve_exact(new_len - mat.values.len());
        advise_hugepage_slice(mat.values.spare_capacity_mut());
        mat.values.resize(new_len, fill);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use p3_goldilocks::Goldilocks;

    #[test]
    fn thp_mode_parser_matches_only_madvise() {
        assert!(is_thp_madvise_mode("always [madvise] never\n"));
        assert!(is_thp_madvise_mode("[madvise]"));
        assert!(!is_thp_madvise_mode("[always] madvise never\n"));
        assert!(!is_thp_madvise_mode("always madvise [never]\n"));
        assert!(!is_thp_madvise_mode(""));
        assert!(!is_thp_madvise_mode("always [madvise_extra] never"));
    }

    #[test]
    fn env_flag_parser_handles_enable_and_disable_values() {
        assert!(is_env_enabled(None));
        assert!(is_env_enabled(Some("")));
        assert!(is_env_enabled(Some("1")));
        assert!(is_env_enabled(Some("true")));
        assert!(is_env_enabled(Some("yes")));
        assert!(!is_env_enabled(Some("0")));
        assert!(!is_env_enabled(Some(" 0 ")));
        assert!(!is_env_enabled(Some("no")));
        assert!(!is_env_enabled(Some("NO")));
        assert!(!is_env_enabled(Some("false")));
        assert!(!is_env_enabled(Some("FALSE")));
    }

    #[test]
    fn inner_aligned_range_bounds_and_alignment() {
        // Below threshold -> None.
        assert_eq!(inner_aligned_range(0x1000_0000, HUGE_PAGE_BYTES - 1), None);
        assert_eq!(inner_aligned_range(0x1000_0000, 0), None);

        // Exact 2 MiB aligned -> full 2 MiB.
        assert_eq!(
            inner_aligned_range(0x1000_0000, HUGE_PAGE_BYTES),
            Some((0x1000_0000, HUGE_PAGE_BYTES))
        );

        // Unaligned 2 MiB has no strictly inner 2 MiB page -> None.
        assert_eq!(inner_aligned_range(0x1000_0010, HUGE_PAGE_BYTES), None);

        // Unaligned 4 MiB has one strictly inner 2 MiB page.
        assert_eq!(
            inner_aligned_range(0x1000_0010, 2 * HUGE_PAGE_BYTES),
            Some((0x1000_0000 + HUGE_PAGE_BYTES, HUGE_PAGE_BYTES))
        );

        // Large slab preserves strict containment and 2 MiB alignment.
        let addr = 0x7f00_0012_3010usize;
        let len = 64 * HUGE_PAGE_BYTES;
        let (start, aligned_len) = inner_aligned_range(addr, len).unwrap();
        assert_eq!(start % HUGE_PAGE_BYTES, 0);
        assert_eq!(aligned_len % HUGE_PAGE_BYTES, 0);
        assert!(start >= addr);
        assert!(start + aligned_len <= addr + len);
        assert_eq!(aligned_len, 63 * HUGE_PAGE_BYTES);

        // Overflow -> None.
        assert_eq!(
            inner_aligned_range(usize::MAX - 16, 2 * HUGE_PAGE_BYTES),
            None
        );
    }

    #[test]
    fn alloc_helpers_preserve_semantics_for_small_and_large_buffers() {
        // Small (< 2 MiB) buffers: exact lengths and contents, no bloat.
        let small_u8 = alloc_hugepage_zeroed_u8(1024);
        assert_eq!(small_u8.len(), 1024);
        assert!(small_u8.iter().all(|&b| b == 0));

        let small_u64 = alloc_hugepage_zeroed_u64(512);
        assert_eq!(small_u64.len(), 512);
        assert!(small_u64.iter().all(|&w| w == 0));

        let small_digests = alloc_hugepage_zeroed_digests(64);
        assert_eq!(small_digests.len(), 64);
        assert!(small_digests.iter().all(|&d| d == [0u8; 32]));

        let small_gl: Vec<Goldilocks> = alloc_hugepage_p3_zero_vec(256);
        assert_eq!(small_gl.len(), 256);
        assert!(small_gl.iter().all(|&v| v == Goldilocks::ZERO));

        let small_filled = alloc_hugepage_vec(Goldilocks::ONE, 128);
        assert_eq!(small_filled.len(), 128);
        assert!(small_filled.iter().all(|&v| v == Goldilocks::ONE));

        // Zero-sized types must safely no-op.
        let zst = alloc_hugepage_vec((), 1024);
        assert_eq!(zst.len(), 1024);

        // >= 4 MiB buffer exercises the madvise path cleanly on Linux.
        let large_elems = (4 << 20) / size_of::<Goldilocks>();
        let mut large_gl: Vec<Goldilocks> = alloc_hugepage_p3_zero_vec(large_elems);
        assert_eq!(large_gl.len(), large_elems);
        large_gl[0] = Goldilocks::ONE;
        large_gl[large_elems - 1] = Goldilocks::TWO;
        assert_eq!(large_gl[0], Goldilocks::ONE);
        assert_eq!(large_gl[1], Goldilocks::ZERO);
        assert_eq!(large_gl[large_elems - 1], Goldilocks::TWO);
    }

    #[test]
    fn pad_matrix_to_height_preserves_prefix_and_fills_tail() {
        let mut mat = RowMajorMatrix::new(vec![Goldilocks::ONE; 4 * 3], 3);
        pad_matrix_to_height(&mut mat, 16, Goldilocks::ZERO);
        assert_eq!(mat.height(), 16);
        assert_eq!(mat.width(), 3);
        assert!(mat.values[..12].iter().all(|&v| v == Goldilocks::ONE));
        assert!(mat.values[12..].iter().all(|&v| v == Goldilocks::ZERO));
    }

    #[cfg(target_os = "linux")]
    fn thread_minor_faults() -> i64 {
        let mut usage = core::mem::MaybeUninit::<libc::rusage>::zeroed();
        // SAFETY: `usage` points to valid writable storage for `getrusage`.
        let rc = unsafe { libc::getrusage(libc::RUSAGE_THREAD, usage.as_mut_ptr()) };
        assert_eq!(rc, 0, "getrusage(RUSAGE_THREAD) failed");
        // SAFETY: `getrusage` succeeded and initialized `usage`.
        unsafe { usage.assume_init() }.ru_minflt
    }

    #[cfg(target_os = "linux")]
    fn vma_anon_huge_pages_kib(addr: usize) -> Option<usize> {
        let smaps = std::fs::read_to_string("/proc/self/smaps").ok()?;
        let mut in_vma = false;
        for line in smaps.lines() {
            if let Some((range, _)) = line.split_once(' ')
                && let Some((lo_hex, hi_hex)) = range.split_once('-')
                && let (Ok(lo), Ok(hi)) = (
                    usize::from_str_radix(lo_hex, 16),
                    usize::from_str_radix(hi_hex, 16),
                )
            {
                in_vma = addr >= lo && addr < hi;
                continue;
            }
            if in_vma && let Some(rest) = line.strip_prefix("AnonHugePages:") {
                let kib = rest.split_whitespace().next()?.parse::<usize>().ok()?;
                return Some(kib);
            }
        }
        None
    }

    /// Measures minor page faults and `AnonHugePages` on a 128 MiB Goldilocks
    /// LDE-sized host slab with and without `MADV_HUGEPAGE` on a Linux
    /// `THP=[madvise]` host. Run with:
    /// `cargo test --release hugepage::tests::linux_thp_slab_fault_reduction -- --ignored --nocapture`
    #[cfg(target_os = "linux")]
    #[test]
    #[ignore = "measures live Linux THP minor page faults and AnonHugePages"]
    fn linux_thp_slab_fault_reduction() {
        let enabled_str = std::fs::read_to_string("/sys/kernel/mm/transparent_hugepage/enabled")
            .expect("read /sys/kernel/mm/transparent_hugepage/enabled");
        assert!(
            is_thp_madvise_mode(&enabled_str),
            "expected Linux THP=[madvise], got: {}",
            enabled_str.trim()
        );
        assert!(
            hugepage_hints_enabled(),
            "MULTI_STARK_MADV_HUGEPAGE must not be disabled for this verification"
        );

        const SLAB_BYTES: usize = 128 << 20;
        const SLAB_ELEMS: usize = SLAB_BYTES / size_of::<Goldilocks>();

        // 1. Baseline: plain `Goldilocks::zero_vec` without `MADV_HUGEPAGE`.
        let mut baseline = Goldilocks::zero_vec(SLAB_ELEMS);
        let base_start = std::time::Instant::now();
        let f0 = thread_minor_faults();
        for chunk in baseline.chunks_mut(512) {
            chunk[0] = Goldilocks::ONE;
        }
        let base_faults = thread_minor_faults() - f0;
        let base_elapsed = base_start.elapsed();
        let base_probe_addr = baseline.as_ptr().addr() + HUGE_PAGE_BYTES;
        let base_anon_huge_kib = vma_anon_huge_pages_kib(base_probe_addr).unwrap_or(0);
        std::hint::black_box(&baseline);
        drop(baseline);

        // 2. Advised: `alloc_hugepage_p3_zero_vec` with `MADV_HUGEPAGE`.
        let mut advised: Vec<Goldilocks> = alloc_hugepage_p3_zero_vec(SLAB_ELEMS);
        let adv_start = std::time::Instant::now();
        let f1 = thread_minor_faults();
        for chunk in advised.chunks_mut(512) {
            chunk[0] = Goldilocks::ONE;
        }
        let adv_faults = thread_minor_faults() - f1;
        let adv_elapsed = adv_start.elapsed();
        let (inner_start, inner_len) =
            inner_aligned_range(advised.as_ptr().addr(), SLAB_BYTES).unwrap();
        let adv_anon_huge_kib = vma_anon_huge_pages_kib(inner_start).unwrap_or(0);
        std::hint::black_box(&advised);
        drop(advised);

        #[allow(clippy::cast_precision_loss)]
        let reduction = base_faults as f64 / adv_faults.max(1) as f64;
        eprintln!(
            "[hugepage verify] 128 MiB Goldilocks slab on THP=[madvise]:\n\
             baseline: minor_faults={base_faults}, AnonHugePages={base_anon_huge_kib} KiB, touch={base_elapsed:?}\n\
             advised : minor_faults={adv_faults}, AnonHugePages={adv_anon_huge_kib} KiB (inner {} MiB), touch={adv_elapsed:?}\n\
             reduction: {reduction:.1}x fewer faults",
            inner_len >> 20,
        );

        assert!(
            adv_anon_huge_kib >= 64 * 1024,
            "expected AnonHugePages >= 64 MiB on 128 MiB advised slab, got {adv_anon_huge_kib} KiB"
        );
        assert!(
            base_faults > adv_faults.saturating_mul(20),
            "expected >20x minor fault reduction (baseline={base_faults}, advised={adv_faults})"
        );
    }
}
