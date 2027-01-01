//! Exact integer contractions for the two-axis cross-field link.
//!
//! Inputs use index i + L*j. Each supplied high-axis position must
//! contain all L entries. No storage is needed for the zero suffix.
//!
//! Arithmetic bounds, including i64::MIN, are uniform over both axes.
//! At most 2^16 terms enter a projection, so its magnitude is at most
//! 2^79. Even doubling a selected sum and subtracting the whole sum is
//! below 2^81. A full sign contraction has magnitude at most 2^95.
//! For fixed output coefficient and bit diagonal there are at most
//! five coefficient pairs and 64 bit pairs per coefficient pair. With
//! the factor 4 and reduction by X^5 = 3, the magnitude is bounded by
//! 4 * 3 * 5 * 64 * 2^95 < 2^107. This also bounds every partial sum.
//!
//! This is a CPU prover routine on public benchmark data. It skips
//! zero blocks and is not constant time.

use rayon::prelude::*;
use std::ops::Add;

pub const PROBES: usize = 704;
const LIMBS: usize = 5;
const BITS: usize = LIMBS * 64;
const TERMS: usize = BITS + PROBES;
const SIGN_WORDS: usize = PROBES / 64;
const DIAGS: usize = 127;
const MAX_AXIS: usize = 1 << 16;
const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;

pub struct Projections {
    /// `bits[i][64*b + v] = sum_j Xij bit(Bj[b], v)`.
    pub bits: Vec<[i128; BITS]>,
    /// `masks[i][l] = sum_j Xij sign(right[j], l)`, where 1 means positive.
    pub masks: Vec<[i128; PROBES]>,
    pub claims: [i128; PROBES],
    pub diagonals: [[i128; DIAGS]; LIMBS],
}

// One lookup selects the subset of eight consecutive high-axis values
// contributing to a coefficient bit or a positive sign. A full nv32
// selector array occupies at most 8 MiB.
type Selectors = [u8; TERMS];
const GROUP: usize = 8;
const SUBSETS: usize = 1 << GROUP;
const LOW_TILE: usize = 8;
const GROUPS_PER_TILE: usize = 256;
const HIGH_TILE: usize = GROUPS_PER_TILE * GROUP;
const SMALL_LIMIT: u64 = 1 << 51;
const _: () = assert!(HIGH_TILE as u64 <= (1 << 62) / SMALL_LIMIT);

fn selectors(b: &[[u64; LIMBS]], right: &[[u64; SIGN_WORDS]]) -> Vec<Selectors> {
    let mut out = vec![[0; TERMS]; b.len().div_ceil(GROUP)];
    for (j, (coeffs, signs)) in b.iter().zip(right).enumerate() {
        let slots = &mut out[j / GROUP];
        let flag = 1_u8 << (j % GROUP);
        for (word, &value) in coeffs.iter().chain(signs).enumerate() {
            let mut set = value;
            while set != 0 {
                let index = word * 64 + set.trailing_zeros() as usize;
                slots[index] |= flag;
                set &= set - 1;
            }
        }
    }
    out
}

#[inline]
fn subset_sums<T>(values: &[i64; GROUP]) -> [T; SUBSETS]
where
    T: Copy + Default + From<i64> + Add<Output = T>,
{
    let mut table = [T::default(); SUBSETS];
    for (bit, &x) in values.iter().enumerate() {
        let (previous, next) = table.split_at_mut(1 << bit);
        let addend = T::from(x);
        for (dst, &v) in next.iter_mut().zip(previous.iter()) {
            *dst = v + addend;
        }
    }
    table
}

/// Add the projections for up to HIGH_TILE columns of one low-axis
/// index. Sign slots initially accumulate only the positive subset.
fn accumulate(
    groups: &[[i64; GROUP]],
    indices: &[Selectors],
    bits: &mut [i128; BITS],
    positive: &mut [i128; PROBES],
) -> i128 {
    let mut small = [0_i64; TERMS];
    let mut small_total = 0_i64;
    let mut wide_total = 0_i128;
    for (group, lookups) in groups.iter().zip(indices) {
        let bound = group.iter().fold(0_u64, |m, v| m | v.unsigned_abs());
        if bound == 0 {
            continue;
        }
        if bound < SMALL_LIMIT {
            // The OR bounds every unsigned magnitude. No more than
            // HIGH_TILE values enter a slot or the total before widening.
            let table = subset_sums::<i64>(group);
            for (dst, &idx) in small.iter_mut().zip(lookups) {
                *dst += table[usize::from(idx)];
            }
            small_total += table[SUBSETS - 1];
        } else {
            let table = subset_sums::<i128>(group);
            for (dst, &idx) in bits.iter_mut().zip(&lookups[..BITS]) {
                *dst += table[usize::from(idx)];
            }
            for (dst, &idx) in positive.iter_mut().zip(&lookups[BITS..]) {
                *dst += table[usize::from(idx)];
            }
            wide_total += table[SUBSETS - 1];
        }
    }
    for (dst, &v) in bits.iter_mut().zip(&small[..BITS]) {
        *dst += i128::from(v);
    }
    for (dst, &v) in positive.iter_mut().zip(&small[BITS..]) {
        *dst += i128::from(v);
    }
    wide_total + i128::from(small_total)
}

/// Load eight adjacent source entries together. The extra group in
/// each scratch row keeps the eight streams on different cache sets.
const STRIDE: usize = GROUPS_PER_TILE + 1;

fn project_rows(
    x: &[i64],
    width: usize,
    indices: &[Selectors],
    bits: &mut [[i128; BITS]],
    masks: &mut [[i128; PROBES]],
) {
    let height = x.len() / width;
    bits.par_chunks_mut(LOW_TILE)
        .zip(masks.par_chunks_mut(LOW_TILE))
        .enumerate()
        .with_min_len(4)
        .for_each_init(
            || vec![[0_i64; GROUP]; LOW_TILE * STRIDE],
            |tile, (tile_id, (bit_rows, mask_rows))| {
                let first = LOW_TILE * tile_id;
                let lanes = bit_rows.len();
                let mut totals = [0_i128; LOW_TILE];
                for (batch, lookups) in indices.chunks(GROUPS_PER_TILE).enumerate() {
                    let j0 = batch * HIGH_TILE;
                    let row_count = (height - j0).min(HIGH_TILE);
                    let rows = x[j0 * width..].chunks_exact(width).take(row_count);
                    for (j, row) in rows.enumerate() {
                        for (lane, &v) in row[first..first + lanes].iter().enumerate() {
                            tile[lane * STRIDE + j / GROUP][j % GROUP] = v;
                        }
                    }
                    for lane in 0..lanes {
                        let start = lane * STRIDE;
                        let groups = &mut tile[start..start + lookups.len()];
                        let tail = row_count % GROUP;
                        if tail != 0 {
                            // The zero suffix also matters for the signed total.
                            groups[row_count / GROUP][tail..].fill(0);
                        }
                        totals[lane] +=
                            accumulate(groups, lookups, &mut bit_rows[lane], &mut mask_rows[lane]);
                    }
                }
                for (row, total) in mask_rows.iter_mut().zip(totals) {
                    for value in row {
                        *value = 2 * *value - total;
                    }
                }
            },
        );
}

// Keep degrees 0 through 8 separate until all partials are merged.
// This avoids multiplying by 3 in the inner convolution.
struct Totals {
    probes: [i128; PROBES],
    coeffs: [[i128; DIAGS]; LIMBS * 2 - 1],
}

impl Totals {
    fn zero() -> Box<Self> {
        Box::new(Self {
            probes: [0; PROBES],
            coeffs: [[0; DIAGS]; LIMBS * 2 - 1],
        })
    }

    fn add_row(
        &mut self,
        a: &[u64; LIMBS],
        left: &[u64; SIGN_WORDS],
        bits: &[i128; BITS],
        masks: &[i128; PROBES],
    ) {
        for (l, (&v, dst)) in masks.iter().zip(&mut self.probes).enumerate() {
            if left[l / 64] >> (l % 64) & 1 == 1 {
                *dst += v;
            } else {
                *dst -= v;
            }
        }
        if bits.iter().all(|&v| v == 0) {
            return;
        }
        for (a_index, &word) in a.iter().enumerate() {
            let mut set = word;
            while set != 0 {
                let u = set.trailing_zeros() as usize;
                for (b_index, values) in bits.chunks_exact(64).enumerate() {
                    let window = &mut self.coeffs[a_index + b_index][u..u + 64];
                    for (dst, &v) in window.iter_mut().zip(values) {
                        *dst += v;
                    }
                }
                set &= set - 1;
            }
        }
    }

    fn merge(mut self: Box<Self>, other: Box<Self>) -> Box<Self> {
        for (dst, &v) in self.probes.iter_mut().zip(&other.probes) {
            *dst += v;
        }
        for (dst, src) in self.coeffs.iter_mut().zip(&other.coeffs) {
            for (v, &x) in dst.iter_mut().zip(src) {
                *v += x;
            }
        }
        self
    }

    fn diagonals(&self) -> [[i128; DIAGS]; LIMBS] {
        std::array::from_fn(|k| {
            std::array::from_fn(|t| {
                let wrapped = self.coeffs.get(k + LIMBS).map_or(0, |row| row[t]);
                4 * (self.coeffs[k][t] + 3 * wrapped)
            })
        })
    }
}

fn zero_rows<const N: usize>(width: usize) -> Result<Vec<[i128; N]>, String> {
    let mut rows = Vec::new();
    rows.try_reserve_exact(width)
        .map_err(|e| format!("cannot allocate link projections: {e}"))?;
    rows.resize(width, [0; N]);
    Ok(rows)
}

/// Compute both right projections, their signed contractions, and the
/// integer coefficient diagonals. Positive signs are represented by set
/// bits in little-endian order inside each packed u64. Inputs are already
/// centered signed representatives, and A and B must be canonical.
pub fn project(
    x: &[i64],
    a: &[[u64; LIMBS]],
    b: &[[u64; LIMBS]],
    left: &[[u64; SIGN_WORDS]],
    right: &[[u64; SIGN_WORDS]],
) -> Result<Projections, String> {
    let width = a.len();
    if !(1..=MAX_AXIS).contains(&width) || !(1..=MAX_AXIS).contains(&b.len()) {
        return Err("link axes must have 1..=65536 entries".into());
    }
    if left.len() != width || right.len() != b.len() {
        return Err("link mask count differs from its axis length".into());
    }
    if !x.len().is_multiple_of(width) || x.len() / width > b.len() {
        return Err("link data must be a prefix of complete low-axis rows".into());
    }
    if a.iter().chain(b).flatten().any(|&v| v >= GOLDILOCKS) {
        return Err("noncanonical Goldilocks factor".into());
    }
    let mut bits = zero_rows::<BITS>(width)?;
    let mut masks = zero_rows::<PROBES>(width)?;
    if !x.is_empty() {
        let used = x.len() / width;
        let indices = selectors(&b[..used], &right[..used]);
        project_rows(x, width, &indices, &mut bits, &mut masks);
    }

    let totals = bits
        .par_iter()
        .zip(&masks)
        .zip(a)
        .zip(left)
        .with_min_len(32)
        .fold(
            Totals::zero,
            |mut totals, (((bit_row, mask_row), a), left)| {
                totals.add_row(a, left, bit_row, mask_row);
                totals
            },
        )
        .reduce(Totals::zero, Totals::merge);
    Ok(Projections {
        bits,
        masks,
        claims: totals.probes,
        diagonals: totals.diagonals(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sign(words: &[u64; SIGN_WORDS], l: usize) -> i128 {
        if words[l / 64] & (1 << (l % 64)) == 0 {
            -1
        } else {
            1
        }
    }

    // Direct expansion per nonzero input. No transposed lookups,
    // subset sums or intermediate projections are used for h or D.
    fn reference(
        x: &[i64],
        a: &[[u64; LIMBS]],
        b: &[[u64; LIMBS]],
        left: &[[u64; SIGN_WORDS]],
        right: &[[u64; SIGN_WORDS]],
    ) -> Projections {
        let mut out = Projections {
            bits: vec![[0; BITS]; a.len()],
            masks: vec![[0; PROBES]; a.len()],
            claims: [0; PROBES],
            diagonals: [[0; DIAGS]; LIMBS],
        };
        for (idx, &value) in x.iter().enumerate() {
            if value == 0 {
                continue;
            }
            let i = idx % a.len();
            let j = idx / a.len();
            let value = i128::from(value);
            for l in 0..PROBES {
                out.masks[i][l] += value * sign(&right[j], l);
                out.claims[l] += value * sign(&left[i], l) * sign(&right[j], l);
            }
            for (r, &br) in b[j].iter().enumerate() {
                for v in 0..64 {
                    if br & (1 << v) == 0 {
                        continue;
                    }
                    out.bits[i][64 * r + v] += value;
                    for (s, &as_) in a[i].iter().enumerate() {
                        let factor = if r + s >= 5 { 3 } else { 1 };
                        for u in 0..64 {
                            if as_ & (1 << u) != 0 {
                                out.diagonals[(r + s) % 5][u + v] += 4 * value * factor;
                            }
                        }
                    }
                }
            }
        }
        out
    }

    fn compare(width: usize, height: usize, x: &[i64]) {
        let mut state = 123_u64;
        let mut word = || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            state
        };
        let a: Vec<_> = (0..width)
            .map(|_| std::array::from_fn(|_| word() % GOLDILOCKS))
            .collect();
        let b: Vec<_> = (0..height)
            .map(|_| std::array::from_fn(|_| word() % GOLDILOCKS))
            .collect();
        let left: Vec<_> = (0..width)
            .map(|_| std::array::from_fn(|_| word()))
            .collect();
        let right: Vec<_> = (0..height)
            .map(|_| std::array::from_fn(|_| word()))
            .collect();
        let got = project(x, &a, &b, &left, &right).unwrap();
        let want = reference(x, &a, &b, &left, &right);
        assert_eq!(got.bits, want.bits);
        assert_eq!(got.masks, want.masks);
        assert_eq!(got.claims, want.claims);
        assert_eq!(got.diagonals, want.diagonals);
    }

    #[test]
    fn non_square_prefix_mixed_magnitudes() {
        let x: Vec<i64> = (0..11 * 13)
            .map(|idx| match idx % 43 {
                0 => i64::MIN,
                1 => i64::MAX,
                2 => (SMALL_LIMIT - 1) as i64,
                3 => -(SMALL_LIMIT as i64),
                _ => i64::from((idx * 157) % 43 - 21),
            })
            .collect();
        compare(11, 17, &x);
        compare(2, 3, &[]);
    }

    #[test]
    fn low_axis_reduction_spans_multiple_tiles() {
        let mut x = vec![0; 81 * 5];
        for i in [0, 32, 63, 64, 80] {
            x[i] = i as i64 - 19;
            x[81 * 4 + i] = i64::MAX - i as i64;
        }
        compare(81, 9, &x);
    }

    #[test]
    fn zero_tiles_and_partial_final_group() {
        let width = LOW_TILE + 1;
        let mut x = vec![0_i64; width * (HIGH_TILE + 3)];
        // The final packet reuses the scratch of the first. Positions
        // beyond its third live value must not enter the sign totals.
        for j in [0, 2, 4, 7, HIGH_TILE - 1, HIGH_TILE, HIGH_TILE + 2] {
            x[j * width] = 9 + j as i64;
            x[j * width + 3] = i64::MIN;
            x[j * width + width - 1] = -5;
        }
        compare(width, HIGH_TILE + 8, &x);
    }

    #[test]
    fn negative_extreme_wrap_and_mask_boundaries() {
        let a = [[0, 0, 0, 0, 1_u64 << 63]];
        let mut left = [[0; SIGN_WORDS]];
        let mut right = [[0; SIGN_WORDS]];
        left[0][0] = 1 << 63;
        left[0][10] = 1 << 63;
        right[0][1] = 1;
        right[0][10] = 1 << 63;
        let v = i128::from(i64::MIN);
        let out = project(&[i64::MIN], &a, &a, &left, &right).unwrap();
        assert_eq!(out.bits[0][319], v);
        assert_eq!(out.masks[0][63], -v);
        assert_eq!(out.masks[0][64], v);
        assert_eq!(out.claims[0], v);
        assert_eq!(out.claims[63], -v);
        assert_eq!(out.claims[64], -v);
        assert_eq!(out.claims[703], v);
        assert_eq!(out.diagonals[3][126], 12 * v);
    }

    #[test]
    fn full_high_axis_widens_before_signing() {
        let a = [[1, 0, 0, 0, 0]];
        let b = vec![[1, 0, 0, 0, 0]; MAX_AXIS];
        let left = [[0; SIGN_WORDS]];
        let right = vec![[u64::MAX; SIGN_WORDS]; MAX_AXIS];
        for x in [i64::MIN, (SMALL_LIMIT - 1) as i64] {
            let out = project(&vec![x; MAX_AXIS], &a, &b, &left, &right).unwrap();
            let total = i128::from(x) * MAX_AXIS as i128;
            assert_eq!(out.bits[0][0], total);
            assert_eq!(out.masks[0], [total; PROBES]);
            assert_eq!(out.claims, [-total; PROBES]);
            assert_eq!(out.diagonals[0][0], 4 * total);
        }
    }

    #[test]
    fn rejects_malformed_axes_masks_prefixes_and_coefficients() {
        let axes = [[0; LIMBS]; 2];
        let signs = [[0; SIGN_WORDS]; 2];
        assert!(project(&[], &[], &axes, &[], &signs).is_err());
        assert!(project(&[], &axes, &[], &signs, &[]).is_err());
        assert!(project(&[], &axes, &axes, &signs[..1], &signs).is_err());
        assert!(project(&[], &axes, &axes, &signs, &signs[..1]).is_err());
        assert!(project(&[1], &axes, &axes, &signs, &signs).is_err());
        assert!(project(&[1; 6], &axes, &axes, &signs, &signs).is_err());
        let mut bad = axes;
        bad[1][4] = GOLDILOCKS;
        assert!(project(&[0; 2], &axes, &bad, &signs, &signs).is_err());
        assert!(project(&[0; 2], &bad, &axes, &signs, &signs).is_err());
        let long = vec![[0; LIMBS]; MAX_AXIS + 1];
        assert!(project(&[], &long, &axes, &signs, &signs).is_err());
        assert!(project(&[], &axes, &long, &signs, &signs).is_err());
    }
}
