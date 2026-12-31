//! A separate CPU diagnostic for the wide verifier AIR. Check each
//! algebraic constraint on the emitted rows and evaluate one deterministic
//! base-field LogUp identity. This replays the entire v7 witness and is
//! neither an Akita opening nor a WHIR or GKR verification procedure.

use super::{AkitaExecution, Input, measure, prepare, prepare_hop25};
use crate::field_ext5::{Ext5, Val, digest64_to_bytes, ext5_from_base};
use crate::gadgets::{
    AIR_BANKS, AIR_NUM_COLS, AIR_SHIFT_EVALS, AirSpec, LOGUP_LEAVES_PER_MACRO, SignedBusTuple,
    XOR_LUT_MACRO_ROWS, check_core_air_constraints_wide, compute_pub_io_rational_sum,
    digest64_to_pub_io_tuples, eval_core_16_logup_leaves_base_wide,
    eval_core_16_logup_leaves_wide_gen, eval_core_air_constraints_wide,
    eval_core_logup_leaves_folded_wide, micro_vm_boundary_tuples_wide,
};
use crate::hop3_v7_aggr_air::{
    CompiledHop3Program, build_prog_verify_batch_v7, build_prog_verify_batch_v7_akita,
};
use crate::micro_vm::{MicroVmAirRow as Row, WideAirStats, stream_wide_micro_vm_air};
use crate::sumcheck::blake2b_pred_macro_rows;
use p3_field::PrimeCharacteristicRing;
use rayon::prelude::*;

const TILE: usize = 1 << 15;
const MAX_LOG: usize = 32;
const PREV: usize = 4;

/// Fixed statement with private fields so the program, sizing and witness
/// cannot be swapped independently between measurement and replay.
pub struct WideInstance {
    input: Input,
    program: CompiledHop3Program,
    counts: AkitaExecution,
}

impl WideInstance {
    pub fn direct(
        vk: &[u8],
        envelope: &[u8],
        claims: &[u8],
        auth: &[u8; 64],
    ) -> Result<Self, String> {
        Self::new(
            prepare(vk, envelope, claims, auth, true)
                .map_err(|e| format!("wide v7 input rejected: {e:?}"))?,
        )
    }

    pub fn hop25(
        root_vk: &[u8],
        original: &[u8],
        key: &[u8],
        proof: &[u8],
        claims: &[u8],
    ) -> Result<Self, String> {
        Self::new(
            prepare_hop25(root_vk, original, key, proof, claims)
                .map_err(|e| format!("wide Hop 2.5 input rejected: {e:?}"))?,
        )
    }

    pub(super) fn new(input: Input) -> Result<Self, String> {
        let counts = measure(&input)?;
        let program = if input.extended {
            build_prog_verify_batch_v7_akita()
        } else {
            build_prog_verify_batch_v7(true)
        };
        if !(15..=MAX_LOG).contains(&counts.log_n)
            || counts.memory_cells > 1 << 24
            || counts.steps > u32::MAX as usize
            || counts.rom_len != program.prog.len()
            || counts.memory_cells != program.mem_size
            || counts.rom_digest != digest64_to_bytes(&program.prog_rom_digest_64)
        {
            return Err("wide trace dimensions or program mismatch".into());
        }
        Ok(Self {
            input,
            program,
            counts,
        })
    }

    pub fn execution(&self) -> &AkitaExecution {
        &self.counts
    }

    /// Rows arrive in the padded, four-bank indexing order. Consumers must
    /// discard all partial output on failure, including a final count mismatch.
    pub fn stream(
        &self,
        mut emit: impl FnMut(usize, &Row) -> Result<(), String>,
    ) -> Result<WideAirStats, String> {
        let n = &self.counts;
        let total = 1usize << (n.log_n - 2);
        let lut = total - XOR_LUT_MACRO_ROWS;
        let mut next = 0usize;
        let stats = stream_wide_micro_vm_air(
            &self.program.prog,
            &self.input.public_io(),
            &self.input.scalars,
            &self.input.ext,
            n.memory_cells,
            n.log_n,
            |g, row| {
                if g != next || g >= total {
                    return Err("wide AIR row sequence mismatch".into());
                }
                if (n.macros..lut).contains(&g) && row.iter().flatten().any(|&v| v != Val::ZERO) {
                    return Err(format!("nonzero padding at row {g}"));
                }
                next += 1;
                emit(g, row)
            },
        )?;
        if next != total
            || stats.total_macros != total
            || stats.lut_start != lut
            || stats.steps != n.steps
            || stats.macros != n.macros
            || stats.cpu_start.checked_add(stats.steps) != Some(n.macros)
            || stats.runtime_compressions != n.runtime_compressions
            || stats.coproc_events != n.coproc_events
            || stats.rom_digest != self.program.prog_rom_digest_64
        {
            return Err("wide AIR replay disagrees with counting run".into());
        }
        Ok(stats)
    }

    /// Host diagnostic only. The context can identify a prior commitment
    /// when replay is part of a larger CPU experiment.
    pub fn check(&self, context: &[u8]) -> Result<WideAirStats, String> {
        let seed = blake2b_simd::Params::new()
            .personal(b"ix/akita/row/v1\0")
            .to_state()
            .update(&self.pub_io_bytes())
            .update(context)
            .finalize();
        let mut words = seed
            .as_bytes()
            .chunks_exact(8)
            .map(|s| Val::from_u64(u64::from_le_bytes(s.try_into().unwrap())));
        let (alpha, beta) = (words.next().unwrap(), words.next().unwrap());
        if alpha == Val::ZERO || beta == Val::ZERO || beta == Val::ONE {
            return Err("degenerate diagnostic challenge".into());
        }
        let mut rows = Vec::with_capacity(TILE + PREV);
        let mut sum = Ratio::ZERO;
        let m = self.counts.log_n - 2;
        let total = 1usize << m;
        let stats = self.stream(|g, row| {
            rows.push(*row);
            if (g + 1).is_multiple_of(TILE) || g + 1 == total {
                let start = (g / TILE) * TILE;
                sum = sum.add(check_tile(start, &rows, m, alpha, beta)?);
                let keep = rows.len() - PREV;
                rows.copy_within(keep.., 0);
                rows.truncate(PREV);
            }
            Ok(())
        })?;
        sum.verify(&self.pub_io_bus_tuples(), alpha, beta)?;
        Ok(stats)
    }
}

impl AirSpec for WideInstance {
    fn pub_io_bytes(&self) -> Vec<u8> {
        let mut bytes = b"ix/akita/wide/v1".to_vec();
        for digest in [
            &self.input.vk_auth,
            &self.input.claim,
            &self.program.prog_rom_digest_64,
        ] {
            bytes.extend_from_slice(&digest64_to_bytes(digest));
        }
        let n = &self.counts;
        for size in [
            n.rom_len,
            n.memory_cells,
            n.log_n,
            n.macros,
            n.steps,
            n.wit_scalars,
            n.wit_ext5s,
        ] {
            bytes.extend_from_slice(&(size as u64).to_le_bytes());
        }
        bytes
    }

    fn pub_io_bus_tuples(&self) -> Vec<SignedBusTuple> {
        let mut out = digest64_to_pub_io_tuples(0, &self.input.vk_auth);
        out.extend(digest64_to_pub_io_tuples(4, &self.input.claim));
        out.extend(micro_vm_boundary_tuples_wide(
            &self.program.prog_rom_digest_64,
            self.program.prog.len(),
            self.program.mem_size,
        ));
        out
    }

    fn eval_air_constraints(
        &self,
        z: &[Ext5],
        w: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        s: &[Ext5; AIR_SHIFT_EVALS],
        zeta: Ext5,
    ) -> Ext5 {
        eval_core_air_constraints_wide(z, w, s, zeta)
    }

    fn eval_logup_leaves_folded(
        &self,
        z: &[Ext5],
        r: &[Ext5; 4],
        w: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        s: &[Ext5; AIR_SHIFT_EVALS],
        a: Ext5,
        b: Ext5,
    ) -> (Ext5, Ext5) {
        eval_core_logup_leaves_folded_wide(z, r, w, s, a, b)
    }

    fn eval_macro_row_16_leaves_base(
        &self,
        g: usize,
        m: usize,
        w: &Row,
        s: &[Val; AIR_SHIFT_EVALS],
        a: Ext5,
        b: Ext5,
    ) -> (
        [Ext5; LOGUP_LEAVES_PER_MACRO],
        [Ext5; LOGUP_LEAVES_PER_MACRO],
    ) {
        eval_core_16_logup_leaves_base_wide(g, m, w, s, a, b)
    }
}

#[derive(Clone, Copy)]
struct Ratio {
    n: Val,
    d: Val,
}

impl Ratio {
    const ZERO: Self = Self {
        n: Val::ZERO,
        d: Val::ONE,
    };
    fn add(self, other: Self) -> Self {
        Self {
            n: self.n * other.d + other.n * self.d,
            d: self.d * other.d,
        }
    }
    fn verify(self, boundary: &[SignedBusTuple], alpha: Val, beta: Val) -> Result<(), String> {
        let target =
            compute_pub_io_rational_sum(boundary, ext5_from_base(alpha), ext5_from_base(beta))
                .ok_or("zero public LogUp denominator")?;
        if self.d == Val::ZERO || ext5_from_base(self.n) != target * ext5_from_base(self.d) {
            return Err("wide AIR LogUp balance disagrees with public boundary".into());
        }
        Ok(())
    }
}

fn shifts(rows: &[Row], first: usize, g: usize) -> [Val; AIR_SHIFT_EVALS] {
    let mut s = [Val::ZERO; AIR_SHIFT_EVALS];
    if let Some((a, b, c, d)) = blake2b_pred_macro_rows(g) {
        s[..8].copy_from_slice(&rows[a - first][2][..8]);
        s[8..16].copy_from_slice(&rows[c - first][2][8..16]);
        s[16..24].copy_from_slice(&rows[b - first][3][..8]);
        s[24..32].copy_from_slice(&rows[d - first][3][8..16]);
        for (i, p) in [a, b, c, d].into_iter().enumerate() {
            s[32 + i] = rows[p - first][3][16];
            s[36 + i] = rows[p - first][3][17];
        }
    }
    s
}

// A tile begins at a multiple of four. The four preceding rows supply
// all cross-tile shifts, and are excluded from this tile's sum.
fn check_tile(
    start: usize,
    rows: &[Row],
    m: usize,
    alpha: Val,
    beta: Val,
) -> Result<Ratio, String> {
    let skip = if start == 0 { 0 } else { PREV };
    let first = start - skip;
    rows[skip..]
        .par_iter()
        .enumerate()
        .with_min_len(256)
        .try_fold(
            || Ratio::ZERO,
            |mut sum, (i, row)| {
                let g = start + i;
                let mut z = [Val::ZERO; MAX_LOG - 2];
                for (b, v) in z[..m].iter_mut().enumerate() {
                    *v = Val::from_u64(((g >> b) & 1) as u64);
                }
                let s = shifts(rows, first, g);
                if !check_core_air_constraints_wide(&z[..m], row, &s) {
                    return Err(format!("wide AIR constraint failure at macro-row {g}"));
                }
                let (ns, ds) = eval_core_16_logup_leaves_wide_gen(&z[..m], row, &s, alpha, beta);
                for (slot, (n, d)) in ns.into_iter().zip(ds).enumerate() {
                    if d == Val::ZERO {
                        return Err(format!("zero denominator at {g}, slot {slot}"));
                    }
                    if n != Val::ZERO {
                        sum = sum.add(Ratio { n, d });
                    }
                }
                Ok(sum)
            },
        )
        .try_reduce(|| Ratio::ZERO, |x, y| Ok(x.add(y)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gadgets::{TAG_XOR, load_macro_row_and_shift};

    #[test]
    fn predecessors_across_a_tile_match_materialized_shifts() {
        // Two tiles of eight rows, covering both permutations of b and d.
        let cols: Vec<Vec<_>> = (0..AIR_NUM_COLS)
            .map(|c| (0..64).map(|i| Val::from_u64(100 * c as u64 + i)).collect())
            .collect();
        let rows: Vec<_> = (0..16)
            .map(|g| load_macro_row_and_shift(&cols, g).0)
            .collect();
        for g in 0..16 {
            let first = if g < 8 { 0 } else { 4 };
            assert_eq!(
                shifts(&rows[first..], first, g),
                load_macro_row_and_shift(&cols, g).1
            );
        }
    }

    #[test]
    fn catches_changed_selector_and_wrong_boundary() {
        let mut rows = vec![[[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS]; 8];
        let a = Val::from_u64(1_000_003);
        let b = Val::from_u64(7);
        let lu = check_tile(0, &rows, 13, a, b).unwrap();
        lu.verify(&[], a, b).unwrap();
        let boundary = [(
            -1,
            vec![Val::from_u64(TAG_XOR), Val::ZERO, Val::ZERO, Val::ZERO],
        )];
        assert!(lu.verify(&boundary, a, b).is_err());
        rows[0][0][0] = Val::ONE;
        let lu = check_tile(0, &rows, 13, a, b).unwrap();
        lu.verify(&boundary, a, b).unwrap();
        assert!(lu.verify(&[], a, b).is_err());
        rows[7][3][18] = Val::ONE;
        assert!(check_tile(0, &rows, 13, a, b).is_err());
    }

    #[test]
    fn zero_denominator_rejected_even_at_zero_multiplicity() {
        let rows = [[[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS]; 4];
        // First LUT slot at g=0 contributes the tuple (XOR,0,0,0).
        let err = check_tile(0, &rows, 13, Val::from_u64(TAG_XOR), Val::from_u64(7));
        assert!(matches!(err,Err(msg) if msg.contains("zero denominator")));
    }
}
