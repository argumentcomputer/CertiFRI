//! Deterministic differential fixtures for the Rust and Lean wide AIR evaluators.
//!
//! Use only public, transparent fixtures. Each ASCII line follows this order.
//!
//!   kind g m z_hi[m] w[4][20] shift[40] alpha beta zeta rSlot[4] air N D
//!
//! The first three columns are natural numbers. Every other entry consists
//! of five canonical decimal Goldilocks coefficients in c0..c4 order.
//! Banks precede columns, and z_hi uses the least significant bit first.
//! The line length in words is 3 + 5*(m+130), with single ASCII spaces.
//! m = log_n - 2. Kind 0 denotes a synthetic dense point (g = 2^m),
//! kind 1 a pinned direct row and kind 2 a paired Hop 2.5 row.
//!
//! This is a sampled implementation check. It emits neither witness tapes
//! nor the complete trace, and supplies no proof of the input statement.

use std::{
    env,
    fmt::Write as _,
    fs::{self, File},
    io::Write as _,
    path::Path,
};

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use whir_prover::{
    AirSpec, Ext5, Val,
    akita_trace::wide::WideInstance,
    field_ext5::{
        GOLDILOCKS_ORDER, digest64_to_bytes, ext5_from_base, ext5_from_coeffs, ext5_to_coeffs,
    },
    gadgets::{
        AIR_BANKS, AIR_NUM_COLS, AIR_SHIFT_EVALS, BLAKE2B_MACRO_ROWS, XOR_LUT_MACRO_ROWS,
        check_core_air_constraints_wide, eq4_table, eval_core_air_constraints_wide,
        eval_core_logup_leaves_folded_wide,
    },
    hop3_v7_aggr_air::{AGGREGATION_V7_C_VK64_HEX_OPT, digest64_from_hex},
    micro_vm::MicroVmAirRow,
    sumcheck::blake2b_pred_macro_rows,
};

const USAGE: &str = "akita-wide-eval OUTPUT --synthetic\n\
    akita-wide-eval OUTPUT --direct VK F900 CLAIMS\n\
    akita-wide-eval OUTPUT --hop25 ROOT_VK ROOT_CLAIMS HOP25_VK HOP25_F900 HOP25_CLAIMS";

type Banks = [[Ext5; AIR_NUM_COLS]; AIR_BANKS];
type Shifts = [Ext5; AIR_SHIFT_EVALS];

// Public, deterministic test values. The little-endian coefficient map
// excludes zero and one so that dense points exercise every basis lane.
fn elements(statement: &[u8], kind: usize, g: usize, m: usize) -> impl FnMut() -> Ext5 {
    let mut base = blake2b_simd::Params::new()
        .hash_length(64)
        .personal(b"ix/akita/eval/v1")
        .to_state();
    for value in [kind, g, m] {
        base.update(&(value as u64).to_le_bytes());
    }
    base.update(statement);
    let mut counter = 0u64;
    move || {
        let block = base.clone().update(&counter.to_le_bytes()).finalize();
        counter += 1;
        ext5_from_coeffs(core::array::from_fn(|i| {
            let bytes = &block.as_bytes()[8 * i..8 * (i + 1)];
            let word = u64::from_le_bytes(bytes.try_into().unwrap());
            Val::new(2 + word % (GOLDILOCKS_ORDER - 2))
        }))
    }
}

struct Point {
    kind: usize,
    g: usize,
    z_hi: Vec<Ext5>,
    w: Banks,
    shift: Shifts,
    alpha: Ext5,
    beta: Ext5,
    zeta: Ext5,
    slots: [Ext5; 4],
}

impl Point {
    fn dense(m: usize) -> Self {
        let g = 1usize << m;
        let mut next = elements(b"public-dense", 0, g, m);
        Self {
            kind: 0,
            g,
            z_hi: (0..m).map(|_| next()).collect(),
            w: core::array::from_fn(|_| core::array::from_fn(|_| next())),
            shift: core::array::from_fn(|_| next()),
            alpha: next(),
            beta: next(),
            zeta: next(),
            slots: core::array::from_fn(|_| next()),
        }
    }

    fn line(&self, out: &mut String, (air, numerator, denominator): (Ext5, Ext5, Ext5)) {
        write!(out, "{} {} {}", self.kind, self.g, self.z_hi.len()).unwrap();
        for &x in self
            .z_hi
            .iter()
            .chain(self.w.iter().flatten())
            .chain(&self.shift)
            .chain([&self.alpha, &self.beta, &self.zeta])
            .chain(&self.slots)
            .chain([&air, &numerator, &denominator])
        {
            for coefficient in ext5_to_coeffs(x) {
                write!(out, " {}", coefficient.as_canonical_u64()).unwrap();
            }
        }
        out.push('\n');
    }

    fn reference(&self) -> (Ext5, Ext5, Ext5) {
        let air = eval_core_air_constraints_wide(&self.z_hi, &self.w, &self.shift, self.zeta);
        let (n, d) = eval_core_logup_leaves_folded_wide(
            &self.z_hi,
            &self.slots,
            &self.w,
            &self.shift,
            self.alpha,
            self.beta,
        );
        (air, n, d)
    }

    fn evaluate(&self, instance: &WideInstance) -> (Ext5, Ext5, Ext5) {
        let air = instance.eval_air_constraints(&self.z_hi, &self.w, &self.shift, self.zeta);
        let (n, d) = instance.eval_logup_leaves_folded(
            &self.z_hi,
            &self.slots,
            &self.w,
            &self.shift,
            self.alpha,
            self.beta,
        );
        (air, n, d)
    }
}

// The four predecessors lie in the previous aligned group of four.
// An eight-entry ring retains both groups even when g is lane three.
fn predecessors(g: usize, ring: &[MicroVmAirRow; 8]) -> [Val; AIR_SHIFT_EVALS] {
    let mut shift = [Val::ZERO; AIR_SHIFT_EVALS];
    if let Some((a, b, c, d)) = blake2b_pred_macro_rows(g) {
        shift[..8].copy_from_slice(&ring[a % 8][2][..8]);
        shift[8..16].copy_from_slice(&ring[c % 8][2][8..16]);
        shift[16..24].copy_from_slice(&ring[b % 8][3][..8]);
        shift[24..32].copy_from_slice(&ring[d % 8][3][8..16]);
        for (j, p) in [a, b, c, d].into_iter().enumerate() {
            shift[32 + j] = ring[p % 8][3][16];
            shift[36 + j] = ring[p % 8][3][17];
        }
    }
    shift
}

fn emit_live(
    out: &mut String,
    instance: &WideInstance,
    kind: usize,
    g: usize,
    row: &MicroVmAirRow,
    shift: &[Val; AIR_SHIFT_EVALS],
) -> Result<(), String> {
    let m = instance.execution().log_n - 2;
    let z: Vec<Val> = (0..m)
        .map(|i| Val::from_u64(((g >> i) & 1) as u64))
        .collect();
    if !check_core_air_constraints_wide(&z, row, shift) {
        return Err(format!("individual wide constraint failed at row {g}"));
    }
    let statement = instance.pub_io_bytes();
    let mut next = elements(&statement, kind, g, m);
    let point = Point {
        kind,
        g,
        z_hi: z.into_iter().map(ext5_from_base).collect(),
        w: row.map(|bank| bank.map(ext5_from_base)),
        shift: shift.map(ext5_from_base),
        alpha: next(),
        beta: next(),
        zeta: next(),
        slots: core::array::from_fn(|_| next()),
    };
    let evaluated = point.evaluate(instance);
    // Cross-check the combined result against the individual base-row
    // leaves before offering it as a cross-language fixture.
    let (ns, ds) =
        instance.eval_macro_row_16_leaves_base(g, m, row, shift, point.alpha, point.beta);
    let eq = eq4_table(&point.slots);
    let mut n = Ext5::ZERO;
    let mut d = Ext5::ZERO;
    for i in 0..16 {
        n += eq[i] * ns[i];
        d += eq[i] * ds[i];
    }
    if evaluated != (Ext5::ZERO, n, d) {
        return Err(format!("combined wide evaluator disagrees at row {g}"));
    }
    point.line(out, evaluated);
    Ok(())
}

fn live(out: &mut String, instance: &WideInstance, kind: usize) -> Result<(), String> {
    let exec = instance.execution();
    let m = exec.log_n - 2;
    let total = 1usize << m;
    let lut = total - XOR_LUT_MACRO_ROWS;
    let cpu = exec.macros - exec.steps;
    let ram = cpu - exec.memory_cells;
    let hashes = (exec.rom_len / 8 + exec.runtime_compressions) * BLAKE2B_MACRO_ROWS;
    let mut ring = [[[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS]; 8];
    let mut seen = [false; 16];
    let mut remaining = 13;
    let mut high_address = false;
    let mut high_step = false;
    let mut high_ts = false;
    let mut high_dt = false;
    let mut emitted = 0;
    let stats = instance.stream(|g, row| {
        // Four distinct G lanes and a diagonal step exercise the predecessor
        // permutations. The first and last hash rows cover init and finish.
        let mut sample = matches!(g, 0 | 4 | 5 | 6 | 7 | 8 | 11)
            || g == BLAKE2B_MACRO_ROWS - 1
            || g + 1 == hashes;
        if remaining > 0 && (hashes..exec.macros).contains(&g) {
            // One example of each live non-hash selector (three CPU families,
            // ROM, RAM, four message rows and four coprocessor families).
            if let Some(j) = (3..16).find(|&j| !seen[j] && row[3][j] == Val::ONE) {
                seen[j] = true;
                remaining -= 1;
                sample = true;
            }
        }
        if (ram..cpu).contains(&g) {
            if g - ram == 1 << 16 {
                if row[3][7] != Val::ONE || row[0][0] != Val::new(1 << 16) {
                    return Err("wide memory boundary mismatch".into());
                }
                high_address = true;
                sample = true;
            }
            if !high_ts && row[0][3].as_canonical_u64() >= 1 << 24 {
                high_ts = true;
                sample = true;
            }
        } else if (cpu..exec.macros).contains(&g) {
            let step = g - cpu;
            if step == 1 << 24 {
                if row[1][0] != Val::new(1 << 24) {
                    return Err("wide step boundary mismatch".into());
                }
                high_step = true;
                sample = true;
            }
            sample |= g + 1 == exec.macros;
            if !high_dt
                && step >= 1 << 24
                && row[3][4] == Val::ONE
                && row[2][9..14].contains(&Val::ONE)
            {
                let prev = row[2][5].as_canonical_u64();
                if (step as u64)
                    .checked_sub(prev)
                    .is_some_and(|dt| dt >= 1 << 24)
                {
                    high_dt = true;
                    sample = true;
                }
            }
        } else if g >= exec.macros {
            sample |= g == exec.macros || g == lut || g == lut + 80 || g + 1 == total;
        }
        if sample {
            emit_live(out, instance, kind, g, row, &predecessors(g, &ring))?;
            emitted += 1;
        }
        ring[g % 8] = *row;
        Ok(())
    })?;
    eprintln!(
        "kind={kind} live_cases={emitted} total_macros={} high_address={high_address} high_step={high_step} high_timestamp={high_ts} high_delta={high_dt}",
        stats.total_macros,
    );
    Ok(())
}

fn generate(args: &[std::ffi::OsString]) -> Result<String, Box<dyn std::error::Error>> {
    let (kind, instance) = match args {
        [mode] if mode == "--synthetic" => (0, None),
        [mode, key, envelope, claims] if mode == "--direct" => {
            let pin = AGGREGATION_V7_C_VK64_HEX_OPT.ok_or("missing fixed-C key pin")?;
            let auth = digest64_to_bytes(&digest64_from_hex(pin));
            let proof = fs::read(envelope)?;
            if !proof.starts_with(&[0xf9, 0]) {
                return Err("expected public F9 00 direct envelope".into());
            }
            (
                1,
                Some(WideInstance::direct(
                    &fs::read(key)?,
                    &proof,
                    &fs::read(claims)?,
                    &auth,
                )?),
            )
        }
        [mode, root_key, original, key, envelope, claims] if mode == "--hop25" => (
            2,
            Some(WideInstance::hop25(
                &fs::read(root_key)?,
                &fs::read(original)?,
                &fs::read(key)?,
                &fs::read(envelope)?,
                &fs::read(claims)?,
            )?),
        ),
        _ => return Err(USAGE.into()),
    };
    let mut out = String::new();
    for m in [13, 28, 30] {
        let point = Point::dense(m);
        let reference = point.reference();
        if let Some(air) = &instance
            && point.evaluate(air) != reference
        {
            return Err("wide instance disagrees on dense point".into());
        }
        point.line(&mut out, reference);
    }
    if let Some(air) = instance {
        live(&mut out, &air, kind)?;
    }
    Ok(out)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = env::args_os().skip(1).collect::<Vec<_>>();
    let (output, inputs) = args.split_first().ok_or(USAGE)?;
    let text = generate(inputs)?;
    File::create_new(Path::new(output))?.write_all(text.as_bytes())?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use whir_prover::gadgets::load_macro_row_and_shift;

    #[test]
    fn dense_text_layout_is_stable_and_canonical() {
        let args = ["--synthetic".into()];
        let out = generate(&args).unwrap();
        assert_eq!(out, generate(&args).unwrap());
        assert!(out.ends_with('\n'));
        assert_eq!(out.lines().count(), 3);
        for (line, m) in out.lines().zip([13usize, 28, 30]) {
            let tokens: Vec<u64> = line.split(' ').map(|s| s.parse().unwrap()).collect();
            assert_eq!(&tokens[..3], &[0, 1 << m, m as u64]);
            assert_eq!(tokens.len(), 3 + 5 * (m + 130));
            assert!(tokens[3..].iter().all(|&v| v < GOLDILOCKS_ORDER));
            assert!(tokens[3..tokens.len() - 15].iter().all(|&v| v > 1));
            let point = Point::dense(m);
            let (air, n, d) = point.reference();
            let results: Vec<_> = [air, n, d]
                .into_iter()
                .flat_map(ext5_to_coeffs)
                .map(|x| x.as_canonical_u64())
                .collect();
            assert_eq!(&tokens[tokens.len() - 15..], results.as_slice());
        }
    }

    #[test]
    fn ring_shifts_match_materialized_predecessors() {
        let cols: Vec<Vec<_>> = (0..AIR_NUM_COLS)
            .map(|c| {
                (0..128)
                    .map(|r| Val::from_u64((128 * c + r + 1) as u64))
                    .collect()
            })
            .collect();
        let mut ring = [[[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS]; 8];
        for g in 0..32 {
            let (row, shift) = load_macro_row_and_shift(&cols, g);
            assert_eq!(predecessors(g, &ring), shift);
            ring[g % 8] = row;
        }
    }
}
