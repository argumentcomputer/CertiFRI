//! Pack pairs in radix 2^64, least significant word first. Each word is
//! canonical Goldilocks, so even the maximum pair is below the fp128 modulus.
//! This is injective serialization. It does not preserve field arithmetic.
use crate::{Inputs, Mode, Result};
use whir_prover::{
    akita_tapes, build_akita_trace,
    field_ext5::{digest64_to_bytes, ext5_to_le_bytes, val_to_le_bytes},
    AkitaTapes, AkitaTrace, Val, WireError,
};

const CATALOG: [usize; 7] = [14, 16, 24, 26, 28, 30, 32];
const GOLDILOCKS: u64 = 0xffff_ffff_0000_0001;
pub struct Instance {
    pub nv: usize,
    pub words: Vec<u128>,
    pub context: Vec<u8>,
    pub trace: Option<AkitaTrace>,
}

fn word(x: Val) -> u64 {
    u64::from_le_bytes(val_to_le_bytes(x))
}

fn wire(e: WireError) -> String {
    format!("v7 input rejected: {e:?}")
}

fn pack(values: impl IntoIterator<Item = u64>, count: usize) -> Result<Vec<u128>> {
    let mut out = Vec::with_capacity(count.div_ceil(2));
    let mut prev = None;
    let mut seen = 0;
    for v in values {
        if v >= GOLDILOCKS || seen == count {
            return Err("bad trace word or length".into());
        }
        if let Some(x) = prev.take() {
            out.push(x | ((v as u128) << 64));
        } else {
            prev = Some(v as u128);
        }
        seen += 1;
    }
    if seen != count {
        return Err("missing trace words".into());
    }
    if let Some(x) = prev {
        out.push(x);
    }
    Ok(out)
}

impl Instance {
    pub fn build(i: &Inputs, mode: Mode) -> Result<Self> {
        let mut context = b"ix/akita/host-replay/v1".to_vec();
        context.push(mode as u8);
        context.extend_from_slice(&i.auth);
        for data in [&i.vk, &i.envelope, &i.claims] {
            context.extend_from_slice(&(data.len() as u64).to_le_bytes());
            context.extend_from_slice(blake2b_simd::blake2b(data).as_bytes());
        }
        let mut trace = None;
        let (words, rom, log_n, s, e) = match mode {
            Mode::Tapes => {
                let AkitaTapes {
                    scalars: base,
                    extensions: ext,
                    execution,
                } = akita_tapes(&i.vk, &i.envelope, &i.claims, &i.auth)?;
                if base.len() != execution.wit_scalars || ext.len() != execution.wit_ext5s {
                    return Err("witness reader and interpreter disagree".into());
                }
                let n = base.len() + 5 * ext.len();
                let data = base
                    .iter()
                    .copied()
                    .map(word)
                    .chain(ext.iter().flat_map(|&x| {
                        let b = ext5_to_le_bytes(x);
                        std::array::from_fn::<u64, 5, _>(|j| {
                            u64::from_le_bytes(b[8 * j..8 * j + 8].try_into().unwrap())
                        })
                    }));
                println!("steps={} macros={} memory_cells={} blake2b_compressions={} extended={} air_dimensions_fit={} messages={} max_message_args={}",
                    execution.steps,execution.macros,execution.memory_cells,execution.runtime_compressions,
                    execution.extended,execution.air_dimensions_fit,execution.messages,execution.max_message_args);
                (
                    pack(data, n)?,
                    execution.rom_digest,
                    execution.log_n,
                    base.len(),
                    ext.len(),
                )
            }
            Mode::Air => {
                let t = build_akita_trace(&i.vk, &i.envelope, &i.claims, &i.auth).map_err(wire)?;
                let height = 1usize << t.log_n;
                if t.cols.len() != 20 || t.cols.iter().any(|c| c.len() != height) {
                    return Err("invalid AIR dimensions".into());
                }
                let packed = pack(t.cols.iter().flatten().copied().map(word), height * 20)?;
                let digest = digest64_to_bytes(&t.air.compiled.prog_rom_digest_64);
                let log_n = t.log_n;
                println!(
                    "steps={} macros={} columns=20 rows={} air_dimensions_fit=true",
                    t.steps, t.macros, height
                );
                trace = Some(t);
                (packed, digest, log_n, height * 20, 0)
            }
        };
        let nv = CATALOG
            .into_iter()
            .find(|&k| words.len() <= 1usize << k)
            .ok_or("trace exceeds pinned direct catalog")?;
        context.extend_from_slice(&rom);
        for size in [log_n, s, e, nv] {
            context.extend_from_slice(&(size as u64).to_le_bytes());
        }
        println!(
            "log_n={log_n} base_words={s} ext5_words={e} packed_fp128={} nv={nv}",
            words.len()
        );
        Ok(Self {
            nv,
            words,
            context,
            trace,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn packing_is_canonical() {
        let m = GOLDILOCKS - 1;
        let f = pack([m, m, 7], 3).unwrap();
        assert_eq!(f, [((m as u128) << 64) | m as u128, 7]);
        assert!(f[0] < u128::MAX - 0x6a23801f + 1);
        assert!(pack([GOLDILOCKS], 1).is_err());
        assert!(pack([1, 2], 1).is_err());
        assert!(pack([1], 2).is_err());
    }
}
