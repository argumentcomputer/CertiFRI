//! Experimental p275 matrix commitment and first-fold request.
//!
//! Only the full-source diagnostic computes and checks the response.
//! The public checker issues the challenge without consuming a PCS proof.

#[path = "akita-quadratic/bound.rs"]
mod bound;
#[path = "akita-quadratic/compress.rs"]
mod compress;
#[path = "akita-quadratic/fusion.rs"]
mod fusion;
#[path = "akita-quadratic/link.rs"]
mod link;
#[path = "akita-quadratic/matrix.rs"]
mod matrix;
#[path = "akita-quadratic/partial.rs"]
mod partial;
#[path = "akita-quadratic/radix.rs"]
mod radix;
#[path = "akita-quadratic/range.rs"]
mod range;
#[path = "akita-quadratic/range_sum.rs"]
mod range_sum;
#[path = "akita-quadratic/response.rs"]
mod response;
#[path = "akita-quadratic/shell.rs"]
mod shell;
#[path = "akita-quadratic/successor.rs"]
mod successor;
#[path = "akita-quadratic/transport.rs"]
mod transport;
#[path = "akita-quadratic/weights.rs"]
mod weights;

use akita_config::{proof_optimized::fp128, CommitmentConfig};
use akita_params::{detect_field_modulus, SisModulusProfileId};
use akita_pcs::AkitaError;
use akita_types::{
    embed_ring_subfield_vector, embed_subfield, recover_ring_subfield_inner_product, trace_h,
    SubfieldParams,
};
use jolt_field::{CanonicalEncoding, Ext2, Field, Prime128Offset275 as F, Ring};
use std::{
    env,
    ffi::OsString,
    fs::File,
    io::{Read, Write},
};

type E = Ext2<F>;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const Q: u128 = u128::MAX - 274;
const USAGE: &str = concat!(
    "akita-quadratic matrix-{begin,air,finish,check,response,successor,range,range-proof,fusion} DIR --hop25 KEY CLAIMS HOP25_KEY PROOF NARROW_CLAIMS\n",
    "akita-quadratic matrix-{begin,air,finish,check,response,successor,range,range-proof,fusion} DIR --direct VK PROOF CLAIMS PIN_FILE\n",
    "akita-quadratic matrix-{public,range-public,range-proof-public,fusion-public,packed-public} DIR a|c KEY CLAIMS\n",
    "akita-quadratic matrix-pack DIR\n",
    "akita-quadratic matrix-fixture M N INPUT OUTPUT\n",
    "akita-quadratic partial-fixture WIDTH INPUT OUTPUT\n",
    "akita-quadratic ring D INPUT OUTPUT (D = 256, 512, 1024 or 2048)\n",
    "The earlier link and check commands use a separate AIR fixture."
);

/// Keep this experiment separate from the existing fp128_dense and
/// generated SIS tables, even if a future upstream revision adds a tag.
fn candidate_only() -> Result<()> {
    let modulus = detect_field_modulus::<F>()?;
    let catalog = detect_field_modulus::<fp128::Field>()?;
    fp128::Dense::validate_sis_modulus_profile()?;
    if modulus != Q {
        return Err("unexpected modulus for Prime128Offset275".into());
    }
    if catalog == modulus || fp128::Dense::sis_modulus_profile().matches_modulus(modulus) {
        return Err("candidate unexpectedly matches the fp128_dense preset".into());
    }
    if (0..=u8::MAX)
        .filter_map(SisModulusProfileId::from_tag)
        .any(|p| p.matches_modulus(modulus))
    {
        return Err("candidate has a registered SIS profile, review the fixture".into());
    }
    Ok(())
}

fn decode(raw: &[u8]) -> Result<F> {
    F::from_u128_checked(u128::from_le_bytes(raw.try_into()?))
        .ok_or("noncanonical quadratic coordinate".into())
}

fn append(out: &mut Vec<u8>, words: &[F]) -> Result<()> {
    for word in words {
        let x = word
            .to_u128_checked()
            .ok_or("coordinate exceeds 128 bits")?;
        if x >= Q {
            return Err("noncanonical field result".into());
        }
        out.extend_from_slice(&x.to_le_bytes());
    }
    Ok(())
}

/// The cyclotomic basis is 1 and u = X^(D/4) - X^(3D/4). Under
/// X^D = -1 this gives u^2 = 2 and sigma_-1(u) = u.
fn check_basis<const D: usize>(params: SubfieldParams<D, 2>) -> Result<()> {
    let zero = F::from_u64(0);
    let one = F::from_u64(1);
    let two = F::from_u64(2);
    let theta = E::new(zero, one);
    let u = embed_subfield(params, &theta.coeffs);
    if theta * theta != E::new(two, zero)
        || u.coefficients()[D / 4] != one
        || u.coefficients()[3 * D / 4] != -one
        || u.sigma_m1() != u
        || u * u != embed_subfield(params, &[two, zero])
    {
        return Err("Jolt and Akita disagree on the quadratic basis".into());
    }
    Ok(())
}

/// Read D/2 left and D/2 right extension values. Emit four rings
/// followed by the recovered extension scalar, all in canonical order.
fn ring<const D: usize>(bytes: &[u8]) -> Result<Vec<u8>> {
    if !matches!(D, 256 | 512 | 1024 | 2048) {
        return Err("unsupported quadratic ring dimension".into());
    }
    if bytes.len() != D * 32 {
        return Err("expected exactly D canonical pairs of 16-byte coordinates".into());
    }
    candidate_only()?;
    let params = SubfieldParams::<D, 2>::new()?;
    if params.packed_len() != D / 2 || params.h_exponents().len() != D / 2 {
        return Err("unexpected quadratic packing or trace size".into());
    }
    let mut values = Vec::with_capacity(D);
    for pair in bytes.chunks_exact(32) {
        values.push(E::new(decode(&pair[..16])?, decode(&pair[16..])?));
    }
    check_basis(params)?;
    let (lhs, rhs) = values.split_at(D / 2);
    let left = embed_ring_subfield_vector::<F, E, D>(lhs, AkitaError::InvalidProof)?;
    let right = embed_ring_subfield_vector::<F, E, D>(rhs, AkitaError::InvalidProof)?;
    let recovered = recover_ring_subfield_inner_product::<F, E, D>(&left, &right)?;
    let direct = lhs
        .iter()
        .zip(rhs)
        .fold(E::new(F::from_u64(0), F::from_u64(0)), |s, (&x, &y)| {
            s + x * y
        });
    if recovered != direct {
        return Err("packed recovery differs from the Ext2 dot product".into());
    }
    let product = left * right.sigma_m1();
    let raw = trace_h(params, &product);
    let scale = F::from_u64((D / 2) as u64);
    let inverse = scale.inverse().ok_or("noninvertible trace scale")?;
    let embedded = embed_subfield(params, &direct.coeffs);
    let normalized = raw.scale(&inverse);
    if raw != embedded.scale(&scale)
        || normalized != embedded
        || E::new(
            normalized.coefficients()[0],
            normalized.coefficients()[D / 4],
        ) != recovered
    {
        return Err("subgroup trace differs from the recovered quadratic scalar".into());
    }

    let mut output = Vec::with_capacity(D * 64 + 32);
    for row in [&left, &right, &product, &raw] {
        append(&mut output, row.coefficients())?;
    }
    append(&mut output, &recovered.coeffs)?;
    Ok(output)
}

fn run(args: &[OsString]) -> Result<()> {
    if let [cmd, m, n, src, dst] = args {
        if cmd == "matrix-fixture" {
            return bound::fixture(m, n, src, dst);
        }
    }
    if let [cmd, width, src, dst] = args {
        if cmd == "partial-fixture" {
            candidate_only()?;
            let width: usize = width.to_str().ok_or("bad partial width")?.parse()?;
            if !matches!(width, 1 | 2 | 4) {
                return Err("expected width 1, 2 or 4".into());
            }
            let off = 32 * (10 + 2 * width.ilog2() as usize);
            let size = off + 8 * width * width * 1024;
            let input = ix_prover_akita::link_source::read(std::path::Path::new(src), size)?;
            if input.len() != size {
                return Err("partial fixture needs the full point and grid".into());
            }
            let point = input[..off]
                .chunks_exact(32)
                .map(|pair| -> Result<E> { Ok(E::new(decode(&pair[..16])?, decode(&pair[16..])?)) })
                .collect::<Result<Vec<_>>>()?;
            let cells = input[off..]
                .chunks_exact(8)
                .map(|c| i64::from_le_bytes(c.try_into().expect("i64")))
                .collect::<Vec<_>>();
            let mut output = partial::fixture(width, &cells, &point)?;
            let d = output.len() - 4096 - 32;
            output.extend_from_slice(&compress::compress(&output[d..d + 4096])?);
            let mut f = File::create_new(dst)?;
            f.write_all(&output)?;
            f.sync_all()?;
            println!("width={width} partial_bytes={}", output.len());
            return Ok(());
        }
    }
    if let [cmd, dir, inputs @ ..] = args {
        if let Some(op) = cmd.to_str().and_then(|s| s.strip_prefix("matrix-")) {
            return bound::run(op, std::path::Path::new(dir), inputs);
        }
        if cmd == "link" || cmd == "check" {
            return link::run(cmd == "check", std::path::Path::new(dir), inputs);
        }
    }
    let [command, dimension, input, output] = args else {
        return Err(USAGE.into());
    };
    if command != "ring" {
        return Err(USAGE.into());
    }
    let d = dimension.to_str().ok_or(USAGE)?.parse::<usize>()?;
    if !matches!(d, 256 | 512 | 1024 | 2048) {
        return Err(USAGE.into());
    }
    let mut bytes = Vec::with_capacity(32 * d + 1);
    File::open(input)?
        .take((32 * d + 1) as u64)
        .read_to_end(&mut bytes)?;
    let out = match d {
        256 => ring::<256>(&bytes)?,
        512 => ring::<512>(&bytes)?,
        1024 => ring::<1024>(&bytes)?,
        2048 => ring::<2048>(&bytes)?,
        _ => return Err(USAGE.into()),
    };
    let mut file = File::create_new(output)?;
    file.write_all(&out)?;
    file.sync_all()?;
    eprintln!(
        "candidate_only=true q=2^128-275 k=2 d={d} trace_size={} bytes={} catalog_match=false sis_profile=false",
        d / 2,
        out.len()
    );
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    run(&args)
}

#[cfg(test)]
mod tests {
    use super::*;

    // Require the sealed upstream codec for this basis. The link's one-trial
    // sampler has its own work check and deliberately omits the spare pool.
    #[cfg(feature = "trace-pcs")]
    #[test]
    fn upstream_extension_coordinates() {
        use akita_transcript::ChallengeCodec;
        let mut tape = vec![0xff; E::challenge_bytes(1).unwrap()];
        assert!(E::decode_challenges(&tape, 1).is_none());
        put(&mut tape, 0, Q - 1, 17);
        let v = E::decode_challenges(&tape, 1).unwrap();
        assert_eq!(v, [E::new(-F::from_u64(1), F::from_u64(17))]);
    }

    fn put(bytes: &mut [u8], i: usize, a: u128, b: u128) {
        let pair = &mut bytes[i * 32..i * 32 + 32];
        pair[..16].copy_from_slice(&a.to_le_bytes());
        pair[16..].copy_from_slice(&b.to_le_bytes());
    }

    fn word(bytes: &[u8], i: usize) -> u128 {
        u128::from_le_bytes(bytes[16 * i..16 * i + 16].try_into().unwrap())
    }

    fn exercise<const D: usize>() {
        let mut src = vec![0; D * 32];
        // The two shifts at residue zero combine both imaginary coordinates.
        put(&mut src, 0, 0, 1);
        put(&mut src, D / 4, 3, 5);
        put(&mut src, D / 2 - 1, Q - 1, 2);
        put(&mut src, D / 2, 0, 1);
        put(&mut src, D / 2 + D / 4, 7, 11);
        put(&mut src, D - 1, Q - 7, Q - 3);
        let out = ring::<D>(&src).unwrap();
        assert_eq!(out.len(), 64 * D + 32);
        assert_eq!(word(&out, D / 4), 6);
        assert_eq!(word(&out, D / 2), 3);
        assert_eq!(word(&out, 3 * D / 4), 4);
        assert_eq!(word(&out, D + D / 4), 12);
        assert_eq!(word(&out, D + D / 2), 7);
        assert_eq!(word(&out, D + 3 * D / 4), 10);
        // u² + (3+5u)(7+11u) + (-1+2u)(-7-3u) = 128 + 57u.
        assert_eq!(word(&out, 4 * D), 128);
        assert_eq!(word(&out, 4 * D + 1), 57);
        let scale = (D / 2) as u128;
        for j in 0..D {
            let expected = match j {
                0 => 128 * scale,
                i if i == D / 4 => 57 * scale,
                i if i == 3 * D / 4 => Q - 57 * scale,
                _ => 0,
            };
            assert_eq!(word(&out, 3 * D + j), expected);
        }
    }

    #[test]
    fn both_packing_shifts_and_trace_at_every_dimension() {
        // Debug builds keep extra copies of large fixed-size ring values.
        std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn(|| {
                exercise::<256>();
                exercise::<512>();
                exercise::<1024>();
                exercise::<2048>();
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn product_conjugates_the_right_operand() {
        const D: usize = 256;
        let mut src = vec![0; 32 * D];
        put(&mut src, 0, 0, 1);
        put(&mut src, D / 2 + 1, 0, 1);
        let out = ring::<D>(&src).unwrap();
        // u * sigma_-1(Xu) = 2 X^-1 = -2 X^(D-1).
        for i in 0..D {
            assert_eq!(word(&out, 2 * D + i), if i == D - 1 { Q - 2 } else { 0 });
        }
        assert!(out[3 * D * 16..].iter().all(|&b| b == 0));
    }

    #[test]
    fn rejects_unsupported_dimensions_lengths_and_noncanonical_words() {
        let mut src = vec![0; 32 * 256];
        assert!(ring::<128>(&src[..32 * 128]).is_err());
        assert!(ring::<256>(&src[..src.len() - 1]).is_err());
        src.push(0);
        assert!(ring::<256>(&src).is_err());
        src.truncate(32 * 256);
        put(&mut src, 255, 0, Q);
        assert!(ring::<256>(&src).is_err());
        put(&mut src, 255, 0, 0);
        put(&mut src, 0, u128::MAX, 0);
        assert!(ring::<256>(&src).is_err());
    }
}
