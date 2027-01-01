//! Direct native p275 commitment and opening request. No WHIR or
//! retained arithmetic verification is performed in this library.
//! Inputs come from the independently selected direct front end.
use jolt_field::CanonicalEncoding;
pub use jolt_field::Prime128Offset275 as F;
pub type E = jolt_field::Ext2<F>;
pub const Q: u128 = u128::MAX - 274;
pub type Digest = [u8; 64];
pub type Image = [u8; 256];
pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub mod backend;
pub mod native;
#[path = "../../p275/signed.rs"]
mod signed;
pub mod wire;
pub use backend::{commit, evaluate, prepare_opening};
pub use wire::{Input, OpeningRequestV1, Profile};

// The same two p275 arithmetic kernels are exercised by both front ends.
use akita_error::AkitaError;
#[path = "../../route/src/bin/akita-quadratic/compress.rs"]
mod compress;
#[path = "../../route/src/bin/akita-quadratic/matrix.rs"]
pub mod matrix;

fn candidate_only() -> Result<()> {
    if akita_params::detect_field_modulus::<F>()? != Q {
        return Err("unexpected modulus for p275".into());
    }
    Ok(())
}

fn decode(b: &[u8]) -> Result<F> {
    F::from_u128_checked(u128::from_le_bytes(b.try_into()?))
        .ok_or("noncanonical p275 scalar".into())
}
fn append(out: &mut Vec<u8>, words: &[F]) -> Result<()> {
    for word in words {
        let v = word.to_u128_checked().ok_or("invalid p275 width")?;
        if v >= Q {
            return Err("noncanonical p275 word".into());
        }
        out.extend_from_slice(&v.to_le_bytes());
    }
    Ok(())
}

fn framed(tag: &[u8; 16], parts: &[&[u8]]) -> blake2b_simd::State {
    let mut h = blake2b_simd::Params::new()
        .hash_length(64)
        .personal(tag)
        .to_state();
    for part in parts {
        h.update(&(part.len() as u64).to_le_bytes()).update(part);
    }
    h
}
fn hash(tag: &[u8; 16], parts: &[&[u8]]) -> Digest {
    *framed(tag, parts).finalize().as_array()
}

/// One full-width lane per block in the selected grid.
pub fn lane(seed: &Digest, block: usize) -> Result<[i8; 256]> {
    signed::decode(&hash(
        b"IX.Akita.PLane01",
        &[seed, &(block as u64).to_le_bytes()],
    ))
}

mod link;
use link::{base, equality, zero};
#[path = "../../route/src/bin/akita-quadratic/fusion.rs"]
mod fusion;
#[path = "../../route/src/bin/akita-quadratic/radix.rs"]
mod radix;
#[path = "../../route/src/bin/akita-quadratic/range.rs"]
mod range;
#[path = "../../route/src/bin/akita-quadratic/range_sum.rs"]
mod range_sum;
pub mod reduction;
#[path = "../../p275/fold.rs"]
mod response;
pub mod second;
#[path = "../../route/src/bin/akita-quadratic/successor.rs"]
mod successor;
pub mod trace_line;
pub mod tail;
mod tail_witness;
mod tail_weights;
#[path = "../../route/src/bin/akita-quadratic/weights.rs"]
mod weights;
