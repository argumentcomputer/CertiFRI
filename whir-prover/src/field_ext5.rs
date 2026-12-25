//! Goldilocks base field (`p = 2^64 - 2^32 + 1`), quintic binomial extension
//! `GoldilocksExt5 = Fp[X]/(X^5 - 3)` matching `Cryptix/CertiFRI/P3/GoldilocksExt5.lean`
//! bit-for-bit, and 64-byte `BLAKE2b-512` digests (`Digest64`).

use p3_field::extension::BinomialExtensionField;
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use p3_goldilocks::Goldilocks;

use crate::wire::WireError;

/// Goldilocks base field (`p = 2^64 - 2^32 + 1`).
pub type Val = Goldilocks;

/// Quintic binomial extension `Goldilocks[X] / (X^5 - 3)` (order `p^5 ≈ 2^320`).
pub type Ext5 = BinomialExtensionField<Goldilocks, 5>;

/// 64-byte `BLAKE2b-512` digest stored as 8 little-endian `u64` words,
/// matching `Cryptix.CertiFRI.P3.Digest64`.
pub type Digest64 = [u64; 8];

/// Canonical Goldilocks prime modulus `p = 2^64 - 2^32 + 1`.
pub const GOLDILOCKS_ORDER: u64 = 0xFFFF_FFFF_0000_0001;

/// Multiplicative coset generator `g = 7` of Goldilocks (matches Plonky3
/// `Val::GENERATOR` and `Cryptix.CertiFRI.P3`).
pub const GOLDILOCKS_GENERATOR: u64 = 7;

/// Primitive 5th root of unity `ζ = 3^((p-1)/5) mod p` in Goldilocks,
/// matching `Cryptix.CertiFRI.P3.GoldilocksExt5.zeta1`.
pub const EXT5_ZETA1: u64 = 1_041_288_259_238_279_555;

/// Serialized byte length of a canonical `Val` (`8` LE bytes).
pub const VAL_BYTES: usize = 8;

/// Serialized byte length of a canonical `Ext5` (`5 × 8 = 40` LE bytes).
pub const EXT5_BYTES: usize = 40;

/// Serialized byte length of a `Digest64` (`64` bytes).
pub const DIGEST64_BYTES: usize = 64;

/// Embeds a base-field element into `Ext5`.
#[inline]
pub fn ext5_from_base(x: Val) -> Ext5 {
    Ext5::from_basis_coefficients_fn(|i| if i == 0 { x } else { Val::ZERO })
}

/// Constructs an `Ext5` element from its 5 basis coordinates `(c0..c4)`.
#[inline]
pub fn ext5_from_coeffs(c: [Val; 5]) -> Ext5 {
    Ext5::from_basis_coefficients_fn(|i| c[i])
}

/// Returns the 5 basis coordinates `(c0..c4)` of an `Ext5` element.
#[inline]
pub fn ext5_to_coeffs(x: Ext5) -> [Val; 5] {
    let s = BasedVectorSpace::<Val>::as_basis_coefficients_slice(&x);
    [s[0], s[1], s[2], s[3], s[4]]
}

/// Appends the 8 canonical little-endian bytes of a `Val` to `out`.
#[inline]
pub fn push_val_le(out: &mut Vec<u8>, x: Val) {
    out.extend_from_slice(&x.as_canonical_u64().to_le_bytes());
}

/// Encodes a `Val` into 8 canonical little-endian bytes.
#[inline]
pub fn val_to_le_bytes(x: Val) -> [u8; VAL_BYTES] {
    x.as_canonical_u64().to_le_bytes()
}

/// Decodes a canonical `Val` from 8 little-endian bytes, rejecting words `>= p`.
#[inline]
pub fn val_from_le_bytes(bytes: &[u8; VAL_BYTES]) -> Result<Val, WireError> {
    let w = u64::from_le_bytes(*bytes);
    if w >= GOLDILOCKS_ORDER {
        return Err(WireError::NonCanonicalFieldElement(w));
    }
    Ok(Val::new(w))
}

/// Appends the 40 canonical little-endian bytes of an `Ext5` (`c0..c4`) to `out`.
#[inline]
pub fn push_ext5_le(out: &mut Vec<u8>, x: Ext5) {
    for &c in BasedVectorSpace::<Val>::as_basis_coefficients_slice(&x) {
        out.extend_from_slice(&c.as_canonical_u64().to_le_bytes());
    }
}

/// Encodes an `Ext5` into 40 canonical little-endian bytes.
#[inline]
pub fn ext5_to_le_bytes(x: Ext5) -> [u8; EXT5_BYTES] {
    let mut out = [0u8; EXT5_BYTES];
    for (i, &c) in BasedVectorSpace::<Val>::as_basis_coefficients_slice(&x)
        .iter()
        .enumerate()
    {
        out[8 * i..8 * (i + 1)].copy_from_slice(&c.as_canonical_u64().to_le_bytes());
    }
    out
}

/// Decodes a canonical `Ext5` from 40 little-endian bytes, rejecting any word `>= p`.
#[inline]
pub fn ext5_from_le_bytes(bytes: &[u8; EXT5_BYTES]) -> Result<Ext5, WireError> {
    let mut coeffs = [Val::ZERO; 5];
    for i in 0..5 {
        let mut word_bytes = [0u8; 8];
        word_bytes.copy_from_slice(&bytes[8 * i..8 * (i + 1)]);
        coeffs[i] = val_from_le_bytes(&word_bytes)?;
    }
    Ok(ext5_from_coeffs(coeffs))
}

/// Converts 64 raw bytes to a `Digest64` (8 little-endian `u64` words).
#[inline]
pub fn bytes_to_digest64(bytes: &[u8; DIGEST64_BYTES]) -> Digest64 {
    core::array::from_fn(|i| {
        let mut w = [0u8; 8];
        w.copy_from_slice(&bytes[8 * i..8 * (i + 1)]);
        u64::from_le_bytes(w)
    })
}

/// Converts a `Digest64` (8 little-endian `u64` words) to 64 raw bytes.
#[inline]
pub fn digest64_to_bytes(d: &Digest64) -> [u8; DIGEST64_BYTES] {
    let mut out = [0u8; DIGEST64_BYTES];
    for (i, &w) in d.iter().enumerate() {
        out[8 * i..8 * (i + 1)].copy_from_slice(&w.to_le_bytes());
    }
    out
}

/// Returns `Ext5::ONE.div_2exp_u64(k)`, i.e. `2^{-k}` in `Ext5`.
#[inline]
pub fn inv_pow2_ext5(k: u64) -> Ext5 {
    ext5_from_base(Val::ONE.div_2exp_u64(k))
}

/// Computes `x^{2^0}, x^{2^1}, ..., x^{2^{len-1}}` — the univariate-to-multilinear
/// evaluation point `(z, z^2, z^4, ..., z^{2^{m-1}})`.
pub fn univariate_to_ml_point(z: Ext5, len: usize) -> Vec<Ext5> {
    let mut out = Vec::with_capacity(len);
    let mut cur = z;
    for _ in 0..len {
        out.push(cur);
        cur = cur.square();
    }
    out
}

/// Evaluates `coeffs[0] + coeffs[1]*x + ... + coeffs[n-1]*x^{n-1}` via Horner's rule.
#[inline]
pub fn horner_eval(coeffs: &[Ext5], x: Ext5) -> Ext5 {
    let mut acc = Ext5::ZERO;
    for &c in coeffs.iter().rev() {
        acc = acc * x + c;
    }
    acc
}

/// Computes the primitive `2^log_n`-th root of unity in Goldilocks.
#[inline]
pub fn two_adic_root(log_n: usize) -> Val {
    Val::two_adic_generator(log_n)
}
