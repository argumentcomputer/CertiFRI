//! Exact `B2M16` (`BLAKE2b-512` 16 KiB streaming Merkle tree) matching
//! `Cryptix/B2M16.lean` bit-for-bit, `TensorBlobV1` (`0xE9 14`) canonical
//! codec, and exact single-limb Goldilocks encoders for `INT8` and OCP `FP8 E4M3FN`.
//!
//! 100% pure RFC 7693 `BLAKE2b-512` — ZERO algebraic hashes.

use p3_field::PrimeCharacteristicRing;
use whir_prover::field_ext5::{
    DIGEST64_BYTES, Digest64, GOLDILOCKS_ORDER, Val, bytes_to_digest64, digest64_to_bytes,
};

/// `B2M16` leaf chunk size in bytes (`16 KiB`), matching `Cryptix.B2M16.chunkSize`.
pub const B2M16_CHUNK_SIZE: usize = 16_384;

/// Exact 16-byte RFC 7693 `personal` tag for `B2M16` leaves (`DomainTag.ixB2mLeaf`).
pub const B2M16_LEAF_PERSONAL: [u8; 16] = *b"ix/b2m/leaf/v1\0\0";

/// Exact 16-byte RFC 7693 `personal` tag for `B2M16` internal nodes (`DomainTag.ixB2mNode`).
pub const B2M16_NODE_PERSONAL: [u8; 16] = *b"ix/b2m/node/v1\0\0";

/// Canonical `TensorBlobV1` (`0xE9 14`, `IxVersion = [0x00, 0x06]`) 4-byte header.
pub const TENSOR_BLOB_V1_HEADER: [u8; 4] = [0xE9, 0x14, 0x00, 0x06];

/// `TensorBlobV1` flag bit 0: finite-only (no `±Inf`, no `qNaN`, no `sNaN`).
pub const TENSOR_FLAG_FINITE_ONLY: u8 = 0x01;
/// `TensorBlobV1` flag bit 1: MUST be `1` on every valid `TensorBlobV1`.
pub const TENSOR_FLAG_CANONICAL_QNAN_ONLY: u8 = 0x02;
/// `TensorBlobV1` flag bit 2: optional 64-byte `B2M16` `blockScaleRef`.
pub const TENSOR_FLAG_HAS_BLOCK_SCALE_REF: u8 = 0x04;
/// Reserved `TensorBlobV1` flag bits `3..7` (MUST be `0`).
pub const TENSOR_FLAG_RESERVED_MASK: u8 = 0xF8;

/// Payload alignment in bytes for `TensorBlobV1`.
pub const TENSOR_BLOB_ALIGN: usize = 64;

/// Maximum OCP `FP8 E4M3FN` scaled magnitude (`448 * 2^9 = 229,376`).
pub const FP8_E4M3FN_MAX_SCALED: i64 = 229_376;

/// Maximum dot-product inner dimension `K` for exact single-limb Goldilocks
/// `FP8 E4M3FN` quire accumulation (`229376^2 * 2^27 < (p - 1) / 2`).
pub const FP8_E4M3FN_MAX_K: usize = 1 << 27;

/// Supported ML weight element dtypes for `TensorBlobV1` (`0xE9 14`) interop.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum WeightDType {
    /// OCP `FP8 E4M3FN` (`1s 4e 3m`, bias 7, `0x7F`/`0xFF` NaN rejected) — wire code `0x05`.
    Fp8E4m3fn,
    /// Signed 8-bit integer `[-128, 127]` — wire code `0x10`.
    Int8,
}

impl WeightDType {
    #[inline]
    pub const fn code(self) -> u8 {
        match self {
            Self::Fp8E4m3fn => 0x05,
            Self::Int8 => 0x10,
        }
    }

    #[inline]
    pub const fn from_code(code: u8) -> Option<Self> {
        match code {
            0x05 => Some(Self::Fp8E4m3fn),
            0x10 => Some(Self::Int8),
            _ => None,
        }
    }
}

/// Errors returned by `TensorBlobV1` decoding or element validation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TensorBlobError {
    Truncated,
    InvalidHeader([u8; 4]),
    UnsupportedDType(u8),
    InvalidFlags(u8),
    InvalidRank(u8),
    DimOverflow,
    PayloadLenMismatch { expected: usize, actual: usize },
    NonZeroAlignmentPad,
    TrailingBytes(usize),
    NonFiniteFp8NaN { index: usize, byte: u8 },
}

/// Number of `B2M16` leaf chunks for `byte_len` bytes (`>= 1`).
#[inline]
pub const fn b2m16_chunk_count(byte_len: usize) -> usize {
    if byte_len == 0 {
        1
    } else {
        byte_len.div_ceil(B2M16_CHUNK_SIZE)
    }
}

/// Largest power of 2 strictly less than `n` (`n >= 2`), matching `Cryptix.B2M16.leftSplit`.
#[inline]
pub const fn b2m16_left_split(n: usize) -> usize {
    if n <= 1 {
        return 0;
    }
    let mut p = 1usize;
    while p * 2 < n {
        p *= 2;
    }
    p
}

/// Hashes one `B2M16` leaf chunk (`<= 16,384` bytes), matching `Cryptix.B2M16.hashLeaf`.
#[inline]
pub fn b2m16_hash_leaf(chunk: &[u8], idx: u64, is_root: bool) -> Digest64 {
    let mut salt = [0u8; 16];
    salt[..8].copy_from_slice(&idx.to_le_bytes());
    salt[8..12].copy_from_slice(&(chunk.len() as u32).to_le_bytes());
    salt[12..16].copy_from_slice(&(u32::from(is_root)).to_le_bytes());
    let mut params = blake2b_simd::Params::new();
    params
        .hash_length(64)
        .salt(&salt)
        .personal(&B2M16_LEAF_PERSONAL);
    let h = params.hash(chunk);
    let mut out = [0u8; DIGEST64_BYTES];
    out.copy_from_slice(h.as_bytes());
    bytes_to_digest64(&out)
}

/// Hashes one `B2M16` internal node (`left || right`), matching `Cryptix.B2M16.hashNode`.
#[inline]
pub fn b2m16_hash_node(left: &Digest64, right: &Digest64, is_root: bool) -> Digest64 {
    let mut salt = [0u8; 16];
    salt[..4].copy_from_slice(&(u32::from(is_root)).to_le_bytes());
    let mut buf = [0u8; 128];
    buf[..64].copy_from_slice(&digest64_to_bytes(left));
    buf[64..].copy_from_slice(&digest64_to_bytes(right));
    let mut params = blake2b_simd::Params::new();
    params
        .hash_length(64)
        .salt(&salt)
        .personal(&B2M16_NODE_PERSONAL);
    let h = params.hash(&buf);
    let mut out = [0u8; DIGEST64_BYTES];
    out.copy_from_slice(h.as_bytes());
    bytes_to_digest64(&out)
}

fn b2m16_subtree(bytes: &[u8], start_chunk: usize, count: usize, is_root: bool) -> Digest64 {
    if count <= 1 {
        let start = start_chunk * B2M16_CHUNK_SIZE;
        let end = (start + B2M16_CHUNK_SIZE).min(bytes.len());
        let chunk = if start <= bytes.len() {
            &bytes[start..end]
        } else {
            &[]
        };
        b2m16_hash_leaf(chunk, start_chunk as u64, is_root)
    } else {
        let split = b2m16_left_split(count);
        let left = b2m16_subtree(bytes, start_chunk, split, false);
        let right = b2m16_subtree(bytes, start_chunk + split, count - split, false);
        b2m16_hash_node(&left, &right, is_root)
    }
}

/// Computes the exact 64-byte `B2M16` root digest matching `Cryptix.B2M16.root` bit-for-bit.
pub fn b2m16_root(bytes: &[u8]) -> Digest64 {
    let n = b2m16_chunk_count(bytes.len());
    b2m16_subtree(bytes, 0, n, true)
}

/// Encodes a signed `i64` in `[-(p-1)/2, (p-1)/2]` canonically into Goldilocks `Val`.
#[inline]
pub fn signed_i64_to_val(x: i64) -> Val {
    if x >= 0 {
        Val::new(x as u64)
    } else {
        let mag = x.unsigned_abs();
        debug_assert!(mag < GOLDILOCKS_ORDER);
        Val::new(GOLDILOCKS_ORDER - mag)
    }
}

/// Encodes a signed `i8` (`[-128, 127]`) canonically into Goldilocks `Val`.
#[inline]
pub fn int8_to_val(x: i8) -> Val {
    signed_i64_to_val(i64::from(x))
}

/// Exact scaled OCP `FP8 E4M3FN` decode (`decodeE4M3FN(b) * 2^9 ∈ [-229376, 229376]`),
/// matching `IxCCAiurZkml.Float.Fp8Quire.decodeE4M3FNScaled`.
/// Returns `None` for NaN bytes `0x7F` and `0xFF` (fail-closed!).
#[inline]
pub const fn decode_fp8_e4m3fn_scaled(b: u8) -> Option<i64> {
    if b == 0x7F || b == 0xFF {
        return None;
    }
    let s = (b >> 7) & 1;
    let e = (b >> 3) & 0x0F;
    let m = (b & 0x07) as i64;
    let mag = if e == 0 { m } else { (8 + m) << (e - 1) };
    if s == 1 { Some(-mag) } else { Some(mag) }
}

/// Encodes a finite OCP `FP8 E4M3FN` byte into Goldilocks `Val` scaled by `2^9 = 512`.
/// Rejects `0x7F` and `0xFF` (NaN) with `None`.
#[inline]
pub fn fp8_e4m3fn_to_val(b: u8) -> Option<Val> {
    decode_fp8_e4m3fn_scaled(b).map(signed_i64_to_val)
}

/// Decodes a packed raw byte buffer of `WeightDType` into exact Goldilocks elements,
/// failing closed on any `FP8 E4M3FN` NaN byte (`0x7F`/`0xFF`).
pub fn decode_weights_to_goldilocks(
    dtype: WeightDType,
    payload: &[u8],
) -> Result<Vec<Val>, TensorBlobError> {
    match dtype {
        WeightDType::Int8 => Ok(payload.iter().map(|&b| int8_to_val(b as i8)).collect()),
        WeightDType::Fp8E4m3fn => {
            let mut out = Vec::with_capacity(payload.len());
            for (idx, &b) in payload.iter().enumerate() {
                let v = fp8_e4m3fn_to_val(b)
                    .ok_or(TensorBlobError::NonFiniteFp8NaN { index: idx, byte: b })?;
                out.push(v);
            }
            Ok(out)
        }
    }
}

/// Decoded rank-2 `TensorBlobV1` (`0xE9 14`) matrix descriptor + raw payload bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodedTensorBlob2D {
    pub dtype: WeightDType,
    pub flags: u8,
    pub rows: usize,
    pub cols: usize,
    pub max_abs_bits: u64,
    pub payload: Vec<u8>,
}

/// Encodes a rank-2 matrix (`rows × cols`, `INT8` or finite `FP8 E4M3FN`) into canonical
/// 64-byte-aligned `TensorBlobV1` (`[0xE9, 0x14, 0x00, 0x06]`) wire bytes matching
/// `Ix/TensorBlobV1.lean` bit-for-bit.
pub fn encode_tensor_blob_v1_2d(
    dtype: WeightDType,
    rows: usize,
    cols: usize,
    payload: &[u8],
) -> Result<Vec<u8>, TensorBlobError> {
    let num_elems = rows.checked_mul(cols).ok_or(TensorBlobError::DimOverflow)?;
    if payload.len() != num_elems {
        return Err(TensorBlobError::PayloadLenMismatch {
            expected: num_elems,
            actual: payload.len(),
        });
    }
    let max_abs_bits: u64 = match dtype {
        WeightDType::Int8 => payload
            .iter()
            .map(|&b| u64::from((b as i8).unsigned_abs()))
            .max()
            .unwrap_or(0),
        WeightDType::Fp8E4m3fn => {
            let mut max_mag = 0u64;
            for (idx, &b) in payload.iter().enumerate() {
                let mag = decode_fp8_e4m3fn_scaled(b)
                    .ok_or(TensorBlobError::NonFiniteFp8NaN { index: idx, byte: b })?
                    .unsigned_abs();
                if mag > max_mag {
                    max_mag = mag;
                }
            }
            max_mag
        }
    };
    let flags = TENSOR_FLAG_FINITE_ONLY | TENSOR_FLAG_CANONICAL_QNAN_ONLY;
    // Header layout before padding:
    // 4 (header) + 1 (dtype) + 1 (flags) + 1 (rank=2) + 16 (dims) + 8 (maxAbs) + 8 (payloadLen) = 39 bytes.
    let pre_pad = 4 + 1 + 1 + 1 + 16 + 8 + 8;
    let rem = pre_pad % TENSOR_BLOB_ALIGN;
    let pad_len = if rem == 0 { 0 } else { TENSOR_BLOB_ALIGN - rem };
    let mut out = Vec::with_capacity(pre_pad + pad_len + payload.len());
    out.extend_from_slice(&TENSOR_BLOB_V1_HEADER);
    out.push(dtype.code());
    out.push(flags);
    out.push(2u8); // rank = 2
    out.extend_from_slice(&(rows as u64).to_le_bytes());
    out.extend_from_slice(&(cols as u64).to_le_bytes());
    out.extend_from_slice(&max_abs_bits.to_le_bytes());
    out.extend_from_slice(&(payload.len() as u64).to_le_bytes());
    out.resize(pre_pad + pad_len, 0u8);
    out.extend_from_slice(payload);
    Ok(out)
}

/// Decodes and validates a canonical rank-2 `TensorBlobV1` (`[0xE9, 0x14, 0x00, 0x06]`)
/// byte buffer fail-closed.
pub fn decode_tensor_blob_v1_2d(bytes: &[u8]) -> Result<DecodedTensorBlob2D, TensorBlobError> {
    if bytes.len() < 39 {
        return Err(TensorBlobError::Truncated);
    }
    let header: [u8; 4] = bytes[0..4].try_into().unwrap();
    if header != TENSOR_BLOB_V1_HEADER {
        return Err(TensorBlobError::InvalidHeader(header));
    }
    let dtype = WeightDType::from_code(bytes[4]).ok_or(TensorBlobError::UnsupportedDType(bytes[4]))?;
    let flags = bytes[5];
    if (flags & TENSOR_FLAG_CANONICAL_QNAN_ONLY) == 0
        || (flags & TENSOR_FLAG_RESERVED_MASK) != 0
        || (flags & TENSOR_FLAG_HAS_BLOCK_SCALE_REF) != 0
    {
        return Err(TensorBlobError::InvalidFlags(flags));
    }
    let rank = bytes[6];
    if rank != 2 {
        return Err(TensorBlobError::InvalidRank(rank));
    }
    let rows = u64::from_le_bytes(bytes[7..15].try_into().unwrap()) as usize;
    let cols = u64::from_le_bytes(bytes[15..23].try_into().unwrap()) as usize;
    let max_abs_bits = u64::from_le_bytes(bytes[23..31].try_into().unwrap());
    let payload_len = u64::from_le_bytes(bytes[31..39].try_into().unwrap()) as usize;
    let expected_elems = rows.checked_mul(cols).ok_or(TensorBlobError::DimOverflow)?;
    if payload_len != expected_elems {
        return Err(TensorBlobError::PayloadLenMismatch {
            expected: expected_elems,
            actual: payload_len,
        });
    }
    let pre_pad = 39usize;
    let rem = pre_pad % TENSOR_BLOB_ALIGN;
    let pad_len = if rem == 0 { 0 } else { TENSOR_BLOB_ALIGN - rem };
    let payload_start = pre_pad + pad_len;
    let total_needed = payload_start
        .checked_add(payload_len)
        .ok_or(TensorBlobError::DimOverflow)?;
    if bytes.len() < total_needed {
        return Err(TensorBlobError::Truncated);
    }
    if bytes.len() > total_needed {
        return Err(TensorBlobError::TrailingBytes(bytes.len() - total_needed));
    }
    if bytes[pre_pad..payload_start].iter().any(|&b| b != 0) {
        return Err(TensorBlobError::NonZeroAlignmentPad);
    }
    let payload = bytes[payload_start..total_needed].to_vec();
    // Validate finite elements when `finiteOnly` is set (always reject FP8 NaN!).
    if dtype == WeightDType::Fp8E4m3fn {
        for (idx, &b) in payload.iter().enumerate() {
            if b == 0x7F || b == 0xFF {
                return Err(TensorBlobError::NonFiniteFp8NaN { index: idx, byte: b });
            }
        }
    }
    Ok(DecodedTensorBlob2D {
        dtype,
        flags,
        rows,
        cols,
        max_abs_bits,
        payload,
    })
}

/// Pads a `rows × cols` row-major matrix of `Val` into a power-of-2 hypercube
/// `(2^log_rows) × (2^log_cols)` stored row-major: `out[r * 2^log_cols + c] = M[r, c]`.
pub fn pad_matrix_row_major(
    vals: &[Val],
    rows: usize,
    cols: usize,
) -> (Vec<Val>, usize, usize) {
    assert_eq!(vals.len(), rows * cols);
    let log_rows = rows.max(1).next_power_of_two().trailing_zeros() as usize;
    let log_cols = cols.max(1).next_power_of_two().trailing_zeros() as usize;
    let pr = 1usize << log_rows;
    let pc = 1usize << log_cols;
    let mut out = vec![Val::ZERO; pr * pc];
    for r in 0..rows {
        let src_off = r * cols;
        let dst_off = r * pc;
        out[dst_off..dst_off + cols].copy_from_slice(&vals[src_off..src_off + cols]);
    }
    (out, log_rows, log_cols)
}
