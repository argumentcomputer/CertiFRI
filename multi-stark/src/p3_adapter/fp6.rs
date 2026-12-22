//! Sextic binomial extension of Goldilocks: `Fp^6 = Fp[X] / (X^6 - 7)` (~384 bits).
//!
//! `7` is a primitive root of `GF(p)^*` (`p = 2^64 - 2^32 + 1`), so `X^6 - 7` is
//! strictly irreducible over `GF(p)` and `|Fp^6| = p^6 ≈ 2^384` with two-adicity
//! `33` (`v_2(p^6 - 1) = v_2(p^3 - 1) + v_2(p^3 + 1) = 32 + 1`).

use core::fmt::{self, Debug, Display, Formatter};
use core::iter::{Product, Sum};
use core::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use p3_field::{
    Algebra as P3Algebra, BasedVectorSpace, ExtensionField as P3ExtensionField,
    Field as P3Field, Packable, PackedFieldExtension, PackedValue, PrimeCharacteristicRing,
    RawDataSerializable, TwoAdicField as P3TwoAdicField,
};
use serde::{Deserialize, Serialize};

use crate::p3_adapter::field::P3Packing;
use crate::traits::{Algebra, ExtensionModulus, ExtensionOf, Packed, PackedExtension};
use crate::types::Val;
#[cfg(all(target_arch = "x86_64", target_feature = "avx2", not(target_feature = "avx512f")))]
type PackedVal = p3_goldilocks::PackedGoldilocksAVX2;
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
type PackedVal = p3_goldilocks::PackedGoldilocksAVX512;
#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
type PackedVal = p3_goldilocks::PackedGoldilocksNeon;
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
type PackedVal = p3_goldilocks::PackedGoldilocksWasmSimd128;
#[cfg(not(any(
    all(target_arch = "x86_64", target_feature = "avx2"),
    all(target_arch = "x86_64", target_feature = "avx512f"),
    all(target_arch = "aarch64", target_feature = "neon"),
    all(target_arch = "wasm32", target_feature = "simd128"),
)))]
type PackedVal = Val;

/// Non-residue `w = 7` defining `Fp^6 = Fp[X] / (X^6 - 7)`.
pub const FP6_BINOMIAL_W: u64 = 7;

/// Primitive 6th root of unity in `GF(p)`: `7^((p - 1) / 6) mod p`.
const ZETA6: u64 = 0xffff_fffe_0000_0002;

/// Coefficient of `X^3` in the primitive `2^33`-th root of unity `g_33 = c * X^3`.
const TWO_ADIC_GEN_33_C3: u64 = 0x006e_4ec9_6492_71fd;

/// Element `c0 + c1*X + c2*X^2 + c3*X^3 + c4*X^4 + c5*X^5` of `Fp[X] / (X^6 - 7)`.
#[derive(Copy, Clone, Default, Eq, PartialEq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[repr(transparent)]
pub struct ExtVal6(pub [Val; 6]);

/// SIMD-packed element of `ExtVal6` storing 6 base `PackedVal` lanes.
#[derive(Copy, Clone, Default, Debug, PartialEq, Eq)]
#[repr(transparent)]
pub struct PackedExtVal6(pub [PackedVal; 6]);

impl Packable for ExtVal6 {}

impl Debug for ExtVal6 {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_tuple("ExtVal6").field(&self.0).finish()
    }
}

impl Display for ExtVal6 {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "({} + {}*X + {}*X^2 + {}*X^3 + {}*X^4 + {}*X^5)",
            self.0[0], self.0[1], self.0[2], self.0[3], self.0[4], self.0[5]
        )
    }
}

impl ExtVal6 {
    pub const ZERO: Self = Self([<Val as PrimeCharacteristicRing>::ZERO; 6]);
    pub const ONE: Self = Self([
        <Val as PrimeCharacteristicRing>::ONE,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
    ]);
    pub const TWO: Self = Self([
        <Val as PrimeCharacteristicRing>::TWO,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
    ]);
    pub const NEG_ONE: Self = Self([
        <Val as PrimeCharacteristicRing>::NEG_ONE,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
    ]);

    #[inline]
    pub const fn new(coeffs: [Val; 6]) -> Self {
        Self(coeffs)
    }

    #[inline]
    fn mul_raw(a: [Val; 6], b: [Val; 6]) -> [Val; 6] {
        let w = Val::new(FP6_BINOMIAL_W);
        let mut out = [<Val as PrimeCharacteristicRing>::ZERO; 6];
        for i in 0..6 {
            for j in 0..6 {
                let prod = a[i] * b[j];
                if i + j < 6 {
                    out[i + j] += prod;
                } else {
                    out[i + j - 6] += prod * w;
                }
            }
        }
        out
    }

    #[inline]
    fn frob_pow(self, k: usize) -> Self {
        let z = <Val as PrimeCharacteristicRing>::exp_u64(&Val::new(ZETA6), k as u64);
        let mut p = <Val as PrimeCharacteristicRing>::ONE;
        let mut out = [<Val as PrimeCharacteristicRing>::ZERO; 6];
        for i in 0..6 {
            out[i] = self.0[i] * p;
            p *= z;
        }
        Self(out)
    }

    #[inline]
    pub fn try_inv(self) -> Option<Self> {
        let s1 = self.frob_pow(1);
        let s2 = self.frob_pow(2);
        let s3 = self.frob_pow(3);
        let s4 = self.frob_pow(4);
        let s5 = self.frob_pow(5);
        let adj = (s1 * s2) * (s3 * s4) * s5;
        let norm = (self * adj).0[0];
        let inv_norm = <Val as P3Field>::try_inverse(&norm)?;
        Some(adj * inv_norm)
    }
}

impl From<Val> for ExtVal6 {
    #[inline]
    fn from(v: Val) -> Self {
        let z = <Val as PrimeCharacteristicRing>::ZERO;
        Self([v, z, z, z, z, z])
    }
}
impl Add for ExtVal6 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self { Self(core::array::from_fn(|i| self.0[i] + rhs.0[i])) }
}
impl Add<Val> for ExtVal6 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Val) -> Self { let mut out = self.0; out[0] += rhs; Self(out) }
}
impl Sub for ExtVal6 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self { Self(core::array::from_fn(|i| self.0[i] - rhs.0[i])) }
}
impl Sub<Val> for ExtVal6 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Val) -> Self { let mut out = self.0; out[0] -= rhs; Self(out) }
}
impl Mul for ExtVal6 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self { Self(Self::mul_raw(self.0, rhs.0)) }
}
impl Mul<Val> for ExtVal6 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Val) -> Self { Self(core::array::from_fn(|i| self.0[i] * rhs)) }
}
impl Div for ExtVal6 {
    type Output = Self;
    #[inline]
    fn div(self, rhs: Self) -> Self { self * <Self as P3Field>::inverse(&rhs) }
}
impl Neg for ExtVal6 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self { Self(core::array::from_fn(|i| -self.0[i])) }
}
impl AddAssign for ExtVal6 {
    #[inline]
    fn add_assign(&mut self, rhs: Self) { *self = *self + rhs; }
}
impl AddAssign<Val> for ExtVal6 {
    #[inline]
    fn add_assign(&mut self, rhs: Val) { *self = *self + rhs; }
}
impl SubAssign for ExtVal6 {
    #[inline]
    fn sub_assign(&mut self, rhs: Self) { *self = *self - rhs; }
}
impl SubAssign<Val> for ExtVal6 {
    #[inline]
    fn sub_assign(&mut self, rhs: Val) { *self = *self - rhs; }
}
impl MulAssign for ExtVal6 {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) { *self = *self * rhs; }
}
impl MulAssign<Val> for ExtVal6 {
    #[inline]
    fn mul_assign(&mut self, rhs: Val) { *self = *self * rhs; }
}
impl DivAssign for ExtVal6 {
    #[inline]
    fn div_assign(&mut self, rhs: Self) { *self = *self / rhs; }
}
impl Sum for ExtVal6 {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self { iter.fold(Self::ZERO, |a, b| a + b) }
}
impl Product for ExtVal6 {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self { iter.fold(Self::ONE, |a, b| a * b) }
}
impl RawDataSerializable for ExtVal6 {
    const NUM_BYTES: usize = 6 * Val::NUM_BYTES;
    fn into_bytes(self) -> impl IntoIterator<Item = u8> {
        self.0.into_iter().flat_map(RawDataSerializable::into_bytes)
    }
}
impl PrimeCharacteristicRing for ExtVal6 {
    type PrimeSubfield = Val;
    const ZERO: Self = Self::ZERO;
    const ONE: Self = Self::ONE;
    const TWO: Self = Self::TWO;
    const NEG_ONE: Self = Self::NEG_ONE;
    #[inline]
    fn from_prime_subfield(f: Val) -> Self { Self::from(f) }
    #[inline]
    fn from_bool(b: bool) -> Self { Self::from(<Val as PrimeCharacteristicRing>::from_bool(b)) }
    #[inline]
    fn from_u8(x: u8) -> Self { Self::from(<Val as PrimeCharacteristicRing>::from_u8(x)) }
    #[inline]
    fn from_u16(x: u16) -> Self { Self::from(<Val as PrimeCharacteristicRing>::from_u16(x)) }
    #[inline]
    fn from_u32(x: u32) -> Self { Self::from(<Val as PrimeCharacteristicRing>::from_u32(x)) }
    #[inline]
    fn from_u64(x: u64) -> Self { Self::from(<Val as PrimeCharacteristicRing>::from_u64(x)) }
    #[inline]
    fn from_usize(x: usize) -> Self { Self::from(<Val as PrimeCharacteristicRing>::from_usize(x)) }
}
impl P3Algebra<Val> for ExtVal6 {}
impl BasedVectorSpace<Val> for ExtVal6 {
    const DIMENSION: usize = 6;
    #[inline]
    fn as_basis_coefficients_slice(&self) -> &[Val] { &self.0 }
    #[inline]
    fn from_basis_coefficients_fn<Fn: FnMut(usize) -> Val>(mut f: Fn) -> Self {
        Self(core::array::from_fn(|i| f(i)))
    }
    #[inline]
    fn from_basis_coefficients_iter<I: ExactSizeIterator<Item = Val>>(mut iter: I) -> Option<Self> {
        if iter.len() != 6 { return None; }
        Some(Self([iter.next()?, iter.next()?, iter.next()?, iter.next()?, iter.next()?, iter.next()?]))
    }
}
impl P3Field for ExtVal6 {
    type Packing = Self;
    const GENERATOR: Self = Self([
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ONE,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
        <Val as PrimeCharacteristicRing>::ZERO,
    ]);
    #[inline]
    fn is_zero(&self) -> bool { self.0.iter().all(P3Field::is_zero) }
    #[inline]
    fn try_inverse(&self) -> Option<Self> { self.try_inv() }
    #[inline]
    fn order() -> num_bigint::BigUint { <Val as P3Field>::order().pow(6) }
}
impl P3TwoAdicField for ExtVal6 {
    const TWO_ADICITY: usize = 33;
    fn two_adic_generator(bits: usize) -> Self {
        assert!(bits <= <Self as P3TwoAdicField>::TWO_ADICITY);
        let z = <Val as PrimeCharacteristicRing>::ZERO;
        let g = Self([z, z, z, Val::new(TWO_ADIC_GEN_33_C3), z, z]);
        <Self as PrimeCharacteristicRing>::exp_power_of_2(&g, <Self as P3TwoAdicField>::TWO_ADICITY - bits)
    }
}

// --- PackedExtVal6 (pure SIMD over [PackedVal; 6], distinct from scalar ExtVal6) ---
impl Add for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self { Self(core::array::from_fn(|i| self.0[i] + rhs.0[i])) }
}
impl Add<Val> for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Val) -> Self { let mut out = self.0; out[0] += rhs; Self(out) }
}
impl Add<ExtVal6> for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: ExtVal6) -> Self { self + Self::from(rhs) }
}
impl Sub for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self { Self(core::array::from_fn(|i| self.0[i] - rhs.0[i])) }
}
impl Sub<Val> for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Val) -> Self { let mut out = self.0; out[0] -= rhs; Self(out) }
}
impl Sub<ExtVal6> for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: ExtVal6) -> Self { self - Self::from(rhs) }
}
impl Mul for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let w = Val::new(FP6_BINOMIAL_W);
        let mut out = [<PackedVal as PrimeCharacteristicRing>::ZERO; 6];
        for i in 0..6 {
            for j in 0..6 {
                let prod = self.0[i] * rhs.0[j];
                if i + j < 6 { out[i + j] += prod; } else { out[i + j - 6] += prod * w; }
            }
        }
        Self(out)
    }
}
#[cfg(any(all(target_arch = "x86_64", any(target_feature = "avx2", target_feature = "avx512f")), all(target_arch = "aarch64", target_feature = "neon"), all(target_arch = "wasm32", target_feature = "simd128")))]
impl Mul<PackedVal> for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: PackedVal) -> Self { Self(core::array::from_fn(|i| self.0[i] * rhs)) }
}
#[cfg(any(all(target_arch = "x86_64", any(target_feature = "avx2", target_feature = "avx512f")), all(target_arch = "aarch64", target_feature = "neon"), all(target_arch = "wasm32", target_feature = "simd128")))]
impl Add<PackedVal> for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn add(self, rhs: PackedVal) -> Self { let mut out = self.0; out[0] += rhs; Self(out) }
}
#[cfg(any(all(target_arch = "x86_64", any(target_feature = "avx2", target_feature = "avx512f")), all(target_arch = "aarch64", target_feature = "neon"), all(target_arch = "wasm32", target_feature = "simd128")))]
impl Sub<PackedVal> for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: PackedVal) -> Self { let mut out = self.0; out[0] -= rhs; Self(out) }
}
impl Mul<P3Packing<Val>> for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: P3Packing<Val>) -> Self { self * rhs.0 }
}
impl Mul<Val> for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Val) -> Self { Self(core::array::from_fn(|i| self.0[i] * rhs)) }
}
impl Mul<ExtVal6> for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: ExtVal6) -> Self { self * Self::from(rhs) }
}
impl Neg for PackedExtVal6 {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self { Self(core::array::from_fn(|i| -self.0[i])) }
}
impl AddAssign for PackedExtVal6 {
    #[inline]
    fn add_assign(&mut self, rhs: Self) { *self = *self + rhs; }
}
impl AddAssign<ExtVal6> for PackedExtVal6 {
    #[inline]
    fn add_assign(&mut self, rhs: ExtVal6) { *self = *self + rhs; }
}
#[cfg(any(all(target_arch = "x86_64", any(target_feature = "avx2", target_feature = "avx512f")), all(target_arch = "aarch64", target_feature = "neon"), all(target_arch = "wasm32", target_feature = "simd128")))]
impl AddAssign<PackedVal> for PackedExtVal6 {
    #[inline]
    fn add_assign(&mut self, rhs: PackedVal) { *self = *self + rhs; }
}
impl AddAssign<Val> for PackedExtVal6 {
    #[inline]
    fn add_assign(&mut self, rhs: Val) { *self = *self + rhs; }
}
impl SubAssign for PackedExtVal6 {
    #[inline]
    fn sub_assign(&mut self, rhs: Self) { *self = *self - rhs; }
}
impl SubAssign<ExtVal6> for PackedExtVal6 {
    #[inline]
    fn sub_assign(&mut self, rhs: ExtVal6) { *self = *self - rhs; }
}
#[cfg(any(all(target_arch = "x86_64", any(target_feature = "avx2", target_feature = "avx512f")), all(target_arch = "aarch64", target_feature = "neon"), all(target_arch = "wasm32", target_feature = "simd128")))]
impl SubAssign<PackedVal> for PackedExtVal6 {
    #[inline]
    fn sub_assign(&mut self, rhs: PackedVal) { *self = *self - rhs; }
}
impl SubAssign<Val> for PackedExtVal6 {
    #[inline]
    fn sub_assign(&mut self, rhs: Val) { *self = *self - rhs; }
}
impl MulAssign for PackedExtVal6 {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) { *self = *self * rhs; }
}
impl MulAssign<ExtVal6> for PackedExtVal6 {
    #[inline]
    fn mul_assign(&mut self, rhs: ExtVal6) { *self = *self * rhs; }
}
#[cfg(any(all(target_arch = "x86_64", any(target_feature = "avx2", target_feature = "avx512f")), all(target_arch = "aarch64", target_feature = "neon"), all(target_arch = "wasm32", target_feature = "simd128")))]
impl MulAssign<PackedVal> for PackedExtVal6 {
    #[inline]
    fn mul_assign(&mut self, rhs: PackedVal) { *self = *self * rhs; }
}
impl MulAssign<Val> for PackedExtVal6 {
    #[inline]
    fn mul_assign(&mut self, rhs: Val) { *self = *self * rhs; }
}
impl Sum for PackedExtVal6 {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(<Self as PrimeCharacteristicRing>::ZERO, |a, b| a + b)
    }
}
impl Product for PackedExtVal6 {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(<Self as PrimeCharacteristicRing>::ONE, |a, b| a * b)
    }
}
impl From<ExtVal6> for PackedExtVal6 {
    #[inline]
    fn from(x: ExtVal6) -> Self { Self(core::array::from_fn(|i| PackedVal::from(x.0[i]))) }
}
impl From<Val> for PackedExtVal6 {
    #[inline]
    fn from(x: Val) -> Self { Self::from(ExtVal6::from(x)) }
}
#[cfg(any(all(target_arch = "x86_64", any(target_feature = "avx2", target_feature = "avx512f")), all(target_arch = "aarch64", target_feature = "neon"), all(target_arch = "wasm32", target_feature = "simd128")))]
impl From<PackedVal> for PackedExtVal6 {
    #[inline]
    fn from(x: PackedVal) -> Self {
        let z = <PackedVal as PrimeCharacteristicRing>::ZERO;
        Self([x, z, z, z, z, z])
    }
}
impl PrimeCharacteristicRing for PackedExtVal6 {
    type PrimeSubfield = Val;
    const ZERO: Self = Self([<PackedVal as PrimeCharacteristicRing>::ZERO; 6]);
    const ONE: Self = Self([
        <PackedVal as PrimeCharacteristicRing>::ONE,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
    ]);
    const TWO: Self = Self([
        <PackedVal as PrimeCharacteristicRing>::TWO,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
    ]);
    const NEG_ONE: Self = Self([
        <PackedVal as PrimeCharacteristicRing>::NEG_ONE,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
        <PackedVal as PrimeCharacteristicRing>::ZERO,
    ]);
    #[inline]
    fn from_prime_subfield(f: Val) -> Self { Self::from(f) }
    #[inline]
    fn from_bool(b: bool) -> Self { Self::from(<Val as PrimeCharacteristicRing>::from_bool(b)) }
    #[inline]
    fn from_u8(x: u8) -> Self { Self::from(<Val as PrimeCharacteristicRing>::from_u8(x)) }
    #[inline]
    fn from_u16(x: u16) -> Self { Self::from(<Val as PrimeCharacteristicRing>::from_u16(x)) }
    #[inline]
    fn from_u32(x: u32) -> Self { Self::from(<Val as PrimeCharacteristicRing>::from_u32(x)) }
    #[inline]
    fn from_u64(x: u64) -> Self { Self::from(<Val as PrimeCharacteristicRing>::from_u64(x)) }
    #[inline]
    fn from_usize(x: usize) -> Self { Self::from(<Val as PrimeCharacteristicRing>::from_usize(x)) }
}
impl P3Algebra<ExtVal6> for PackedExtVal6 {}
#[cfg(any(all(target_arch = "x86_64", any(target_feature = "avx2", target_feature = "avx512f")), all(target_arch = "aarch64", target_feature = "neon"), all(target_arch = "wasm32", target_feature = "simd128")))]
impl P3Algebra<PackedVal> for PackedExtVal6 {}
impl P3Algebra<Val> for PackedExtVal6 {}

#[cfg(any(all(target_arch = "x86_64", any(target_feature = "avx2", target_feature = "avx512f")), all(target_arch = "aarch64", target_feature = "neon"), all(target_arch = "wasm32", target_feature = "simd128")))]
impl BasedVectorSpace<PackedVal> for PackedExtVal6 {
    const DIMENSION: usize = 6;
    #[inline]
    fn as_basis_coefficients_slice(&self) -> &[PackedVal] { &self.0 }
    #[inline]
    fn from_basis_coefficients_fn<Fn: FnMut(usize) -> PackedVal>(mut f: Fn) -> Self {
        Self(core::array::from_fn(|i| f(i)))
    }
    #[inline]
    fn from_basis_coefficients_iter<I: ExactSizeIterator<Item = PackedVal>>(mut iter: I) -> Option<Self> {
        if iter.len() != 6 { return None; }
        Some(Self([iter.next()?, iter.next()?, iter.next()?, iter.next()?, iter.next()?, iter.next()?]))
    }
}
impl PackedFieldExtension<Val, ExtVal6> for PackedExtVal6 {
    #[inline]
    fn from_ext_slice(ext_slice: &[ExtVal6]) -> Self {
        assert_eq!(ext_slice.len(), PackedVal::WIDTH);
        Self(core::array::from_fn(|c| PackedVal::from_fn(|lane| ext_slice[lane].0[c])))
    }
    #[inline]
    fn packed_ext_powers(base: ExtVal6) -> p3_field::Powers<Self> {
        let step = <ExtVal6 as PrimeCharacteristicRing>::exp_u64(&base, PackedVal::WIDTH as u64);
        let mut cur = ExtVal6::ONE;
        let first: Vec<ExtVal6> = (0..PackedVal::WIDTH).map(|_| { let v = cur; cur *= base; v }).collect();
        p3_field::Powers { base: Self::from(step), current: Self::from_ext_slice(&first) }
    }
}
impl P3ExtensionField<Val> for ExtVal6 {
    type ExtensionPacking = PackedExtVal6;
    #[inline]
    fn is_in_basefield(&self) -> bool { self.0[1..].iter().all(P3Field::is_zero) }
    #[inline]
    fn as_base(&self) -> Option<Val> { <Self as P3ExtensionField<Val>>::is_in_basefield(self).then_some(self.0[0]) }
}

// --- crate::traits impls ---
impl Algebra<ExtVal6> for ExtVal6 {
    const ZERO: Self = Self::ZERO;
    const ONE: Self = Self::ONE;
}
impl Algebra<Val> for ExtVal6 {
    const ZERO: Self = Self::ZERO;
    const ONE: Self = Self::ONE;
}
impl Packed<ExtVal6> for ExtVal6 {
    const WIDTH: usize = 1;
    #[inline]
    fn from_slice(slice: &[ExtVal6]) -> &Self { &slice[0] }
    #[inline]
    fn as_slice(&self) -> &[ExtVal6] { core::slice::from_ref(self) }
    #[inline]
    fn packed_row_pair<M: p3_matrix::Matrix<ExtVal6>>(matrix: &M, i: usize, step: usize) -> Vec<Self> {
        let mut out = matrix.row_slice(i % matrix.height()).expect("row").to_vec();
        out.extend_from_slice(&matrix.row_slice((i + step) % matrix.height()).expect("row"));
        out
    }
}
impl crate::traits::Field for ExtVal6 {
    type Packing = Self;
    const TWO: Self = Self::TWO;
    const NEG_ONE: Self = Self::NEG_ONE;
    fn prime_order_exceeds(bound: usize) -> bool { <Val as P3Field>::order() > bound.into() }
    #[inline]
    fn inverse(&self) -> Self { <Self as P3Field>::inverse(self) }
    #[inline]
    fn exp_u64(&self, exp: u64) -> Self { <Self as PrimeCharacteristicRing>::exp_u64(self, exp) }
    #[inline]
    fn from_bool(b: bool) -> Self { <Self as PrimeCharacteristicRing>::from_bool(b) }
    #[inline]
    fn from_u8(x: u8) -> Self { <Self as PrimeCharacteristicRing>::from_u8(x) }
    #[inline]
    fn from_u32(x: u32) -> Self { <Self as PrimeCharacteristicRing>::from_u32(x) }
    #[inline]
    fn from_u64(x: u64) -> Self { <Self as PrimeCharacteristicRing>::from_u64(x) }
    #[inline]
    fn from_usize(x: usize) -> Self { <Self as PrimeCharacteristicRing>::from_usize(x) }
}
impl crate::traits::TwoAdicField for ExtVal6 {
    const TWO_ADICITY: usize = 33;
    #[inline]
    fn two_adic_generator(bits: usize) -> Self { <Self as P3TwoAdicField>::two_adic_generator(bits) }
}
impl PackedExtension<Val, ExtVal6> for PackedExtVal6 {
    #[inline]
    fn from_basis_coefficients_fn(mut f: impl FnMut(usize) -> P3Packing<Val>) -> Self {
        Self(core::array::from_fn(|i| f(i).0))
    }
    #[inline]
    fn as_basis_coefficients_slice(&self) -> &[P3Packing<Val>] {
        // SAFETY: P3Packing<Val> is repr(transparent) over PackedVal.
        unsafe { core::slice::from_raw_parts(self.0.as_ptr().cast::<P3Packing<Val>>(), 6) }
    }
}
impl ExtensionOf<Val> for ExtVal6 {
    const D: usize = 6;
    const MODULUS: ExtensionModulus<Val> = ExtensionModulus::Binomial { w: Val::new(FP6_BINOMIAL_W) };
    type ExtPacking = PackedExtVal6;
    #[inline]
    fn as_basis_coefficients_slice(&self) -> &[Val] { &self.0 }
    #[inline]
    fn from_basis_coefficients_fn(mut f: impl FnMut(usize) -> Val) -> Self {
        Self(core::array::from_fn(|i| f(i)))
    }
    #[inline]
    fn flatten_vec_to_base(values: Vec<Self>) -> Vec<Val> {
        values.into_iter().flat_map(|e| e.0).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fp6_field_axioms_and_two_adicity() {
        let z = Val::new(ZETA6);
        assert_eq!(<Val as PrimeCharacteristicRing>::exp_u64(&z, 6), <Val as PrimeCharacteristicRing>::ONE);
        assert_eq!(<Val as PrimeCharacteristicRing>::exp_u64(&z, 3), <Val as PrimeCharacteristicRing>::NEG_ONE);
        let g33 = <ExtVal6 as P3TwoAdicField>::two_adic_generator(33);
        assert_eq!(<ExtVal6 as PrimeCharacteristicRing>::exp_power_of_2(&g33, 32), ExtVal6::NEG_ONE);
        assert_eq!(<ExtVal6 as PrimeCharacteristicRing>::exp_power_of_2(&g33, 33), ExtVal6::ONE);
        let a = ExtVal6::new([3, 7, 11, 13, 17, 19].map(Val::new));
        let b = ExtVal6::new([23, 29, 31, 37, 41, 43].map(Val::new));
        let inv = a.try_inv().expect("nonzero inverse");
        assert_eq!(a * inv, ExtVal6::ONE);
        assert_eq!((a * b) * inv, b);
        assert!(ExtVal6::ZERO.try_inv().is_none());
    }
}
