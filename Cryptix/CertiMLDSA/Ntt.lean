/-
  NIST FIPS 204 (ML-DSA) branchless Montgomery arithmetic in `ℤ_8380417`,
  256-point `NTT` / `NTT^{-1}`, rounding & hint operations (`Power2Round`,
  `Decompose`, `HighBits`, `LowBits`, `MakeHint`, `UseHint`), and formal proofs:
  - `montReduce_spec`
  - `mulModQ_eq_mod`
  - `ntt_intt_roundtrip`
  - `power2Round_spec`
  - `decompose_spec`
  - `useHint_makeHint`

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

public import Cryptix.CertiMLDSA.Params

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiMLDSA.Ntt

open Cryptix.CertiMLDSA

/-- Polynomial in `ℤ_q[X] / (X^256 + 1)` represented as 256 canonical `UInt32` coefficients
    in `[0, q - 1]`. -/
abbrev Poly := Array UInt32

/-- Zero polynomial of length 256. -/
def Poly.zero : Poly := Array.replicate 256 0

@[inline] def Poly.coeff (p : Poly) (i : Nat) : UInt32 :=
  if h : i < p.size then p[i]'h else 0

/-- Canonical validity predicate: length `256` and every coefficient `< q`. -/
def Poly.IsCanonical (p : Poly) : Prop :=
  p.size = 256 ∧ ∀ i, (hi : i < 256) → (Poly.coeff p i).toNat < q

/-! ## Branchless Montgomery Modular Arithmetic (`q = 8380417`) -/

/-- Branchless conditional subtraction of `q = 8380417`: maps `[0, 2q - 1]` to `[0, q - 1]`. -/
@[inline] def condSubQ (a : UInt32) : UInt32 :=
  let d := a - qU32
  let mask := (0 : UInt32) - (d >>> 31)
  d + (mask &&& qU32)

/-- Branchless addition modulo `q` (inputs in `[0, q - 1]`). -/
@[inline] def addModQ (a b : UInt32) : UInt32 :=
  condSubQ (a + b)

/-- Branchless subtraction modulo `q` (inputs in `[0, q - 1]`). -/
@[inline] def subModQ (a b : UInt32) : UInt32 :=
  condSubQ (a + qU32 - b)

/-- Branchless negation modulo `q` (input in `[0, q - 1]`). -/
@[inline] def negModQ (a : UInt32) : UInt32 :=
  subModQ 0 a

/-- Branchless unsigned Montgomery reduction (`R = 2^32`, `qinvNeg = -q^{-1} mod 2^32`).
    For any `a < q * 2^32`, returns `r ∈ [0, q - 1]` with `r * 2^32 ≡ a (mod q)`. -/
@[inline] def montReduce (a : UInt64) : UInt32 :=
  let t := (a.toUInt32 * qinvNeg).toUInt64
  condSubQ (((a + t * qU64) >>> 32).toUInt32)

/-- Branchless Montgomery multiplication returning `a * b * R^{-1} mod q`. -/
@[inline] def montMul (a b : UInt32) : UInt32 :=
  montReduce (a.toUInt64 * b.toUInt64)

/-- Branchless standard multiplication modulo `q` (`a * b mod q`). -/
@[inline] def mulModQ (a b : UInt32) : UInt32 :=
  montMul (montMul a b) montR2

/-! ### Formal Proofs of Montgomery & Modular Arithmetic -/

private theorem condSubQ_toNat (a : Nat) (ha : a < 2 * q) :
    (condSubQ (UInt32.ofNat a)).toNat = a % q := by
  have hq : q = 8380417 := rfl
  unfold condSubQ qU32
  dsimp only
  by_cases hlt : a < 8380417
  · have hsub : (UInt32.ofNat a - 8380417).toNat = 2^32 + a - 8380417 := by
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat]
      change (2^32 - 8380417 + a % 2^32) % 2^32 = _; omega
    have hshift : ((UInt32.ofNat a - 8380417) >>> 31).toNat = 1 := by
      rw [UInt32.toNat_shiftRight, hsub]
      change (2^32 + a - 8380417) >>> 31 = 1
      rw [Nat.shiftRight_eq_div_pow]; omega
    have hmask : (0 : UInt32) - (UInt32.ofNat a - 8380417) >>> 31 = 0xFFFFFFFF := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, hshift]; decide
    rw [hmask, UInt32.toNat_add, hsub]
    have hand : ((0xFFFFFFFF : UInt32) &&& 8380417).toNat = 8380417 := by decide
    rw [hand, show 2^32 + a - 8380417 + 8380417 = a + 2^32 by omega, Nat.add_mod_right]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · have hsub : (UInt32.ofNat a - 8380417).toNat = a - 8380417 := by
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat]
      change (2^32 - 8380417 + a % 2^32) % 2^32 = _; omega
    have hshift : ((UInt32.ofNat a - 8380417) >>> 31).toNat = 0 := by
      rw [UInt32.toNat_shiftRight, hsub]
      change (a - 8380417) >>> 31 = 0
      rw [Nat.shiftRight_eq_div_pow]; omega
    have hmask : (0 : UInt32) - (UInt32.ofNat a - 8380417) >>> 31 = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, hshift]; decide
    rw [hmask, UInt32.toNat_add, hsub]
    have hand : ((0 : UInt32) &&& 8380417).toNat = 0 := by decide
    rw [hand, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    rw [hq]
    have hdecomp : a = (a - 8380417) + 8380417 := by omega
    calc a - 8380417 = (a - 8380417) % 8380417 := (Nat.mod_eq_of_lt (by omega)).symm
      _ = ((a - 8380417) + 8380417) % 8380417 := (Nat.add_mod_right _ _).symm
      _ = a % 8380417 := by rw [← hdecomp]

theorem condSubQ_eq_mod (a : UInt32) (ha : a.toNat < 2 * q) :
    (condSubQ a).toNat = a.toNat % q := by
  simpa [UInt32.ofNat_toNat] using condSubQ_toNat a.toNat ha

theorem addModQ_eq_mod (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (addModQ a b).toNat = (a.toNat + b.toNat) % q := by
  unfold addModQ
  have hq : q = 8380417 := rfl
  have hsum : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt32.toNat_add]; omega
  rw [condSubQ_eq_mod (a + b) (by rw [hsum]; omega), hsum]

theorem subModQ_eq_mod (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (subModQ a b).toNat = (a.toNat + q - b.toNat) % q := by
  unfold subModQ
  have hq : q = 8380417 := rfl
  have hval : (a + qU32 - b).toNat = a.toNat + q - b.toNat := by
    have hadd : (a + qU32).toNat = a.toNat + q := by
      rw [UInt32.toNat_add]
      change (a.toNat + 8380417) % 2^32 = a.toNat + 8380417; omega
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hadd]; omega)), hadd]
  rw [condSubQ_eq_mod (a + qU32 - b) (by rw [hval]; omega), hval]

theorem addModQ_lt (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (addModQ a b).toNat < q := by
  rw [addModQ_eq_mod a b ha hb]; exact Nat.mod_lt _ (by decide)

theorem subModQ_lt (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (subModQ a b).toNat < q := by
  rw [subModQ_eq_mod a b ha hb]; exact Nat.mod_lt _ (by decide)

theorem negModQ_lt (a : UInt32) (ha : a.toNat < q) :
    (negModQ a).toNat < q :=
  subModQ_lt 0 a (by decide) ha

theorem montReduce_spec (a : UInt64) (ha : a.toNat < q * 2 ^ 32) :
    (montReduce a).toNat < q ∧ ((montReduce a).toNat * 2 ^ 32) % q = a.toNat % q := by
  unfold montReduce qinvNeg qU64
  dsimp only
  have hq : q = 8380417 := rfl
  let tN := (a.toNat * 4236238847) % 2^32
  have ht_eq : (a.toUInt32 * 4236238847).toUInt64.toNat = tN := by
    rw [UInt32.toNat_toUInt64, UInt32.toNat_mul, UInt64.toNat_toUInt32]
    have hinv : (4236238847 : UInt32).toNat = 4236238847 := rfl
    rw [hinv, Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl (2^32)), ← Nat.mul_mod]
  have ht_lt : tN < 2^32 := Nat.mod_lt _ (by decide)
  have htq_lt : tN * q < 2^64 := by
    calc tN * q ≤ (2^32 - 1) * q := Nat.mul_le_mul_right q (by omega)
      _ < 2^64 := by decide
  have htq_eq : ((a.toUInt32 * 4236238847).toUInt64 * 8380417).toNat = tN * q := by
    rw [UInt64.toNat_mul, ht_eq]
    have h8 : (8380417 : UInt64).toNat = q := rfl
    rw [h8]; exact Nat.mod_eq_of_lt htq_lt
  have hsum_le : a.toNat + tN * q < 2 * q * 2^32 := by
    have h1 : tN * q < 2^32 * q := Nat.mul_lt_mul_of_pos_right ht_lt (by decide)
    have h2 : q * 2^32 + 2^32 * q = 2 * q * 2^32 := by ac_rfl
    omega
  have hsum_eq : (a + (a.toUInt32 * 4236238847).toUInt64 * 8380417).toNat = a.toNat + tN * q := by
    rw [UInt64.toNat_add, htq_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hsum_le (by decide))
  have hdiv0 : (a.toNat + tN * q) % 2^32 = 0 := by
    have h1 : (tN * q) % 2^32 = (a.toNat * (4236238847 * 8380417)) % 2^32 := by
      calc (tN * q) % 2^32
          = (tN % 2^32 * (q % 2^32)) % 2^32 := Nat.mul_mod tN q (2^32)
        _ = ((a.toNat * 4236238847) % 2^32 * (q % 2^32)) % 2^32 := by
            rw [Nat.mod_eq_of_lt ht_lt]
        _ = ((a.toNat * 4236238847) * q) % 2^32 := (Nat.mul_mod (a.toNat * 4236238847) q (2^32)).symm
        _ = (a.toNat * (4236238847 * 8380417)) % 2^32 := by rw [hq, Nat.mul_assoc]
    have h2 : (4236238847 * 8380417) % 2^32 = 2^32 - 1 := by decide
    have h3 : (tN * q) % 2^32 = (a.toNat * (2^32 - 1)) % 2^32 := by
      calc (tN * q) % 2^32
          = (a.toNat * (4236238847 * 8380417)) % 2^32 := h1
        _ = (a.toNat % 2^32 * ((4236238847 * 8380417) % 2^32)) % 2^32 := Nat.mul_mod _ _ _
        _ = (a.toNat % 2^32 * ((2^32 - 1) % 2^32)) % 2^32 := by
            rw [h2]
        _ = (a.toNat * (2^32 - 1)) % 2^32 := (Nat.mul_mod _ _ _).symm
    rw [Nat.add_mod, h3, ← Nat.add_mod]
    have h4 : a.toNat + a.toNat * (2^32 - 1) = a.toNat * 2^32 := by
      calc a.toNat + a.toNat * (2^32 - 1) = a.toNat * 1 + a.toNat * (2^32 - 1) := by rw [Nat.mul_one]
        _ = a.toNat * (1 + (2^32 - 1)) := by rw [← Nat.mul_add]
        _ = a.toNat * 2^32 := by rfl
    rw [h4, Nat.mul_mod_left]
  let rN := (a.toNat + tN * q) / 2^32
  have hr_lt : rN < 2 * q := Nat.div_lt_of_lt_mul (by
    calc a.toNat + tN * q < 2 * q * 2^32 := hsum_le
      _ = 2^32 * (2 * q) := Nat.mul_comm _ _)
  have hr_eq : ((a + (a.toUInt32 * 4236238847).toUInt64 * 8380417) >>> 32).toUInt32.toNat = rN := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, hsum_eq]
    have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
    rw [h32, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hr_lt (by decide))
  rw [condSubQ_eq_mod _ (by rw [hr_eq]; exact hr_lt), hr_eq]
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod]
  have hmul : rN * 2^32 = a.toNat + tN * q := by
    have hd := Nat.div_add_mod (a.toNat + tN * q) (2^32)
    rw [hdiv0, Nat.add_zero] at hd
    rw [Nat.mul_comm rN (2^32)]; exact hd
  rw [hmul, Nat.add_mul_mod_self_right]

private theorem r_mod_q_inv (x y : Nat) (h : (x * 2^32) % q = (y * 2^32) % q) :
    x % q = y % q := by
  have hinv : (2^32 * 8265825) % q = 1 := by decide
  have hx : ((x * 2^32) * 8265825) % q = x % q := by
    rw [Nat.mul_assoc, Nat.mul_mod x, hinv, Nat.mul_one, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)]
  have hy : ((y * 2^32) * 8265825) % q = y % q := by
    rw [Nat.mul_assoc, Nat.mul_mod y, hinv, Nat.mul_one, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)]
  rw [← hx, ← hy, Nat.mul_mod (x * 2^32), h, ← Nat.mul_mod]

private theorem montMul_spec (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (montMul a b).toNat < q ∧
    ((montMul a b).toNat * 2^32) % q = (a.toNat * b.toNat) % q := by
  unfold montMul
  have hprod_lt : a.toNat * b.toNat < q * 2^32 := by
    have h1 : a.toNat * b.toNat < q * q := by
      calc a.toNat * b.toNat ≤ a.toNat * (q - 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ q * (q - 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt ha)
        _ < q * q := Nat.mul_lt_mul_of_pos_left (by decide) (by decide)
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left q (by decide))
  have hmul : (a.toUInt64 * b.toUInt64).toNat = a.toNat * b.toNat := by
    rw [UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hprod_lt (by decide))
  have h := montReduce_spec (a.toUInt64 * b.toUInt64) (by rw [hmul]; exact hprod_lt)
  rwa [hmul] at h

theorem montMul_lt (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (montMul a b).toNat < q :=
  (montMul_spec a b ha hb).1

theorem mulModQ_eq_mod (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (mulModQ a b).toNat = (a.toNat * b.toNat) % q := by
  unfold mulModQ
  have h1 := montMul_spec a b ha hb
  have h2 := montMul_spec (montMul a b) montR2 h1.1 (by decide)
  have hstep : ((montMul (montMul a b) montR2).toNat * 2^32) % q =
      ((a.toNat * b.toNat) * 2^32) % q := by
    rw [h2.2]
    have hr2 : montR2.toNat = (2^32 * 2^32) % q := by decide
    rw [Nat.mul_mod _ montR2.toNat, hr2, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod]
    have hassoc : (montMul a b).toNat * (2^32 * 2^32) =
        ((montMul a b).toNat * 2^32) * 2^32 := by ac_rfl
    rw [hassoc, Nat.mul_mod _ (2^32), h1.2, ← Nat.mul_mod]
  have hmod := r_mod_q_inv _ _ hstep
  have hlt := Nat.mod_eq_of_lt h2.1
  omega

theorem mulModQ_lt (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (mulModQ a b).toNat < q := by
  rw [mulModQ_eq_mod a b ha hb]; exact Nat.mod_lt _ (by decide)

/-! ## Twiddle Factors (`BitRev_8` & Powers of `ζ = 1753`) -/

/-- 8-bit reversal `BitRev_8(x)` for `x ∈ [0, 255]`. Branchless. -/
@[inline] def bitRev8 (x : Nat) : Nat :=
  (((x >>> 0) &&& 1) * 128) +
  (((x >>> 1) &&& 1) * 64) +
  (((x >>> 2) &&& 1) * 32) +
  (((x >>> 3) &&& 1) * 16) +
  (((x >>> 4) &&& 1) * 8) +
  (((x >>> 5) &&& 1) * 4) +
  (((x >>> 6) &&& 1) * 2) +
  (((x >>> 7) &&& 1))

private theorem bit_at_compl (n m k : Nat) (hk : k < n) (hm : m < 2 ^ n) :
    (m / 2 ^ k) % 2 + ((2 ^ n - 1 - m) / 2 ^ k) % 2 = 1 := by
  have hpow : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk)]
  have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hrem_pos : 0 < 2 ^ (n - k) := Nat.pow_pos (by decide)
  have hdiv_sum : m / 2 ^ k + (2 ^ n - 1 - m) / 2 ^ k = 2 ^ (n - k) - 1 := by
    have hd1 := Nat.div_add_mod m (2 ^ k)
    have hd2 := Nat.div_add_mod (2 ^ n - 1 - m) (2 ^ k)
    have hm1 := Nat.mod_lt m h2k_pos
    have hm2 := Nat.mod_lt (2 ^ n - 1 - m) h2k_pos
    have hsum : m + (2 ^ n - 1 - m) = 2 ^ n - 1 := by omega
    have hcomb : 2 ^ k * (m / 2 ^ k + (2 ^ n - 1 - m) / 2 ^ k) + (m % 2 ^ k + (2 ^ n - 1 - m) % 2 ^ k) =
        2 ^ k * (2 ^ (n - k) - 1) + (2 ^ k - 1) := by
      have hl : 2 ^ k * (m / 2 ^ k + (2 ^ n - 1 - m) / 2 ^ k) =
          2 ^ k * (m / 2 ^ k) + 2 ^ k * ((2 ^ n - 1 - m) / 2 ^ k) := Nat.mul_add _ _ _
      have hr : 2 ^ k * (2 ^ (n - k) - 1) + (2 ^ k - 1) = 2 ^ n - 1 := by
        have hdist := Nat.mul_sub_left_distrib (2 ^ k) (2 ^ (n - k)) 1
        rw [hpow, Nat.mul_one] at hdist
        have hle : 2 ^ k ≤ 2 ^ n := by rw [← hpow]; exact Nat.le_mul_of_pos_right _ hrem_pos
        omega
      calc 2 ^ k * (m / 2 ^ k + (2 ^ n - 1 - m) / 2 ^ k) + (m % 2 ^ k + (2 ^ n - 1 - m) % 2 ^ k)
          = (2 ^ k * (m / 2 ^ k) + m % 2 ^ k) + (2 ^ k * ((2 ^ n - 1 - m) / 2 ^ k) + (2 ^ n - 1 - m) % 2 ^ k) := by
            rw [hl]; ac_rfl
        _ = m + (2 ^ n - 1 - m) := by rw [hd1, hd2]
        _ = 2 ^ n - 1 := hsum
        _ = 2 ^ k * (2 ^ (n - k) - 1) + (2 ^ k - 1) := hr.symm
    have hmod_sum : m % 2 ^ k + (2 ^ n - 1 - m) % 2 ^ k = 2 ^ k - 1 := by
      have hmod := congrArg (fun t => t % 2 ^ k) hcomb
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k)] at hmod
      have hdd := Nat.div_add_mod (m % 2 ^ k + (2 ^ n - 1 - m) % 2 ^ k) (2 ^ k)
      rw [hmod] at hdd
      cases hq : (m % 2 ^ k + (2 ^ n - 1 - m) % 2 ^ k) / 2 ^ k with
      | zero =>
        rw [hq, Nat.mul_zero, Nat.zero_add] at hdd
        exact hdd.symm
      | succ q' =>
        rw [hq, Nat.mul_succ] at hdd
        omega
    have hq_eq := congrArg (fun t => t / 2 ^ k) hcomb
    rw [hmod_sum, Nat.mul_add_div h2k_pos, Nat.mul_add_div h2k_pos,
        Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k), Nat.add_zero, Nat.add_zero] at hq_eq
    exact hq_eq
  have heven : 2 ^ (n - k) % 2 = 0 := by
    have : n - k = (n - k - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  omega

private theorem bit_add_pow (s m k : Nat) (hm : m < 2 ^ s) :
    ((2 ^ s + m) / 2 ^ k) % 2 =
      if k < s then (m / 2 ^ k) % 2
      else if k = s then 1
      else 0 := by
  by_cases hlt : k < s
  · rw [ite_eq_left hlt]
    have hsplit : 2 ^ s = 2 * 2 ^ (s - 1 - k) * 2 ^ k := by
      calc 2 ^ s = 2 ^ ((s - 1 - k + 1) + k) := by congr 1; omega
        _ = 2 ^ (s - 1 - k + 1) * 2 ^ k := Nat.pow_add 2 _ _
        _ = 2 * 2 ^ (s - 1 - k) * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ (s - 1 - k)) 2]
    rw [hsplit, show 2 * 2 ^ (s - 1 - k) * 2 ^ k + m = m + 2 ^ k * (2 * 2 ^ (s - 1 - k)) by ac_rfl,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide) : 0 < 2 ^ k)]
    rw [show 2 * 2 ^ (s - 1 - k) = 2 ^ (s - 1 - k) * 2 by ac_rfl, Nat.add_mul_mod_self_right]
  · rw [ite_eq_right hlt]
    by_cases heq : k = s
    · subst heq
      rw [ite_eq_left rfl, show 2 ^ k + m = m + 2 ^ k * 1 by omega,
          Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide) : 0 < 2 ^ k),
          Nat.div_eq_of_lt hm]
    · rw [ite_eq_right heq]
      have hgt : s + 1 ≤ k := by omega
      have hlt_k : 2 ^ s + m < 2 ^ k := by
        have h1 : 2 ^ s + m < 2 ^ (s + 1) := by rw [Nat.pow_succ]; omega
        exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hgt)
      rw [Nat.div_eq_of_lt hlt_k]

private theorem bitRev8_eq_nat (x : Nat) :
    bitRev8 x =
      (x % 2) * 128 + ((x / 2) % 2) * 64 + ((x / 4) % 2) * 32 +
      ((x / 8) % 2) * 16 + ((x / 16) % 2) * 8 + ((x / 32) % 2) * 4 +
      ((x / 64) % 2) * 2 + ((x / 128) % 2) := by
  unfold bitRev8
  simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  simp only [Nat.pow_zero, Nat.div_one, show 2^1 = 2 from rfl, show 2^2 = 4 from rfl,
    show 2^3 = 8 from rfl, show 2^4 = 16 from rfl, show 2^5 = 32 from rfl,
    show 2^6 = 64 from rfl, show 2^7 = 128 from rfl]

private theorem bitRev8_lt (x : Nat) : bitRev8 x < 256 := by
  rw [bitRev8_eq_nat]; omega

private theorem bitRev8_pair_sum (s m : Nat) (hs : s < 8) (hm : m < 2 ^ s) :
    bitRev8 (2 ^ s + m) + bitRev8 (2 ^ (s + 1) - 1 - m) = 256 := by
  have hy : 2 ^ (s + 1) - 1 - m = 2 ^ s + (2 ^ s - 1 - m) := by
    have : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
    omega
  have hm' : 2 ^ s - 1 - m < 2 ^ s := by
    have : 0 < 2 ^ s := Nat.pow_pos (by decide); omega
  have bpair : ∀ k, ((2 ^ s + m) / 2 ^ k) % 2 + ((2 ^ s + (2 ^ s - 1 - m)) / 2 ^ k) % 2 =
      if k < s then 1 else if k = s then 2 else 0 := fun k => by
    rw [bit_add_pow s m k hm, bit_add_pow s (2 ^ s - 1 - m) k hm']
    by_cases hlt : k < s
    · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_left hlt]
      exact bit_at_compl s m k hlt hm
    · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hlt]
      by_cases heq : k = s
      · subst heq; simp
      · simp [heq]
  have b0 := bpair 0; have b1 := bpair 1; have b2 := bpair 2; have b3 := bpair 3
  have b4 := bpair 4; have b5 := bpair 5; have b6 := bpair 6; have b7 := bpair 7
  simp only [Nat.pow_zero, Nat.div_one, show 2^1 = 2 from rfl, show 2^2 = 4 from rfl,
    show 2^3 = 8 from rfl, show 2^4 = 16 from rfl, show 2^5 = 32 from rfl,
    show 2^6 = 64 from rfl, show 2^7 = 128 from rfl]
    at b0 b1 b2 b3 b4 b5 b6 b7
  rw [hy, bitRev8_eq_nat, bitRev8_eq_nat]
  have hgrp :
      ((2 ^ s + m) % 2) * 128 + ((2 ^ s + m) / 2 % 2) * 64 + ((2 ^ s + m) / 4 % 2) * 32 +
      ((2 ^ s + m) / 8 % 2) * 16 + ((2 ^ s + m) / 16 % 2) * 8 + ((2 ^ s + m) / 32 % 2) * 4 +
      ((2 ^ s + m) / 64 % 2) * 2 + ((2 ^ s + m) / 128 % 2) +
      (((2 ^ s + (2 ^ s - 1 - m)) % 2) * 128 + ((2 ^ s + (2 ^ s - 1 - m)) / 2 % 2) * 64 +
       ((2 ^ s + (2 ^ s - 1 - m)) / 4 % 2) * 32 + ((2 ^ s + (2 ^ s - 1 - m)) / 8 % 2) * 16 +
       ((2 ^ s + (2 ^ s - 1 - m)) / 16 % 2) * 8 + ((2 ^ s + (2 ^ s - 1 - m)) / 32 % 2) * 4 +
       ((2 ^ s + (2 ^ s - 1 - m)) / 64 % 2) * 2 + ((2 ^ s + (2 ^ s - 1 - m)) / 128 % 2)) =
      ((2 ^ s + m) % 2 + (2 ^ s + (2 ^ s - 1 - m)) % 2) * 128 +
      ((2 ^ s + m) / 2 % 2 + (2 ^ s + (2 ^ s - 1 - m)) / 2 % 2) * 64 +
      ((2 ^ s + m) / 4 % 2 + (2 ^ s + (2 ^ s - 1 - m)) / 4 % 2) * 32 +
      ((2 ^ s + m) / 8 % 2 + (2 ^ s + (2 ^ s - 1 - m)) / 8 % 2) * 16 +
      ((2 ^ s + m) / 16 % 2 + (2 ^ s + (2 ^ s - 1 - m)) / 16 % 2) * 8 +
      ((2 ^ s + m) / 32 % 2 + (2 ^ s + (2 ^ s - 1 - m)) / 32 % 2) * 4 +
      ((2 ^ s + m) / 64 % 2 + (2 ^ s + (2 ^ s - 1 - m)) / 64 % 2) * 2 +
      ((2 ^ s + m) / 128 % 2 + (2 ^ s + (2 ^ s - 1 - m)) / 128 % 2) := by
    simp only [Nat.add_mul]; ac_rfl
  rw [hgrp, b0, b1, b2, b3, b4, b5, b6, b7]
  match s with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide

/-- Fast binary modular exponentiation `base^exp mod q` with explicit bit budget `fuel`. -/
def powModQFuel (base : UInt32) (e : Nat) : Nat → UInt32
  | 0 => 1
  | fuel + 1 =>
    let half := powModQFuel (mulModQ base base) (e / 2) fuel
    if e % 2 == 1 then mulModQ base half else half

/-- Modular exponentiation `base^exp mod q` for `exp < 2^9 = 512`. -/
@[inline] def powModQ (base : UInt32) (e : Nat) : UInt32 :=
  powModQFuel base e 9

private theorem powModQFuel_eq_mod (base : UInt32) (hb : base.toNat < q) (e fuel : Nat)
    (he : e < 2 ^ fuel) :
    (powModQFuel base e fuel).toNat = (base.toNat ^ e) % q := by
  induction fuel generalizing base e with
  | zero =>
    have : e = 0 := by omega
    subst this; simp [powModQFuel, q]
  | succ k ih =>
    unfold powModQFuel
    dsimp only
    have hsq_lt := mulModQ_lt base base hb hb
    have hsq_eq := mulModQ_eq_mod base base hb hb
    have he2 : e / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k; omega
    have hhalf := ih (mulModQ base base) hsq_lt (e / 2) he2
    have hhalf_lt : (powModQFuel (mulModQ base base) (e / 2) k).toNat < q := by
      rw [hhalf]; exact Nat.mod_lt _ (by decide)
    have hpow_sq : (mulModQ base base).toNat ^ (e / 2) % q =
        (base.toNat ^ (2 * (e / 2))) % q := by
      rw [hsq_eq]
      have h1 : ∀ t, ((base.toNat * base.toNat) % q) ^ t % q =
          (base.toNat * base.toNat) ^ t % q := fun t => by
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Nat.pow_succ, Nat.mul_mod, iht, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q),
              ← Nat.mul_mod, ← Nat.pow_succ]
      rw [h1, ← Nat.pow_two, ← Nat.pow_mul]
    by_cases hodd : e % 2 = 1
    · have hbeq : (e % 2 == 1) = true := by simp [hodd]
      simp only [hbeq, ↓reduceIte]
      rw [mulModQ_eq_mod base _ hb hhalf_lt, hhalf, hpow_sq]
      rw [Nat.mul_mod base.toNat, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod,
          ← Nat.pow_succ']
      congr 2; omega
    · have hbeq : (e % 2 == 1) = false := by simp [hodd]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [hhalf, hpow_sq]
      congr 2; omega

private theorem powModQ_eq_mod (base : UInt32) (hb : base.toNat < q) (e : Nat) (he : e < 512) :
    (powModQ base e).toNat = (base.toNat ^ e) % q :=
  powModQFuel_eq_mod base hb e 9 he

/-- Precomputed twiddles `zetas[i] = 1753^{BitRev_8(i)} mod q` for `i ∈ [0, 255]`. -/
def zetas : Array UInt32 :=
  Array.ofFn (n := 256) fun i => powModQ 1753 (bitRev8 i.val)

/-- Precomputed twiddles in Montgomery domain (`zetas[i] * R mod q`), self-contained. -/
def zetasMont : Array UInt32 :=
  Array.ofFn (n := 256) fun i => montMul (powModQ 1753 (bitRev8 i.val)) montR2

private theorem zetas_size : zetas.size = 256 := by simp [zetas]
private theorem zetasMont_size : zetasMont.size = 256 := by simp [zetasMont]

private theorem zeta_lt (i : Nat) (hi : i < 256) :
    (zetas[i]'(by rw [zetas_size]; exact hi)).toNat < q := by
  simp only [zetas, Array.getElem_ofFn]
  have hb := bitRev8_lt i
  rw [powModQ_eq_mod 1753 (by decide) _ (by omega)]
  exact Nat.mod_lt _ (by decide)

private theorem zetaMont_lt (i : Nat) (hi : i < 256) :
    (zetasMont[i]'(by rw [zetasMont_size]; exact hi)).toNat < q := by
  simp only [zetasMont, Array.getElem_ofFn]
  have hp : (powModQ 1753 (bitRev8 i)).toNat < q := by
    have hb := bitRev8_lt i
    rw [powModQ_eq_mod 1753 (by decide) _ (by omega)]
    exact Nat.mod_lt _ (by decide)
  exact montMul_lt _ montR2 hp (by decide)

private theorem zetaMont_getD_eq (i : Nat) (hi : i < 256) :
    zetasMont.getD i montR = zetasMont[i]'(by rw [zetasMont_size]; exact hi) := by
  have hz : i < zetasMont.size := by rw [zetasMont_size]; exact hi
  simp [Array.getD, hz]

private theorem zetaMont_or_R_lt (i : Nat) :
    (zetasMont.getD i montR).toNat < q := by
  by_cases h : i < 256
  · rw [zetaMont_getD_eq i h]; exact zetaMont_lt i h
  · have hz : ¬(i < zetasMont.size) := by rw [zetasMont_size]; exact h
    simp [Array.getD, hz]; decide

private theorem zetaMont_eq (i : Nat) (hi : i < 256) (x : UInt32) (hx : x.toNat < q) :
    montMul (zetasMont[i]'(by rw [zetasMont_size]; exact hi)) x =
      mulModQ (zetas[i]'(by rw [zetas_size]; exact hi)) x := by
  have hpow : (powModQ 1753 (bitRev8 i)).toNat < q := by
    have hb := bitRev8_lt i
    rw [powModQ_eq_mod 1753 (by decide) _ (by omega)]
    exact Nat.mod_lt _ (by decide)
  simp only [zetasMont, zetas, Array.getElem_ofFn]
  apply UInt32.toNat_inj.mp
  rw [mulModQ_eq_mod _ x hpow hx]
  have h1 := montMul_spec (powModQ 1753 (bitRev8 i)) montR2 hpow (by decide)
  have h2 := montMul_spec (montMul (powModQ 1753 (bitRev8 i)) montR2) x h1.1 hx
  have hm_val : (montMul (powModQ 1753 (bitRev8 i)) montR2).toNat =
      ((powModQ 1753 (bitRev8 i)).toNat * 2^32) % q := by
    have : ((montMul (powModQ 1753 (bitRev8 i)) montR2).toNat * 2^32) % q =
        (((powModQ 1753 (bitRev8 i)).toNat * 2^32) * 2^32) % q := by
      rw [h1.2]
      have hr2 : montR2.toNat = (2^32 * 2^32) % q := by decide
      rw [Nat.mul_mod _ montR2.toNat, hr2, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod,
          Nat.mul_assoc]
    have := r_mod_q_inv _ _ this
    rwa [Nat.mod_eq_of_lt h1.1] at this
  have hfin : ((montMul (montMul (powModQ 1753 (bitRev8 i)) montR2) x).toNat * 2^32) % q =
      (((powModQ 1753 (bitRev8 i)).toNat * x.toNat) * 2^32) % q := by
    rw [h2.2, hm_val, Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod]
    congr 1; ac_rfl
  have := r_mod_q_inv _ _ hfin
  rwa [Nat.mod_eq_of_lt h2.1] at this

private theorem sq_mod (a b k : Nat) (h : (a ^ k) % q = b) :
    (a ^ (2 * k)) % q = (b * b) % q := by
  rw [show 2 * k = k + k by omega, Nat.pow_add, Nat.mul_mod, h]

private theorem pow1753_256 : (1753 ^ 256) % q = q - 1 := by
  have h1   : (1753 ^ 1) % q = 1753     := by decide
  have h2   : (1753 ^ 2) % q = 3073009  := by rw [sq_mod 1753 1753 1 h1]; decide
  have h4   : (1753 ^ 4) % q = 3602218  := by rw [sq_mod 1753 3073009 2 h2]; decide
  have h8   : (1753 ^ 8) % q = 5010068  := by rw [sq_mod 1753 3602218 4 h4]; decide
  have h16  : (1753 ^ 16) % q = 7778734 := by rw [sq_mod 1753 5010068 8 h8]; decide
  have h32  : (1753 ^ 32) % q = 5178923 := by rw [sq_mod 1753 7778734 16 h16]; decide
  have h64  : (1753 ^ 64) % q = 3765607 := by rw [sq_mod 1753 5178923 32 h32]; decide
  have h128 : (1753 ^ 128) % q = 4808194 := by rw [sq_mod 1753 3765607 64 h64]; decide
  rw [sq_mod 1753 4808194 128 h128]; decide

private theorem zeta_pair_mul (s m : Nat) (hs : s < 8) (hm : m < 2 ^ s)
    (h1 : 2 ^ s + m < 256) (h2 : 2 ^ (s + 1) - 1 - m < 256) :
    ((zetas[2 ^ s + m]'(by rw [zetas_size]; exact h1)).toNat *
     (zetas[2 ^ (s + 1) - 1 - m]'(by rw [zetas_size]; exact h2)).toNat) % q = q - 1 := by
  simp only [zetas, Array.getElem_ofFn]
  have hb1 := bitRev8_lt (2 ^ s + m)
  have hb2 := bitRev8_lt (2 ^ (s + 1) - 1 - m)
  rw [powModQ_eq_mod 1753 (by decide) _ (by omega), powModQ_eq_mod 1753 (by decide) _ (by omega)]
  change (1753 ^ bitRev8 (2 ^ s + m) % q * (1753 ^ bitRev8 (2 ^ (s + 1) - 1 - m) % q)) % q = q - 1
  rw [← Nat.mul_mod, ← Nat.pow_add, bitRev8_pair_sum s m hs hm]
  exact pow1753_256

/-! ## Pure Recursive 256-Point `NTT` & `NTT^{-1}` (FIPS 204 Algorithms 41 & 42) -/

/-- Execute `rem` butterflies inside `[start, start + 2*len)` for `NTT`. -/
def nttBlock (f : Poly) (start len : Nat) (zM : UInt32) : Nat → Poly
  | 0 => f
  | rem + 1 =>
    let j := start + rem
    let u := Poly.coeff f j
    let t := montMul zM (Poly.coeff f (j + len))
    let f1 := f.set! j (addModQ u t)
    let f2 := f1.set! (j + len) (subModQ u t)
    nttBlock f2 start len zM rem

/-- Execute all `blocks` blocks of stage `s` (`len = 2^(7-s)`, `iBase = 2^s`) for `NTT`. -/
def nttStageLoop (f : Poly) (len iBase : Nat) : Nat → Poly
  | 0 => f
  | m + 1 =>
    let fPrev := nttStageLoop f len iBase m
    let start := m * (2 * len)
    let zM := zetasMont.getD (iBase + m) montR
    nttBlock fPrev start len zM len

/-- Execute `rem` butterflies inside `[start, start + 2*len)` for `NTT^{-1}`. -/
def inttBlock (f : Poly) (start len : Nat) (negZM : UInt32) : Nat → Poly
  | 0 => f
  | rem + 1 =>
    let j := start + rem
    let u := Poly.coeff f j
    let v := Poly.coeff f (j + len)
    let f1 := f.set! j (addModQ u v)
    let f2 := f1.set! (j + len) (montMul negZM (subModQ u v))
    inttBlock f2 start len negZM rem

/-- Execute all `blocks` blocks of stage `s` (`len = 2^(7-s)`, `iTop = 2^(s+1) - 1`) for `NTT^{-1}`. -/
def inttStageLoop (f : Poly) (len iTop : Nat) : Nat → Poly
  | 0 => f
  | m + 1 =>
    let fPrev := inttStageLoop f len iTop m
    let start := m * (2 * len)
    let zM := zetasMont.getD (iTop - m) montR
    inttBlock fPrev start len (negModQ zM) len

/-- Scale every coefficient by `inv256 = 8347681 mod q` via `montMul _ inv256Mont`. -/
def scaleInv256 (f : Poly) : Poly :=
  Array.ofFn (n := 256) fun i => montMul (Poly.coeff f i.val) inv256Mont

/-- FIPS 204 Algorithm 41: forward 256-point `NTT` (8 layers, `len = 128, ..., 1`). -/
def ntt (f : Poly) : Poly :=
  let f0 := nttStageLoop f  128 1   1
  let f1 := nttStageLoop f0 64  2   2
  let f2 := nttStageLoop f1 32  4   4
  let f3 := nttStageLoop f2 16  8   8
  let f4 := nttStageLoop f3 8   16  16
  let f5 := nttStageLoop f4 4   32  32
  let f6 := nttStageLoop f5 2   64  64
  nttStageLoop f6 1 128 128

/-- FIPS 204 Algorithm 42: inverse 256-point `NTT^{-1}` (8 layers, `len = 1, ..., 128`, scaled by `256^{-1}`). -/
def intt (f : Poly) : Poly :=
  let g0 := inttStageLoop f  1   255 128
  let g1 := inttStageLoop g0 2   127 64
  let g2 := inttStageLoop g1 4   63  32
  let g3 := inttStageLoop g2 8   31  16
  let g4 := inttStageLoop g3 16  15  8
  let g5 := inttStageLoop g4 32  7   4
  let g6 := inttStageLoop g5 64  3   2
  let g7 := inttStageLoop g6 128 1   1
  scaleInv256 g7

/-- Pointwise NTT multiplication `a ∘ b` in `ℤ_q^{256}` (branchless Montgomery). -/
def pointwiseMul (a b : Poly) : Poly :=
  Array.ofFn (n := 256) fun i => mulModQ (Poly.coeff a i.val) (Poly.coeff b i.val)

/-- Pointwise polynomial addition modulo `q`. -/
def polyAdd (a b : Poly) : Poly :=
  Array.ofFn (n := 256) fun i => addModQ (Poly.coeff a i.val) (Poly.coeff b i.val)

/-- Pointwise polynomial subtraction modulo `q`. -/
def polySub (a b : Poly) : Poly :=
  Array.ofFn (n := 256) fun i => subModQ (Poly.coeff a i.val) (Poly.coeff b i.val)

/-- Pointwise polynomial negation modulo `q`. -/
def polyNeg (a : Poly) : Poly :=
  Array.ofFn (n := 256) fun i => negModQ (Poly.coeff a i.val)

/-- Scale polynomial by `2^d = 8192 mod q`. -/
def polyShiftD (a : Poly) : Poly :=
  Array.ofFn (n := 256) fun i => mulModQ (Poly.coeff a i.val) 8192

theorem pointwiseMul_size (a b : Poly) : (pointwiseMul a b).size = 256 := by simp [pointwiseMul]
theorem polyAdd_size (a b : Poly) : (polyAdd a b).size = 256 := by simp [polyAdd]
theorem polySub_size (a b : Poly) : (polySub a b).size = 256 := by simp [polySub]

/-! ### Formal Proof of `ntt_intt_roundtrip` -/

private theorem coeff_set!_eq (p : Poly) (hp : p.size = 256) (idx : Nat) (v : UInt32)
    (hidx : idx < 256) : Poly.coeff (p.set! idx v) idx = v := by
  simp [Poly.coeff, Array.set!_eq_setIfInBounds, hp, hidx]

private theorem coeff_set!_ne (p : Poly) (idx k : Nat) (v : UInt32)
    (hne : k ≠ idx) : Poly.coeff (p.set! idx v) k = Poly.coeff p k := by
  unfold Poly.coeff
  rw [Array.set!_eq_setIfInBounds]
  by_cases hk : k < p.size
  · have hsz : k < (p.setIfInBounds idx v).size := by simpa using hk
    rw [dite_eq_left hsz, dite_eq_left hk]
    exact Array.getElem_setIfInBounds_ne hk (Ne.symm hne)
  · have hsz : ¬(k < (p.setIfInBounds idx v).size) := by simpa using hk
    rw [dite_eq_right hsz, dite_eq_right hk]

private theorem nttBlock_size (f : Poly) (start len : Nat) (z : UInt32) (rem : Nat) :
    (nttBlock f start len z rem).size = f.size := by
  induction rem generalizing f with
  | zero => rfl
  | succ r ih => simp [nttBlock, ih]

private theorem inttBlock_size (f : Poly) (start len : Nat) (z : UInt32) (rem : Nat) :
    (inttBlock f start len z rem).size = f.size := by
  induction rem generalizing f with
  | zero => rfl
  | succ r ih => simp [inttBlock, ih]

private theorem nttBlock_coeff (f : Poly) (hf : f.size = 256) (start len : Nat) (z : UInt32)
    (rem : Nat) (hrem : rem ≤ len) (hbnd : start + 2 * len ≤ 256) (idx : Nat) (hidx : idx < 256) :
    Poly.coeff (nttBlock f start len z rem) idx =
      if start ≤ idx ∧ idx < start + rem then
        addModQ (Poly.coeff f idx) (montMul z (Poly.coeff f (idx + len)))
      else if start + len ≤ idx ∧ idx < start + len + rem then
        subModQ (Poly.coeff f (idx - len)) (montMul z (Poly.coeff f idx))
      else Poly.coeff f idx := by
  induction rem generalizing f with
  | zero =>
    unfold nttBlock
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ r ih =>
    unfold nttBlock
    dsimp only
    let u := Poly.coeff f (start + r)
    let t := montMul z (Poly.coeff f (start + r + len))
    let f1 := f.set! (start + r) (addModQ u t)
    let f2 := f1.set! (start + r + len) (subModQ u t)
    have hf1 : f1.size = 256 := by simp [f1, hf]
    have hf2 : f2.size = 256 := by simp [f2, hf1]
    rw [ih f2 hf2 (by omega)]
    by_cases h1 : start ≤ idx ∧ idx < start + r
    · rw [ite_eq_left h1, ite_eq_left (by omega : start ≤ idx ∧ idx < start + (r + 1))]
      simp only [f2, f1,
        coeff_set!_ne _ _ _ _ (by omega : idx ≠ start + r + len),
        coeff_set!_ne _ _ _ _ (by omega : idx ≠ start + r),
        coeff_set!_ne _ _ _ _ (by omega : idx + len ≠ start + r + len),
        coeff_set!_ne _ _ _ _ (by omega : idx + len ≠ start + r)]
    · by_cases h2 : start + len ≤ idx ∧ idx < start + len + r
      · rw [ite_eq_right h1, ite_eq_left h2,
            ite_eq_right (by omega : ¬(start ≤ idx ∧ idx < start + (r + 1))),
            ite_eq_left (by omega : start + len ≤ idx ∧ idx < start + len + (r + 1))]
        simp only [f2, f1,
          coeff_set!_ne _ _ _ _ (by omega : idx ≠ start + r + len),
          coeff_set!_ne _ _ _ _ (by omega : idx ≠ start + r),
          coeff_set!_ne _ _ _ _ (by omega : idx - len ≠ start + r + len),
          coeff_set!_ne _ _ _ _ (by omega : idx - len ≠ start + r)]
      · by_cases h3 : idx = start + r
        · subst h3
          rw [ite_eq_right h1, ite_eq_right h2,
              ite_eq_left (by omega : start ≤ start + r ∧ start + r < start + (r + 1))]
          simp only [f2, f1,
            coeff_set!_ne _ _ _ _ (by omega : start + r ≠ start + r + len),
            coeff_set!_eq _ hf _ _ (by omega : start + r < 256), u, t]
        · by_cases h4 : idx = start + r + len
          · subst h4
            rw [ite_eq_right h1, ite_eq_right h2,
                ite_eq_right (by omega : ¬(start ≤ start + r + len ∧ start + r + len < start + (r + 1))),
                ite_eq_left (by omega : start + len ≤ start + r + len ∧ start + r + len < start + len + (r + 1))]
            simp only [f2, coeff_set!_eq _ hf1 _ _ (by omega : start + r + len < 256), u, t]
            rw [show start + r + len - len = start + r by omega]
          · rw [ite_eq_right h1, ite_eq_right h2,
                ite_eq_right (by omega : ¬(start ≤ idx ∧ idx < start + (r + 1))),
                ite_eq_right (by omega : ¬(start + len ≤ idx ∧ idx < start + len + (r + 1)))]
            simp only [f2, f1, coeff_set!_ne _ _ _ _ h4, coeff_set!_ne _ _ _ _ h3]

private theorem inttBlock_coeff (f : Poly) (hf : f.size = 256) (start len : Nat) (z : UInt32)
    (rem : Nat) (hrem : rem ≤ len) (hbnd : start + 2 * len ≤ 256) (idx : Nat) (hidx : idx < 256) :
    Poly.coeff (inttBlock f start len z rem) idx =
      if start ≤ idx ∧ idx < start + rem then
        addModQ (Poly.coeff f idx) (Poly.coeff f (idx + len))
      else if start + len ≤ idx ∧ idx < start + len + rem then
        montMul z (subModQ (Poly.coeff f (idx - len)) (Poly.coeff f idx))
      else Poly.coeff f idx := by
  induction rem generalizing f with
  | zero =>
    unfold inttBlock
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ r ih =>
    unfold inttBlock
    dsimp only
    let u := Poly.coeff f (start + r)
    let v := Poly.coeff f (start + r + len)
    let f1 := f.set! (start + r) (addModQ u v)
    let f2 := f1.set! (start + r + len) (montMul z (subModQ u v))
    have hf1 : f1.size = 256 := by simp [f1, hf]
    have hf2 : f2.size = 256 := by simp [f2, hf1]
    rw [ih f2 hf2 (by omega)]
    by_cases h1 : start ≤ idx ∧ idx < start + r
    · rw [ite_eq_left h1, ite_eq_left (by omega : start ≤ idx ∧ idx < start + (r + 1))]
      simp only [f2, f1,
        coeff_set!_ne _ _ _ _ (by omega : idx ≠ start + r + len),
        coeff_set!_ne _ _ _ _ (by omega : idx ≠ start + r),
        coeff_set!_ne _ _ _ _ (by omega : idx + len ≠ start + r + len),
        coeff_set!_ne _ _ _ _ (by omega : idx + len ≠ start + r)]
    · by_cases h2 : start + len ≤ idx ∧ idx < start + len + r
      · rw [ite_eq_right h1, ite_eq_left h2,
            ite_eq_right (by omega : ¬(start ≤ idx ∧ idx < start + (r + 1))),
            ite_eq_left (by omega : start + len ≤ idx ∧ idx < start + len + (r + 1))]
        simp only [f2, f1,
          coeff_set!_ne _ _ _ _ (by omega : idx ≠ start + r + len),
          coeff_set!_ne _ _ _ _ (by omega : idx ≠ start + r),
          coeff_set!_ne _ _ _ _ (by omega : idx - len ≠ start + r + len),
          coeff_set!_ne _ _ _ _ (by omega : idx - len ≠ start + r)]
      · by_cases h3 : idx = start + r
        · subst h3
          rw [ite_eq_right h1, ite_eq_right h2,
              ite_eq_left (by omega : start ≤ start + r ∧ start + r < start + (r + 1))]
          simp only [f2, f1,
            coeff_set!_ne _ _ _ _ (by omega : start + r ≠ start + r + len),
            coeff_set!_eq _ hf _ _ (by omega : start + r < 256), u, v]
        · by_cases h4 : idx = start + r + len
          · subst h4
            rw [ite_eq_right h1, ite_eq_right h2,
                ite_eq_right (by omega : ¬(start ≤ start + r + len ∧ start + r + len < start + (r + 1))),
                ite_eq_left (by omega : start + len ≤ start + r + len ∧ start + r + len < start + len + (r + 1))]
            simp only [f2, coeff_set!_eq _ hf1 _ _ (by omega : start + r + len < 256), u, v]
            rw [show start + r + len - len = start + r by omega]
          · rw [ite_eq_right h1, ite_eq_right h2,
                ite_eq_right (by omega : ¬(start ≤ idx ∧ idx < start + (r + 1))),
                ite_eq_right (by omega : ¬(start + len ≤ idx ∧ idx < start + len + (r + 1)))]
            simp only [f2, f1, coeff_set!_ne _ _ _ _ h4, coeff_set!_ne _ _ _ _ h3]

private theorem nttStageLoop_size (f : Poly) (len iBase blocks : Nat) :
    (nttStageLoop f len iBase blocks).size = f.size := by
  induction blocks with
  | zero => rfl
  | succ m ih => simp [nttStageLoop, nttBlock_size, ih]

private theorem inttStageLoop_size (f : Poly) (len iTop blocks : Nat) :
    (inttStageLoop f len iTop blocks).size = f.size := by
  induction blocks with
  | zero => rfl
  | succ m ih => simp [inttStageLoop, inttBlock_size, ih]

private theorem block_div_mod (len m idx : Nat) (h1 : m * (2 * len) ≤ idx)
    (h2 : idx < m * (2 * len) + 2 * len) :
    idx / (2 * len) = m ∧ idx % (2 * len) = idx - m * (2 * len) := by
  have hpos : 0 < 2 * len := by omega
  have heq : idx = (idx - m * (2 * len)) + (2 * len) * m := by
    rw [Nat.mul_comm (2 * len) m]; omega
  have hrem_lt : idx - m * (2 * len) < 2 * len := by omega
  constructor
  · calc idx / (2 * len) = ((idx - m * (2 * len)) + (2 * len) * m) / (2 * len) :=
          congrArg (· / (2 * len)) heq
      _ = (idx - m * (2 * len)) / (2 * len) + m := Nat.add_mul_div_left _ _ hpos
      _ = m := by rw [Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  · calc idx % (2 * len) = ((idx - m * (2 * len)) + (2 * len) * m) % (2 * len) :=
          congrArg (· % (2 * len)) heq
      _ = (idx - m * (2 * len)) % (2 * len) := Nat.add_mul_mod_self_left _ _ _
      _ = idx - m * (2 * len) := Nat.mod_eq_of_lt hrem_lt

private theorem block_hi_lt (len blocks idx : Nat) (_hlen : 0 < len)
    (hin : idx < blocks * (2 * len)) (hbnd : blocks * (2 * len) ≤ 256)
    (hmod : idx % (2 * len) < len) : idx + len < 256 := by
  have hd := Nat.div_add_mod idx (2 * len)
  have hdiv : idx / (2 * len) < blocks :=
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hin)
  have hle : (idx / (2 * len) + 1) * (2 * len) ≤ blocks * (2 * len) :=
    Nat.mul_le_mul_right _ hdiv
  rw [Nat.succ_mul, Nat.mul_comm (idx / (2 * len)) (2 * len)] at hle
  omega

private theorem nttStageLoop_coeff (f : Poly) (hf : f.size = 256) (len iBase blocks : Nat)
    (hlen : 0 < len) (hbnd : blocks * (2 * len) ≤ 256) (idx : Nat) (hidx : idx < 256) :
    Poly.coeff (nttStageLoop f len iBase blocks) idx =
      if idx < blocks * (2 * len) then
        let m := idx / (2 * len)
        let z := zetasMont.getD (iBase + m) montR
        if idx % (2 * len) < len then
          addModQ (Poly.coeff f idx) (montMul z (Poly.coeff f (idx + len)))
        else
          subModQ (Poly.coeff f (idx - len)) (montMul z (Poly.coeff f idx))
      else Poly.coeff f idx := by
  induction blocks generalizing idx with
  | zero => simp [nttStageLoop]
  | succ m ih =>
    unfold nttStageLoop
    dsimp only
    have hsucc : (m + 1) * (2 * len) = m * (2 * len) + 2 * len := Nat.succ_mul m (2 * len)
    have hprevBnd : m * (2 * len) ≤ 256 := by omega
    have hprevSz : (nttStageLoop f len iBase m).size = 256 := by rw [nttStageLoop_size, hf]
    have hmbnd : m * (2 * len) + 2 * len ≤ 256 := by omega
    rw [nttBlock_coeff _ hprevSz _ len _ len (Nat.le_refl len) hmbnd idx hidx]
    by_cases hlow : m * (2 * len) ≤ idx ∧ idx < m * (2 * len) + len
    · have hdm := block_div_mod len m idx hlow.1 (by omega)
      have hidx_in : idx < (m + 1) * (2 * len) := by omega
      rw [ite_eq_left hlow, ite_eq_left hidx_in]
      rw [hdm.1, ite_eq_left (by omega : idx % (2 * len) < len)]
      rw [ih hprevBnd idx hidx, ih hprevBnd (idx + len) (by omega),
          ite_eq_right (by omega : ¬(idx < m * (2 * len))),
          ite_eq_right (by omega : ¬(idx + len < m * (2 * len)))]
    · by_cases hhigh : m * (2 * len) + len ≤ idx ∧ idx < m * (2 * len) + len + len
      · have hdm := block_div_mod len m idx (by omega) (by omega)
        have hidx_in : idx < (m + 1) * (2 * len) := by omega
        rw [ite_eq_right hlow, ite_eq_left hhigh, ite_eq_left hidx_in]
        rw [hdm.1, ite_eq_right (by omega : ¬(idx % (2 * len) < len))]
        rw [ih hprevBnd (idx - len) (by omega), ih hprevBnd idx hidx,
            ite_eq_right (by omega : ¬(idx - len < m * (2 * len))),
            ite_eq_right (by omega : ¬(idx < m * (2 * len)))]
      · rw [ite_eq_right hlow, ite_eq_right hhigh, ih hprevBnd idx hidx]
        have heq_iff : (idx < m * (2 * len)) ↔ (idx < (m + 1) * (2 * len)) := by omega
        by_cases hlt : idx < m * (2 * len)
        · rw [ite_eq_left hlt, ite_eq_left (heq_iff.mp hlt)]
        · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (heq_iff.mpr h))]

private theorem inttStageLoop_coeff (f : Poly) (hf : f.size = 256) (len iTop blocks : Nat)
    (hlen : 0 < len) (hbnd : blocks * (2 * len) ≤ 256) (idx : Nat) (hidx : idx < 256) :
    Poly.coeff (inttStageLoop f len iTop blocks) idx =
      if idx < blocks * (2 * len) then
        let m := idx / (2 * len)
        let z := zetasMont.getD (iTop - m) montR
        if idx % (2 * len) < len then
          addModQ (Poly.coeff f idx) (Poly.coeff f (idx + len))
        else
          montMul (negModQ z) (subModQ (Poly.coeff f (idx - len)) (Poly.coeff f idx))
      else Poly.coeff f idx := by
  induction blocks generalizing idx with
  | zero => simp [inttStageLoop]
  | succ m ih =>
    unfold inttStageLoop
    dsimp only
    have hsucc : (m + 1) * (2 * len) = m * (2 * len) + 2 * len := Nat.succ_mul m (2 * len)
    have hprevBnd : m * (2 * len) ≤ 256 := by omega
    have hprevSz : (inttStageLoop f len iTop m).size = 256 := by rw [inttStageLoop_size, hf]
    have hmbnd : m * (2 * len) + 2 * len ≤ 256 := by omega
    rw [inttBlock_coeff _ hprevSz _ len _ len (Nat.le_refl len) hmbnd idx hidx]
    by_cases hlow : m * (2 * len) ≤ idx ∧ idx < m * (2 * len) + len
    · have hdm := block_div_mod len m idx hlow.1 (by omega)
      have hidx_in : idx < (m + 1) * (2 * len) := by omega
      rw [ite_eq_left hlow, ite_eq_left hidx_in]
      rw [hdm.1, ite_eq_left (by omega : idx % (2 * len) < len)]
      rw [ih hprevBnd idx hidx, ih hprevBnd (idx + len) (by omega),
          ite_eq_right (by omega : ¬(idx < m * (2 * len))),
          ite_eq_right (by omega : ¬(idx + len < m * (2 * len)))]
    · by_cases hhigh : m * (2 * len) + len ≤ idx ∧ idx < m * (2 * len) + len + len
      · have hdm := block_div_mod len m idx (by omega) (by omega)
        have hidx_in : idx < (m + 1) * (2 * len) := by omega
        rw [ite_eq_right hlow, ite_eq_left hhigh, ite_eq_left hidx_in]
        rw [hdm.1, ite_eq_right (by omega : ¬(idx % (2 * len) < len))]
        rw [ih hprevBnd (idx - len) (by omega), ih hprevBnd idx hidx,
            ite_eq_right (by omega : ¬(idx - len < m * (2 * len))),
            ite_eq_right (by omega : ¬(idx < m * (2 * len)))]
      · rw [ite_eq_right hlow, ite_eq_right hhigh, ih hprevBnd idx hidx]
        have heq_iff : (idx < m * (2 * len)) ↔ (idx < (m + 1) * (2 * len)) := by omega
        by_cases hlt : idx < m * (2 * len)
        · rw [ite_eq_left hlt, ite_eq_left (heq_iff.mp hlt)]
        · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (heq_iff.mpr h))]

private theorem poly_ext (a b : Poly) (ha : a.size = 256) (hb : b.size = 256)
    (h : ∀ i, i < 256 → Poly.coeff a i = Poly.coeff b i) : a = b := by
  apply Array.ext (by omega)
  intro i h1 h2
  have hi := h i (by omega)
  unfold Poly.coeff at hi
  rw [dite_eq_left h1, dite_eq_left h2] at hi
  exact hi

private theorem mod_add_cancel_q {x y c : Nat} (hx : x < q) (hy : y < q) (hc : c < q)
    (h : (x + c) % q = (y + c) % q) : x = y := by
  have hq : q = 8380417 := rfl
  have hred : ∀ w, w < 2 * 8380417 → w % 8380417 = if w < 8380417 then w else w - 8380417 :=
    fun w hw => by
      by_cases hlt : w < 8380417
      · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
      · rw [ite_eq_right hlt]
        have hsub : w % 8380417 = ((w - 8380417) + 8380417) % 8380417 := by
          rw [Nat.sub_add_cancel (by omega : 8380417 ≤ w)]
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hq, hred (x + c) (by omega), hred (y + c) (by omega)] at h
  by_cases h1 : x + c < 8380417 <;> by_cases h2 : y + c < 8380417
  · rw [ite_eq_left h1, ite_eq_left h2] at h; omega
  · rw [ite_eq_left h1, ite_eq_right h2] at h; omega
  · rw [ite_eq_right h1, ite_eq_left h2] at h; omega
  · rw [ite_eq_right h1, ite_eq_right h2] at h; omega

private theorem montMul_neg_sum (zM x : UInt32) (hzM : zM.toNat < q) (hx : x.toNat < q) :
    ((montMul (negModQ zM) x).toNat + (montMul zM x).toNat) % q = 0 := by
  have h1 := montMul_spec (negModQ zM) x (negModQ_lt _ hzM) hx
  have h2 := montMul_spec zM x hzM hx
  have hstep : (((montMul (negModQ zM) x).toNat + (montMul zM x).toNat) * 2^32) % q = 0 := by
    rw [Nat.add_mul, Nat.add_mod, h1.2, h2.2, ← Nat.add_mod, ← Nat.add_mul]
    unfold negModQ
    rw [subModQ_eq_mod 0 zM (by decide) hzM, UInt32.toNat_zero]
    have h0 : ((0 + q - zM.toNat) % q + zM.toNat) % q = 0 := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.add_mod,
          show 0 + q - zM.toNat + zM.toNat = q by omega, Nat.mod_self]
    rw [Nat.mul_mod _ x.toNat, h0, Nat.zero_mul, Nat.zero_mod]
  simpa using r_mod_q_inv _ 0 (by simpa using hstep)

private theorem negMont_eq (i : Nat) (hi : i < 256) (x : UInt32) (hx : x.toNat < q) :
    montMul (negModQ (zetasMont[i]'(by rw [zetasMont_size]; exact hi))) x =
      mulModQ (negModQ (zetas[i]'(by rw [zetas_size]; exact hi))) x := by
  have hz := zeta_lt i hi
  have hzM := zetaMont_lt i hi
  have hpos := zetaMont_eq i hi x hx
  apply UInt32.toNat_inj.mp
  rw [mulModQ_eq_mod _ x (negModQ_lt _ hz) hx]
  have hsum := montMul_neg_sum (zetasMont[i]'(by rw [zetasMont_size]; exact hi)) x hzM hx
  rw [hpos, mulModQ_eq_mod _ x hz hx] at hsum
  have hrhs_sum : (((negModQ (zetas[i]'(by rw [zetas_size]; exact hi))).toNat * x.toNat) % q +
      ((zetas[i]'(by rw [zetas_size]; exact hi)).toNat * x.toNat) % q) % q = 0 := by
    rw [← Nat.add_mod, ← Nat.add_mul]
    unfold negModQ
    rw [subModQ_eq_mod 0 _ (by decide) hz, UInt32.toNat_zero]
    have h0 : ((0 + q - (zetas[i]'(by rw [zetas_size]; exact hi)).toNat) % q +
        (zetas[i]'(by rw [zetas_size]; exact hi)).toNat) % q = 0 := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.add_mod,
          show 0 + q - (zetas[i]'(by rw [zetas_size]; exact hi)).toNat +
            (zetas[i]'(by rw [zetas_size]; exact hi)).toNat = q by omega,
          Nat.mod_self]
    rw [Nat.mul_mod _ x.toNat, h0, Nat.zero_mul, Nat.zero_mod]
  have hl := montMul_lt _ _ (negModQ_lt _ hzM) hx
  have hm1 : ((zetas[i]'(by rw [zetas_size]; exact hi)).toNat * x.toNat) % q < q :=
    Nat.mod_lt _ (by decide)
  have hm2 : ((negModQ (zetas[i]'(by rw [zetas_size]; exact hi))).toNat * x.toNat) % q < q :=
    Nat.mod_lt _ (by decide)
  have heq_sum : ((montMul (negModQ (zetasMont[i]'(by rw [zetasMont_size]; exact hi))) x).toNat +
      ((zetas[i]'(by rw [zetas_size]; exact hi)).toNat * x.toNat) % q) % q =
      (((negModQ (zetas[i]'(by rw [zetas_size]; exact hi))).toNat * x.toNat) % q +
      ((zetas[i]'(by rw [zetas_size]; exact hi)).toNat * x.toNat) % q) % q := by
    rw [hsum, hrhs_sum]
  exact mod_add_cancel_q hl hm2 hm1 heq_sum

private def scaleMod (c : UInt32) (f : Poly) : Poly :=
  Array.ofFn (n := 256) fun i => mulModQ c (Poly.coeff f i.val)

private theorem scaleMod_coeff (c : UInt32) (f : Poly) (idx : Nat) (hidx : idx < 256) :
    Poly.coeff (scaleMod c f) idx = mulModQ c (Poly.coeff f idx) := by
  simp [Poly.coeff, scaleMod, hidx]

private theorem scaleMod_size (c : UInt32) (f : Poly) : (scaleMod c f).size = 256 := by
  simp [scaleMod]

private theorem scaleMod_canon (c : UInt32) (hc : c.toNat < q) (f : Poly) (hf : f.IsCanonical) :
    (scaleMod c f).IsCanonical := by
  refine ⟨scaleMod_size c f, fun i hi => ?_⟩
  rw [scaleMod_coeff c f i hi]
  exact mulModQ_lt c (Poly.coeff f i) hc (hf.2 i hi)

private theorem scaleMod_scaleMod (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q)
    (f : Poly) (hf : f.IsCanonical) :
    scaleMod a (scaleMod b f) = scaleMod (mulModQ a b) f := by
  apply poly_ext _ _ (scaleMod_size _ _) (scaleMod_size _ _)
  intro idx hidx
  rw [scaleMod_coeff a _ idx hidx, scaleMod_coeff b f idx hidx,
      scaleMod_coeff (mulModQ a b) f idx hidx]
  apply UInt32.toNat_inj.mp
  rw [mulModQ_eq_mod a _ ha (mulModQ_lt b _ hb (hf.2 idx hidx)),
      mulModQ_eq_mod b _ hb (hf.2 idx hidx),
      mulModQ_eq_mod (mulModQ a b) _ (mulModQ_lt a b ha hb) (hf.2 idx hidx),
      mulModQ_eq_mod a b ha hb]
  rw [Nat.mul_mod a.toNat, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod,
      Nat.mul_mod (a.toNat * b.toNat % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod,
      Nat.mul_assoc]

private theorem nttStageLoop_canon (f : Poly) (hf : f.IsCanonical) (len iBase blocks : Nat)
    (hlen : 0 < len) (hbnd : blocks * (2 * len) ≤ 256) :
    (nttStageLoop f len iBase blocks).IsCanonical := by
  refine ⟨by rw [nttStageLoop_size, hf.1], fun idx hidx => ?_⟩
  rw [nttStageLoop_coeff f hf.1 len iBase blocks hlen hbnd idx hidx]
  dsimp only
  by_cases hin : idx < blocks * (2 * len)
  · rw [ite_eq_left hin]
    have hz := zetaMont_or_R_lt (iBase + idx / (2 * len))
    by_cases hmod : idx % (2 * len) < len
    · rw [ite_eq_left hmod]
      exact addModQ_lt _ _ (hf.2 idx hidx)
        (montMul_lt _ _ hz (hf.2 (idx + len) (block_hi_lt len blocks idx hlen hin hbnd hmod)))
    · rw [ite_eq_right hmod]
      exact subModQ_lt _ _ (hf.2 (idx - len) (by omega)) (montMul_lt _ _ hz (hf.2 idx hidx))
  · rw [ite_eq_right hin]; exact hf.2 idx hidx

private theorem nat_butterfly_low_dsa (u v z : Nat) (_hu : u < q) :
    ((u + (z * v) % q) % q + (u + q - (z * v) % q) % q) % q = (2 * u) % q := by
  rw [Nat.add_mod ((u + (z * v) % q) % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q),
      Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.add_mod]
  have ht : (z * v) % q < q := Nat.mod_lt _ (by decide)
  rw [show (u + (z * v) % q) + (u + q - (z * v) % q) = 2 * u + q by omega, Nat.add_mod_right]

private theorem nat_butterfly_high_dsa (u v z z' : Nat)
    (_hu : u < q) (hv : v < q) (_hz : z < q) (hz' : z' < q)
    (hpair : (z * z') % q = q - 1) :
    (((0 + q - z') % q) * ((u + (z * v) % q) % q + q - (u + q - (z * v) % q) % q) % q) % q =
      (2 * v) % q := by
  let t := (z * v) % q
  have ht : t < q := Nat.mod_lt _ (by decide)
  have hdiff : ((u + t) % q + q - (u + q - t) % q) % q = (2 * t) % q := by
    have hm1 : (u + t) % q < q := Nat.mod_lt _ (by decide)
    have hm2 : (u + q - t) % q < q := Nat.mod_lt _ (by decide)
    have hsum : ((u + t) % q + q - (u + q - t) % q + (u + q - t)) % q = (2 * t + (u + q - t)) % q := by
      have h1 : ((u + t) % q + q - (u + q - t) % q + (u + q - t)) % q =
          ((u + t) % q + q) % q := by
        have hsub : (u + t) % q + q - (u + q - t) % q + (u + q - t) % q = (u + t) % q + q := by omega
        calc ((u + t) % q + q - (u + q - t) % q + (u + q - t)) % q
            = (((u + t) % q + q - (u + q - t) % q) % q + (u + q - t) % q) % q := Nat.add_mod _ _ _
          _ = (((u + t) % q + q - (u + q - t) % q) + (u + q - t) % q) % q := by
              rw [Nat.add_mod ((u + t) % q + q - (u + q - t) % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)]
          _ = ((u + t) % q + q) % q := by rw [hsub]
      rw [h1, Nat.add_mod_right, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q),
          show 2 * t + (u + q - t) = (u + t) + q by omega, Nat.add_mod_right]
    have hcancel : ∀ a b c : Nat, (a + c) % q = (b + c) % q → a % q = b % q := by
      intro a b c h
      rw [Nat.add_mod a c, Nat.add_mod b c] at h
      exact mod_add_cancel_q (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) h
    exact hcancel _ _ (u + q - t) hsum
  rw [Nat.mul_mod, hdiff, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod]
  have hstep : (0 + q - z') % q * (2 * t) = 2 * ((0 + q - z') % q * t) := by ac_rfl
  rw [hstep, Nat.mul_mod 2]
  have hzt : ((0 + q - z') % q * t) % q = v := by
    have h1 : (z' * t) % q = ((z * z') * v) % q := by
      change (z' * ((z * v) % q)) % q = ((z * z') * v) % q
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod]
      congr 1; ac_rfl
    have h2 : ((z * z') * v) % q = ((q - 1) * v) % q := by
      calc ((z * z') * v) % q
          = (((z * z') % q) * (v % q)) % q := Nat.mul_mod _ _ _
        _ = (((q - 1) % q) * (v % q)) % q := by
            rw [hpair, Nat.mod_eq_of_lt (by decide : q - 1 < q)]
        _ = ((q - 1) * v) % q := (Nat.mul_mod _ _ _).symm
    have h3 : ((0 + q - z') % q * t + z' * t) % q = 0 := by
      rw [← Nat.add_mul, Nat.mul_mod _ t]
      have h0 : ((0 + q - z') % q + z') % q = 0 := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.add_mod,
            show 0 + q - z' + z' = q by omega, Nat.mod_self]
      rw [h0, Nat.zero_mul, Nat.zero_mod]
    have h4 : (z' * t) % q = ((q - 1) * v) % q := h1.trans h2
    have h5 : ((q - 1) * v + v) % q = 0 := by
      have : (q - 1) * v + v = q * v := by
        calc (q - 1) * v + v = (q - 1 + 1) * v := by rw [Nat.add_mul, Nat.one_mul]
          _ = q * v := by rw [Nat.sub_add_cancel (by decide : 1 ≤ q)]
      rw [this, Nat.mul_mod_right]
    rw [Nat.add_mod ((0 + q - z') % q * t) (z' * t), h4] at h3
    rw [Nat.add_mod ((q - 1) * v) v, Nat.mod_eq_of_lt hv] at h5
    have hsum_eq : (((0 + q - z') % q * t) % q + ((q - 1) * v) % q) % q =
        (v + ((q - 1) * v) % q) % q := by
      rw [h3, Nat.add_comm v, h5]
    exact mod_add_cancel_q (Nat.mod_lt _ (by decide)) hv (Nat.mod_lt _ (by decide)) hsum_eq
  rw [hzt, Nat.mod_eq_of_lt (by decide : 2 < q)]

private theorem stage_cancel (s : Nat) (hs : s < 8) (f : Poly) (hf : f.IsCanonical) :
    let len := 2 ^ (7 - s)
    let blocks := 2 ^ s
    let iBase := 2 ^ s
    let iTop := 2 ^ (s + 1) - 1
    inttStageLoop (nttStageLoop f len iBase blocks) len iTop blocks = scaleMod 2 f := by
  intro len blocks iBase iTop
  have hlen_pos : 0 < len := Nat.pow_pos (by decide)
  have hprod : blocks * (2 * len) = 256 := by
    have h1 : blocks * (2 * len) = 2 ^ s * 2 ^ (8 - s) := by
      congr 1
      change 2 ^ 1 * 2 ^ (7 - s) = 2 ^ (8 - s)
      rw [← Nat.pow_add]; congr 1; omega
    rw [h1, ← Nat.pow_add, show s + (8 - s) = 8 by omega]
  have hntt_c := nttStageLoop_canon f hf len iBase blocks hlen_pos (by omega)
  apply poly_ext _ _ (by rw [inttStageLoop_size, hntt_c.1]) (scaleMod_size 2 f)
  intro idx hidx
  rw [inttStageLoop_coeff _ hntt_c.1 len iTop blocks hlen_pos (by omega) idx hidx,
      scaleMod_coeff 2 f idx hidx, ite_eq_left (by omega)]
  dsimp only
  generalize hm_eq : idx / (2 * len) = m
  have hm : m < blocks := by
    have hlt_mul : idx < 2 * len * blocks := by
      have hlt_b : idx < blocks * (2 * len) := by omega
      rwa [Nat.mul_comm blocks (2 * len)] at hlt_b
    rw [← hm_eq]
    exact Nat.div_lt_of_lt_mul hlt_mul
  have hi1 : iBase + m < 256 := by
    have hpow : 2 ^ (s + 1) ≤ 256 := by
      show 2 ^ (s + 1) ≤ 2 ^ 8
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hsum : iBase + blocks = 2 ^ (s + 1) := by
      change 2 ^ s + 2 ^ s = 2 ^ (s + 1); rw [Nat.pow_succ]; omega
    omega
  have hi2 : iTop - m < 256 := by
    have hpow : 2 ^ (s + 1) ≤ 256 := by
      show 2 ^ (s + 1) ≤ 2 ^ 8
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    change 2 ^ (s + 1) - 1 - m < 256
    omega
  have hz1 : (zetas[iBase + m]'(by rw [zetas_size]; exact hi1)).toNat < q := zeta_lt _ hi1
  have hz2 : (zetas[iTop - m]'(by rw [zetas_size]; exact hi2)).toNat < q := zeta_lt _ hi2
  have hpair := zeta_pair_mul s m hs hm hi1 hi2
  apply UInt32.toNat_inj.mp
  rw [mulModQ_eq_mod 2 (Poly.coeff f idx) (by decide) (hf.2 idx hidx)]
  have hdm0 := Nat.div_add_mod idx (2 * len)
  rw [Nat.mul_comm (2 * len), hm_eq] at hdm0
  by_cases hmod : idx % (2 * len) < len
  · have hhi : idx + len < 256 := block_hi_lt len blocks idx hlen_pos (by omega) (by omega) hmod
    have hdm_hi := block_div_mod len m (idx + len) (by omega) (by omega)
    rw [ite_eq_left hmod]
    rw [nttStageLoop_coeff f hf.1 len iBase blocks hlen_pos (by omega) idx hidx,
        nttStageLoop_coeff f hf.1 len iBase blocks hlen_pos (by omega) (idx + len) hhi]
    rw [ite_eq_left (by omega : idx < blocks * (2 * len)),
        ite_eq_left (by omega : idx + len < blocks * (2 * len))]
    dsimp only
    rw [hm_eq, ite_eq_left hmod, zetaMont_getD_eq (iBase + m) hi1, hdm_hi.1,
        ite_eq_right (by omega : ¬((idx + len) % (2 * len) < len)),
        zetaMont_getD_eq (iBase + m) hi1, Nat.add_sub_cancel]
    rw [zetaMont_eq _ hi1 _ (hf.2 (idx + len) hhi)]
    rw [addModQ_eq_mod _ _
          (addModQ_lt _ _ (hf.2 idx hidx) (mulModQ_lt _ _ hz1 (hf.2 (idx + len) hhi)))
          (subModQ_lt _ _ (hf.2 idx hidx) (mulModQ_lt _ _ hz1 (hf.2 (idx + len) hhi))),
        addModQ_eq_mod _ _ (hf.2 idx hidx) (mulModQ_lt _ _ hz1 (hf.2 (idx + len) hhi)),
        subModQ_eq_mod _ _ (hf.2 idx hidx) (mulModQ_lt _ _ hz1 (hf.2 (idx + len) hhi)),
        mulModQ_eq_mod _ _ hz1 (hf.2 (idx + len) hhi)]
    exact nat_butterfly_low_dsa _ _ _ (hf.2 idx hidx)
  · have hrm := Nat.mod_lt idx (by omega : 0 < 2 * len)
    have hlo : idx - len < 256 := by omega
    have hdm_lo := block_div_mod len m (idx - len) (by omega) (by omega)
    have hadd_back : idx - len + len = idx := by omega
    rw [ite_eq_right hmod, zetaMont_getD_eq (iTop - m) hi2]
    rw [nttStageLoop_coeff f hf.1 len iBase blocks hlen_pos (by omega) idx hidx,
        nttStageLoop_coeff f hf.1 len iBase blocks hlen_pos (by omega) (idx - len) hlo]
    rw [ite_eq_left (by omega : idx < blocks * (2 * len)),
        ite_eq_left (by omega : idx - len < blocks * (2 * len))]
    dsimp only
    rw [hm_eq, ite_eq_right hmod, zetaMont_getD_eq (iBase + m) hi1, hdm_lo.1,
        ite_eq_left (by omega : (idx - len) % (2 * len) < len),
        zetaMont_getD_eq (iBase + m) hi1, hadd_back]
    rw [zetaMont_eq _ hi1 _ (hf.2 idx hidx)]
    rw [negMont_eq _ hi2 _
          (subModQ_lt _ _
            (addModQ_lt _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx)))
            (subModQ_lt _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx))))]
    rw [mulModQ_eq_mod _ _ (negModQ_lt _ hz2)
          (subModQ_lt _ _
            (addModQ_lt _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx)))
            (subModQ_lt _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx)))),
        subModQ_eq_mod _ _
          (addModQ_lt _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx)))
          (subModQ_lt _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx))),
        addModQ_eq_mod _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx)),
        subModQ_eq_mod _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx)),
        mulModQ_eq_mod _ _ hz1 (hf.2 idx hidx)]
    unfold negModQ
    rw [subModQ_eq_mod 0 _ (by decide) hz2, UInt32.toNat_zero]
    have hbh := nat_butterfly_high_dsa _ _ _ _ (hf.2 (idx - len) hlo) (hf.2 idx hidx) hz1 hz2 hpair
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)] at hbh
    simpa [show (2 : UInt32).toNat = 2 from rfl] using hbh

private theorem montMul_scale_sub_comm (nzU c a b : UInt32)
    (hnz : nzU.toNat < q) (hc : c.toNat < q) (ha : a.toNat < q) (hb : b.toNat < q) :
    montMul nzU (subModQ (mulModQ c a) (mulModQ c b)) = mulModQ c (montMul nzU (subModQ a b)) := by
  have hsub_lt := subModQ_lt a b ha hb
  have hsubC_lt := subModQ_lt (mulModQ c a) (mulModQ c b) (mulModQ_lt c a hc ha) (mulModQ_lt c b hc hb)
  have hs1 := montMul_spec nzU (subModQ (mulModQ c a) (mulModQ c b)) hnz hsubC_lt
  have hs2 := montMul_spec nzU (subModQ a b) hnz hsub_lt
  apply UInt32.toNat_inj.mp
  rw [mulModQ_eq_mod c _ hc hs2.1]
  have hstep : ((montMul nzU (subModQ (mulModQ c a) (mulModQ c b))).toNat * 2^32) % q =
      (((c.toNat * (montMul nzU (subModQ a b)).toNat) % q) * 2^32) % q := by
    rw [hs1.2, subModQ_eq_mod _ _ (mulModQ_lt c a hc ha) (mulModQ_lt c b hc hb),
        mulModQ_eq_mod c a hc ha, mulModQ_eq_mod c b hc hb]
    let cN := c.toNat; let aN := a.toNat; let bN := b.toNat; let nZ := nzU.toNat
    have hle : bN ≤ q := Nat.le_of_lt hb
    have hadd : ((cN * bN) % q + (cN * (q - bN)) % q) % q = 0 := by
      rw [← Nat.add_mod, ← Nat.mul_add, Nat.add_sub_cancel' hle, Nat.mul_comm cN q, Nat.mul_mod_right]
    have hm1 : (cN * bN) % q < q := Nat.mod_lt _ (by decide)
    have hm2 : (cN * (q - bN)) % q < q := Nat.mod_lt _ (by decide)
    have hcompl : (q - (cN * bN) % q) % q = (cN * (q - bN)) % q := by
      by_cases hz0 : (cN * bN) % q = 0
      · rw [hz0, Nat.sub_zero, Nat.mod_self]
        rw [hz0, Nat.zero_add, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)] at hadd
        exact hadd.symm
      · have hlt_q : q - (cN * bN) % q < q := by omega
        have hsum_eq : ((q - (cN * bN) % q) + (cN * bN) % q) % q =
            ((cN * (q - bN)) % q + (cN * bN) % q) % q := by
          rw [Nat.sub_add_cancel (Nat.le_of_lt hm1), Nat.mod_self, Nat.add_comm _ ((cN * bN) % q), hadd]
        rw [Nat.mod_eq_of_lt hlt_q]
        exact mod_add_cancel_q hlt_q hm2 hm1 hsum_eq
    have hdist : ((cN * aN) % q + q - (cN * bN) % q) % q = (cN * (aN + q - bN)) % q := by
      calc ((cN * aN) % q + q - (cN * bN) % q) % q
          = ((cN * aN) % q + (q - (cN * bN) % q)) % q := by rw [Nat.add_sub_assoc (Nat.le_of_lt hm1)]
        _ = (((cN * aN) % q) % q + (q - (cN * bN) % q) % q) % q := Nat.add_mod _ _ _
        _ = ((cN * aN) % q + (cN * (q - bN)) % q) % q := by
              rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), hcompl]
        _ = (cN * aN + cN * (q - bN)) % q := (Nat.add_mod _ _ _).symm
        _ = (cN * (aN + (q - bN))) % q := by rw [← Nat.mul_add]
        _ = (cN * (aN + q - bN)) % q := by rw [Nat.add_sub_assoc hle aN]
    have hmul_c : ∀ x : Nat, (cN * (x % q)) % q = (cN * x) % q := fun x => by
      rw [Nat.mul_mod cN (x % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod cN x]
    have hmul_z : ∀ x : Nat, (nZ * (x % q)) % q = (nZ * x) % q := fun x => by
      rw [Nat.mul_mod nZ (x % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod nZ x]
    have hsub_eq := subModQ_eq_mod a b ha hb
    calc (nZ * (((cN * aN) % q + q - (cN * bN) % q) % q)) % q
        = (nZ * ((cN * (aN + q - bN)) % q)) % q := by rw [hdist]
      _ = (nZ * (cN * (aN + q - bN))) % q := hmul_z _
      _ = (cN * (nZ * (aN + q - bN))) % q := by rw [Nat.mul_left_comm]
      _ = (cN * ((nZ * (aN + q - bN)) % q)) % q := (hmul_c _).symm
      _ = (cN * ((nZ * ((aN + q - bN) % q)) % q)) % q := by rw [hmul_z (aN + q - bN)]
      _ = (cN * ((montMul nzU (subModQ a b)).toNat * 2^32 % q)) % q := by rw [← hsub_eq, ← hs2.2]
      _ = (cN * ((montMul nzU (subModQ a b)).toNat * 2^32)) % q := hmul_c _
      _ = ((cN * (montMul nzU (subModQ a b)).toNat) * 2^32) % q := by rw [Nat.mul_assoc]
      _ = (((cN * (montMul nzU (subModQ a b)).toNat) % q) * 2^32) % q := by
            symm
            rw [Nat.mul_mod ((cN * (montMul nzU (subModQ a b)).toNat) % q) (2^32),
                Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod]
  have hfin := r_mod_q_inv _ _ hstep
  rw [Nat.mod_eq_of_lt hs1.1, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)] at hfin
  exact hfin

private theorem inttStageLoop_scaleC (c : UInt32) (hc : c.toNat < q)
    (f : Poly) (hf : f.IsCanonical) (len iTop blocks : Nat)
    (hlen : 0 < len) (hbnd : blocks * (2 * len) ≤ 256) :
    inttStageLoop (scaleMod c f) len iTop blocks =
      scaleMod c (inttStageLoop f len iTop blocks) := by
  have hsc := scaleMod_canon c hc f hf
  apply poly_ext _ _ (by rw [inttStageLoop_size, hsc.1]) (scaleMod_size _ _)
  intro idx hidx
  rw [inttStageLoop_coeff (scaleMod c f) hsc.1 len iTop blocks hlen hbnd idx hidx,
      scaleMod_coeff c (inttStageLoop f len iTop blocks) idx hidx,
      inttStageLoop_coeff f hf.1 len iTop blocks hlen hbnd idx hidx]
  dsimp only
  by_cases hin : idx < blocks * (2 * len)
  · rw [ite_eq_left hin, ite_eq_left hin]
    by_cases hmod : idx % (2 * len) < len
    · rw [ite_eq_left hmod, ite_eq_left hmod]
      have hhi := block_hi_lt len blocks idx hlen hin hbnd hmod
      rw [scaleMod_coeff c f idx hidx, scaleMod_coeff c f (idx + len) hhi]
      apply UInt32.toNat_inj.mp
      rw [addModQ_eq_mod _ _ (mulModQ_lt c _ hc (hf.2 idx hidx))
            (mulModQ_lt c _ hc (hf.2 (idx + len) hhi)),
          mulModQ_eq_mod c _ hc (addModQ_lt _ _ (hf.2 idx hidx) (hf.2 (idx + len) hhi)),
          mulModQ_eq_mod c _ hc (hf.2 idx hidx),
          mulModQ_eq_mod c _ hc (hf.2 (idx + len) hhi),
          addModQ_eq_mod _ _ (hf.2 idx hidx) (hf.2 (idx + len) hhi)]
      rw [← Nat.add_mod, ← Nat.mul_add]
      rw [Nat.mul_mod c.toNat ((Poly.coeff f idx).toNat + (Poly.coeff f (idx + len)).toNat),
          Nat.mul_mod c.toNat (((Poly.coeff f idx).toNat + (Poly.coeff f (idx + len)).toNat) % q),
          Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)]
    · rw [ite_eq_right hmod, ite_eq_right hmod]
      have hlo : idx - len < 256 := by omega
      rw [scaleMod_coeff c f (idx - len) hlo, scaleMod_coeff c f idx hidx]
      exact montMul_scale_sub_comm _ c _ _ (negModQ_lt _ (zetaMont_or_R_lt _)) hc
        (hf.2 (idx - len) hlo) (hf.2 idx hidx)
  · rw [ite_eq_right hin, ite_eq_right hin, scaleMod_coeff c f idx hidx]

private theorem scaleInv256_coeff (f : Poly) (idx : Nat) (hidx : idx < 256) :
    Poly.coeff (scaleInv256 f) idx = montMul (Poly.coeff f idx) inv256Mont := by
  simp [Poly.coeff, scaleInv256, hidx]

/-- Exact FIPS 204 NTT round-trip theorem: for every canonical polynomial `f`,
    `intt (ntt f) = f`. -/
theorem ntt_intt_roundtrip (f : Poly) (hf : f.IsCanonical) :
    intt (ntt f) = f := by
  have hc0 := nttStageLoop_canon f hf 128 1 1 (by decide) (by decide)
  have hc1 := nttStageLoop_canon _ hc0 64 2 2 (by decide) (by decide)
  have hc2 := nttStageLoop_canon _ hc1 32 4 4 (by decide) (by decide)
  have hc3 := nttStageLoop_canon _ hc2 16 8 8 (by decide) (by decide)
  have hc4 := nttStageLoop_canon _ hc3 8 16 16 (by decide) (by decide)
  have hc5 := nttStageLoop_canon _ hc4 4 32 32 (by decide) (by decide)
  have hc6 := nttStageLoop_canon _ hc5 2 64 64 (by decide) (by decide)
  unfold intt ntt
  dsimp only
  rw [stage_cancel 7 (by decide) _ hc6]
  rw [inttStageLoop_scaleC 2 (by decide) _ (nttStageLoop_canon _ hc5 2 64 64 (by decide) (by decide)) 2 127 64 (by decide) (by decide)]
  rw [stage_cancel 6 (by decide) _ hc5, scaleMod_scaleMod 2 2 (by decide) (by decide) _ hc5]
  rw [show mulModQ 2 2 = 4 by apply UInt32.toNat_inj.mp; rw [mulModQ_eq_mod 2 2 (by decide) (by decide)]; decide]
  rw [inttStageLoop_scaleC 4 (by decide) _ (nttStageLoop_canon _ hc4 4 32 32 (by decide) (by decide)) 4 63 32 (by decide) (by decide)]
  rw [stage_cancel 5 (by decide) _ hc4, scaleMod_scaleMod 4 2 (by decide) (by decide) _ hc4]
  rw [show mulModQ 4 2 = 8 by apply UInt32.toNat_inj.mp; rw [mulModQ_eq_mod 4 2 (by decide) (by decide)]; decide]
  rw [inttStageLoop_scaleC 8 (by decide) _ (nttStageLoop_canon _ hc3 8 16 16 (by decide) (by decide)) 8 31 16 (by decide) (by decide)]
  rw [stage_cancel 4 (by decide) _ hc3, scaleMod_scaleMod 8 2 (by decide) (by decide) _ hc3]
  rw [show mulModQ 8 2 = 16 by apply UInt32.toNat_inj.mp; rw [mulModQ_eq_mod 8 2 (by decide) (by decide)]; decide]
  rw [inttStageLoop_scaleC 16 (by decide) _ (nttStageLoop_canon _ hc2 16 8 8 (by decide) (by decide)) 16 15 8 (by decide) (by decide)]
  rw [stage_cancel 3 (by decide) _ hc2, scaleMod_scaleMod 16 2 (by decide) (by decide) _ hc2]
  rw [show mulModQ 16 2 = 32 by apply UInt32.toNat_inj.mp; rw [mulModQ_eq_mod 16 2 (by decide) (by decide)]; decide]
  rw [inttStageLoop_scaleC 32 (by decide) _ (nttStageLoop_canon _ hc1 32 4 4 (by decide) (by decide)) 32 7 4 (by decide) (by decide)]
  rw [stage_cancel 2 (by decide) _ hc1, scaleMod_scaleMod 32 2 (by decide) (by decide) _ hc1]
  rw [show mulModQ 32 2 = 64 by apply UInt32.toNat_inj.mp; rw [mulModQ_eq_mod 32 2 (by decide) (by decide)]; decide]
  rw [inttStageLoop_scaleC 64 (by decide) _ (nttStageLoop_canon _ hc0 64 2 2 (by decide) (by decide)) 64 3 2 (by decide) (by decide)]
  rw [stage_cancel 1 (by decide) _ hc0, scaleMod_scaleMod 64 2 (by decide) (by decide) _ hc0]
  rw [show mulModQ 64 2 = 128 by apply UInt32.toNat_inj.mp; rw [mulModQ_eq_mod 64 2 (by decide) (by decide)]; decide]
  rw [inttStageLoop_scaleC 128 (by decide) _ hc0 128 1 1 (by decide) (by decide)]
  rw [stage_cancel 0 (by decide) f hf, scaleMod_scaleMod 128 2 (by decide) (by decide) f hf]
  rw [show mulModQ 128 2 = 256 by apply UInt32.toNat_inj.mp; rw [mulModQ_eq_mod 128 2 (by decide) (by decide)]; decide]
  apply poly_ext _ _ (by simp [scaleInv256]) hf.1
  intro idx hidx
  rw [scaleInv256_coeff _ idx hidx, scaleMod_coeff 256 f idx hidx]
  apply UInt32.toNat_inj.mp
  have hs := montMul_spec (mulModQ 256 (Poly.coeff f idx)) inv256Mont
    (mulModQ_lt 256 _ (by decide) (hf.2 idx hidx)) (by decide)
  have hstep : ((montMul (mulModQ 256 (Poly.coeff f idx)) inv256Mont).toNat * 2^32) % q =
      ((Poly.coeff f idx).toNat * 2^32) % q := by
    rw [hs.2, mulModQ_eq_mod 256 _ (by decide) (hf.2 idx hidx),
        show (256 : UInt32).toNat = 256 from rfl]
    rw [Nat.mul_mod _ inv256Mont.toNat, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod]
    have hinv : (256 * inv256Mont.toNat) % q = 2^32 % q := by decide
    have hassoc : 256 * (Poly.coeff f idx).toNat * inv256Mont.toNat =
        (Poly.coeff f idx).toNat * (256 * inv256Mont.toNat) := by ac_rfl
    rw [hassoc, Nat.mul_mod (Poly.coeff f idx).toNat, hinv,
        ← Nat.mul_mod (Poly.coeff f idx).toNat]
  have hfin := r_mod_q_inv _ _ hstep
  rw [Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt (hf.2 idx hidx)] at hfin
  exact hfin

/-! ## Branchless Rounding & Hint Operations (FIPS 204 §7.4, Algorithms 35–40) -/

/-- Centered integer interpretation of a canonical residue `r ∈ [0, q - 1]`. -/
def centeredVal (r : Nat) : Int :=
  if r ≤ q / 2 then (r : Int) else (r : Int) - (q : Int)

/-- Branchless `a == b` returning `1` or `0` on `UInt32`. -/
@[inline] def ctEqU32 (a b : UInt32) : UInt32 :=
  let x := a ^^^ b
  let x := x ||| (x >>> 16)
  let x := x ||| (x >>> 8)
  let x := x ||| (x >>> 4)
  let x := x ||| (x >>> 2)
  let x := x ||| (x >>> 1)
  (x &&& 1) ^^^ 1

/-- FIPS 204 Algorithm 35: `Power2Round(r)` returning `(r1, r0)` with `r1 ∈ [0, 1023]`
    and `r0 ∈ [0, q - 1]` encoding `mod± 2^13 r`. Branchless. -/
@[inline] def power2Round (r : UInt32) : UInt32 × UInt32 :=
  let t := r &&& 8191
  let gt := ctGtU32 t 4096
  let r0 := ctSelectU32 gt (qU32 + t - 8192) t
  let r1 := (r + (gt <<< 13) - t) >>> 13
  (r1, r0)

/-- Branchless division by `2 * γ2 = 523776` using Barrett multiplier `8200`. -/
@[inline] def divTwoGamma2 (r : UInt32) : UInt32 × UInt32 :=
  let q0 := ((r.toUInt64 * g2BarrettM) >>> 32).toUInt32
  let rem0 := r - q0 * 523776
  let inc := ctGeU32 rem0 523776
  (q0 + inc, rem0 - inc * 523776)

/-- FIPS 204 Algorithm 36: `Decompose(r)` for `γ2 = (q-1)/32 = 261888`.
    Returns `(r1, r0)` with `r1 ∈ [0, 15]` and `r0 ∈ [0, q - 1]` encoding `r0 ∈ [-γ2, γ2]`.
    100% branchless (Barrett division, zero hardware div). -/
@[inline] def decompose (r : UInt32) : UInt32 × UInt32 :=
  let (r1Base, t) := divTwoGamma2 r
  let gt := ctGtU32 t 261888
  let r1Adj := r1Base + gt
  let r0Base := ctSelectU32 gt (qU32 + t - 523776) t
  let isTop := ctEqU32 r1Adj 16
  let r1 := ctSelectU32 isTop 0 r1Adj
  let r0 := ctSelectU32 isTop (subModQ r0Base 1) r0Base
  (r1, r0)

/-- FIPS 204 Algorithm 37: `HighBits(r)`. -/
@[inline] def highBits (r : UInt32) : UInt32 := (decompose r).1

/-- FIPS 204 Algorithm 38: `LowBits(r)`. -/
@[inline] def lowBits (r : UInt32) : UInt32 := (decompose r).2

/-- FIPS 204 Algorithm 39: `MakeHint(z, r) = 1` iff `HighBits(r) ≠ HighBits(r + z)`. Branchless. -/
@[inline] def makeHint (z r : UInt32) : UInt32 :=
  ctEqU32 (highBits r) (highBits (addModQ r z)) ^^^ 1

/-- FIPS 204 Algorithm 40: `UseHint(h, r)` for `m = (q - 1) / (2 * γ2) = 16`. Branchless. -/
@[inline] def useHint (h r : UInt32) : UInt32 :=
  let (r1, r0) := decompose r
  let r0Pos := ctGtU32 r0 0 &&& (ctGtU32 r0 4190208 ^^^ 1)
  let up := (r1 + 1) &&& 15
  let dn := (r1 + 15) &&& 15
  ctSelectU32 (h &&& 1) (ctSelectU32 r0Pos up dn) r1

/-! ### Formal Proofs of FIPS 204 Rounding & Hint Identities -/

private theorem ctGtU32_eq (a b : UInt32) (ha : a.toNat < 2^31) (hb : b.toNat < 2^31) :
    ctGtU32 a b = if a.toNat > b.toNat then 1 else 0 := by
  unfold ctGtU32
  apply UInt32.toNat_inj.mp
  by_cases h : a.toNat > b.toNat
  · have hsub : (b - a).toNat = 2^32 + b.toNat - a.toNat := by
      rw [UInt32.toNat_sub]; omega
    rw [ite_eq_left h, UInt32.toNat_shiftRight, hsub]
    change (2^32 + b.toNat - a.toNat) >>> 31 = 1
    rw [Nat.shiftRight_eq_div_pow]; omega
  · have hsub : (b - a).toNat = b.toNat - a.toNat :=
      UInt32.toNat_sub_of_le b a (UInt32.le_iff_toNat_le.mpr (by omega))
    rw [ite_eq_right h, UInt32.toNat_shiftRight, hsub]
    change (b.toNat - a.toNat) >>> 31 = 0
    rw [Nat.shiftRight_eq_div_pow]; omega

private theorem ctGeU32_eq (a b : UInt32) (ha : a.toNat < 2^31) (hb : b.toNat < 2^31) :
    ctGeU32 a b = if a.toNat ≥ b.toNat then 1 else 0 := by
  unfold ctGeU32
  apply UInt32.toNat_inj.mp
  by_cases h : a.toNat ≥ b.toNat
  · have hsub : (a - b).toNat = a.toNat - b.toNat :=
      UInt32.toNat_sub_of_le a b (UInt32.le_iff_toNat_le.mpr (by omega))
    rw [ite_eq_left h, UInt32.toNat_xor, UInt32.toNat_shiftRight, hsub]
    change ((a.toNat - b.toNat) >>> 31) ^^^ 1 = 1
    rw [Nat.shiftRight_eq_div_pow, show (a.toNat - b.toNat) / 2^31 = 0 by omega]; rfl
  · have hsub : (a - b).toNat = 2^32 + a.toNat - b.toNat := by
      rw [UInt32.toNat_sub]; omega
    rw [ite_eq_right h, UInt32.toNat_xor, UInt32.toNat_shiftRight, hsub]
    change ((2^32 + a.toNat - b.toNat) >>> 31) ^^^ 1 = 0
    rw [Nat.shiftRight_eq_div_pow, show (2^32 + a.toNat - b.toNat) / 2^31 = 1 by omega]; rfl

private theorem exists_testBit_of_pos (x k : Nat) (hpos : 0 < x) (hlt : x < 2 ^ k) :
    ∃ i, i < k ∧ x.testBit i = true := by
  induction k generalizing x with
  | zero => simp at hlt; omega
  | succ k ih =>
    by_cases hodd : x % 2 = 1
    · exact ⟨0, Nat.zero_lt_succ k, by simp [Nat.testBit_zero, hodd]⟩
    · have hhalf_pos : 0 < x / 2 := by omega
      have hhalf_lt : x / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rcases ih (x / 2) hhalf_pos hhalf_lt with ⟨i, hi, hti⟩
      refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
      have hdiv : (x / 2^1).testBit i = x.testBit (i + 1) := by
        rw [Nat.testBit_div_two_pow]
      simpa [Nat.pow_one] using hdiv.symm.trans hti

private theorem foldOr_bit0_eq_one (x : Nat) (hpos : 0 < x) (hlt : x < 2^32) :
    let x1 := x ||| (x / 2^16)
    let x2 := x1 ||| (x1 / 2^8)
    let x3 := x2 ||| (x2 / 2^4)
    let x4 := x3 ||| (x3 / 2^2)
    let x5 := x4 ||| (x4 / 2^1)
    x5 &&& 1 = 1 := by
  dsimp only
  let x1 := x ||| (x / 2^16)
  let x2 := x1 ||| (x1 / 2^8)
  let x3 := x2 ||| (x2 / 2^4)
  let x4 := x3 ||| (x3 / 2^2)
  let x5 := x4 ||| (x4 / 2^1)
  have hex : ∃ i, i < 32 ∧ x.testBit i = true := exists_testBit_of_pos x 32 hpos hlt
  rcases hex with ⟨i, hi, hti⟩
  have hx1 : ∃ j, j < 16 ∧ x1.testBit j = true := by
    by_cases h16 : i < 16
    · exact ⟨i, h16, by show (x ||| x / 2^16).testBit i = true; rw [Nat.testBit_or, hti, Bool.true_or]⟩
    · exact ⟨i - 16, by omega, by
        show (x ||| x / 2^16).testBit (i - 16) = true
        rw [Nat.testBit_or, Nat.testBit_div_two_pow, show i - 16 + 16 = i by omega, hti, Bool.or_true]⟩
  rcases hx1 with ⟨j1, hj1, ht1⟩
  have hx2 : ∃ j, j < 8 ∧ x2.testBit j = true := by
    by_cases h8 : j1 < 8
    · exact ⟨j1, h8, by show (x1 ||| x1 / 2^8).testBit j1 = true; rw [Nat.testBit_or, ht1, Bool.true_or]⟩
    · exact ⟨j1 - 8, by omega, by
        show (x1 ||| x1 / 2^8).testBit (j1 - 8) = true
        rw [Nat.testBit_or, Nat.testBit_div_two_pow, show j1 - 8 + 8 = j1 by omega, ht1, Bool.or_true]⟩
  rcases hx2 with ⟨j2, hj2, ht2⟩
  have hx3 : ∃ j, j < 4 ∧ x3.testBit j = true := by
    by_cases h4 : j2 < 4
    · exact ⟨j2, h4, by show (x2 ||| x2 / 2^4).testBit j2 = true; rw [Nat.testBit_or, ht2, Bool.true_or]⟩
    · exact ⟨j2 - 4, by omega, by
        show (x2 ||| x2 / 2^4).testBit (j2 - 4) = true
        rw [Nat.testBit_or, Nat.testBit_div_two_pow, show j2 - 4 + 4 = j2 by omega, ht2, Bool.or_true]⟩
  rcases hx3 with ⟨j3, hj3, ht3⟩
  have hx4 : ∃ j, j < 2 ∧ x4.testBit j = true := by
    by_cases h2 : j3 < 2
    · exact ⟨j3, h2, by show (x3 ||| x3 / 2^2).testBit j3 = true; rw [Nat.testBit_or, ht3, Bool.true_or]⟩
    · exact ⟨j3 - 2, by omega, by
        show (x3 ||| x3 / 2^2).testBit (j3 - 2) = true
        rw [Nat.testBit_or, Nat.testBit_div_two_pow, show j3 - 2 + 2 = j3 by omega, ht3, Bool.or_true]⟩
  rcases hx4 with ⟨j4, hj4, ht4⟩
  have ht5 : x5.testBit 0 = true := by
    show (x4 ||| x4 / 2^1).testBit 0 = true
    by_cases h0 : j4 = 0
    · subst h0; rw [Nat.testBit_or, ht4, Bool.true_or]
    · have hj4_1 : j4 = 1 := by omega
      subst hj4_1; rw [Nat.testBit_or, Nat.testBit_div_two_pow, ht4, Bool.or_true]
  have hmod : x5 &&& 1 = x5 % 2 := Nat.and_two_pow_sub_one_eq_mod x5 1
  rw [hmod]
  simpa [Nat.testBit_zero] using ht5

private theorem ctEqU32_eq (a b : UInt32) :
    ctEqU32 a b = if a = b then 1 else 0 := by
  unfold ctEqU32
  dsimp only
  by_cases h : a = b
  · subst h; simp
  · have hne : a.toNat ≠ b.toNat := fun he => h (UInt32.toNat_inj.mp he)
    rw [ite_eq_right h]
    have hxor_ne : (a ^^^ b).toNat ≠ 0 := by
      intro hz
      apply hne
      have h0 : a ^^^ b = 0 := UInt32.toNat_inj.mp hz
      have htb : ∀ i, a.toNat.testBit i = b.toNat.testBit i := fun i => by
        have hi := congrArg (fun t => t.toNat.testBit i) h0
        simp only [UInt32.toNat_xor, UInt32.toNat_zero, Nat.testBit_xor, Nat.zero_testBit] at hi
        cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp [ha, hb] at hi ⊢
      exact Nat.eq_of_testBit_eq htb
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_xor, UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow,
      show (16 : UInt32).toNat % 32 = 16 from rfl,
      show (8 : UInt32).toNat % 32 = 8 from rfl,
      show (4 : UInt32).toNat % 32 = 4 from rfl,
      show (2 : UInt32).toNat % 32 = 2 from rfl,
      show (1 : UInt32).toNat = 1 from rfl]
    have hfold := foldOr_bit0_eq_one (a.toNat ^^^ b.toNat)
      (Nat.pos_of_ne_zero (by simpa [UInt32.toNat_xor] using hxor_ne))
      (by simpa [UInt32.toNat_xor] using (a ^^^ b).toBitVec.isLt)
    dsimp only at hfold
    change _ ^^^ 1 = 0
    rw [hfold]; rfl

private theorem ctSelectU32_one (a b : UInt32) : ctSelectU32 1 a b = a := by
  unfold ctSelectU32
  apply UInt32.toNat_inj.mp
  have h1 : ((1 : UInt32) &&& 1) = 1 := by decide
  have hm : ((0 : UInt32) - 1) = 0xFFFFFFFF := by decide
  rw [h1, hm, UInt32.toNat_xor, UInt32.toNat_and, UInt32.toNat_xor]
  have ha : a.toNat < 2^32 := a.toBitVec.isLt
  have hb : b.toNat < 2^32 := b.toBitVec.isLt
  have hm_val : (0xFFFFFFFF : UInt32).toNat = 2^32 - 1 := rfl
  rw [hm_val]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_and]
  by_cases hi : i < 32
  · have hmask : (2^32 - 1).testBit i = true := by rw [Nat.testBit_two_pow_sub_one]; simp [hi]
    rw [hmask, Bool.true_and]
    cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> rfl
  · have hta : a.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
      have : 2^32 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega); omega)
    have htb : b.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
      have : 2^32 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega); omega)
    simp [hta, htb]

private theorem ctSelectU32_zero (a b : UInt32) : ctSelectU32 0 a b = b := by
  simp [ctSelectU32]

/-- Exact FIPS 204 `Power2Round` specification:
    `r1 * 2^13 + centeredVal r0 = r`, `r1 ≤ 1023`, and `-2^12 < centeredVal r0 ≤ 2^12`. -/
theorem power2Round_spec (r : UInt32) (hr : r.toNat < q) :
    let (r1, r0) := power2Round r
    r1.toNat ≤ 1023 ∧
    -(halfTwoD : Int) < centeredVal r0.toNat ∧
    centeredVal r0.toNat ≤ (halfTwoD : Int) ∧
    (r1.toNat : Int) * (twoD : Int) + centeredVal r0.toNat = (r.toNat : Int) := by
  unfold power2Round centeredVal
  dsimp only
  have hq : q = 8380417 := rfl
  have hhalf : halfTwoD = 4096 := rfl
  have htwo : twoD = 8192 := rfl
  have ht_eq : (r &&& 8191).toNat = r.toNat % 8192 := by
    rw [UInt32.toNat_and]
    change r.toNat &&& (2^13 - 1) = r.toNat % 2^13
    exact Nat.and_two_pow_sub_one_eq_mod r.toNat 13
  have ht_lt : (r &&& 8191).toNat < 8192 := by rw [ht_eq]; exact Nat.mod_lt _ (by decide)
  rw [ctGtU32_eq (r &&& 8191) 4096 (by omega) (by decide), show (4096 : UInt32).toNat = 4096 from rfl]
  by_cases hgt : (r &&& 8191).toNat > 4096
  · rw [ite_eq_left hgt, ctSelectU32_one]
    have hr0_nat : (qU32 + (r &&& 8191) - 8192).toNat = q + (r &&& 8191).toNat - 8192 := by
      have ha : (qU32 + (r &&& 8191)).toNat = q + (r &&& 8191).toNat := by
        rw [UInt32.toNat_add]; change (8380417 + (r &&& 8191).toNat) % 2^32 = _; omega
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [ha]; change 8192 ≤ _; omega)),
          ha, show (8192 : UInt32).toNat = 8192 from rfl]
    have hr1_nat : ((r + ((1 : UInt32) <<< 13) - (r &&& 8191)) >>> 13).toNat =
        (r.toNat + 8192 - (r &&& 8191).toNat) / 8192 := by
      have hsh : ((1 : UInt32) <<< 13).toNat = 8192 := by decide
      have ha : (r + ((1 : UInt32) <<< 13)).toNat = r.toNat + 8192 := by
        rw [UInt32.toNat_add, hsh]; omega
      have hs : (r + ((1 : UInt32) <<< 13) - (r &&& 8191)).toNat = r.toNat + 8192 - (r &&& 8191).toNat := by
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [ha]; omega)), ha]
      rw [UInt32.toNat_shiftRight, hs]
      change (r.toNat + 8192 - (r &&& 8191).toNat) >>> 13 = _
      rw [Nat.shiftRight_eq_div_pow]
    rw [hr0_nat, hr1_nat, hq, hhalf, htwo]
    have hd_r := Nat.div_add_mod r.toNat 8192
    have hnot_le : ¬(8380417 + (r &&& 8191).toNat - 8192 ≤ 8380417 / 2) := by omega
    have hr1_eq : (r.toNat + 8192 - (r &&& 8191).toNat) / 8192 = r.toNat / 8192 + 1 := by
      have hnum : r.toNat + 8192 - (r &&& 8191).toNat = 8192 * (r.toNat / 8192 + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hnum, Nat.mul_div_right _ (by decide : 0 < 8192)]
    rw [ite_eq_right hnot_le, hr1_eq]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · rw [ite_eq_right hgt, ctSelectU32_zero]
    have hr1_nat : ((r + ((0 : UInt32) <<< 13) - (r &&& 8191)) >>> 13).toNat =
        (r.toNat - (r &&& 8191).toNat) / 8192 := by
      have hsh : ((0 : UInt32) <<< 13).toNat = 0 := by decide
      have ha : (r + ((0 : UInt32) <<< 13)).toNat = r.toNat := by
        rw [UInt32.toNat_add, hsh]; omega
      have hs : (r + ((0 : UInt32) <<< 13) - (r &&& 8191)).toNat = r.toNat - (r &&& 8191).toNat := by
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [ha]; omega)), ha]
      rw [UInt32.toNat_shiftRight, hs]
      change (r.toNat - (r &&& 8191).toNat) >>> 13 = _
      rw [Nat.shiftRight_eq_div_pow]
    rw [hr1_nat, hq, hhalf, htwo]
    have hd_r := Nat.div_add_mod r.toNat 8192
    have hle : (r &&& 8191).toNat ≤ 8380417 / 2 := by omega
    have hr1_eq : (r.toNat - (r &&& 8191).toNat) / 8192 = r.toNat / 8192 := by
      have hnum : r.toNat - (r &&& 8191).toNat = 8192 * (r.toNat / 8192) := by omega
      rw [hnum, Nat.mul_div_right _ (by decide : 0 < 8192)]
    rw [ite_eq_left hle, hr1_eq]
    refine ⟨by omega, by omega, by omega, by omega⟩

private theorem g2_barrett_bound (r : Nat) (hr : r < q) :
    let q0 := (r * 8200) / 2^32
    q0 * 523776 ≤ r ∧ r - q0 * 523776 < 2 * 523776 := by
  intro q0
  have hq : q = 8380417 := rfl
  constructor
  · have h1 : q0 * 2^32 ≤ r * 8200 := Nat.div_mul_le_self (r * 8200) (2^32)
    have h2 : (q0 * 523776) * 2^32 ≤ r * 2^32 := by
      calc (q0 * 523776) * 2^32 = (q0 * 2^32) * 523776 := by ac_rfl
        _ ≤ (r * 8200) * 523776 := Nat.mul_le_mul_right 523776 h1
        _ = r * (8200 * 523776) := by ac_rfl
        _ ≤ r * 2^32 := Nat.mul_le_mul_left r (by decide)
    exact Nat.le_of_mul_le_mul_right h2 (by decide)
  · have h1 : r * 8200 < (q0 + 1) * 2^32 := by
      have hd := Nat.div_add_mod (r * 8200) (2^32)
      have hm := Nat.mod_lt (r * 8200) (by decide : 0 < 2^32)
      have hc : (q0 + 1) * 2^32 = 2^32 * q0 + 2^32 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have h2 : r * 2^32 < ((q0 + 2) * 523776) * 2^32 := by
      have hconst : (2^32 : Nat) = 8200 * 523776 + 4096 := by decide
      calc r * 2^32 = r * (8200 * 523776 + 4096) := by rw [hconst]
        _ = (r * 8200) * 523776 + r * 4096 := by rw [Nat.mul_add, Nat.mul_assoc]
        _ < (q0 + 1) * 2^32 * 523776 + 2^32 * 4096 :=
            Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right h1 (by decide))
              (Nat.mul_lt_mul_of_pos_right (by omega) (by decide))
        _ < (q0 + 1) * 2^32 * 523776 + 2^32 * 523776 :=
            Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by decide : 4096 < 523776) (by decide : 0 < 2^32)) _
        _ = ((q0 + 2) * 523776) * 2^32 := by
            calc (q0 + 1) * 2^32 * 523776 + 2^32 * 523776
                = (q0 + 1) * (2^32 * 523776) + 1 * (2^32 * 523776) := by ac_rfl
              _ = ((q0 + 1) + 1) * (2^32 * 523776) := by rw [← Nat.add_mul]
              _ = ((q0 + 2) * 523776) * 2^32 := by ac_rfl
    have hlt : r < (q0 + 2) * 523776 := Nat.lt_of_mul_lt_mul_right h2
    have hmul : (q0 + 2) * 523776 = q0 * 523776 + 2 * 523776 := Nat.add_mul q0 2 523776
    omega

private theorem divTwoGamma2_eq (r : UInt32) (hr : r.toNat < q) :
    (divTwoGamma2 r).1.toNat = r.toNat / twoGamma2Val ∧
    (divTwoGamma2 r).2.toNat = r.toNat % twoGamma2Val := by
  unfold divTwoGamma2 g2BarrettM
  dsimp only
  have hq : q = 8380417 := rfl
  have htg : twoGamma2Val = 523776 := rfl
  have hmul : (r.toUInt64 * 8200).toNat = r.toNat * 8200 := by
    rw [UInt64.toNat_mul, UInt32.toNat_toUInt64]
    have : (8200 : UInt64).toNat = 8200 := rfl
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have hq0 : ((r.toUInt64 * 8200) >>> 32).toUInt32.toNat = (r.toNat * 8200) / 2^32 := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, hmul]
    have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
    rw [h32, Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt (by omega)
  have hb := g2_barrett_bound r.toNat hr
  have hq0_mul : (((r.toUInt64 * 8200) >>> 32).toUInt32 * 523776).toNat =
      ((r.toNat * 8200) / 2^32) * 523776 := by
    rw [UInt32.toNat_mul, hq0]
    have : (523776 : UInt32).toNat = 523776 := rfl
    rw [this]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb.1 (by omega))
  have hrem0 : (r - ((r.toUInt64 * 8200) >>> 32).toUInt32 * 523776).toNat =
      r.toNat - ((r.toNat * 8200) / 2^32) * 523776 := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hq0_mul]; exact hb.1)), hq0_mul]
  rw [ctGeU32_eq _ 523776 (by rw [hrem0]; omega) (by decide)]
  have hdiv_unique : ∀ n d k rem : Nat, 0 < d → rem < d → n = rem + d * k → n / d = k ∧ n % d = rem := by
    intro n d k rem hd hrem hn
    subst hn
    exact ⟨by rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hrem, Nat.zero_add],
           by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]⟩
  by_cases hinc : (r - ((r.toUInt64 * 8200) >>> 32).toUInt32 * 523776).toNat ≥ (523776 : UInt32).toNat
  · rw [ite_eq_left hinc]
    have hinc' : r.toNat - ((r.toNat * 8200) / 2^32) * 523776 ≥ 523776 := by rw [← hrem0]; exact hinc
    have hdu := hdiv_unique r.toNat 523776 ((r.toNat * 8200) / 2^32 + 1)
      (r.toNat - ((r.toNat * 8200) / 2^32) * 523776 - 523776) (by decide)
      (by have := hb.2; omega)
      (by have := hb.1; rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 523776]; omega)
    constructor
    · rw [UInt32.toNat_add, hq0]
      change ((r.toNat * 8200) / 2^32 + 1) % 2^32 = r.toNat / 523776
      rw [Nat.mod_eq_of_lt (by omega), hdu.1]
    · rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by
        rw [show ((1 : UInt32) * 523776).toNat = 523776 by decide]; exact hinc)), hrem0,
        show ((1 : UInt32) * 523776).toNat = 523776 by decide]
      change _ = r.toNat % 523776
      exact hdu.2.symm
  · rw [ite_eq_right hinc]
    have hlt : r.toNat - ((r.toNat * 8200) / 2^32) * 523776 < 523776 := by
      have : (r - ((r.toUInt64 * 8200) >>> 32).toUInt32 * 523776).toNat < 523776 := by
        change _ < (523776 : UInt32).toNat; omega
      rwa [hrem0] at this
    have hdu := hdiv_unique r.toNat 523776 ((r.toNat * 8200) / 2^32)
      (r.toNat - ((r.toNat * 8200) / 2^32) * 523776) (by decide) hlt
      (by have := hb.1; rw [Nat.mul_comm 523776]; omega)
    constructor
    · rw [UInt32.toNat_add, hq0]
      change ((r.toNat * 8200) / 2^32 + 0) % 2^32 = r.toNat / 523776
      rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), hdu.1]
    · rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by
        rw [show ((0 : UInt32) * 523776).toNat = 0 by decide]; exact Nat.zero_le _)), hrem0,
        show ((0 : UInt32) * 523776).toNat = 0 by decide, Nat.sub_zero]
      change _ = r.toNat % 523776
      exact hdu.2.symm

private theorem decompose_eq_math (r : UInt32) (hr : r.toNat < q) :
    let (r1, r0) := decompose r
    r1.toNat < 16 ∧ r0.toNat < q ∧
    -(gamma2Val : Int) ≤ centeredVal r0.toNat ∧
    (r1.toNat ≠ 0 → -(gamma2Val : Int) < centeredVal r0.toNat) ∧
    centeredVal r0.toNat ≤ (gamma2Val : Int) ∧
    ((r1.toNat : Int) * (twoGamma2Val : Int) + centeredVal r0.toNat - (r.toNat : Int)) % (q : Int) = 0 := by
  unfold decompose centeredVal
  dsimp only
  have hd := divTwoGamma2_eq r hr
  let qN := r.toNat / twoGamma2Val
  let tN := r.toNat % twoGamma2Val
  have hq : q = 8380417 := rfl
  have hg2 : gamma2Val = 261888 := rfl
  have h2g2 : twoGamma2Val = 523776 := rfl
  have hqN_le : qN ≤ 16 := by
    have : r.toNat / 523776 ≤ 16 := by omega
    simpa [qN, h2g2] using this
  have htN_lt : tN < 523776 := by
    have : r.toNat % 523776 < 523776 := Nat.mod_lt _ (by decide)
    simpa [tN, h2g2] using this
  have hdm : qN * 523776 + tN = r.toNat := by
    have := Nat.div_add_mod r.toNat 523776
    rw [Nat.mul_comm] at this
    simpa [qN, tN, h2g2] using this
  rw [ctGtU32_eq (divTwoGamma2 r).2 261888 (by omega) (by decide)]
  by_cases hgt : tN > 261888
  · have hcond : (divTwoGamma2 r).2.toNat > (261888 : UInt32).toNat := by
      rw [hd.2, show (261888 : UInt32).toNat = 261888 from rfl]; exact hgt
    rw [ite_eq_left hcond, ctSelectU32_one]
    have hr1Adj : ((divTwoGamma2 r).1 + 1).toNat = qN + 1 := by
      rw [UInt32.toNat_add, hd.1]; change (qN + 1) % 2^32 = _; omega
    have hr0Base : (qU32 + (divTwoGamma2 r).2 - 523776).toNat = q + tN - 523776 := by
      have ha : (qU32 + (divTwoGamma2 r).2).toNat = q + tN := by
        rw [UInt32.toNat_add, hd.2]; change (8380417 + tN) % 2^32 = _; omega
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [ha]; change 523776 ≤ _; omega)),
          ha, show (523776 : UInt32).toNat = 523776 from rfl]
    rw [ctEqU32_eq ((divTwoGamma2 r).1 + 1) 16]
    by_cases htop : qN + 1 = 16
    · have heq : (divTwoGamma2 r).1 + 1 = 16 := UInt32.toNat_inj.mp (by rw [hr1Adj, htop]; rfl)
      rw [ite_eq_left heq, ctSelectU32_one, ctSelectU32_one]
      have hsub := subModQ_eq_mod (qU32 + (divTwoGamma2 r).2 - 523776) 1 (by omega) (by decide)
      rw [hr0Base, show (1 : UInt32).toNat = 1 from rfl] at hsub
      rw [hsub, show (0 : UInt32).toNat = 0 from rfl, hq, hg2, h2g2]
      have hmod : (8380417 + tN - 523776 + 8380417 - 1) % 8380417 = 8380417 + tN - 523776 - 1 := by
        have hsum : 8380417 + tN - 523776 + 8380417 - 1 = (8380417 + tN - 523776 - 1) + 8380417 := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hnot_le : ¬(8380417 + tN - 523776 - 1 ≤ 8380417 / 2) := by omega
      rw [ite_eq_right hnot_le]
      refine ⟨by decide, by omega, by omega, fun hne => (hne rfl).elim, by omega, Int.emod_eq_zero_of_dvd ⟨-1, by omega⟩⟩
    · have hne : (divTwoGamma2 r).1 + 1 ≠ 16 := fun h => htop (by rw [← hr1Adj, h]; rfl)
      rw [ite_eq_right hne, ctSelectU32_zero, ctSelectU32_zero, hr1Adj, hr0Base, hq, hg2, h2g2]
      have hnot_le : ¬(8380417 + tN - 523776 ≤ 8380417 / 2) := by omega
      rw [ite_eq_right hnot_le]
      refine ⟨by omega, by omega, by omega, fun _ => by omega, by omega, Int.emod_eq_zero_of_dvd ⟨0, by omega⟩⟩
  · have hcond : ¬((divTwoGamma2 r).2.toNat > (261888 : UInt32).toNat) := by
      rw [hd.2, show (261888 : UInt32).toNat = 261888 from rfl]; exact hgt
    rw [ite_eq_right hcond, ctSelectU32_zero]
    have hr1Adj : ((divTwoGamma2 r).1 + 0).toNat = qN := by
      rw [UInt32.toNat_add, hd.1]; change (qN + 0) % 2^32 = _; omega
    rw [ctEqU32_eq ((divTwoGamma2 r).1 + 0) 16]
    by_cases htop : qN = 16
    · have heq : (divTwoGamma2 r).1 + 0 = 16 := UInt32.toNat_inj.mp (by rw [hr1Adj, htop]; rfl)
      rw [ite_eq_left heq, ctSelectU32_one, ctSelectU32_one]
      have hsub := subModQ_eq_mod (divTwoGamma2 r).2 1 (by omega) (by decide)
      rw [hd.2, show (1 : UInt32).toNat = 1 from rfl] at hsub
      rw [hsub, show (0 : UInt32).toNat = 0 from rfl, hq, hg2, h2g2]
      have ht0 : tN = 0 := by omega
      have ht_eq : r.toNat % 523776 = 0 := by simpa [tN, h2g2] using ht0
      rw [ht_eq]
      have hm1 : (0 + 8380417 - 1) % 8380417 = 8380416 := by decide
      rw [hm1]
      have hnot_le : ¬(8380416 ≤ 8380417 / 2) := by decide
      rw [ite_eq_right hnot_le]
      refine ⟨by decide, by decide, by decide, fun hne => (hne rfl).elim, by decide, Int.emod_eq_zero_of_dvd ⟨-1, by omega⟩⟩
    · have hne : (divTwoGamma2 r).1 + 0 ≠ 16 := fun h => htop (by rw [← hr1Adj, h]; rfl)
      rw [ite_eq_right hne, ctSelectU32_zero, ctSelectU32_zero, hr1Adj, hd.2, hq, hg2, h2g2]
      have ht_def : r.toNat % 523776 = tN := by simp [tN, h2g2]
      rw [ht_def]
      have hle : tN ≤ 8380417 / 2 := by omega
      rw [ite_eq_left hle]
      refine ⟨by omega, by omega, by omega, fun _ => by omega, by omega, Int.emod_eq_zero_of_dvd ⟨0, by omega⟩⟩

theorem decompose_spec (r : UInt32) (hr : r.toNat < q) :
    let (r1, r0) := decompose r
    r1.toNat < 16 ∧
    -(gamma2Val : Int) ≤ centeredVal r0.toNat ∧
    centeredVal r0.toNat ≤ (gamma2Val : Int) ∧
    ((r1.toNat : Int) * (twoGamma2Val : Int) + centeredVal r0.toNat - (r.toNat : Int)) % (q : Int) = 0 := by
  have h := decompose_eq_math r hr
  generalize hde : decompose r = pr at h ⊢
  rcases pr with ⟨r1, r0⟩
  dsimp only at h ⊢
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Exact FIPS 204 `UseHint(MakeHint(z, r), r) = HighBits(r + z)` for every `r < q`
    and every `z < q` with `|centeredVal z| ≤ γ2`. -/
theorem useHint_makeHint (r z : UInt32) (hr : r.toNat < q) (hz : z.toNat < q)
    (hzBnd : -(gamma2Val : Int) ≤ centeredVal z.toNat ∧ centeredVal z.toNat ≤ (gamma2Val : Int)) :
    useHint (makeHint z r) r = highBits (addModQ r z) := by
  have hq : q = 8380417 := rfl
  have hg2 : gamma2Val = 261888 := rfl
  have h2g2 : twoGamma2Val = 523776 := rfl
  have hd_r := decompose_eq_math r hr
  have hsum_lt := addModQ_lt r z hr hz
  have hsum_eq := addModQ_eq_mod r z hr hz
  have hd_rz := decompose_eq_math (addModQ r z) hsum_lt
  unfold useHint makeHint highBits
  generalize hr_eq : decompose r = pr at hd_r ⊢
  rcases pr with ⟨r1, r0⟩
  generalize hrz_eq : decompose (addModQ r z) = pv at hd_rz ⊢
  rcases pv with ⟨v1, v0⟩
  dsimp only at hd_r hd_rz ⊢
  have hr1_lt : r1.toNat < 16 := hd_r.1
  have hv1_lt : v1.toNat < 16 := hd_rz.1
  have hr0_lt : r0.toNat < q := hd_r.2.1
  have hd_r_b1 := hd_r.2.2.1
  have hd_r_b2 := hd_r.2.2.2.2.1
  have hd_r_mod := hd_r.2.2.2.2.2
  have hd_rz_b1 := hd_rz.2.2.1
  have hd_rz_gt := hd_rz.2.2.2.1
  have hd_rz_b2 := hd_rz.2.2.2.2.1
  have hd_rz_mod := hd_rz.2.2.2.2.2
  rw [ctEqU32_eq r1 v1]
  by_cases heq : r1 = v1
  · rw [ite_eq_left heq]
    have h0 : ((1 : UInt32) ^^^ 1) &&& 1 = 0 := by decide
    rw [h0, ctSelectU32_zero, heq]
  · rw [ite_eq_right heq]
    have h1 : ((0 : UInt32) ^^^ 1) &&& 1 = 1 := by decide
    rw [h1, ctSelectU32_one]
    have hr1_ne : r1.toNat ≠ v1.toNat := fun h => heq (UInt32.toNat_inj.mp h)
    have hr0_pos_eq :
        (ctGtU32 r0 0 &&& (ctGtU32 r0 4190208 ^^^ 1)) =
          if centeredVal r0.toNat > 0 then 1 else 0 := by
      rw [ctGtU32_eq r0 0 (by omega) (by decide), ctGtU32_eq r0 4190208 (by omega) (by decide),
          show (0 : UInt32).toNat = 0 from rfl,
          show (4190208 : UInt32).toNat = 4190208 from rfl]
      unfold centeredVal
      by_cases hgt0 : r0.toNat > 0
      · by_cases hgtH : r0.toNat > 4190208
        · have hn : ¬((if r0.toNat ≤ q / 2 then (r0.toNat : Int) else (r0.toNat : Int) - q) > 0) := by omega
          rw [ite_eq_left hgt0, ite_eq_left hgtH, ite_eq_right hn]; decide
        · have hp : (if r0.toNat ≤ q / 2 then (r0.toNat : Int) else (r0.toNat : Int) - q) > 0 := by omega
          rw [ite_eq_left hgt0, ite_eq_right hgtH, ite_eq_left hp]; decide
      · have hn : ¬((if r0.toNat ≤ q / 2 then (r0.toNat : Int) else (r0.toNat : Int) - q) > 0) := by omega
        rw [ite_eq_right hgt0, ite_eq_right hn]
        have hgtH : ¬(r0.toNat > 4190208) := by omega
        rw [ite_eq_right hgtH]; decide
    have hup_nat : ((r1 + 1) &&& 15).toNat = (r1.toNat + 1) % 16 := by
      rw [UInt32.toNat_and, UInt32.toNat_add]
      change ((r1.toNat + 1) % 2^32) &&& (2^4 - 1) = (r1.toNat + 1) % 2^4
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    have hdn_nat : ((r1 + 15) &&& 15).toNat = (r1.toNat + 15) % 16 := by
      rw [UInt32.toNat_and, UInt32.toNat_add]
      change ((r1.toNat + 15) % 2^32) &&& (2^4 - 1) = (r1.toNat + 15) % 2^4
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hr0_pos_eq]
    have hcv_mod : ∀ u : Nat, (centeredVal u - (u : Int)) % 8380417 = 0 := fun u => by
      unfold centeredVal; rw [hq]
      by_cases hle : u ≤ 8380417 / 2
      · rw [ite_eq_left hle]; exact Int.emod_eq_zero_of_dvd ⟨0, by omega⟩
      · rw [ite_eq_right hle]; exact Int.emod_eq_zero_of_dvd ⟨-1, by omega⟩
    let r0c : Int := centeredVal r0.toNat
    let v0c : Int := centeredVal v0.toNat
    let zc  : Int := centeredVal z.toNat
    have hr0_b : -261888 ≤ r0c ∧ r0c ≤ 261888 := by
      have hb1 := hd_r_b1; have hb2 := hd_r_b2; rw [hg2] at hb1 hb2; exact ⟨hb1, hb2⟩
    have hv0_b : -261888 ≤ v0c ∧ v0c ≤ 261888 := by
      have hb1 := hd_rz_b1; have hb2 := hd_rz_b2; rw [hg2] at hb1 hb2; exact ⟨hb1, hb2⟩
    have hz_b  : -261888 ≤ zc  ∧ zc  ≤ 261888 := by
      have hb1 := hzBnd.1; have hb2 := hzBnd.2; rw [hg2] at hb1 hb2; exact ⟨hb1, hb2⟩
    have hdiff_mod :
        (((v1.toNat : Int) - (r1.toNat : Int)) * 523776 - (r0c + zc - v0c)) % 8380417 = 0 := by
      rw [hq, h2g2] at hd_r_mod hd_rz_mod
      rw [hq] at hsum_eq
      rcases Int.dvd_of_emod_eq_zero hd_r_mod with ⟨k1, hk1⟩
      rcases Int.dvd_of_emod_eq_zero hd_rz_mod with ⟨k2, hk2⟩
      rcases Int.dvd_of_emod_eq_zero (hcv_mod z.toNat) with ⟨kz, hkz⟩
      have hsum_int : ((addModQ r z).toNat : Int) = (r.toNat : Int) + (z.toNat : Int) -
          (if r.toNat + z.toNat < 8380417 then 0 else 8380417) := by
        rw [hsum_eq]
        by_cases hlt : r.toNat + z.toNat < 8380417
        · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]; omega
        · rw [ite_eq_right hlt]
          have hsub : (r.toNat + z.toNat) % 8380417 = r.toNat + z.toNat - 8380417 := by
            have : (r.toNat + z.toNat) % 8380417 = ((r.toNat + z.toNat - 8380417) + 8380417) % 8380417 := by
              rw [Nat.sub_add_cancel (by omega : 8380417 ≤ r.toNat + z.toNat)]
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]; omega
      apply Int.emod_eq_zero_of_dvd
      change (v1.toNat : Int) * 523776 + v0c - (addModQ r z).toNat = 8380417 * k2 at hk2
      change (r1.toNat : Int) * 523776 + r0c - r.toNat = 8380417 * k1 at hk1
      change zc - z.toNat = 8380417 * kz at hkz
      by_cases hlt : r.toNat + z.toNat < 8380417
      · rw [ite_eq_left hlt] at hsum_int
        exact ⟨k2 - k1 - kz, by omega⟩
      · rw [ite_eq_right hlt] at hsum_int
        exact ⟨k2 - k1 - 1 - kz, by omega⟩
    rcases Int.dvd_of_emod_eq_zero hdiff_mod with ⟨km, hkm⟩
    change ctSelectU32 (if r0c > 0 then 1 else 0) ((r1 + 1) &&& 15) ((r1 + 15) &&& 15) = v1
    have hv0_strict : v1.toNat ≠ 0 → -261888 < v0c := fun hne => by
      have := hd_rz_gt hne; rw [hg2] at this; exact this
    by_cases hpos : r0c > 0
    · rw [ite_eq_left hpos, ctSelectU32_one]
      apply UInt32.toNat_inj.mp
      rw [hup_nat]
      have hkm_cases : km = -1 ∨ km = 0 := by omega
      rcases hkm_cases with rfl | rfl <;> omega
    · rw [ite_eq_right hpos, ctSelectU32_zero]
      apply UInt32.toNat_inj.mp
      rw [hdn_nat]
      have hkm_cases : km = 0 ∨ km = 1 := by omega
      rcases hkm_cases with rfl | rfl
      · have hsum_lt_523776 : r0c + zc - v0c < 523776 := by
          by_cases hv0_z : v1.toNat = 0
          · omega
          · have := hv0_strict hv0_z; omega
        omega
      · omega

end Cryptix.CertiMLDSA.Ntt
