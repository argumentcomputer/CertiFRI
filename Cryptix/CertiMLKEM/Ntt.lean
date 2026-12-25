/-
  NIST FIPS 203 (ML-KEM) branchless arithmetic in `ℤ_3329`, 128-point
  Number Theoretic Transform (`NTT` / `NTT^{-1}`), `BaseCaseMultiply`,
  `MultiplyNTTs`, and formal correctness proofs (`barrettReduce_modEq`,
  `barrettReduce_lt`, `ntt_intt_roundtrip`).

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

public import Cryptix.CertiMLKEM.Params

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiMLKEM.Ntt

open Cryptix.CertiMLKEM

/-- Polynomial in `ℤ_q[X] / (X^256 + 1)` represented as 256 canonical `UInt32` coefficients
    in `[0, 3328]`. -/
abbrev Poly := Array UInt32

/-- Zero polynomial of length 256. -/
def Poly.zero : Poly := Array.replicate 256 0

@[inline] def Poly.coeff (p : Poly) (i : Nat) : UInt32 :=
  if h : i < p.size then p[i]'h else 0

/-- Canonical validity predicate: length `256` and every coefficient `< 3329`. -/
def Poly.IsCanonical (p : Poly) : Prop :=
  p.size = 256 ∧ ∀ i, (hi : i < 256) → (Poly.coeff p i).toNat < q

/-! ## Branchless Modular Arithmetic (`q = 3329`) -/

/-- Branchless conditional subtraction of `q = 3329`: maps `[0, 2q - 1]` to `[0, q - 1]`. -/
@[inline] def condSubQ (a : UInt32) : UInt32 :=
  let d := a - qU32
  let mask := (0 : UInt32) - (d >>> 31)
  d + (mask &&& qU32)

/-- Branchless addition modulo `3329` (inputs in `[0, 3328]`). -/
@[inline] def addModQ (a b : UInt32) : UInt32 :=
  condSubQ (a + b)

/-- Branchless subtraction modulo `3329` (inputs in `[0, 3328]`). -/
@[inline] def subModQ (a b : UInt32) : UInt32 :=
  condSubQ (a + qU32 - b)

/-- Branchless negation modulo `3329` (input in `[0, 3328]`). -/
@[inline] def negModQ (a : UInt32) : UInt32 :=
  subModQ 0 a

/-- Branchless Barrett reduction modulo `3329` using `m = ⌊2^26 / 3329⌋ = 20158`.
    Exact for all `a < 2^26 = 67108864` (covers `3328 * 3328 = 11075584`). -/
@[inline] def barrettReduce (a : UInt32) : UInt32 :=
  let t := ((a.toUInt64 * barrettM) >>> barrettShift).toUInt32
  condSubQ (a - t * qU32)

/-- Branchless multiplication modulo `3329` (inputs in `[0, 3328]`). -/
@[inline] def mulModQ (a b : UInt32) : UInt32 :=
  barrettReduce (a * b)

/-! ### Formal Arithmetic Proofs -/

private theorem condSubQ_toNat (a : Nat) (ha : a < 2 * q) :
    (condSubQ (UInt32.ofNat a)).toNat = a % q := by
  have hq : q = 3329 := rfl
  unfold condSubQ qU32
  dsimp only
  by_cases hlt : a < 3329
  · have hsub : (UInt32.ofNat a - 3329).toNat = 2^32 + a - 3329 := by
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat]
      change (2^32 - 3329 + a % 2^32) % 2^32 = _; omega
    have hshift : ((UInt32.ofNat a - 3329) >>> 31).toNat = 1 := by
      rw [UInt32.toNat_shiftRight, hsub]
      change (2^32 + a - 3329) >>> 31 = 1
      rw [Nat.shiftRight_eq_div_pow]; omega
    have hmask : (0 : UInt32) - (UInt32.ofNat a - 3329) >>> 31 = 0xFFFFFFFF := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, hshift]; decide
    rw [hmask, UInt32.toNat_add, hsub]
    have hand : ((0xFFFFFFFF : UInt32) &&& 3329).toNat = 3329 := by decide
    rw [hand, show 2^32 + a - 3329 + 3329 = a + 2^32 by omega, Nat.add_mod_right]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · have hsub : (UInt32.ofNat a - 3329).toNat = a - 3329 := by
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat]
      change (2^32 - 3329 + a % 2^32) % 2^32 = _; omega
    have hshift : ((UInt32.ofNat a - 3329) >>> 31).toNat = 0 := by
      rw [UInt32.toNat_shiftRight, hsub]
      change (a - 3329) >>> 31 = 0
      rw [Nat.shiftRight_eq_div_pow]; omega
    have hmask : (0 : UInt32) - (UInt32.ofNat a - 3329) >>> 31 = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, hshift]; decide
    rw [hmask, UInt32.toNat_add, hsub]
    have hand : ((0 : UInt32) &&& 3329).toNat = 0 := by decide
    rw [hand, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    rw [hq]
    have hdecomp : a = (a - 3329) + 3329 := by omega
    calc a - 3329 = (a - 3329) % 3329 := (Nat.mod_eq_of_lt (by omega)).symm
      _ = ((a - 3329) + 3329) % 3329 := (Nat.add_mod_right _ _).symm
      _ = a % 3329 := by rw [← hdecomp]

theorem condSubQ_eq_mod (a : UInt32) (ha : a.toNat < 2 * q) :
    (condSubQ a).toNat = a.toNat % q := by
  simpa [UInt32.ofNat_toNat] using condSubQ_toNat a.toNat ha

theorem addModQ_eq_mod (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (addModQ a b).toNat = (a.toNat + b.toNat) % q := by
  unfold addModQ
  have hq : q = 3329 := rfl
  have hsum : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt32.toNat_add]; omega
  rw [condSubQ_eq_mod (a + b) (by rw [hsum]; omega), hsum]

theorem subModQ_eq_mod (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (subModQ a b).toNat = (a.toNat + q - b.toNat) % q := by
  unfold subModQ
  have hq : q = 3329 := rfl
  have hval : (a + qU32 - b).toNat = a.toNat + q - b.toNat := by
    have hadd : (a + qU32).toNat = a.toNat + q := by
      rw [UInt32.toNat_add]
      change (a.toNat + 3329) % 2^32 = a.toNat + 3329; omega
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hadd]; omega)), hadd]
  rw [condSubQ_eq_mod (a + qU32 - b) (by rw [hval]; omega), hval]

private theorem barrett_nat_bound (a : Nat) (ha : a < 67108864) :
    let k := (a * 20158) / 67108864
    k * 3329 ≤ a ∧ a - k * 3329 < 6658 := by
  intro k
  constructor
  · have h1 : k * 67108864 ≤ a * 20158 := Nat.div_mul_le_self (a * 20158) 67108864
    have h2 : (k * 3329) * 67108864 ≤ a * 67108864 := by
      calc (k * 3329) * 67108864 = (k * 67108864) * 3329 := by ac_rfl
        _ ≤ (a * 20158) * 3329 := Nat.mul_le_mul_right 3329 h1
        _ = a * (20158 * 3329) := by ac_rfl
        _ ≤ a * 67108864 := Nat.mul_le_mul_left a (by decide)
    exact Nat.le_of_mul_le_mul_right h2 (by decide)
  · have h1 : a * 20158 < (k + 1) * 67108864 := by
      have hd := Nat.div_add_mod (a * 20158) 67108864
      have hm := Nat.mod_lt (a * 20158) (by decide : 0 < 67108864)
      have hc : (k + 1) * 67108864 = 67108864 * k + 67108864 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have h2 : a * 67108864 < ((k + 2) * 3329) * 67108864 := by
      have hconst : (67108864 : Nat) = 20158 * 3329 + 2882 := by decide
      calc a * 67108864 = a * (20158 * 3329 + 2882) := by rw [hconst]
        _ = (a * 20158) * 3329 + a * 2882 := by rw [Nat.mul_add, Nat.mul_assoc]
        _ < (k + 1) * 67108864 * 3329 + 67108864 * 2882 :=
            Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right h1 (by decide))
              (Nat.mul_lt_mul_of_pos_right ha (by decide))
        _ < (k + 1) * 67108864 * 3329 + 67108864 * 3329 :=
            Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by decide : 2882 < 3329) (by decide : 0 < 67108864)) _
        _ = ((k + 2) * 3329) * 67108864 := by
            rw [Nat.add_mul (k + 1) 1 3329, Nat.one_mul,
                Nat.add_mul ((k + 1) * 3329) 3329 67108864,
                Nat.mul_comm 67108864 3329,
                Nat.mul_right_comm (k + 1) 67108864 3329]
    have hlt : a < (k + 2) * 3329 := Nat.lt_of_mul_lt_mul_right h2
    have hmul : (k + 2) * 3329 = k * 3329 + 6658 := by rw [Nat.add_mul]
    omega

theorem barrettReduce_modEq (a : UInt32) (ha : a.toNat < 67108864) :
    (barrettReduce a).toNat = a.toNat % q := by
  unfold barrettReduce barrettM barrettShift qU32
  dsimp only
  have hq : q = 3329 := rfl
  have ht_mul : (a.toUInt64 * 20158).toNat = a.toNat * 20158 := by
    rw [UInt64.toNat_mul, UInt32.toNat_toUInt64]
    have h20158 : (20158 : UInt64).toNat = 20158 := rfl
    rw [h20158]
    exact Nat.mod_eq_of_lt (by omega)
  have ht_nat : ((a.toUInt64 * 20158) >>> 26).toUInt32.toNat = (a.toNat * 20158) / 67108864 := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, ht_mul]
    have h26 : (26 : UInt64).toNat % 64 = 26 := rfl
    rw [h26, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by
      have h1 : a.toNat * 20158 < 67108864 * 2^32 := by
        calc a.toNat * 20158 ≤ 67108863 * 20158 := Nat.mul_le_mul_right 20158 (by omega)
          _ < 67108864 * 2^32 := by decide
      exact Nat.div_lt_of_lt_mul h1)
  have hb := barrett_nat_bound a.toNat ha
  have hle : ((a.toNat * 20158) / 67108864) * 3329 ≤ a.toNat := hb.1
  have hlt2q : a.toNat - ((a.toNat * 20158) / 67108864) * 3329 < 2 * q := hb.2
  have hmul32 : (((a.toUInt64 * 20158) >>> 26).toUInt32 * 3329).toNat =
      ((a.toNat * 20158) / 67108864) * 3329 := by
    rw [UInt32.toNat_mul, ht_nat]
    have h3329 : (3329 : UInt32).toNat = 3329 := rfl
    rw [h3329]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle (Nat.lt_trans ha (by decide)))
  have hsub : (a - ((a.toUInt64 * 20158) >>> 26).toUInt32 * 3329).toNat =
      a.toNat - ((a.toNat * 20158) / 67108864) * 3329 := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hmul32]; exact hle)), hmul32]
  rw [condSubQ_eq_mod _ (by rw [hsub]; exact hlt2q), hsub, hq]
  have hdecomp : a.toNat =
      (a.toNat - ((a.toNat * 20158) / 67108864) * 3329) +
        3329 * ((a.toNat * 20158) / 67108864) := by
    rw [Nat.mul_comm 3329]; exact (Nat.sub_add_cancel hle).symm
  calc (a.toNat - ((a.toNat * 20158) / 67108864) * 3329) % 3329
      = ((a.toNat - ((a.toNat * 20158) / 67108864) * 3329) + 3329 * ((a.toNat * 20158) / 67108864)) % 3329 :=
        (Nat.add_mul_mod_self_left _ _ _).symm
    _ = a.toNat % 3329 := by rw [← hdecomp]

theorem barrettReduce_lt (a : UInt32) (ha : a.toNat < 67108864) :
    (barrettReduce a).toNat < q := by
  rw [barrettReduce_modEq a ha]
  exact Nat.mod_lt _ (by decide)

theorem mulModQ_eq_mod (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (mulModQ a b).toNat = (a.toNat * b.toNat) % q := by
  unfold mulModQ
  have hprod : a.toNat * b.toNat < 67108864 := by
    have hq : q = 3329 := rfl
    calc a.toNat * b.toNat ≤ 3328 * 3328 := Nat.mul_le_mul (by omega) (by omega)
      _ < 67108864 := by decide
  have hmul : (a * b).toNat = a.toNat * b.toNat := by
    rw [UInt32.toNat_mul]; exact Nat.mod_eq_of_lt (Nat.lt_trans hprod (by decide))
  rw [barrettReduce_modEq (a * b) (by rw [hmul]; exact hprod), hmul]

theorem addModQ_lt (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (addModQ a b).toNat < q := by
  rw [addModQ_eq_mod a b ha hb]; exact Nat.mod_lt _ (by decide)

theorem subModQ_lt (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (subModQ a b).toNat < q := by
  rw [subModQ_eq_mod a b ha hb]; exact Nat.mod_lt _ (by decide)

theorem mulModQ_lt (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (mulModQ a b).toNat < q := by
  rw [mulModQ_eq_mod a b ha hb]; exact Nat.mod_lt _ (by decide)

/-! ## Twiddle Factors (`BitRev_7` & Powers of `ζ = 17`) -/

/-- 7-bit reversal `BitRev_7(x)` for `x ∈ [0, 127]`. Branchless. -/
@[inline] def bitRev7 (x : Nat) : Nat :=
  (((x >>> 0) &&& 1) * 64) +
  (((x >>> 1) &&& 1) * 32) +
  (((x >>> 2) &&& 1) * 16) +
  (((x >>> 3) &&& 1) * 8) +
  (((x >>> 4) &&& 1) * 4) +
  (((x >>> 5) &&& 1) * 2) +
  (((x >>> 6) &&& 1))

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
    have hsub_eq : 2 ^ n - 1 - m = 2 ^ n - (1 + m) := by omega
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
    have hr_lt : m % 2 ^ k + (2 ^ n - 1 - m) % 2 ^ k < 2 * 2 ^ k := by omega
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

private theorem bitRev7_eq_nat (x : Nat) :
    bitRev7 x =
      (x % 2) * 64 + ((x / 2) % 2) * 32 + ((x / 4) % 2) * 16 +
      ((x / 8) % 2) * 8 + ((x / 16) % 2) * 4 + ((x / 32) % 2) * 2 + ((x / 64) % 2) := by
  unfold bitRev7
  simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  simp only [Nat.pow_zero, Nat.div_one, show 2^1 = 2 from rfl, show 2^2 = 4 from rfl,
    show 2^3 = 8 from rfl, show 2^4 = 16 from rfl, show 2^5 = 32 from rfl, show 2^6 = 64 from rfl]

private theorem bitRev7_lt (x : Nat) : bitRev7 x < 128 := by
  rw [bitRev7_eq_nat]; omega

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

private theorem bitRev7_pair_sum (s m : Nat) (hs : s < 7) (hm : m < 2 ^ s) :
    bitRev7 (2 ^ s + m) + bitRev7 (2 ^ (s + 1) - 1 - m) = 128 := by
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
  have b4 := bpair 4; have b5 := bpair 5; have b6 := bpair 6
  simp only [Nat.pow_zero, Nat.div_one, show 2^1 = 2 from rfl, show 2^2 = 4 from rfl,
    show 2^3 = 8 from rfl, show 2^4 = 16 from rfl, show 2^5 = 32 from rfl, show 2^6 = 64 from rfl]
    at b0 b1 b2 b3 b4 b5 b6
  rw [hy, bitRev7_eq_nat, bitRev7_eq_nat]
  have hgrp :
      ((2 ^ s + m) % 2) * 64 + ((2 ^ s + m) / 2 % 2) * 32 + ((2 ^ s + m) / 4 % 2) * 16 +
      ((2 ^ s + m) / 8 % 2) * 8 + ((2 ^ s + m) / 16 % 2) * 4 + ((2 ^ s + m) / 32 % 2) * 2 +
      ((2 ^ s + m) / 64 % 2) +
      (((2 ^ s + (2 ^ s - 1 - m)) % 2) * 64 + ((2 ^ s + (2 ^ s - 1 - m)) / 2 % 2) * 32 +
       ((2 ^ s + (2 ^ s - 1 - m)) / 4 % 2) * 16 + ((2 ^ s + (2 ^ s - 1 - m)) / 8 % 2) * 8 +
       ((2 ^ s + (2 ^ s - 1 - m)) / 16 % 2) * 4 + ((2 ^ s + (2 ^ s - 1 - m)) / 32 % 2) * 2 +
       ((2 ^ s + (2 ^ s - 1 - m)) / 64 % 2)) =
      ((2 ^ s + m) % 2 + (2 ^ s + (2 ^ s - 1 - m)) % 2) * 64 +
      ((2 ^ s + m) / 2 % 2 + (2 ^ s + (2 ^ s - 1 - m)) / 2 % 2) * 32 +
      ((2 ^ s + m) / 4 % 2 + (2 ^ s + (2 ^ s - 1 - m)) / 4 % 2) * 16 +
      ((2 ^ s + m) / 8 % 2 + (2 ^ s + (2 ^ s - 1 - m)) / 8 % 2) * 8 +
      ((2 ^ s + m) / 16 % 2 + (2 ^ s + (2 ^ s - 1 - m)) / 16 % 2) * 4 +
      ((2 ^ s + m) / 32 % 2 + (2 ^ s + (2 ^ s - 1 - m)) / 32 % 2) * 2 +
      ((2 ^ s + m) / 64 % 2 + (2 ^ s + (2 ^ s - 1 - m)) / 64 % 2) := by
    simp only [Nat.add_mul]; ac_rfl
  rw [hgrp, b0, b1, b2, b3, b4, b5, b6]
  match s with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide

/-- Fast binary modular exponentiation `base^exp mod 3329` with explicit bit budget `fuel`. -/
def powModQFuel (base : UInt32) (e : Nat) : Nat → UInt32
  | 0 => 1
  | fuel + 1 =>
    let half := powModQFuel (mulModQ base base) (e / 2) fuel
    if e % 2 == 1 then mulModQ base half else half

/-- Modular exponentiation `base^exp mod 3329` for `exp < 2^9 = 512`. -/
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

/-- Precomputed table `zetas[i] = 17^{BitRev_7(i)} mod 3329` for `i ∈ [0, 127]`. -/
def zetas : Array UInt32 :=
  Array.ofFn (n := 128) fun i => powModQ 17 (bitRev7 i.val)

/-- Precomputed base-case multiplication twists `gammas[i] = 17^{2 * BitRev_7(i) + 1} mod 3329`. -/
def gammas : Array UInt32 :=
  Array.ofFn (n := 128) fun i => powModQ 17 (2 * bitRev7 i.val + 1)

private theorem zetas_size : zetas.size = 128 := by simp [zetas]

private theorem zeta_table_lt (i : Nat) (hi : i < 128) :
    (zetas[i]'(by rw [zetas_size]; exact hi)).toNat < q := by
  simp only [zetas, Array.getElem_ofFn]
  have hb := bitRev7_lt i
  rw [powModQ_eq_mod 17 (by decide) _ (by omega)]
  exact Nat.mod_lt _ (by decide)

private theorem zeta_or_one_lt (i : Nat) :
    (if h : i < zetas.size then zetas[i]'h else 1).toNat < q := by
  by_cases h : i < zetas.size
  · rw [dite_eq_left h]
    exact zeta_table_lt i (by rwa [← zetas_size])
  · rw [dite_eq_right h]; decide

private theorem sq_mod (a b k : Nat) (h : (a ^ k) % q = b) :
    (a ^ (2 * k)) % q = (b * b) % q := by
  rw [show 2 * k = k + k by omega, Nat.pow_add, Nat.mul_mod, h]

private theorem pow17_128 : (17 ^ 128) % q = 3328 := by
  have h1   : (17 ^ 1) % q = 17     := by decide
  have h2   : (17 ^ 2) % q = 289    := by rw [sq_mod 17 17 1 h1]; decide
  have h4   : (17 ^ 4) % q = 296    := by rw [sq_mod 17 289 2 h2]; decide
  have h8   : (17 ^ 8) % q = 1062   := by rw [sq_mod 17 296 4 h4]; decide
  have h16  : (17 ^ 16) % q = 2642  := by rw [sq_mod 17 1062 8 h8]; decide
  have h32  : (17 ^ 32) % q = 2580  := by rw [sq_mod 17 2642 16 h16]; decide
  have h64  : (17 ^ 64) % q = 1729  := by rw [sq_mod 17 2580 32 h32]; decide
  rw [sq_mod 17 1729 64 h64]; decide

private theorem zeta_pair_mul (s m : Nat) (hs : s < 7) (hm : m < 2 ^ s)
    (h1 : 2 ^ s + m < 128) (h2 : 2 ^ (s + 1) - 1 - m < 128) :
    ((zetas[2 ^ s + m]'(by rw [zetas_size]; exact h1)).toNat *
     (zetas[2 ^ (s + 1) - 1 - m]'(by rw [zetas_size]; exact h2)).toNat) % q = q - 1 := by
  simp only [zetas, Array.getElem_ofFn]
  have hb1 := bitRev7_lt (2 ^ s + m)
  have hb2 := bitRev7_lt (2 ^ (s + 1) - 1 - m)
  rw [powModQ_eq_mod 17 (by decide) _ (by omega), powModQ_eq_mod 17 (by decide) _ (by omega)]
  change (17 ^ bitRev7 (2 ^ s + m) % q * (17 ^ bitRev7 (2 ^ (s + 1) - 1 - m) % q)) % q = q - 1
  rw [← Nat.mul_mod, ← Nat.pow_add, bitRev7_pair_sum s m hs hm]
  exact pow17_128

/-! ## Pure Recursive `NTT` and `NTT^{-1}` (FIPS 203 Algorithms 9 & 10) -/

/-- Execute `rem` butterflies inside a single block `[start, start + 2*len)` for `NTT`. -/
def nttBlock (f : Poly) (start len : Nat) (z : UInt32) : Nat → Poly
  | 0 => f
  | rem + 1 =>
    let j := start + rem
    let u := Poly.coeff f j
    let t := mulModQ z (Poly.coeff f (j + len))
    let f1 := f.set! j (addModQ u t)
    let f2 := f1.set! (j + len) (subModQ u t)
    nttBlock f2 start len z rem

/-- Execute all `blocks` blocks of stage `s` (`len = 2^(7-s)`, `iBase = 2^s`) for `NTT`. -/
def nttStageLoop (f : Poly) (len iBase : Nat) : Nat → Poly
  | 0 => f
  | m + 1 =>
    let fPrev := nttStageLoop f len iBase m
    let start := m * (2 * len)
    let z := if h : iBase + m < zetas.size then zetas[iBase + m]'h else 1
    nttBlock fPrev start len z len

/-- Execute `rem` butterflies inside a single block `[start, start + 2*len)` for `NTT^{-1}`. -/
def inttBlock (f : Poly) (start len : Nat) (z : UInt32) : Nat → Poly
  | 0 => f
  | rem + 1 =>
    let j := start + rem
    let u := Poly.coeff f j
    let v := Poly.coeff f (j + len)
    let f1 := f.set! j (addModQ u v)
    let f2 := f1.set! (j + len) (mulModQ z (subModQ v u))
    inttBlock f2 start len z rem

/-- Execute all `blocks` blocks of stage `s` (`len = 2^(7-s)`, `iTop = 2^(s+1) - 1`) for `NTT^{-1}`. -/
def inttStageLoop (f : Poly) (len iTop : Nat) : Nat → Poly
  | 0 => f
  | m + 1 =>
    let fPrev := inttStageLoop f len iTop m
    let start := m * (2 * len)
    let z := if h : iTop - m < zetas.size then zetas[iTop - m]'h else 1
    inttBlock fPrev start len z len

/-- Scale every coefficient by `inv128 = 3303 mod 3329`. -/
def scaleInv128 (f : Poly) : Poly :=
  Array.ofFn (n := 256) fun i => mulModQ (Poly.coeff f i.val) inv128

/-- FIPS 203 Algorithm 9: forward 128-point `NTT` (7 layers, `len = 128, 64, ..., 2`). -/
def ntt (f : Poly) : Poly :=
  let f0 := nttStageLoop f  128 1  1
  let f1 := nttStageLoop f0 64  2  2
  let f2 := nttStageLoop f1 32  4  4
  let f3 := nttStageLoop f2 16  8  8
  let f4 := nttStageLoop f3 8   16 16
  let f5 := nttStageLoop f4 4   32 32
  nttStageLoop f5 2 64 64

/-- FIPS 203 Algorithm 10: inverse 128-point `NTT^{-1}` (7 layers, `len = 2, 4, ..., 128`, scaled by `3303`). -/
def intt (f : Poly) : Poly :=
  let g0 := inttStageLoop f  2   127 64
  let g1 := inttStageLoop g0 4   63  32
  let g2 := inttStageLoop g1 8   31  16
  let g3 := inttStageLoop g2 16  15  8
  let g4 := inttStageLoop g3 32  7   4
  let g5 := inttStageLoop g4 64  3   2
  let g6 := inttStageLoop g5 128 1   1
  scaleInv128 g6

/-! ### Formal Proof of `ntt_intt_roundtrip` -/

private theorem coeff_set!_eq (p : Poly) (hp : p.size = 256) (idx : Nat) (v : UInt32)
    (hidx : idx < 256) :
    Poly.coeff (p.set! idx v) idx = v := by
  simp [Poly.coeff, Array.set!_eq_setIfInBounds, hp, hidx]

private theorem coeff_set!_ne (p : Poly) (idx k : Nat) (v : UInt32)
    (hne : k ≠ idx) :
    Poly.coeff (p.set! idx v) k = Poly.coeff p k := by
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
        addModQ (Poly.coeff f idx) (mulModQ z (Poly.coeff f (idx + len)))
      else if start + len ≤ idx ∧ idx < start + len + rem then
        subModQ (Poly.coeff f (idx - len)) (mulModQ z (Poly.coeff f idx))
      else Poly.coeff f idx := by
  induction rem generalizing f with
  | zero =>
    unfold nttBlock
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ r ih =>
    unfold nttBlock
    dsimp only
    let u := Poly.coeff f (start + r)
    let t := mulModQ z (Poly.coeff f (start + r + len))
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
        mulModQ z (subModQ (Poly.coeff f idx) (Poly.coeff f (idx - len)))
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
    let f2 := f1.set! (start + r + len) (mulModQ z (subModQ v u))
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

private theorem nttStageLoop_coeff (f : Poly) (hf : f.size = 256) (len iBase blocks : Nat)
    (hlen : 0 < len) (hbnd : blocks * (2 * len) ≤ 256) (idx : Nat) (hidx : idx < 256) :
    Poly.coeff (nttStageLoop f len iBase blocks) idx =
      if idx < blocks * (2 * len) then
        let m := idx / (2 * len)
        let z := if h : iBase + m < zetas.size then zetas[iBase + m]'h else 1
        if idx % (2 * len) < len then
          addModQ (Poly.coeff f idx) (mulModQ z (Poly.coeff f (idx + len)))
        else
          subModQ (Poly.coeff f (idx - len)) (mulModQ z (Poly.coeff f idx))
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
        let z := if h : iTop - m < zetas.size then zetas[iTop - m]'h else 1
        if idx % (2 * len) < len then
          addModQ (Poly.coeff f idx) (Poly.coeff f (idx + len))
        else
          mulModQ z (subModQ (Poly.coeff f idx) (Poly.coeff f (idx - len)))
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
        rw [ih hprevBnd idx hidx, ih hprevBnd (idx - len) (by omega),
            ite_eq_right (by omega : ¬(idx < m * (2 * len))),
            ite_eq_right (by omega : ¬(idx - len < m * (2 * len)))]
      · rw [ite_eq_right hlow, ite_eq_right hhigh, ih hprevBnd idx hidx]
        have heq_iff : (idx < m * (2 * len)) ↔ (idx < (m + 1) * (2 * len)) := by omega
        by_cases hlt : idx < m * (2 * len)
        · rw [ite_eq_left hlt, ite_eq_left (heq_iff.mp hlt)]
        · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (heq_iff.mpr h))]

/-- Scalar multiplication of a canonical polynomial by `c < q`. -/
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

private theorem nttStageLoop_canon (f : Poly) (hf : f.IsCanonical) (len iBase blocks : Nat)
    (hlen : 0 < len) (hbnd : blocks * (2 * len) ≤ 256) :
    (nttStageLoop f len iBase blocks).IsCanonical := by
  refine ⟨by rw [nttStageLoop_size, hf.1], fun idx hidx => ?_⟩
  rw [nttStageLoop_coeff f hf.1 len iBase blocks hlen hbnd idx hidx]
  dsimp only
  by_cases hin : idx < blocks * (2 * len)
  · rw [ite_eq_left hin]
    have hz := zeta_or_one_lt (iBase + idx / (2 * len))
    by_cases hmod : idx % (2 * len) < len
    · rw [ite_eq_left hmod]
      exact addModQ_lt _ _ (hf.2 idx hidx)
        (mulModQ_lt _ _ hz (hf.2 (idx + len) (block_hi_lt len blocks idx hlen hin hbnd hmod)))
    · rw [ite_eq_right hmod]
      exact subModQ_lt _ _ (hf.2 (idx - len) (by omega)) (mulModQ_lt _ _ hz (hf.2 idx hidx))
  · rw [ite_eq_right hin]; exact hf.2 idx hidx

private theorem nat_butterfly_cancel_low (u v z z' : Nat)
    (_hu : u < q) (_hv : v < q) (_hz : z < q) (_hz' : z' < q) :
    ((u + (z * v) % q) % q + (u + q - (z * v) % q) % q) % q = (2 * u) % q := by
  rw [Nat.add_mod ((u + (z * v) % q) % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q),
      Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.add_mod]
  have ht : (z * v) % q < q := Nat.mod_lt _ (by decide)
  have heq : (u + (z * v) % q) + (u + q - (z * v) % q) = 2 * u + q := by omega
  rw [heq, Nat.add_mod_right]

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
  have hq : q = 3329 := rfl
  have hred : ∀ w, w < 2 * 3329 → w % 3329 = if w < 3329 then w else w - 3329 := fun w hw => by
    by_cases hlt : w < 3329
    · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
    · rw [ite_eq_right hlt]
      have hsub : w % 3329 = ((w - 3329) + 3329) % 3329 := by
        rw [Nat.sub_add_cancel (by omega : 3329 ≤ w)]
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hq, hred (x + c) (by omega), hred (y + c) (by omega)] at h
  by_cases h1 : x + c < 3329 <;> by_cases h2 : y + c < 3329
  · rw [ite_eq_left h1, ite_eq_left h2] at h; omega
  · rw [ite_eq_left h1, ite_eq_right h2] at h; omega
  · rw [ite_eq_right h1, ite_eq_left h2] at h; omega
  · rw [ite_eq_right h1, ite_eq_right h2] at h; omega

private theorem nat_butterfly_cancel_high (u v z z' : Nat)
    (_hu : u < q) (hv : v < q) (_hz : z < q) (_hz' : z' < q)
    (hpair : (z * z') % q = q - 1) :
    (z' * ((u + q - (z * v) % q) % q + q - (u + (z * v) % q) % q) % q) % q = (2 * v) % q := by
  let t := (z * v) % q
  have ht : t < q := Nat.mod_lt _ (by decide)
  have hdiff : ((u + q - t) % q + q - (u + t) % q) % q = (2 * (q - t)) % q := by
    have hm1 : (u + q - t) % q < q := Nat.mod_lt _ (by decide)
    have hm2 : (u + t) % q < q := Nat.mod_lt _ (by decide)
    have hsum : ((u + q - t) % q + q - (u + t) % q + (u + t)) % q = (2 * (q - t) + (u + t)) % q := by
      have h1 : ((u + q - t) % q + q - (u + t) % q + (u + t)) % q =
          ((u + q - t) % q + q) % q := by
        rw [Nat.add_mod ((u + q - t) % q + q - (u + t) % q) (u + t) q]
        have hsub : (u + q - t) % q + q - (u + t) % q + (u + t) % q = (u + q - t) % q + q := by omega
        calc (((u + q - t) % q + q - (u + t) % q) % q + (u + t) % q) % q
            = (((u + q - t) % q + q - (u + t) % q) + (u + t) % q) % q := by
              rw [Nat.add_mod ((u + q - t) % q + q - (u + t) % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)]
          _ = ((u + q - t) % q + q) % q := by rw [hsub]
      rw [h1, Nat.add_mod_right, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)]
      have h2 : 2 * (q - t) + (u + t) = (u + q - t) + q := by omega
      rw [h2, Nat.add_mod_right]
    rw [Nat.add_mod ((u + q - t) % q + q - (u + t) % q) (u + t),
        Nat.add_mod (2 * (q - t)) (u + t)] at hsum
    exact mod_add_cancel_q (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) hsum
  rw [Nat.mul_mod, hdiff, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod]
  have hstep : z' * (2 * (q - t)) = 2 * (z' * (q - t)) := by ac_rfl
  rw [hstep, Nat.mul_mod 2]
  have hzt : (z' * (q - t)) % q = v := by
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
    have h3 : (z' * (q - t) + z' * t) % q = 0 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt ht), Nat.mul_comm z' q, Nat.mul_mod_right]
    have h4 : (z' * t) % q = ((q - 1) * v) % q := h1.trans h2
    have h5 : (((q - 1) * v) + v) % q = 0 := by
      have : (q - 1) * v + v = q * v := by
        calc (q - 1) * v + v = (q - 1 + 1) * v := by rw [Nat.add_mul, Nat.one_mul]
          _ = q * v := by rw [Nat.sub_add_cancel (by decide : 1 ≤ q)]
      rw [this, Nat.mul_mod_right]
    rw [Nat.add_mod (z' * (q - t)) (z' * t), h4] at h3
    rw [Nat.add_mod ((q - 1) * v) v, Nat.mod_eq_of_lt hv] at h5
    have hsum_eq : ((z' * (q - t)) % q + ((q - 1) * v) % q) % q =
        (v + ((q - 1) * v) % q) % q := by
      rw [h3, Nat.add_comm v, h5]
    exact mod_add_cancel_q (Nat.mod_lt _ (by decide)) hv (Nat.mod_lt _ (by decide)) hsum_eq
  rw [hzt, Nat.mod_eq_of_lt (by decide : 2 < q)]

private theorem stage_cancel (s : Nat) (hs : s < 7) (f : Poly) (hf : f.IsCanonical) :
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
    rw [h1, ← Nat.pow_add]
    rw [show s + (8 - s) = 8 by omega]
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
  have hi1 : iBase + m < 128 := by
    have hpow : 2 ^ (s + 1) ≤ 128 := by
      show 2 ^ (s + 1) ≤ 2 ^ 7
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hsum : iBase + blocks = 2 ^ (s + 1) := by
      change 2 ^ s + 2 ^ s = 2 ^ (s + 1); rw [Nat.pow_succ]; omega
    omega
  have hi2 : iTop - m < 128 := by
    have hpow : 2 ^ (s + 1) ≤ 128 := by
      show 2 ^ (s + 1) ≤ 2 ^ 7
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    change 2 ^ (s + 1) - 1 - m < 128
    omega
  have hsz1 : iBase + m < zetas.size := by rw [zetas_size]; exact hi1
  have hsz2 : iTop - m < zetas.size := by rw [zetas_size]; exact hi2
  have hz1 : (zetas[iBase + m]'hsz1).toNat < q := zeta_table_lt _ hi1
  have hz2 : (zetas[iTop - m]'hsz2).toNat < q := zeta_table_lt _ hi2
  have hpair : ((zetas[iBase + m]'hsz1).toNat * (zetas[iTop - m]'hsz2).toNat) % q = q - 1 :=
    zeta_pair_mul s m hs hm hi1 hi2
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
    rw [hm_eq, ite_eq_left hmod, dite_eq_left hsz1, hdm_hi.1,
        ite_eq_right (by omega : ¬((idx + len) % (2 * len) < len)),
        dite_eq_left hsz1, Nat.add_sub_cancel]
    rw [addModQ_eq_mod _ _
          (addModQ_lt _ _ (hf.2 idx hidx) (mulModQ_lt _ _ hz1 (hf.2 (idx + len) hhi)))
          (subModQ_lt _ _ (hf.2 idx hidx) (mulModQ_lt _ _ hz1 (hf.2 (idx + len) hhi))),
        addModQ_eq_mod _ _ (hf.2 idx hidx) (mulModQ_lt _ _ hz1 (hf.2 (idx + len) hhi)),
        subModQ_eq_mod _ _ (hf.2 idx hidx) (mulModQ_lt _ _ hz1 (hf.2 (idx + len) hhi)),
        mulModQ_eq_mod _ _ hz1 (hf.2 (idx + len) hhi)]
    exact nat_butterfly_cancel_low _ _ _ _ (hf.2 idx hidx) (hf.2 (idx + len) hhi) hz1 hz2
  · have hrm := Nat.mod_lt idx (by omega : 0 < 2 * len)
    have hlo : idx - len < 256 := by omega
    have hdm_lo := block_div_mod len m (idx - len) (by omega) (by omega)
    have hadd_back : idx - len + len = idx := by omega
    rw [ite_eq_right hmod, dite_eq_left hsz2]
    rw [nttStageLoop_coeff f hf.1 len iBase blocks hlen_pos (by omega) idx hidx,
        nttStageLoop_coeff f hf.1 len iBase blocks hlen_pos (by omega) (idx - len) hlo]
    rw [ite_eq_left (by omega : idx < blocks * (2 * len)),
        ite_eq_left (by omega : idx - len < blocks * (2 * len))]
    dsimp only
    rw [hm_eq, ite_eq_right hmod, dite_eq_left hsz1, hdm_lo.1,
        ite_eq_left (by omega : (idx - len) % (2 * len) < len),
        dite_eq_left hsz1, hadd_back]
    rw [mulModQ_eq_mod _ _ hz2
          (subModQ_lt _ _
            (subModQ_lt _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx)))
            (addModQ_lt _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx)))),
        subModQ_eq_mod _ _
          (subModQ_lt _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx)))
          (addModQ_lt _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx))),
        subModQ_eq_mod _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx)),
        addModQ_eq_mod _ _ (hf.2 (idx - len) hlo) (mulModQ_lt _ _ hz1 (hf.2 idx hidx)),
        mulModQ_eq_mod _ _ hz1 (hf.2 idx hidx)]
    have hbh := nat_butterfly_cancel_high _ _ _ _ (hf.2 (idx - len) hlo) (hf.2 idx hidx) hz1 hz2 hpair
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)] at hbh
    simpa [show (2 : UInt32).toNat = 2 from rfl] using hbh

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
    have hz := zeta_or_one_lt (iTop - idx / (2 * len))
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
      have hmr : ∀ x : Nat, (c.toNat * (x % q)) % q = (c.toNat * x) % q := fun x => by
        rw [Nat.mul_mod c.toNat (x % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod c.toNat x]
      exact (hmr _).symm
    · rw [ite_eq_right hmod, ite_eq_right hmod]
      have hlo : idx - len < 256 := by omega
      rw [scaleMod_coeff c f idx hidx, scaleMod_coeff c f (idx - len) hlo]
      apply UInt32.toNat_inj.mp
      rw [mulModQ_eq_mod _ _ hz
            (subModQ_lt _ _ (mulModQ_lt c _ hc (hf.2 idx hidx))
              (mulModQ_lt c _ hc (hf.2 (idx - len) hlo))),
          mulModQ_eq_mod c _ hc
            (mulModQ_lt _ _ hz (subModQ_lt _ _ (hf.2 idx hidx) (hf.2 (idx - len) hlo))),
          mulModQ_eq_mod _ _ hz (subModQ_lt _ _ (hf.2 idx hidx) (hf.2 (idx - len) hlo)),
          subModQ_eq_mod _ _ (mulModQ_lt c _ hc (hf.2 idx hidx))
            (mulModQ_lt c _ hc (hf.2 (idx - len) hlo)),
          subModQ_eq_mod _ _ (hf.2 idx hidx) (hf.2 (idx - len) hlo),
          mulModQ_eq_mod c _ hc (hf.2 idx hidx),
          mulModQ_eq_mod c _ hc (hf.2 (idx - len) hlo)]
      let zN := (if h : iTop - idx / (2 * len) < zetas.size then zetas[iTop - idx / (2 * len)]'h else 1).toNat
      let a := (Poly.coeff f idx).toNat
      let b := (Poly.coeff f (idx - len)).toNat
      let cN := c.toNat
      have hsub : ((cN * a) % q + q - (cN * b) % q) % q = (cN * ((a + q - b) % q)) % q := by
        have hle_b : b ≤ q := Nat.le_of_lt (hf.2 (idx - len) hlo)
        have hadd : ((cN * b) % q + (cN * (q - b)) % q) % q = 0 := by
          rw [← Nat.add_mod, ← Nat.mul_add, Nat.add_sub_cancel' hle_b, Nat.mul_comm cN q, Nat.mul_mod_right]
        have hm1 : (cN * b) % q < q := Nat.mod_lt _ (by decide)
        have hm2 : (cN * (q - b)) % q < q := Nat.mod_lt _ (by decide)
        have hcompl : (q - (cN * b) % q) % q = (cN * (q - b)) % q := by
          by_cases hz0 : (cN * b) % q = 0
          · rw [hz0, Nat.sub_zero, Nat.mod_self]
            rw [hz0, Nat.zero_add, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)] at hadd
            exact hadd.symm
          · have hlt_q : q - (cN * b) % q < q := by omega
            have hsum_eq : ((q - (cN * b) % q) + (cN * b) % q) % q =
                ((cN * (q - b)) % q + (cN * b) % q) % q := by
              rw [Nat.sub_add_cancel (Nat.le_of_lt hm1), Nat.mod_self, Nat.add_comm _ ((cN * b) % q), hadd]
            rw [Nat.mod_eq_of_lt hlt_q]
            exact mod_add_cancel_q hlt_q hm2 hm1 hsum_eq
        have h1 : ((cN * a) % q + q - (cN * b) % q) % q = (cN * a + cN * (q - b)) % q := by
          calc ((cN * a) % q + q - (cN * b) % q) % q
              = ((cN * a) % q + (q - (cN * b) % q)) % q := by
                  rw [Nat.add_sub_assoc (Nat.le_of_lt hm1)]
            _ = (((cN * a) % q) % q + (q - (cN * b) % q) % q) % q := Nat.add_mod _ _ _
            _ = ((cN * a) % q + (cN * (q - b)) % q) % q := by
                  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), hcompl]
            _ = (cN * a + cN * (q - b)) % q := (Nat.add_mod _ _ _).symm
        rw [h1, ← Nat.mul_add, Nat.mul_mod cN (a + (q - b))]
        have harg : a + (q - b) = a + q - b := (Nat.add_sub_assoc hle_b a).symm
        rw [harg, Nat.mul_mod cN ((a + q - b) % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)]
      have hmul_z : ∀ x : Nat, (zN * (x % q)) % q = (zN * x) % q := fun x => by
        rw [Nat.mul_mod zN (x % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod zN x]
      have hmul_c : ∀ x : Nat, (cN * (x % q)) % q = (cN * x) % q := fun x => by
        rw [Nat.mul_mod cN (x % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod cN x]
      calc (zN * (((cN * a) % q + q - (cN * b) % q) % q)) % q
          = (zN * ((cN * ((a + q - b) % q)) % q)) % q := by rw [hsub]
        _ = (zN * (cN * ((a + q - b) % q))) % q := hmul_z _
        _ = (cN * (zN * ((a + q - b) % q))) % q := by rw [Nat.mul_left_comm]
        _ = (cN * ((zN * ((a + q - b) % q)) % q)) % q := (hmul_c _).symm
  · rw [ite_eq_right hin, ite_eq_right hin, scaleMod_coeff c f idx hidx]

private theorem scaleInv128_coeff (f : Poly) (idx : Nat) (hidx : idx < 256) :
    Poly.coeff (scaleInv128 f) idx = mulModQ (Poly.coeff f idx) inv128 := by
  simp [Poly.coeff, scaleInv128, hidx]

/-- Exact FIPS 203 NTT round-trip theorem: for every canonical polynomial `f`,
    `intt (ntt f) = f`. -/
theorem ntt_intt_roundtrip (f : Poly) (hf : f.IsCanonical) :
    intt (ntt f) = f := by
  have hc0 := nttStageLoop_canon f hf 128 1 1 (by decide) (by decide)
  have hc1 := nttStageLoop_canon _ hc0 64 2 2 (by decide) (by decide)
  have hc2 := nttStageLoop_canon _ hc1 32 4 4 (by decide) (by decide)
  have hc3 := nttStageLoop_canon _ hc2 16 8 8 (by decide) (by decide)
  have hc4 := nttStageLoop_canon _ hc3 8 16 16 (by decide) (by decide)
  have hc5 := nttStageLoop_canon _ hc4 4 32 32 (by decide) (by decide)
  unfold intt ntt
  dsimp only
  rw [stage_cancel 6 (by decide) _ hc5]
  rw [inttStageLoop_scaleC 2 (by decide) _ (nttStageLoop_canon _ hc4 4 32 32 (by decide) (by decide)) 4 63 32 (by decide) (by decide)]
  rw [stage_cancel 5 (by decide) _ hc4, scaleMod_scaleMod 2 2 (by decide) (by decide) _ hc4]
  rw [show mulModQ 2 2 = 4 by apply UInt32.toNat_inj.mp; rw [mulModQ_eq_mod 2 2 (by decide) (by decide)]; decide]
  rw [inttStageLoop_scaleC 4 (by decide) _ (nttStageLoop_canon _ hc3 8 16 16 (by decide) (by decide)) 8 31 16 (by decide) (by decide)]
  rw [stage_cancel 4 (by decide) _ hc3, scaleMod_scaleMod 4 2 (by decide) (by decide) _ hc3]
  rw [show mulModQ 4 2 = 8 by apply UInt32.toNat_inj.mp; rw [mulModQ_eq_mod 4 2 (by decide) (by decide)]; decide]
  rw [inttStageLoop_scaleC 8 (by decide) _ (nttStageLoop_canon _ hc2 16 8 8 (by decide) (by decide)) 16 15 8 (by decide) (by decide)]
  rw [stage_cancel 3 (by decide) _ hc2, scaleMod_scaleMod 8 2 (by decide) (by decide) _ hc2]
  rw [show mulModQ 8 2 = 16 by apply UInt32.toNat_inj.mp; rw [mulModQ_eq_mod 8 2 (by decide) (by decide)]; decide]
  rw [inttStageLoop_scaleC 16 (by decide) _ (nttStageLoop_canon _ hc1 32 4 4 (by decide) (by decide)) 32 7 4 (by decide) (by decide)]
  rw [stage_cancel 2 (by decide) _ hc1, scaleMod_scaleMod 16 2 (by decide) (by decide) _ hc1]
  rw [show mulModQ 16 2 = 32 by apply UInt32.toNat_inj.mp; rw [mulModQ_eq_mod 16 2 (by decide) (by decide)]; decide]
  rw [inttStageLoop_scaleC 32 (by decide) _ (nttStageLoop_canon _ hc0 64 2 2 (by decide) (by decide)) 64 3 2 (by decide) (by decide)]
  rw [stage_cancel 1 (by decide) _ hc0, scaleMod_scaleMod 32 2 (by decide) (by decide) _ hc0]
  rw [show mulModQ 32 2 = 64 by apply UInt32.toNat_inj.mp; rw [mulModQ_eq_mod 32 2 (by decide) (by decide)]; decide]
  rw [inttStageLoop_scaleC 64 (by decide) _ hc0 128 1 1 (by decide) (by decide)]
  rw [stage_cancel 0 (by decide) f hf, scaleMod_scaleMod 64 2 (by decide) (by decide) f hf]
  rw [show mulModQ 64 2 = 128 by apply UInt32.toNat_inj.mp; rw [mulModQ_eq_mod 64 2 (by decide) (by decide)]; decide]
  apply poly_ext _ _ (by simp [scaleInv128]) hf.1
  intro idx hidx
  rw [scaleInv128_coeff _ idx hidx, scaleMod_coeff 128 f idx hidx]
  apply UInt32.toNat_inj.mp
  rw [mulModQ_eq_mod _ inv128 (mulModQ_lt 128 _ (by decide) (hf.2 idx hidx)) (by decide),
      mulModQ_eq_mod 128 _ (by decide) (hf.2 idx hidx)]
  rw [Nat.mul_mod _ inv128.toNat, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod]
  have hinv : inv128.toNat = 3303 := rfl
  rw [hinv, show (128 : UInt32).toNat = 128 from rfl,
      Nat.mul_comm 128, Nat.mul_assoc, Nat.mul_mod _ (128 * 3303),
      show (128 * 3303) % q = 1 by decide, Nat.mul_one,
      Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), Nat.mod_eq_of_lt (hf.2 idx hidx)]

/-! ## `MultiplyNTTs` & Polynomial Vector Helpers (FIPS 203 Algorithms 11 & 12) -/

/-- FIPS 203 Algorithm 12: `BaseCaseMultiply` in `ℤ_q[X] / (X^2 - γ)`. -/
@[inline] def baseCaseMultiply (a0 a1 b0 b1 gamma : UInt32) : UInt32 × UInt32 :=
  let c0 := addModQ (mulModQ a0 b0) (mulModQ (mulModQ a1 b1) gamma)
  let c1 := addModQ (mulModQ a0 b1) (mulModQ a1 b0)
  (c0, c1)

/-- FIPS 203 Algorithm 11: `MultiplyNTTs(f̂, ĝ)`. -/
def multiplyNTTs (f g : Poly) : Poly :=
  Id.run do
    let mut c := Array.replicate 256 (0 : UInt32)
    for i in [0:128] do
      let idx := 2 * i
      let gamma := if h : i < gammas.size then gammas[i]'h else 1
      let (c0, c1) := baseCaseMultiply
        (Poly.coeff f idx) (Poly.coeff f (idx + 1))
        (Poly.coeff g idx) (Poly.coeff g (idx + 1)) gamma
      c := c.set! idx c0
      c := c.set! (idx + 1) c1
    return c

/-- Pointwise polynomial addition modulo `3329`. -/
def polyAdd (a b : Poly) : Poly :=
  Array.ofFn (n := 256) fun i => addModQ (Poly.coeff a i.val) (Poly.coeff b i.val)

/-- Pointwise polynomial subtraction modulo `3329`. -/
def polySub (a b : Poly) : Poly :=
  Array.ofFn (n := 256) fun i => subModQ (Poly.coeff a i.val) (Poly.coeff b i.val)

theorem polyAdd_size (a b : Poly) : (polyAdd a b).size = 256 := by simp [polyAdd]
theorem polySub_size (a b : Poly) : (polySub a b).size = 256 := by simp [polySub]

end Cryptix.CertiMLKEM.Ntt
