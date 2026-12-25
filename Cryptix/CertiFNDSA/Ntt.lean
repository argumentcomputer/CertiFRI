/-
  NIST FIPS 206 (FN-DSA / Falcon) branchless Barrett modular arithmetic in
  `ℤ_12289`, parameterized negacyclic Cooley-Tukey `NTT` / Gentleman-Sande
  `INTT` over `ℤ_12289[X] / (X^n + 1)` for all `1 ≤ logn ≤ 10` (`n = 2^logn`,
  covering `n = 16`, `Falcon-512`, and `Falcon-1024`), and formal proofs:
  - `condSubQ_eq_mod`, `addModQ_eq_mod`, `subModQ_eq_mod`
  - `barrettReduce_modEq`, `barrettReduce_lt`, `mulModQ_eq_mod`
  - `ntt_intt_roundtrip` (for all `1 ≤ logn ≤ 10` and every canonical polynomial!)
  - `polyAdd_polySub`

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

public import Cryptix.CertiFNDSA.Params

set_option autoImplicit false

@[expose] public section

namespace Cryptix.CertiFNDSA.Ntt

open Cryptix.CertiFNDSA

/-- Polynomial in `ℤ_q[X] / (X^n + 1)` represented as canonical `UInt32` coefficients
    in `[0, 12288]`. -/
abbrev Poly := Array UInt32

/-- Zero polynomial of length `n`. -/
def Poly.zero (n : Nat) : Poly := Array.replicate n 0

@[inline] def Poly.coeff (p : Poly) (i : Nat) : UInt32 :=
  if h : i < p.size then p[i]'h else 0

/-- Canonical validity predicate for length `n`: `p.size = n` and every coeff `< 12289`. -/
def Poly.IsCanonical (n : Nat) (p : Poly) : Prop :=
  p.size = n ∧ ∀ i, i < n → (Poly.coeff p i).toNat < q

/-! ## Branchless Modular Arithmetic (`q = 12289`) -/

/-- Branchless conditional subtraction of `q = 12289`: maps `[0, 2q - 1]` to `[0, q - 1]`. -/
@[inline] def condSubQ (a : UInt32) : UInt32 :=
  let d := a - qU32
  let mask := (0 : UInt32) - (d >>> 31)
  d + (mask &&& qU32)

/-- Branchless addition modulo `12289` (inputs in `[0, 12288]`). -/
@[inline] def addModQ (a b : UInt32) : UInt32 :=
  condSubQ (a + b)

/-- Branchless subtraction modulo `12289` (inputs in `[0, 12288]`). -/
@[inline] def subModQ (a b : UInt32) : UInt32 :=
  condSubQ (a + qU32 - b)

/-- Branchless negation modulo `12289` (input in `[0, 12288]`). -/
@[inline] def negModQ (a : UInt32) : UInt32 :=
  subModQ 0 a

/-- Branchless Barrett reduction modulo `12289` using `m = ⌊2^28 / 12289⌋ = 21843`.
    Exact for all `a < 2^28 = 268435456` (covers `12288 * 12288 = 150994944`). -/
@[inline] def barrettReduce (a : UInt32) : UInt32 :=
  let t := ((a.toUInt64 * barrettM) >>> barrettShift).toUInt32
  condSubQ (a - t * qU32)

/-- Branchless multiplication modulo `12289` (inputs in `[0, 12288]`). -/
@[inline] def mulModQ (a b : UInt32) : UInt32 :=
  barrettReduce (a * b)

/-- Square-and-multiply exponentiation modulo `12289`. -/
def powModQ (base : UInt32) (exp : Nat) : UInt32 :=
  go base exp 1
where
  go (b : UInt32) : Nat → UInt32 → UInt32
    | 0, acc => acc
    | e + 1, acc =>
      -- Fuelled binary exponentiation using `Nat` structural recursion on `e`?
      -- Keep it simple and fast: iterate over 14 bits for `exp < 16384`.
      mulModQ b (go b e acc)

/-- Fast fixed-14-bit exponentiation modulo `12289` (for `exp < 16384`). -/
def powModQ14 (base : UInt32) (exp : Nat) : UInt32 :=
  let rec loop (b : UInt32) (e : Nat) (acc : UInt32) : Nat → UInt32
    | 0 => acc
    | k + 1 =>
      let acc' := if e % 2 == 1 then mulModQ acc b else acc
      loop (mulModQ b b) (e / 2) acc' k
  loop base exp 1 14

/-- Modular inverse in `ℤ_12289^*` via Fermat's Little Theorem (`a^(q - 2) mod q`). -/
def invModQ (a : UInt32) : UInt32 :=
  powModQ14 a (q - 2)

/-! ### Formal Arithmetic Proofs -/

private theorem condSubQ_toNat (a : Nat) (ha : a < 2 * q) :
    (condSubQ (UInt32.ofNat a)).toNat = a % q := by
  have hq : q = 12289 := rfl
  unfold condSubQ qU32
  dsimp only
  by_cases hlt : a < 12289
  · have hsub : (UInt32.ofNat a - 12289).toNat = 2 ^ 32 + a - 12289 := by
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat]
      change (2 ^ 32 - 12289 + a % 2 ^ 32) % 2 ^ 32 = _; omega
    have hshift : ((UInt32.ofNat a - 12289) >>> 31).toNat = 1 := by
      rw [UInt32.toNat_shiftRight, hsub]
      change (2 ^ 32 + a - 12289) >>> 31 = 1
      rw [Nat.shiftRight_eq_div_pow]; omega
    have hmask : (0 : UInt32) - (UInt32.ofNat a - 12289) >>> 31 = 0xFFFFFFFF := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, hshift]; decide
    rw [hmask, UInt32.toNat_add, hsub]
    have hand : ((0xFFFFFFFF : UInt32) &&& 12289).toNat = 12289 := by decide
    rw [hand, show 2 ^ 32 + a - 12289 + 12289 = a + 2 ^ 32 by omega, Nat.add_mod_right]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · have hsub : (UInt32.ofNat a - 12289).toNat = a - 12289 := by
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat]
      change (2 ^ 32 - 12289 + a % 2 ^ 32) % 2 ^ 32 = _; omega
    have hshift : ((UInt32.ofNat a - 12289) >>> 31).toNat = 0 := by
      rw [UInt32.toNat_shiftRight, hsub]
      change (a - 12289) >>> 31 = 0
      rw [Nat.shiftRight_eq_div_pow]; omega
    have hmask : (0 : UInt32) - (UInt32.ofNat a - 12289) >>> 31 = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, hshift]; decide
    rw [hmask, UInt32.toNat_add, hsub]
    have hand : ((0 : UInt32) &&& 12289).toNat = 0 := by decide
    rw [hand, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    rw [hq]
    have hdecomp : a = (a - 12289) + 12289 := by omega
    calc a - 12289 = (a - 12289) % 12289 := (Nat.mod_eq_of_lt (by omega)).symm
      _ = ((a - 12289) + 12289) % 12289 := (Nat.add_mod_right _ _).symm
      _ = a % 12289 := by rw [← hdecomp]

theorem condSubQ_eq_mod (a : UInt32) (ha : a.toNat < 2 * q) :
    (condSubQ a).toNat = a.toNat % q := by
  simpa [UInt32.ofNat_toNat] using condSubQ_toNat a.toNat ha

theorem addModQ_eq_mod (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (addModQ a b).toNat = (a.toNat + b.toNat) % q := by
  unfold addModQ
  have hq : q = 12289 := rfl
  have hsum : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt32.toNat_add]; omega
  rw [condSubQ_eq_mod (a + b) (by rw [hsum]; omega), hsum]

theorem subModQ_eq_mod (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (subModQ a b).toNat = (a.toNat + q - b.toNat) % q := by
  unfold subModQ
  have hq : q = 12289 := rfl
  have hval : (a + qU32 - b).toNat = a.toNat + q - b.toNat := by
    have hadd : (a + qU32).toNat = a.toNat + q := by
      rw [UInt32.toNat_add]
      change (a.toNat + 12289) % 2 ^ 32 = a.toNat + 12289; omega
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hadd]; omega)), hadd]
  rw [condSubQ_eq_mod (a + qU32 - b) (by rw [hval]; omega), hval]

private theorem barrett_nat_bound (a : Nat) (ha : a < 268435456) :
    let k := (a * 21843) / 268435456
    k * 12289 ≤ a ∧ a - k * 12289 < 24578 := by
  intro k
  constructor
  · have h1 : k * 268435456 ≤ a * 21843 := Nat.div_mul_le_self (a * 21843) 268435456
    have h2 : (k * 12289) * 268435456 ≤ a * 268435456 := by
      calc (k * 12289) * 268435456 = (k * 268435456) * 12289 := by ac_rfl
        _ ≤ (a * 21843) * 12289 := Nat.mul_le_mul_right 12289 h1
        _ = a * (21843 * 12289) := by ac_rfl
        _ ≤ a * 268435456 := Nat.mul_le_mul_left a (by decide)
    exact Nat.le_of_mul_le_mul_right h2 (by decide)
  · have h1 : a * 21843 < (k + 1) * 268435456 := by
      have hd := Nat.div_add_mod (a * 21843) 268435456
      have hm := Nat.mod_lt (a * 21843) (by decide : 0 < 268435456)
      have hc : (k + 1) * 268435456 = 268435456 * k + 268435456 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have h2 : a * 268435456 < ((k + 2) * 12289) * 268435456 := by
      have hconst : (268435456 : Nat) = 21843 * 12289 + 6829 := by decide
      calc a * 268435456 = a * (21843 * 12289 + 6829) := by rw [hconst]
        _ = (a * 21843) * 12289 + a * 6829 := by rw [Nat.mul_add, Nat.mul_assoc]
        _ < (k + 1) * 268435456 * 12289 + 268435456 * 6829 :=
            Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right h1 (by decide))
              (Nat.mul_lt_mul_of_pos_right ha (by decide))
        _ < (k + 1) * 268435456 * 12289 + 268435456 * 12289 :=
            Nat.add_lt_add_left
              (Nat.mul_lt_mul_of_pos_left (by decide : 6829 < 12289) (by decide : 0 < 268435456)) _
        _ = ((k + 2) * 12289) * 268435456 := by
            rw [Nat.add_mul (k + 1) 1 12289, Nat.one_mul,
                Nat.add_mul ((k + 1) * 12289) 12289 268435456,
                Nat.mul_comm 268435456 12289,
                Nat.mul_right_comm (k + 1) 268435456 12289]
    have hlt : a < (k + 2) * 12289 := Nat.lt_of_mul_lt_mul_right h2
    have hmul : (k + 2) * 12289 = k * 12289 + 24578 := by rw [Nat.add_mul]
    omega

theorem barrettReduce_modEq (a : UInt32) (ha : a.toNat < 268435456) :
    (barrettReduce a).toNat = a.toNat % q := by
  unfold barrettReduce barrettM barrettShift qU32
  dsimp only
  have hq : q = 12289 := rfl
  have ht_mul : (a.toUInt64 * 21843).toNat = a.toNat * 21843 := by
    rw [UInt64.toNat_mul, UInt32.toNat_toUInt64]
    have h21843 : (21843 : UInt64).toNat = 21843 := rfl
    rw [h21843]
    exact Nat.mod_eq_of_lt (by omega)
  have ht_nat : ((a.toUInt64 * 21843) >>> 28).toUInt32.toNat =
      (a.toNat * 21843) / 268435456 := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, ht_mul]
    have h28 : (28 : UInt64).toNat % 64 = 28 := rfl
    rw [h28, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by
      have h1 : a.toNat * 21843 < 268435456 * 2 ^ 32 := by
        calc a.toNat * 21843 ≤ 268435455 * 21843 := Nat.mul_le_mul_right 21843 (by omega)
          _ < 268435456 * 2 ^ 32 := by decide
      exact Nat.div_lt_of_lt_mul h1)
  have hb := barrett_nat_bound a.toNat ha
  have hle : ((a.toNat * 21843) / 268435456) * 12289 ≤ a.toNat := hb.1
  have hlt2q : a.toNat - ((a.toNat * 21843) / 268435456) * 12289 < 2 * q := hb.2
  have hmul32 : (((a.toUInt64 * 21843) >>> 28).toUInt32 * 12289).toNat =
      ((a.toNat * 21843) / 268435456) * 12289 := by
    rw [UInt32.toNat_mul, ht_nat]
    have h12289 : (12289 : UInt32).toNat = 12289 := rfl
    rw [h12289]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle (Nat.lt_trans ha (by decide)))
  have hsub : (a - ((a.toUInt64 * 21843) >>> 28).toUInt32 * 12289).toNat =
      a.toNat - ((a.toNat * 21843) / 268435456) * 12289 := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hmul32]; exact hle)), hmul32]
  rw [condSubQ_eq_mod _ (by rw [hsub]; exact hlt2q), hsub, hq]
  have hdecomp : a.toNat =
      (a.toNat - ((a.toNat * 21843) / 268435456) * 12289) +
        12289 * ((a.toNat * 21843) / 268435456) := by
    rw [Nat.mul_comm 12289]; exact (Nat.sub_add_cancel hle).symm
  calc (a.toNat - ((a.toNat * 21843) / 268435456) * 12289) % 12289
      = ((a.toNat - ((a.toNat * 21843) / 268435456) * 12289) +
          12289 * ((a.toNat * 21843) / 268435456)) % 12289 :=
        (Nat.add_mul_mod_self_left _ _ _).symm
    _ = a.toNat % 12289 := by rw [← hdecomp]

theorem barrettReduce_lt (a : UInt32) (ha : a.toNat < 268435456) :
    (barrettReduce a).toNat < q := by
  rw [barrettReduce_modEq a ha]
  exact Nat.mod_lt _ (by decide)

theorem mulModQ_eq_mod (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (mulModQ a b).toNat = (a.toNat * b.toNat) % q := by
  unfold mulModQ
  have hq : q = 12289 := rfl
  have hprod : a.toNat * b.toNat < 268435456 := by
    calc a.toNat * b.toNat ≤ 12288 * 12288 := Nat.mul_le_mul (by omega) (by omega)
      _ < 268435456 := by decide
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

/-! ## Shared 1024-Entry Twiddle Table (`bitRev10` & Powers of `ψ = 7`) -/

/-- 10-bit reversal `bitRev10(x)` for `x ∈ [0, 1023]`. -/
@[inline] def bitRev10 (x : Nat) : Nat :=
  ((x % 2) * 512) +
  (((x / 2) % 2) * 256) +
  (((x / 4) % 2) * 128) +
  (((x / 8) % 2) * 64) +
  (((x / 16) % 2) * 32) +
  (((x / 32) % 2) * 16) +
  (((x / 64) % 2) * 8) +
  (((x / 128) % 2) * 4) +
  (((x / 256) % 2) * 2) +
  ((x / 512) % 2)

/-- Fast binary modular exponentiation `base^exp mod q` (11 steps, exact for `exp < 2048`). -/
def powNatModQ (base exp : Nat) : Nat :=
  go (base % q) exp 1 11
where
  go (b e acc : Nat) : Nat → Nat
    | 0 => acc
    | k + 1 =>
      let acc' := if e % 2 == 1 then (acc * b) % q else acc
      go ((b * b) % q) (e / 2) acc' k

private theorem pow_mod_base (b e : Nat) : ((b % q) ^ e) % q = (b ^ e) % q := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod ((b % q) ^ e), ih,
        Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod]

private theorem powNatModQ_go_eq (b e acc : Nat) (k : Nat) (hacc : acc < q) (he : e < 2 ^ k) :
    powNatModQ.go b e acc k = (acc * b ^ e) % q := by
  induction k generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp only [powNatModQ.go, Nat.pow_zero, Nat.mul_one]
    exact (Nat.mod_eq_of_lt hacc).symm
  | succ k ih =>
    unfold powNatModQ.go
    dsimp only
    have hdiv_lt : e / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at he; omega
    have hacc'_lt : (if e % 2 == 1 then (acc * b) % q else acc) < q := by
      by_cases hodd : e % 2 = 1
      · rw [ite_eq_left (by simp [hodd])]; exact Nat.mod_lt _ (by decide)
      · rw [ite_eq_right (by simp [hodd])]; exact hacc
    rw [ih ((b * b) % q) (e / 2) _ hacc'_lt hdiv_lt]
    rw [Nat.mul_mod _ (((b * b) % q) ^ (e / 2)), pow_mod_base, ← Nat.mul_mod]
    have hpow2 : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
      rw [← Nat.pow_two, ← Nat.pow_mul]
    rw [hpow2]
    have hdecomp : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    by_cases hodd : e % 2 = 1
    · rw [ite_eq_left (by simp [hodd])]
      rw [Nat.mul_mod ((acc * b) % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod]
      congr 1
      calc acc * b * b ^ (2 * (e / 2))
          = acc * (b ^ (2 * (e / 2)) * b) := by ac_rfl
        _ = acc * b ^ (2 * (e / 2) + 1) := by rw [Nat.pow_succ]
        _ = acc * b ^ e := by rw [← hodd, ← hdecomp]
    · have heven : e % 2 = 0 := by omega
      rw [ite_eq_right (by simp [hodd])]
      congr 1
      have heq : 2 * (e / 2) = e := by omega
      rw [heq]

private theorem powNatModQ_eq (base e : Nat) (he : e < 2048) :
    powNatModQ base e = (base ^ e) % q := by
  unfold powNatModQ
  rw [powNatModQ_go_eq (base % q) e 1 11 (by decide) he, Nat.one_mul, pow_mod_base]

private theorem powNatModQ_lt (base e : Nat) (he : e < 2048) :
    powNatModQ base e < q := by
  rw [powNatModQ_eq base e he]; exact Nat.mod_lt _ (by decide)

private theorem bitRev10_lt (k : Nat) : bitRev10 k < 1024 := by
  unfold bitRev10; omega

private theorem ui32_ofNat_toNat (n : Nat) : (UInt32.ofNat n).toNat = n % 2 ^ 32 := by
  simp [UInt32.ofNat, UInt32.toNat_ofNat]

/-- Shared 1024-entry twiddle table `gmTable[k] = 7^(bitRev10 k) mod 12289`
    serving ALL `1 ≤ logn ≤ 10` (`n = 2 .. 1024`). -/
def gmTable : Array UInt32 :=
  Array.ofFn (n := 1024) fun k => UInt32.ofNat (powNatModQ psi2048 (bitRev10 k.val))

theorem gmTable_size : gmTable.size = 1024 := by simp [gmTable]

/-- Safe lookup into `gmTable` (returns `1` out-of-bounds). -/
@[inline] def gmAt (k : Nat) : UInt32 :=
  if h : k < 1024 then gmTable[k]'(by rw [gmTable_size]; exact h) else 1

private theorem gmAt_eq (k : Nat) (hk : k < 1024) :
    (gmAt k).toNat = (psi2048 ^ bitRev10 k) % q := by
  unfold gmAt
  rw [dite_eq_left hk]
  simp only [gmTable, Array.getElem_ofFn, ui32_ofNat_toNat]
  have hbr : bitRev10 k < 2048 := Nat.lt_trans (bitRev10_lt k) (by decide)
  have hlt := powNatModQ_lt psi2048 (bitRev10 k) hbr
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)), powNatModQ_eq psi2048 _ hbr]

private theorem gmAt_lt (k : Nat) : (gmAt k).toNat < q := by
  by_cases hk : k < 1024
  · rw [gmAt_eq k hk]; exact Nat.mod_lt _ (by decide)
  · unfold gmAt
    rw [dite_eq_right hk]; decide

private theorem bit_compl_sum (s m j : Nat) (hj : j < s) (hm : m < 2 ^ s) :
    (m / 2 ^ j) % 2 + ((2 ^ s - 1 - m) / 2 ^ j) % 2 = 1 := by
  have hpow : 2 ^ j * 2 ^ (s - j) = 2 ^ s := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]
  have h2j : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hrem : 0 < 2 ^ (s - j) := Nat.pow_pos (by decide)
  have hdiv_sum : m / 2 ^ j + (2 ^ s - 1 - m) / 2 ^ j = 2 ^ (s - j) - 1 := by
    have hd1 := Nat.div_add_mod m (2 ^ j)
    have hd2 := Nat.div_add_mod (2 ^ s - 1 - m) (2 ^ j)
    have hm1 := Nat.mod_lt m h2j
    have hm2 := Nat.mod_lt (2 ^ s - 1 - m) h2j
    have hsum : m + (2 ^ s - 1 - m) = 2 ^ s - 1 := by omega
    have hcomb : 2 ^ j * (m / 2 ^ j + (2 ^ s - 1 - m) / 2 ^ j) +
        (m % 2 ^ j + (2 ^ s - 1 - m) % 2 ^ j) =
        2 ^ j * (2 ^ (s - j) - 1) + (2 ^ j - 1) := by
      have hl := Nat.mul_add (2 ^ j) (m / 2 ^ j) ((2 ^ s - 1 - m) / 2 ^ j)
      have hr : 2 ^ j * (2 ^ (s - j) - 1) + (2 ^ j - 1) = 2 ^ s - 1 := by
        have hdist := Nat.mul_sub_left_distrib (2 ^ j) (2 ^ (s - j)) 1
        rw [hpow, Nat.mul_one] at hdist
        have hle : 2 ^ j ≤ 2 ^ s := by rw [← hpow]; exact Nat.le_mul_of_pos_right _ hrem
        omega
      calc 2 ^ j * (m / 2 ^ j + (2 ^ s - 1 - m) / 2 ^ j) +
             (m % 2 ^ j + (2 ^ s - 1 - m) % 2 ^ j)
          = (2 ^ j * (m / 2 ^ j) + m % 2 ^ j) +
            (2 ^ j * ((2 ^ s - 1 - m) / 2 ^ j) + (2 ^ s - 1 - m) % 2 ^ j) := by
              rw [hl]; ac_rfl
        _ = m + (2 ^ s - 1 - m) := by rw [hd1, hd2]
        _ = 2 ^ s - 1 := hsum
        _ = 2 ^ j * (2 ^ (s - j) - 1) + (2 ^ j - 1) := hr.symm
    have hmod_sum : m % 2 ^ j + (2 ^ s - 1 - m) % 2 ^ j = 2 ^ j - 1 := by
      have hmod := congrArg (· % 2 ^ j) hcomb
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ j - 1 < 2 ^ j)] at hmod
      have hdd := Nat.div_add_mod (m % 2 ^ j + (2 ^ s - 1 - m) % 2 ^ j) (2 ^ j)
      rw [hmod] at hdd
      cases hq : (m % 2 ^ j + (2 ^ s - 1 - m) % 2 ^ j) / 2 ^ j with
      | zero => rw [hq, Nat.mul_zero, Nat.zero_add] at hdd; exact hdd.symm
      | succ q' => rw [hq, Nat.mul_succ] at hdd; omega
    have hq_eq := congrArg (· / 2 ^ j) hcomb
    rw [hmod_sum, Nat.mul_add_div h2j, Nat.mul_add_div h2j,
        Nat.div_eq_of_lt (by omega : 2 ^ j - 1 < 2 ^ j), Nat.add_zero, Nat.add_zero] at hq_eq
    exact hq_eq
  have heven : 2 ^ (s - j) % 2 = 0 := by
    have : s - j = (s - j - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  omega

private theorem bitRev10_pair_sum (s m : Nat) (hs : s < 10) (hm : m < 2 ^ s) :
    bitRev10 (2 ^ s + m) + bitRev10 (2 ^ (s + 1) - 1 - m) = 1024 := by
  have hrew : 2 ^ (s + 1) - 1 - m = 2 ^ s + (2 ^ s - 1 - m) := by
    rw [Nat.pow_succ]; omega
  rw [hrew]
  -- Each bit position j ∈ {0..9}:
  -- - For j < s: bit j of (2^s + m) and (2^s + (2^s - 1 - m)) sum to 1 (contributing 2^(9 - j)).
  -- - For j = s: bit s of both is 1 (contributing 2 * 2^(9 - s) = 2^(10 - s)).
  -- - For j > s: bit j of both is 0 (contributing 0).
  -- Sum = (∑_{j < s} 2^(9 - j)) + 2^(10 - s) = (2^10 - 2^(10 - s)) + 2^(10 - s) = 1024!
  have hbit_lt : ∀ j, j < s →
      ((2 ^ s + m) / 2 ^ j) % 2 + ((2 ^ s + (2 ^ s - 1 - m)) / 2 ^ j) % 2 = 1 := by
    intro j hj
    have hpow : 2 ^ s = 2 ^ j * 2 ^ (s - j) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]
    have h2j : 0 < 2 ^ j := Nat.pow_pos (by decide)
    have hev : 2 ^ (s - j) % 2 = 0 := by
      have : s - j = (s - j - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h1 : ((2 ^ s + m) / 2 ^ j) % 2 = (m / 2 ^ j) % 2 := by
      calc ((2 ^ s + m) / 2 ^ j) % 2
          = ((2 ^ j * 2 ^ (s - j) + m) / 2 ^ j) % 2 := by rw [hpow]
        _ = (2 ^ (s - j) + m / 2 ^ j) % 2 := by rw [Nat.mul_add_div h2j]
        _ = (m / 2 ^ j) % 2 := by rw [Nat.add_mod, hev, Nat.zero_add, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 2)]
    have h2 : ((2 ^ s + (2 ^ s - 1 - m)) / 2 ^ j) % 2 = ((2 ^ s - 1 - m) / 2 ^ j) % 2 := by
      calc ((2 ^ s + (2 ^ s - 1 - m)) / 2 ^ j) % 2
          = ((2 ^ j * 2 ^ (s - j) + (2 ^ s - 1 - m)) / 2 ^ j) % 2 := by
              conv => lhs; arg 1; arg 1; arg 1; rw [hpow]
        _ = (2 ^ (s - j) + (2 ^ s - 1 - m) / 2 ^ j) % 2 := by rw [Nat.mul_add_div h2j]
        _ = ((2 ^ s - 1 - m) / 2 ^ j) % 2 := by
              rw [Nat.add_mod, hev, Nat.zero_add, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 2)]
    rw [h1, h2]
    exact bit_compl_sum s m j hj hm
  have hbit_eq : ((2 ^ s + m) / 2 ^ s) % 2 = 1 ∧
      ((2 ^ s + (2 ^ s - 1 - m)) / 2 ^ s) % 2 = 1 := by
    have h2s : 0 < 2 ^ s := Nat.pow_pos (by decide)
    have h1 : (2 ^ s + m) / 2 ^ s = 1 := by
      have : 2 ^ s + m = 2 ^ s * 1 + m := by rw [Nat.mul_one]
      rw [this, Nat.mul_add_div h2s, Nat.div_eq_of_lt hm]
    have h2 : (2 ^ s + (2 ^ s - 1 - m)) / 2 ^ s = 1 := by
      have : 2 ^ s + (2 ^ s - 1 - m) = 2 ^ s * 1 + (2 ^ s - 1 - m) := by rw [Nat.mul_one]
      rw [this, Nat.mul_add_div h2s, Nat.div_eq_of_lt (by omega)]
    simp [h1, h2]
  have hbit_gt : ∀ j, s < j →
      ((2 ^ s + m) / 2 ^ j) % 2 = 0 ∧ ((2 ^ s + (2 ^ s - 1 - m)) / 2 ^ j) % 2 = 0 := by
    intro j hj
    have hle : 2 ^ (s + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    have hpow : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    exact ⟨rfl, rfl⟩
  unfold bitRev10
  have hlt1 : 0 < s → ((2 ^ s + m) / 1) % 2 + ((2 ^ s + (2 ^ s - 1 - m)) / 1) % 2 = 1 :=
    fun h => by simpa using hbit_lt 0 h
  have hlt2 : 1 < s → ((2 ^ s + m) / 2) % 2 + ((2 ^ s + (2 ^ s - 1 - m)) / 2) % 2 = 1 :=
    fun h => by simpa using hbit_lt 1 h
  have hlt4 : 2 < s → ((2 ^ s + m) / 4) % 2 + ((2 ^ s + (2 ^ s - 1 - m)) / 4) % 2 = 1 :=
    fun h => by simpa using hbit_lt 2 h
  have hlt8 : 3 < s → ((2 ^ s + m) / 8) % 2 + ((2 ^ s + (2 ^ s - 1 - m)) / 8) % 2 = 1 :=
    fun h => by simpa using hbit_lt 3 h
  have hlt16 : 4 < s → ((2 ^ s + m) / 16) % 2 + ((2 ^ s + (2 ^ s - 1 - m)) / 16) % 2 = 1 :=
    fun h => by simpa using hbit_lt 4 h
  have hlt32 : 5 < s → ((2 ^ s + m) / 32) % 2 + ((2 ^ s + (2 ^ s - 1 - m)) / 32) % 2 = 1 :=
    fun h => by simpa using hbit_lt 5 h
  have hlt64 : 6 < s → ((2 ^ s + m) / 64) % 2 + ((2 ^ s + (2 ^ s - 1 - m)) / 64) % 2 = 1 :=
    fun h => by simpa using hbit_lt 6 h
  have hlt128 : 7 < s → ((2 ^ s + m) / 128) % 2 + ((2 ^ s + (2 ^ s - 1 - m)) / 128) % 2 = 1 :=
    fun h => by simpa using hbit_lt 7 h
  have hlt256 : 8 < s → ((2 ^ s + m) / 256) % 2 + ((2 ^ s + (2 ^ s - 1 - m)) / 256) % 2 = 1 :=
    fun h => by simpa using hbit_lt 8 h
  have hgt2 : s < 1 → ((2 ^ s + m) / 2) % 2 = 0 ∧ ((2 ^ s + (2 ^ s - 1 - m)) / 2) % 2 = 0 :=
    fun h => by simpa using hbit_gt 1 h
  have hgt4 : s < 2 → ((2 ^ s + m) / 4) % 2 = 0 ∧ ((2 ^ s + (2 ^ s - 1 - m)) / 4) % 2 = 0 :=
    fun h => by simpa using hbit_gt 2 h
  have hgt8 : s < 3 → ((2 ^ s + m) / 8) % 2 = 0 ∧ ((2 ^ s + (2 ^ s - 1 - m)) / 8) % 2 = 0 :=
    fun h => by simpa using hbit_gt 3 h
  have hgt16 : s < 4 → ((2 ^ s + m) / 16) % 2 = 0 ∧ ((2 ^ s + (2 ^ s - 1 - m)) / 16) % 2 = 0 :=
    fun h => by simpa using hbit_gt 4 h
  have hgt32 : s < 5 → ((2 ^ s + m) / 32) % 2 = 0 ∧ ((2 ^ s + (2 ^ s - 1 - m)) / 32) % 2 = 0 :=
    fun h => by simpa using hbit_gt 5 h
  have hgt64 : s < 6 → ((2 ^ s + m) / 64) % 2 = 0 ∧ ((2 ^ s + (2 ^ s - 1 - m)) / 64) % 2 = 0 :=
    fun h => by simpa using hbit_gt 6 h
  have hgt128 : s < 7 → ((2 ^ s + m) / 128) % 2 = 0 ∧ ((2 ^ s + (2 ^ s - 1 - m)) / 128) % 2 = 0 :=
    fun h => by simpa using hbit_gt 7 h
  have hgt256 : s < 8 → ((2 ^ s + m) / 256) % 2 = 0 ∧ ((2 ^ s + (2 ^ s - 1 - m)) / 256) % 2 = 0 :=
    fun h => by simpa using hbit_gt 8 h
  have hgt512 : s < 9 → ((2 ^ s + m) / 512) % 2 = 0 ∧ ((2 ^ s + (2 ^ s - 1 - m)) / 512) % 2 = 0 :=
    fun h => by simpa using hbit_gt 9 h
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e0 : (1 + m) % 2 = 1 ∧ (1 + (1 - 1 - m)) % 2 = 1 := by simpa using hbit_eq
    have g1 := hgt2 (by decide); have g2 := hgt4 (by decide); have g3 := hgt8 (by decide)
    have g4 := hgt16 (by decide); have g5 := hgt32 (by decide); have g6 := hgt64 (by decide)
    have g7 := hgt128 (by decide); have g8 := hgt256 (by decide); have g9 := hgt512 (by decide)
    omega
  · have b0 := hlt1 (by decide)
    have e1 : ((2 + m) / 2) % 2 = 1 ∧ ((2 + (2 - 1 - m)) / 2) % 2 = 1 := by simpa using hbit_eq
    have g2 := hgt4 (by decide); have g3 := hgt8 (by decide); have g4 := hgt16 (by decide)
    have g5 := hgt32 (by decide); have g6 := hgt64 (by decide); have g7 := hgt128 (by decide)
    have g8 := hgt256 (by decide); have g9 := hgt512 (by decide)
    simp only [Nat.div_one] at b0; omega
  · have b0 := hlt1 (by decide); have b1 := hlt2 (by decide)
    have e2 : ((4 + m) / 4) % 2 = 1 ∧ ((4 + (4 - 1 - m)) / 4) % 2 = 1 := by simpa using hbit_eq
    have g3 := hgt8 (by decide); have g4 := hgt16 (by decide); have g5 := hgt32 (by decide)
    have g6 := hgt64 (by decide); have g7 := hgt128 (by decide); have g8 := hgt256 (by decide)
    have g9 := hgt512 (by decide)
    simp only [Nat.div_one] at b0; omega
  · have b0 := hlt1 (by decide); have b1 := hlt2 (by decide); have b2 := hlt4 (by decide)
    have e3 : ((8 + m) / 8) % 2 = 1 ∧ ((8 + (8 - 1 - m)) / 8) % 2 = 1 := by simpa using hbit_eq
    have g4 := hgt16 (by decide); have g5 := hgt32 (by decide); have g6 := hgt64 (by decide)
    have g7 := hgt128 (by decide); have g8 := hgt256 (by decide); have g9 := hgt512 (by decide)
    simp only [Nat.div_one] at b0; omega
  · have b0 := hlt1 (by decide); have b1 := hlt2 (by decide); have b2 := hlt4 (by decide)
    have b3 := hlt8 (by decide)
    have e4 : ((16 + m) / 16) % 2 = 1 ∧ ((16 + (16 - 1 - m)) / 16) % 2 = 1 := by simpa using hbit_eq
    have g5 := hgt32 (by decide); have g6 := hgt64 (by decide); have g7 := hgt128 (by decide)
    have g8 := hgt256 (by decide); have g9 := hgt512 (by decide)
    simp only [Nat.div_one] at b0; omega
  · have b0 := hlt1 (by decide); have b1 := hlt2 (by decide); have b2 := hlt4 (by decide)
    have b3 := hlt8 (by decide); have b4 := hlt16 (by decide)
    have e5 : ((32 + m) / 32) % 2 = 1 ∧ ((32 + (32 - 1 - m)) / 32) % 2 = 1 := by simpa using hbit_eq
    have g6 := hgt64 (by decide); have g7 := hgt128 (by decide); have g8 := hgt256 (by decide)
    have g9 := hgt512 (by decide)
    simp only [Nat.div_one] at b0; omega
  · have b0 := hlt1 (by decide); have b1 := hlt2 (by decide); have b2 := hlt4 (by decide)
    have b3 := hlt8 (by decide); have b4 := hlt16 (by decide); have b5 := hlt32 (by decide)
    have e6 : ((64 + m) / 64) % 2 = 1 ∧ ((64 + (64 - 1 - m)) / 64) % 2 = 1 := by simpa using hbit_eq
    have g7 := hgt128 (by decide); have g8 := hgt256 (by decide); have g9 := hgt512 (by decide)
    simp only [Nat.div_one] at b0; omega
  · have b0 := hlt1 (by decide); have b1 := hlt2 (by decide); have b2 := hlt4 (by decide)
    have b3 := hlt8 (by decide); have b4 := hlt16 (by decide); have b5 := hlt32 (by decide)
    have b6 := hlt64 (by decide)
    have e7 : ((128 + m) / 128) % 2 = 1 ∧ ((128 + (128 - 1 - m)) / 128) % 2 = 1 := by simpa using hbit_eq
    have g8 := hgt256 (by decide); have g9 := hgt512 (by decide)
    simp only [Nat.div_one] at b0; omega
  · have b0 := hlt1 (by decide); have b1 := hlt2 (by decide); have b2 := hlt4 (by decide)
    have b3 := hlt8 (by decide); have b4 := hlt16 (by decide); have b5 := hlt32 (by decide)
    have b6 := hlt64 (by decide); have b7 := hlt128 (by decide)
    have e8 : ((256 + m) / 256) % 2 = 1 ∧ ((256 + (256 - 1 - m)) / 256) % 2 = 1 := by simpa using hbit_eq
    have g9 := hgt512 (by decide)
    simp only [Nat.div_one] at b0; omega
  · have b0 := hlt1 (by decide); have b1 := hlt2 (by decide); have b2 := hlt4 (by decide)
    have b3 := hlt8 (by decide); have b4 := hlt16 (by decide); have b5 := hlt32 (by decide)
    have b6 := hlt64 (by decide); have b7 := hlt128 (by decide); have b8 := hlt256 (by decide)
    have e9 : ((512 + m) / 512) % 2 = 1 ∧ ((512 + (512 - 1 - m)) / 512) % 2 = 1 := by simpa using hbit_eq
    simp only [Nat.div_one] at b0; omega

private theorem pow7_1024_mod : (psi2048 ^ 1024) % q = q - 1 := by
  rw [← powNatModQ_eq psi2048 1024 (by decide)]
  decide

private theorem gmAt_pair_mul (s m : Nat) (hs : s < 10) (hm : m < 2 ^ s)
    (hi1 : 2 ^ s + m < 1024) (hi2 : 2 ^ (s + 1) - 1 - m < 1024) :
    ((gmAt (2 ^ s + m)).toNat * (gmAt (2 ^ (s + 1) - 1 - m)).toNat) % q = q - 1 := by
  rw [gmAt_eq _ hi1, gmAt_eq _ hi2,
      Nat.mul_mod (psi2048 ^ bitRev10 (2 ^ s + m) % q),
      Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q),
      ← Nat.mul_mod, ← Nat.pow_add, bitRev10_pair_sum s m hs hm]
  exact pow7_1024_mod

/-! ## Parameterized Cooley-Tukey `NTT` & Gentleman-Sande `INTT` (`1 ≤ logn ≤ 10`) -/

/-- Exact inverse of `2^logn` modulo `12289` for `1 ≤ logn ≤ 10`. -/
def invPow2ModQ : Nat → UInt32
  | 0  => 1
  | 1  => 6145
  | 2  => 9217
  | 3  => 10753
  | 4  => 11521
  | 5  => 11905
  | 6  => 12097
  | 7  => 12193
  | 8  => 12241
  | 9  => 12265
  | 10 => 12277
  | _  => 1

private theorem invPow2ModQ_spec (logn : Nat) (hlog : logn ≤ 10) :
    (invPow2ModQ logn).toNat < q ∧
    (2 ^ logn * (invPow2ModQ logn).toNat) % q = 1 := by
  have : logn = 0 ∨ logn = 1 ∨ logn = 2 ∨ logn = 3 ∨ logn = 4 ∨ logn = 5 ∨
         logn = 6 ∨ logn = 7 ∨ logn = 8 ∨ logn = 9 ∨ logn = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

/-- One forward Cooley-Tukey butterfly block of `rem` butterflies starting at `start` with stride `len`. -/
def nttBlock (f : Poly) (start len : Nat) (z : UInt32) : Nat → Poly
  | 0 => f
  | r + 1 =>
    let u := Poly.coeff f (start + r)
    let t := mulModQ z (Poly.coeff f (start + r + len))
    let f1 := f.set! (start + r) (addModQ u t)
    let f2 := f1.set! (start + r + len) (subModQ u t)
    nttBlock f2 start len z r

/-- One forward NTT stage across `blocks` butterfly blocks of half-length `len`. -/
def nttStageLoop (f : Poly) (len iBase : Nat) : Nat → Poly
  | 0 => f
  | m + 1 =>
    let fPrev := nttStageLoop f len iBase m
    let z := gmAt (iBase + m)
    nttBlock fPrev (m * (2 * len)) len z len

/-- Run the first `k` forward NTT stages (`s = 0, ..., k - 1`) for degree `2^logn`. -/
def nttStages (logn : Nat) (f : Poly) : Nat → Poly
  | 0 => f
  | k + 1 =>
    let fPrev := nttStages logn f k
    let len := 2 ^ (logn - 1 - k)
    let blocks := 2 ^ k
    nttStageLoop fPrev len blocks blocks

/-- Forward negacyclic NTT over `ℤ_12289[X] / (X^(2^logn) + 1)` (`1 ≤ logn ≤ 10`). -/
def ntt (logn : Nat) (f : Poly) : Poly :=
  nttStages logn f logn

/-- One inverse Gentleman-Sande butterfly block of `rem` butterflies. -/
def inttBlock (f : Poly) (start len : Nat) (z : UInt32) : Nat → Poly
  | 0 => f
  | r + 1 =>
    let u := Poly.coeff f (start + r)
    let v := Poly.coeff f (start + r + len)
    let f1 := f.set! (start + r) (addModQ u v)
    let f2 := f1.set! (start + r + len) (mulModQ z (subModQ v u))
    inttBlock f2 start len z r

/-- One inverse NTT stage across `blocks` butterfly blocks of half-length `len`. -/
def inttStageLoop (f : Poly) (len iTop : Nat) : Nat → Poly
  | 0 => f
  | m + 1 =>
    let fPrev := inttStageLoop f len iTop m
    let z := gmAt (iTop - m)
    inttBlock fPrev (m * (2 * len)) len z len

/-- Run the first `k` inverse NTT stages in reverse order (`s = k - 1` down to `0`). -/
def inttStages (logn : Nat) (f : Poly) : Nat → Poly
  | 0 => f
  | k + 1 =>
    let len := 2 ^ (logn - 1 - k)
    let blocks := 2 ^ k
    let iTop := 2 ^ (k + 1) - 1
    let fMid := inttStageLoop f len iTop blocks
    inttStages logn fMid k

/-- Multiply every coefficient of `f` by scalar `c < q`. -/
def scaleMod (n : Nat) (c : UInt32) (f : Poly) : Poly :=
  Array.ofFn (n := n) fun i => mulModQ c (Poly.coeff f i.val)

/-- Inverse negacyclic NTT over `ℤ_12289[X] / (X^(2^logn) + 1)` (`1 ≤ logn ≤ 10`). -/
def intt (logn : Nat) (f : Poly) : Poly :=
  scaleMod (2 ^ logn) (invPow2ModQ logn) (inttStages logn f logn)

/-! ## Polynomial Operations Mod `q = 12289` -/

/-- Pointwise multiplication in NTT domain. -/
def pointwiseMul (a b : Poly) : Poly :=
  Array.ofFn (n := a.size) fun i => mulModQ (Poly.coeff a i.val) (Poly.coeff b i.val)

/-- Pointwise polynomial addition modulo `12289`. -/
def polyAdd (a b : Poly) : Poly :=
  Array.ofFn (n := a.size) fun i => addModQ (Poly.coeff a i.val) (Poly.coeff b i.val)

/-- Pointwise polynomial subtraction modulo `12289`. -/
def polySub (a b : Poly) : Poly :=
  Array.ofFn (n := a.size) fun i => subModQ (Poly.coeff a i.val) (Poly.coeff b i.val)

/-- Negacyclic polynomial multiplication in `ℤ_12289[X] / (X^(2^logn) + 1)` via NTT. -/
def polyMulModQ (logn : Nat) (a b : Poly) : Poly :=
  intt logn (pointwiseMul (ntt logn a) (ntt logn b))

/-! ## Formal Proof of `ntt_intt_roundtrip` for All `logn ≤ 10` -/

private theorem coeff_set!_eq (f : Poly) (n : Nat) (hf : f.size = n) (i : Nat) (v : UInt32)
    (hi : i < n) :
    Poly.coeff (f.set! i v) i = v := by
  have h1 : i < f.size := by omega
  simp [Poly.coeff, Array.set!, h1]

private theorem coeff_set!_ne (f : Poly) (i j : Nat) (v : UInt32) (hne : j ≠ i) :
    Poly.coeff (f.set! i v) j = Poly.coeff f j := by
  unfold Poly.coeff
  by_cases hj : j < f.size
  · have hj' : j < (f.set! i v).size := by simpa using hj
    rw [dite_eq_left hj', dite_eq_left hj]
    unfold Array.set! Array.setIfInBounds
    split
    · exact Array.getElem_set_ne _ _ (Ne.symm hne)
    · rfl
  · have hj' : ¬ j < (f.set! i v).size := by simpa using hj
    rw [dite_eq_right hj', dite_eq_right hj]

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

private theorem nttBlock_coeff (n : Nat) (f : Poly) (hf : f.size = n) (start len : Nat)
    (z : UInt32) (rem : Nat) (hrem : rem ≤ len) (_hbnd : start + 2 * len ≤ n)
    (idx : Nat) (hidx : idx < n) :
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
    have hf1 : f1.size = n := by simp [f1, hf]
    have hf2 : f2.size = n := by simp [f2, hf1]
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
            coeff_set!_eq _ n hf _ _ (by omega : start + r < n), u, t]
        · by_cases h4 : idx = start + r + len
          · subst h4
            rw [ite_eq_right h1, ite_eq_right h2,
                ite_eq_right (by omega : ¬(start ≤ start + r + len ∧ start + r + len < start + (r + 1))),
                ite_eq_left (by omega : start + len ≤ start + r + len ∧ start + r + len < start + len + (r + 1))]
            simp only [f2, coeff_set!_eq _ n hf1 _ _ (by omega : start + r + len < n), u, t]
            rw [show start + r + len - len = start + r by omega]
          · rw [ite_eq_right h1, ite_eq_right h2,
                ite_eq_right (by omega : ¬(start ≤ idx ∧ idx < start + (r + 1))),
                ite_eq_right (by omega : ¬(start + len ≤ idx ∧ idx < start + len + (r + 1)))]
            simp only [f2, f1, coeff_set!_ne _ _ _ _ h4, coeff_set!_ne _ _ _ _ h3]

private theorem inttBlock_coeff (n : Nat) (f : Poly) (hf : f.size = n) (start len : Nat)
    (z : UInt32) (rem : Nat) (hrem : rem ≤ len) (_hbnd : start + 2 * len ≤ n)
    (idx : Nat) (hidx : idx < n) :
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
    have hf1 : f1.size = n := by simp [f1, hf]
    have hf2 : f2.size = n := by simp [f2, hf1]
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
            coeff_set!_eq _ n hf _ _ (by omega : start + r < n), u, v]
        · by_cases h4 : idx = start + r + len
          · subst h4
            rw [ite_eq_right h1, ite_eq_right h2,
                ite_eq_right (by omega : ¬(start ≤ start + r + len ∧ start + r + len < start + (r + 1))),
                ite_eq_left (by omega : start + len ≤ start + r + len ∧ start + r + len < start + len + (r + 1))]
            simp only [f2, coeff_set!_eq _ n hf1 _ _ (by omega : start + r + len < n), u, v]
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

private theorem nttStageLoop_coeff (n : Nat) (f : Poly) (hf : f.size = n)
    (len iBase blocks : Nat) (hlen : 0 < len) (hbnd : blocks * (2 * len) ≤ n)
    (idx : Nat) (hidx : idx < n) :
    Poly.coeff (nttStageLoop f len iBase blocks) idx =
      if idx < blocks * (2 * len) then
        let m := idx / (2 * len)
        let z := gmAt (iBase + m)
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
    have hprevBnd : m * (2 * len) ≤ n := by omega
    have hprevSz : (nttStageLoop f len iBase m).size = n := by rw [nttStageLoop_size, hf]
    have hmbnd : m * (2 * len) + 2 * len ≤ n := by omega
    rw [nttBlock_coeff n _ hprevSz _ len _ len (Nat.le_refl len) hmbnd idx hidx]
    by_cases hlow : m * (2 * len) ≤ idx ∧ idx < m * (2 * len) + len
    · have hdm := block_div_mod len m idx hlow.1 (by omega)
      have hidx_in : idx < (m + 1) * (2 * len) := by omega
      rw [ite_eq_left hlow, ite_eq_left hidx_in, hdm.1, ite_eq_left (by omega : idx % (2 * len) < len)]
      rw [ih hprevBnd idx hidx, ih hprevBnd (idx + len) (by omega),
          ite_eq_right (by omega : ¬(idx < m * (2 * len))),
          ite_eq_right (by omega : ¬(idx + len < m * (2 * len)))]
    · by_cases hhigh : m * (2 * len) + len ≤ idx ∧ idx < m * (2 * len) + len + len
      · have hdm := block_div_mod len m idx (by omega) (by omega)
        have hidx_in : idx < (m + 1) * (2 * len) := by omega
        rw [ite_eq_right hlow, ite_eq_left hhigh, ite_eq_left hidx_in, hdm.1,
            ite_eq_right (by omega : ¬(idx % (2 * len) < len))]
        rw [ih hprevBnd (idx - len) (by omega), ih hprevBnd idx hidx,
            ite_eq_right (by omega : ¬(idx - len < m * (2 * len))),
            ite_eq_right (by omega : ¬(idx < m * (2 * len)))]
      · rw [ite_eq_right hlow, ite_eq_right hhigh, ih hprevBnd idx hidx]
        have heq_iff : (idx < m * (2 * len)) ↔ (idx < (m + 1) * (2 * len)) := by omega
        by_cases hlt : idx < m * (2 * len)
        · rw [ite_eq_left hlt, ite_eq_left (heq_iff.mp hlt)]
        · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (heq_iff.mpr h))]

private theorem inttStageLoop_coeff (n : Nat) (f : Poly) (hf : f.size = n)
    (len iTop blocks : Nat) (hlen : 0 < len) (hbnd : blocks * (2 * len) ≤ n)
    (idx : Nat) (hidx : idx < n) :
    Poly.coeff (inttStageLoop f len iTop blocks) idx =
      if idx < blocks * (2 * len) then
        let m := idx / (2 * len)
        let z := gmAt (iTop - m)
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
    have hprevBnd : m * (2 * len) ≤ n := by omega
    have hprevSz : (inttStageLoop f len iTop m).size = n := by rw [inttStageLoop_size, hf]
    have hmbnd : m * (2 * len) + 2 * len ≤ n := by omega
    rw [inttBlock_coeff n _ hprevSz _ len _ len (Nat.le_refl len) hmbnd idx hidx]
    by_cases hlow : m * (2 * len) ≤ idx ∧ idx < m * (2 * len) + len
    · have hdm := block_div_mod len m idx hlow.1 (by omega)
      have hidx_in : idx < (m + 1) * (2 * len) := by omega
      rw [ite_eq_left hlow, ite_eq_left hidx_in, hdm.1, ite_eq_left (by omega : idx % (2 * len) < len)]
      rw [ih hprevBnd idx hidx, ih hprevBnd (idx + len) (by omega),
          ite_eq_right (by omega : ¬(idx < m * (2 * len))),
          ite_eq_right (by omega : ¬(idx + len < m * (2 * len)))]
    · by_cases hhigh : m * (2 * len) + len ≤ idx ∧ idx < m * (2 * len) + len + len
      · have hdm := block_div_mod len m idx (by omega) (by omega)
        have hidx_in : idx < (m + 1) * (2 * len) := by omega
        rw [ite_eq_right hlow, ite_eq_left hhigh, ite_eq_left hidx_in, hdm.1,
            ite_eq_right (by omega : ¬(idx % (2 * len) < len))]
        rw [ih hprevBnd idx hidx, ih hprevBnd (idx - len) (by omega),
            ite_eq_right (by omega : ¬(idx < m * (2 * len))),
            ite_eq_right (by omega : ¬(idx - len < m * (2 * len)))]
      · rw [ite_eq_right hlow, ite_eq_right hhigh, ih hprevBnd idx hidx]
        have heq_iff : (idx < m * (2 * len)) ↔ (idx < (m + 1) * (2 * len)) := by omega
        by_cases hlt : idx < m * (2 * len)
        · rw [ite_eq_left hlt, ite_eq_left (heq_iff.mp hlt)]
        · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (heq_iff.mpr h))]

private theorem scaleMod_coeff (n : Nat) (c : UInt32) (f : Poly) (idx : Nat) (hidx : idx < n) :
    Poly.coeff (scaleMod n c f) idx = mulModQ c (Poly.coeff f idx) := by
  simp [Poly.coeff, scaleMod, hidx]

private theorem scaleMod_size (n : Nat) (c : UInt32) (f : Poly) :
    (scaleMod n c f).size = n := by
  simp [scaleMod]

private theorem scaleMod_canon (n : Nat) (c : UInt32) (hc : c.toNat < q)
    (f : Poly) (hf : f.IsCanonical n) :
    (scaleMod n c f).IsCanonical n := by
  refine ⟨scaleMod_size n c f, fun i hi => ?_⟩
  rw [scaleMod_coeff n c f i hi]
  exact mulModQ_lt c (Poly.coeff f i) hc (hf.2 i hi)

private theorem block_hi_lt (n len blocks idx : Nat) (_hlen : 0 < len)
    (hin : idx < blocks * (2 * len)) (hbnd : blocks * (2 * len) ≤ n)
    (hmod : idx % (2 * len) < len) : idx + len < n := by
  have hd := Nat.div_add_mod idx (2 * len)
  have hdiv : idx / (2 * len) < blocks :=
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hin)
  have hle : (idx / (2 * len) + 1) * (2 * len) ≤ blocks * (2 * len) :=
    Nat.mul_le_mul_right _ hdiv
  rw [Nat.succ_mul, Nat.mul_comm (idx / (2 * len)) (2 * len)] at hle
  omega

private theorem nttStageLoop_canon (n : Nat) (f : Poly) (hf : f.IsCanonical n)
    (len iBase blocks : Nat) (hlen : 0 < len) (hbnd : blocks * (2 * len) ≤ n) :
    (nttStageLoop f len iBase blocks).IsCanonical n := by
  refine ⟨by rw [nttStageLoop_size, hf.1], fun idx hidx => ?_⟩
  rw [nttStageLoop_coeff n f hf.1 len iBase blocks hlen hbnd idx hidx]
  dsimp only
  by_cases hin : idx < blocks * (2 * len)
  · rw [ite_eq_left hin]
    have hz := gmAt_lt (iBase + idx / (2 * len))
    by_cases hmod : idx % (2 * len) < len
    · rw [ite_eq_left hmod]
      exact addModQ_lt _ _ (hf.2 idx hidx)
        (mulModQ_lt _ _ hz (hf.2 (idx + len) (block_hi_lt n len blocks idx hlen hin hbnd hmod)))
    · rw [ite_eq_right hmod]
      exact subModQ_lt _ _ (hf.2 (idx - len) (by omega)) (mulModQ_lt _ _ hz (hf.2 idx hidx))
  · rw [ite_eq_right hin]; exact hf.2 idx hidx

private theorem inttStageLoop_canon (n : Nat) (f : Poly) (hf : f.IsCanonical n)
    (len iTop blocks : Nat) (hlen : 0 < len) (hbnd : blocks * (2 * len) ≤ n) :
    (inttStageLoop f len iTop blocks).IsCanonical n := by
  refine ⟨by rw [inttStageLoop_size, hf.1], fun idx hidx => ?_⟩
  rw [inttStageLoop_coeff n f hf.1 len iTop blocks hlen hbnd idx hidx]
  dsimp only
  by_cases hin : idx < blocks * (2 * len)
  · rw [ite_eq_left hin]
    have hz := gmAt_lt (iTop - idx / (2 * len))
    by_cases hmod : idx % (2 * len) < len
    · rw [ite_eq_left hmod]
      exact addModQ_lt _ _ (hf.2 idx hidx)
        (hf.2 (idx + len) (block_hi_lt n len blocks idx hlen hin hbnd hmod))
    · rw [ite_eq_right hmod]
      exact mulModQ_lt _ _ hz (subModQ_lt _ _ (hf.2 idx hidx) (hf.2 (idx - len) (by omega)))
  · rw [ite_eq_right hin]; exact hf.2 idx hidx

private theorem poly_ext (n : Nat) (a b : Poly) (ha : a.size = n) (hb : b.size = n)
    (h : ∀ i, i < n → Poly.coeff a i = Poly.coeff b i) : a = b := by
  apply Array.ext (by omega)
  intro i h1 h2
  have hi := h i (by omega)
  unfold Poly.coeff at hi
  rw [dite_eq_left h1, dite_eq_left h2] at hi
  exact hi

private theorem mod_add_cancel_q {x y c : Nat} (hx : x < q) (hy : y < q) (hc : c < q)
    (h : (x + c) % q = (y + c) % q) : x = y := by
  have hq : q = 12289 := rfl
  have hred : ∀ w, w < 2 * 12289 → w % 12289 = if w < 12289 then w else w - 12289 := fun w hw => by
    by_cases hlt : w < 12289
    · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
    · rw [ite_eq_right hlt]
      have hsub : w % 12289 = ((w - 12289) + 12289) % 12289 := by
        rw [Nat.sub_add_cancel (by omega : 12289 ≤ w)]
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hq, hred (x + c) (by omega), hred (y + c) (by omega)] at h
  by_cases h1 : x + c < 12289 <;> by_cases h2 : y + c < 12289
  · rw [ite_eq_left h1, ite_eq_left h2] at h; omega
  · rw [ite_eq_left h1, ite_eq_right h2] at h; omega
  · rw [ite_eq_right h1, ite_eq_left h2] at h; omega
  · rw [ite_eq_right h1, ite_eq_right h2] at h; omega

private theorem nat_butterfly_cancel_low (u v z : Nat) :
    ((u + (z * v) % q) % q + (u + q - (z * v) % q) % q) % q = (2 * u) % q := by
  rw [Nat.add_mod ((u + (z * v) % q) % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q),
      Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.add_mod]
  have ht : (z * v) % q < q := Nat.mod_lt _ (by decide)
  have heq : (u + (z * v) % q) + (u + q - (z * v) % q) = 2 * u + q := by omega
  rw [heq, Nat.add_mod_right]

private theorem nat_butterfly_cancel_high (u v z z' : Nat) (hv : v < q)
    (hpair : (z * z') % q = q - 1) :
    (z' * ((u + q - (z * v) % q) % q + q - (u + (z * v) % q) % q) % q) % q = (2 * v) % q := by
  let t := (z * v) % q
  have ht : t < q := Nat.mod_lt _ (by decide)
  have hdiff : ((u + q - t) % q + q - (u + t) % q) % q = (2 * (q - t)) % q := by
    have hm1 : (u + q - t) % q < q := Nat.mod_lt _ (by decide)
    have hm2 : (u + t) % q < q := Nat.mod_lt _ (by decide)
    have hsum : ((u + q - t) % q + q - (u + t) % q + (u + t)) % q =
        (2 * (q - t) + (u + t)) % q := by
      have h1 : ((u + q - t) % q + q - (u + t) % q + (u + t)) % q =
          ((u + q - t) % q + q) % q := by
        rw [Nat.add_mod ((u + q - t) % q + q - (u + t) % q) (u + t) q]
        have hsub : (u + q - t) % q + q - (u + t) % q + (u + t) % q =
            (u + q - t) % q + q := by omega
        calc (((u + q - t) % q + q - (u + t) % q) % q + (u + t) % q) % q
            = (((u + q - t) % q + q - (u + t) % q) + (u + t) % q) % q := by
              rw [Nat.add_mod ((u + q - t) % q + q - (u + t) % q),
                  Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)]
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

private theorem stage_cancel (logn s : Nat) (hlog : logn ≤ 10) (hs : s < logn)
    (f : Poly) (hf : f.IsCanonical (2 ^ logn)) :
    let len := 2 ^ (logn - 1 - s)
    let blocks := 2 ^ s
    let iTop := 2 ^ (s + 1) - 1
    inttStageLoop (nttStageLoop f len blocks blocks) len iTop blocks =
      scaleMod (2 ^ logn) 2 f := by
  intro len blocks iTop
  have hlen_pos : 0 < len := Nat.pow_pos (by decide)
  have hprod : blocks * (2 * len) = 2 ^ logn := by
    have h1 : 2 * len = 2 ^ (logn - s) := by
      change 2 ^ 1 * 2 ^ (logn - 1 - s) = 2 ^ (logn - s)
      rw [← Nat.pow_add]; congr 1; omega
    rw [h1, show blocks = 2 ^ s from rfl, ← Nat.pow_add]
    congr 1; omega
  have hntt_c := nttStageLoop_canon (2 ^ logn) f hf len blocks blocks hlen_pos (by omega)
  apply poly_ext (2 ^ logn) _ _ (by rw [inttStageLoop_size, hntt_c.1]) (scaleMod_size _ 2 f)
  intro idx hidx
  rw [inttStageLoop_coeff (2 ^ logn) _ hntt_c.1 len iTop blocks hlen_pos (by omega) idx hidx,
      scaleMod_coeff (2 ^ logn) 2 f idx hidx, ite_eq_left (by omega)]
  dsimp only
  generalize hm_eq : idx / (2 * len) = m
  have hm : m < blocks := by
    have hlt_mul : idx < 2 * len * blocks := by
      have hlt_b : idx < blocks * (2 * len) := by omega
      rwa [Nat.mul_comm blocks (2 * len)] at hlt_b
    rw [← hm_eq]
    exact Nat.div_lt_of_lt_mul hlt_mul
  have hs10 : s < 10 := by omega
  have hi1 : blocks + m < 1024 := by
    have hpow : 2 ^ (s + 1) ≤ 1024 := by
      show 2 ^ (s + 1) ≤ 2 ^ 10
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hsum : blocks + blocks = 2 ^ (s + 1) := by
      change 2 ^ s + 2 ^ s = 2 ^ (s + 1); rw [Nat.pow_succ]; omega
    omega
  have hi2 : iTop - m < 1024 := by
    have hpow : 2 ^ (s + 1) ≤ 1024 := by
      show 2 ^ (s + 1) ≤ 2 ^ 10
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    change 2 ^ (s + 1) - 1 - m < 1024
    omega
  have hz1 : (gmAt (blocks + m)).toNat < q := gmAt_lt _
  have hz2 : (gmAt (iTop - m)).toNat < q := gmAt_lt _
  have hpair : ((gmAt (blocks + m)).toNat * (gmAt (iTop - m)).toNat) % q = q - 1 :=
    gmAt_pair_mul s m hs10 hm hi1 hi2
  apply UInt32.toNat_inj.mp
  rw [mulModQ_eq_mod 2 (Poly.coeff f idx) (by decide) (hf.2 idx hidx)]
  have hdm0 := Nat.div_add_mod idx (2 * len)
  rw [Nat.mul_comm (2 * len), hm_eq] at hdm0
  by_cases hmod : idx % (2 * len) < len
  · have hhi : idx + len < 2 ^ logn :=
      block_hi_lt (2 ^ logn) len blocks idx hlen_pos (by omega) (by omega) hmod
    have hdm_hi := block_div_mod len m (idx + len) (by omega) (by omega)
    rw [ite_eq_left hmod]
    rw [nttStageLoop_coeff (2 ^ logn) f hf.1 len blocks blocks hlen_pos (by omega) idx hidx,
        nttStageLoop_coeff (2 ^ logn) f hf.1 len blocks blocks hlen_pos (by omega) (idx + len) hhi]
    rw [ite_eq_left (by omega : idx < blocks * (2 * len)),
        ite_eq_left (by omega : idx + len < blocks * (2 * len))]
    dsimp only
    rw [hm_eq, ite_eq_left hmod, hdm_hi.1,
        ite_eq_right (by omega : ¬((idx + len) % (2 * len) < len)),
        Nat.add_sub_cancel]
    rw [addModQ_eq_mod _ _
          (addModQ_lt _ _ (hf.2 idx hidx) (mulModQ_lt _ _ hz1 (hf.2 (idx + len) hhi)))
          (subModQ_lt _ _ (hf.2 idx hidx) (mulModQ_lt _ _ hz1 (hf.2 (idx + len) hhi))),
        addModQ_eq_mod _ _ (hf.2 idx hidx) (mulModQ_lt _ _ hz1 (hf.2 (idx + len) hhi)),
        subModQ_eq_mod _ _ (hf.2 idx hidx) (mulModQ_lt _ _ hz1 (hf.2 (idx + len) hhi)),
        mulModQ_eq_mod _ _ hz1 (hf.2 (idx + len) hhi)]
    exact nat_butterfly_cancel_low _ _ _
  · have hrm := Nat.mod_lt idx (by omega : 0 < 2 * len)
    have hlo : idx - len < 2 ^ logn := by omega
    have hdm_lo := block_div_mod len m (idx - len) (by omega) (by omega)
    have hadd_back : idx - len + len = idx := by omega
    rw [ite_eq_right hmod]
    rw [nttStageLoop_coeff (2 ^ logn) f hf.1 len blocks blocks hlen_pos (by omega) idx hidx,
        nttStageLoop_coeff (2 ^ logn) f hf.1 len blocks blocks hlen_pos (by omega) (idx - len) hlo]
    rw [ite_eq_left (by omega : idx < blocks * (2 * len)),
        ite_eq_left (by omega : idx - len < blocks * (2 * len))]
    dsimp only
    rw [hm_eq, ite_eq_right hmod, hdm_lo.1,
        ite_eq_left (by omega : (idx - len) % (2 * len) < len),
        hadd_back]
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
    have hbh := nat_butterfly_cancel_high (Poly.coeff f (idx - len)).toNat
      (Poly.coeff f idx).toNat (gmAt (blocks + m)).toNat (gmAt (iTop - m)).toNat
      (hf.2 idx hidx) hpair
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)] at hbh
    simpa [show (2 : UInt32).toNat = 2 from rfl] using hbh

private theorem scaleMod_scaleMod (n : Nat) (a b : UInt32) (ha : a.toNat < q) (hb : b.toNat < q)
    (f : Poly) (hf : f.IsCanonical n) :
    scaleMod n a (scaleMod n b f) = scaleMod n (mulModQ a b) f := by
  apply poly_ext n _ _ (scaleMod_size n _ _) (scaleMod_size n _ _)
  intro idx hidx
  rw [scaleMod_coeff n a _ idx hidx, scaleMod_coeff n b f idx hidx,
      scaleMod_coeff n (mulModQ a b) f idx hidx]
  apply UInt32.toNat_inj.mp
  rw [mulModQ_eq_mod a _ ha (mulModQ_lt b _ hb (hf.2 idx hidx)),
      mulModQ_eq_mod b _ hb (hf.2 idx hidx),
      mulModQ_eq_mod (mulModQ a b) _ (mulModQ_lt a b ha hb) (hf.2 idx hidx),
      mulModQ_eq_mod a b ha hb]
  rw [Nat.mul_mod a.toNat, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod,
      Nat.mul_mod (a.toNat * b.toNat % q), Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.mul_mod,
      Nat.mul_assoc]

private theorem inttStageLoop_scaleC (n : Nat) (c : UInt32) (hc : c.toNat < q)
    (f : Poly) (hf : f.IsCanonical n) (len iTop blocks : Nat)
    (hlen : 0 < len) (hbnd : blocks * (2 * len) ≤ n) :
    inttStageLoop (scaleMod n c f) len iTop blocks =
      scaleMod n c (inttStageLoop f len iTop blocks) := by
  have hsc := scaleMod_canon n c hc f hf
  apply poly_ext n _ _ (by rw [inttStageLoop_size, hsc.1]) (scaleMod_size n _ _)
  intro idx hidx
  rw [inttStageLoop_coeff n (scaleMod n c f) hsc.1 len iTop blocks hlen hbnd idx hidx,
      scaleMod_coeff n c (inttStageLoop f len iTop blocks) idx hidx,
      inttStageLoop_coeff n f hf.1 len iTop blocks hlen hbnd idx hidx]
  dsimp only
  by_cases hin : idx < blocks * (2 * len)
  · rw [ite_eq_left hin, ite_eq_left hin]
    have hz := gmAt_lt (iTop - idx / (2 * len))
    by_cases hmod : idx % (2 * len) < len
    · rw [ite_eq_left hmod, ite_eq_left hmod]
      have hhi := block_hi_lt n len blocks idx hlen hin hbnd hmod
      rw [scaleMod_coeff n c f idx hidx, scaleMod_coeff n c f (idx + len) hhi]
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
      have hlo : idx - len < n := by omega
      rw [scaleMod_coeff n c f idx hidx, scaleMod_coeff n c f (idx - len) hlo]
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
      let zN := (gmAt (iTop - idx / (2 * len))).toNat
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
              rw [Nat.sub_add_cancel (Nat.le_of_lt hm1), Nat.mod_self,
                  Nat.add_comm _ ((cN * b) % q), hadd]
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
  · rw [ite_eq_right hin, ite_eq_right hin, scaleMod_coeff n c f idx hidx]

private theorem nttStages_canon (logn k : Nat) (hk : k ≤ logn)
    (f : Poly) (hf : f.IsCanonical (2 ^ logn)) :
    (nttStages logn f k).IsCanonical (2 ^ logn) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    unfold nttStages
    dsimp only
    have hprev := ih (by omega)
    have hlen : 0 < 2 ^ (logn - 1 - k) := Nat.pow_pos (by decide)
    have hprod : 2 ^ k * (2 * 2 ^ (logn - 1 - k)) ≤ 2 ^ logn := by
      have h1 : 2 * 2 ^ (logn - 1 - k) = 2 ^ (logn - k) := by
        change 2 ^ 1 * 2 ^ (logn - 1 - k) = 2 ^ (logn - k)
        rw [← Nat.pow_add]; congr 1; omega
      rw [h1, ← Nat.pow_add, show k + (logn - k) = logn by omega]
      exact Nat.le_refl _
    exact nttStageLoop_canon (2 ^ logn) _ hprev _ _ _ hlen hprod

private theorem inttStages_scaleC (logn k : Nat) (hk : k ≤ logn)
    (c : UInt32) (hc : c.toNat < q) (f : Poly) (hf : f.IsCanonical (2 ^ logn)) :
    inttStages logn (scaleMod (2 ^ logn) c f) k =
      scaleMod (2 ^ logn) c (inttStages logn f k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    unfold inttStages
    dsimp only
    have hlen : 0 < 2 ^ (logn - 1 - k) := Nat.pow_pos (by decide)
    have hprod : 2 ^ k * (2 * 2 ^ (logn - 1 - k)) ≤ 2 ^ logn := by
      have h1 : 2 * 2 ^ (logn - 1 - k) = 2 ^ (logn - k) := by
        change 2 ^ 1 * 2 ^ (logn - 1 - k) = 2 ^ (logn - k)
        rw [← Nat.pow_add]; congr 1; omega
      rw [h1, ← Nat.pow_add, show k + (logn - k) = logn by omega]
      exact Nat.le_refl _
    rw [inttStageLoop_scaleC (2 ^ logn) c hc f hf (2 ^ (logn - 1 - k)) (2 ^ (k + 1) - 1) (2 ^ k) hlen hprod]
    have hmid := inttStageLoop_canon (2 ^ logn) f hf (2 ^ (logn - 1 - k)) (2 ^ (k + 1) - 1) (2 ^ k) hlen hprod
    exact ih (by omega) _ hmid

private theorem inttStages_nttStages (logn k : Nat) (hlog : logn ≤ 10) (hk : k ≤ logn)
    (f : Poly) (hf : f.IsCanonical (2 ^ logn)) :
    inttStages logn (nttStages logn f k) k =
      scaleMod (2 ^ logn) (UInt32.ofNat (2 ^ k)) f := by
  induction k with
  | zero =>
    unfold inttStages nttStages
    apply poly_ext (2 ^ logn) _ _ hf.1 (scaleMod_size _ _ _)
    intro idx hidx
    rw [scaleMod_coeff (2 ^ logn) _ f idx hidx]
    apply UInt32.toNat_inj.mp
    have h1 : UInt32.ofNat (2 ^ 0) = 1 := rfl
    rw [h1, mulModQ_eq_mod 1 (Poly.coeff f idx) (by decide) (hf.2 idx hidx),
        show (1 : UInt32).toNat = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt (hf.2 idx hidx)]
  | succ k ih =>
    unfold inttStages nttStages
    dsimp only
    have hprev_c := nttStages_canon logn k (by omega) f hf
    rw [stage_cancel logn k hlog (by omega) _ hprev_c]
    rw [inttStages_scaleC logn k (by omega) 2 (by decide) _ hprev_c]
    rw [ih (by omega)]
    have hk_lt : (UInt32.ofNat (2 ^ k)).toNat < q := by
      have h2k : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [ui32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
      have hq : q = 12289 := rfl; omega
    rw [scaleMod_scaleMod (2 ^ logn) 2 (UInt32.ofNat (2 ^ k)) (by decide) hk_lt f hf]
    congr 1
    apply UInt32.toNat_inj.mp
    have h2k : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2k1 : 2 ^ (k + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [mulModQ_eq_mod 2 (UInt32.ofNat (2 ^ k)) (by decide) hk_lt,
        ui32_ofNat_toNat, ui32_ofNat_toNat,
        show (2 : UInt32).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega : 2 ^ k < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 2 ^ (k + 1) < 2 ^ 32),
        Nat.pow_succ', Nat.mod_eq_of_lt (by have hq : q = 12289 := rfl; omega)]

/-- Exact negacyclic NTT round-trip theorem for ALL `logn ≤ 10` (`n = 2^logn`,
    covering `n = 16`, `Falcon-512`, and `Falcon-1024`):
    for every canonical polynomial `f`, `intt logn (ntt logn f) = f`. -/
theorem ntt_intt_roundtrip (logn : Nat) (hlog : logn ≤ 10)
    (f : Poly) (hf : f.IsCanonical (2 ^ logn)) :
    intt logn (ntt logn f) = f := by
  unfold intt ntt
  rw [inttStages_nttStages logn logn hlog (Nat.le_refl logn) f hf]
  have hinv := invPow2ModQ_spec logn hlog
  have h2n : 2 ^ logn ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hlog
  have hpow_lt : (UInt32.ofNat (2 ^ logn)).toNat < q := by
    rw [ui32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
    have hq : q = 12289 := rfl; omega
  rw [scaleMod_scaleMod (2 ^ logn) (invPow2ModQ logn) (UInt32.ofNat (2 ^ logn)) hinv.1 hpow_lt f hf]
  apply poly_ext (2 ^ logn) _ _ (scaleMod_size _ _ _) hf.1
  intro idx hidx
  rw [scaleMod_coeff (2 ^ logn) _ f idx hidx]
  apply UInt32.toNat_inj.mp
  have hmul1 : mulModQ (invPow2ModQ logn) (UInt32.ofNat (2 ^ logn)) = 1 := by
    apply UInt32.toNat_inj.mp
    rw [mulModQ_eq_mod _ _ hinv.1 hpow_lt, ui32_ofNat_toNat,
        Nat.mod_eq_of_lt (by omega : 2 ^ logn < 2 ^ 32), Nat.mul_comm, hinv.2]
    rfl
  rw [hmul1, mulModQ_eq_mod 1 (Poly.coeff f idx) (by decide) (hf.2 idx hidx),
      show (1 : UInt32).toNat = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt (hf.2 idx hidx)]

/-! ## Canonical Preservation & Algebraic Lemmas for Verification Proofs -/

theorem ntt_canon (logn : Nat) (f : Poly) (hf : f.IsCanonical (2 ^ logn)) :
    (ntt logn f).IsCanonical (2 ^ logn) :=
  nttStages_canon logn logn (Nat.le_refl logn) f hf

theorem intt_canon (logn : Nat) (hlog : logn ≤ 10) (f : Poly) (hf : f.IsCanonical (2 ^ logn)) :
    (intt logn f).IsCanonical (2 ^ logn) := by
  unfold intt
  have hinv := (invPow2ModQ_spec logn hlog).1
  have hst : ∀ k, k ≤ logn → ∀ g : Poly, g.IsCanonical (2 ^ logn) →
      (inttStages logn g k).IsCanonical (2 ^ logn) := by
    intro k
    induction k with
    | zero => intro _ g hg; exact hg
    | succ k ih =>
      intro hk g hg
      unfold inttStages
      dsimp only
      have hlen : 0 < 2 ^ (logn - 1 - k) := Nat.pow_pos (by decide)
      have hprod : 2 ^ k * (2 * 2 ^ (logn - 1 - k)) ≤ 2 ^ logn := by
        have h1 : 2 * 2 ^ (logn - 1 - k) = 2 ^ (logn - k) := by
          change 2 ^ 1 * 2 ^ (logn - 1 - k) = 2 ^ (logn - k)
          rw [← Nat.pow_add]; congr 1; omega
        rw [h1, ← Nat.pow_add, show k + (logn - k) = logn by omega]
        exact Nat.le_refl _
      exact ih (by omega) _ (inttStageLoop_canon (2 ^ logn) g hg (2 ^ (logn - 1 - k)) (2 ^ (k + 1) - 1) (2 ^ k) hlen hprod)
  exact scaleMod_canon (2 ^ logn) (invPow2ModQ logn) hinv _ (hst logn (Nat.le_refl logn) f hf)

private theorem pointwiseMul_coeff (a b : Poly) (i : Nat) (hi : i < a.size) :
    Poly.coeff (pointwiseMul a b) i = mulModQ (Poly.coeff a i) (Poly.coeff b i) := by
  unfold Poly.coeff
  have hsz : i < (pointwiseMul a b).size := by simp [pointwiseMul, hi]
  rw [dite_eq_left hsz]
  simp only [pointwiseMul, Array.getElem_ofFn]
  rfl

private theorem polySub_coeff (a b : Poly) (i : Nat) (hi : i < a.size) :
    Poly.coeff (polySub a b) i = subModQ (Poly.coeff a i) (Poly.coeff b i) := by
  unfold Poly.coeff
  have hsz : i < (polySub a b).size := by simp [polySub, hi]
  rw [dite_eq_left hsz]
  simp only [polySub, Array.getElem_ofFn]
  rfl

private theorem polyAdd_coeff (a b : Poly) (i : Nat) (hi : i < a.size) :
    Poly.coeff (polyAdd a b) i = addModQ (Poly.coeff a i) (Poly.coeff b i) := by
  unfold Poly.coeff
  have hsz : i < (polyAdd a b).size := by simp [polyAdd, hi]
  rw [dite_eq_left hsz]
  simp only [polyAdd, Array.getElem_ofFn]
  rfl

theorem pointwiseMul_canon (n : Nat) (a b : Poly)
    (ha : a.IsCanonical n) (hb : b.IsCanonical n) :
    (pointwiseMul a b).IsCanonical n := by
  refine ⟨by simp [pointwiseMul, ha.1], fun i hi => ?_⟩
  rw [pointwiseMul_coeff a b i (by rw [ha.1]; exact hi)]
  exact mulModQ_lt _ _ (ha.2 i hi) (hb.2 i hi)

theorem polyMulModQ_canon (logn : Nat) (hlog : logn ≤ 10) (a b : Poly)
    (ha : a.IsCanonical (2 ^ logn)) (hb : b.IsCanonical (2 ^ logn)) :
    (polyMulModQ logn a b).IsCanonical (2 ^ logn) :=
  intt_canon logn hlog _ (pointwiseMul_canon (2 ^ logn) _ _ (ntt_canon logn a ha) (ntt_canon logn b hb))

theorem polySub_canon (n : Nat) (a b : Poly) (ha : a.IsCanonical n) (hb : b.IsCanonical n) :
    (polySub a b).IsCanonical n := by
  refine ⟨by simp [polySub, ha.1], fun i hi => ?_⟩
  rw [polySub_coeff a b i (by rw [ha.1]; exact hi)]
  exact subModQ_lt _ _ (ha.2 i hi) (hb.2 i hi)

theorem polyAdd_polySub (n : Nat) (a b : Poly) (ha : a.IsCanonical n) (hb : b.IsCanonical n) :
    polyAdd (polySub a b) b = a := by
  have hsub := polySub_canon n a b ha hb
  apply poly_ext n _ _ (by simp [polyAdd, hsub.1]) ha.1
  intro i hi
  rw [polyAdd_coeff (polySub a b) b i (by rw [hsub.1]; exact hi),
      polySub_coeff a b i (by rw [ha.1]; exact hi)]
  apply UInt32.toNat_inj.mp
  rw [addModQ_eq_mod _ _ (subModQ_lt _ _ (ha.2 i hi) (hb.2 i hi)) (hb.2 i hi),
      subModQ_eq_mod _ _ (ha.2 i hi) (hb.2 i hi)]
  have hbmod : (Poly.coeff b i).toNat % q = (Poly.coeff b i).toNat :=
    Nat.mod_eq_of_lt (hb.2 i hi)
  have hsub_le : (Poly.coeff b i).toNat ≤ (Poly.coeff a i).toNat + q := by
    have := hb.2 i hi; omega
  calc (((Poly.coeff a i).toNat + q - (Poly.coeff b i).toNat) % q + (Poly.coeff b i).toNat) % q
      = (((Poly.coeff a i).toNat + q - (Poly.coeff b i).toNat) % q +
         (Poly.coeff b i).toNat % q) % q := by rw [hbmod]
    _ = ((Poly.coeff a i).toNat + q - (Poly.coeff b i).toNat + (Poly.coeff b i).toNat) % q :=
        (Nat.add_mod _ _ _).symm
    _ = ((Poly.coeff a i).toNat + q) % q := by rw [Nat.sub_add_cancel hsub_le]
    _ = (Poly.coeff a i).toNat % q := Nat.add_mod_right _ _
    _ = (Poly.coeff a i).toNat := Nat.mod_eq_of_lt (ha.2 i hi)

end Cryptix.CertiFNDSA.Ntt
