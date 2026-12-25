import CryptixProofs.CertiFRI.P3.GoldilocksExt5
import CryptixProofs.CertiFRI.Exec.Stark.Model
import CryptixProofs.CertiFRI.Exec.Stark.Unconditional

/-!
# Goldilocks and its quintic binomial extension `Fp5` as a `StarkModel`

Constructs `GoldilocksExt5.starkModel : Exec.Stark.StarkModel Goldilocks GoldilocksExt5 Fp5Model`
for the quintic binomial extension `Fp5Model ≃+* GF(p)[X] / (X^5 - 3)` of order
`p ^ 5 = (2^64 - 2^32 + 1)^5 ≈ 2^320`, and instantiates the unconditional STARK soundness theorems
over `Goldilocks` / `GoldilocksExt5` with zero field-model or proximity assumptions.

## Contents

* `Fp5Model.extData`: degree-`5` extension basis `(1, X, X^2, X^3, X^4)` and coordinates
  `(c0, c1, c2, c3, c4)`.
* `Fp5Model.natCast_inj`, `Fp5Model.natCast_inj_le`, `Fp5Model.two_ne_zero`: natural-number cast
  injectivity below `p` and characteristic-not-two in `Fp5Model`.
* `GoldilocksExt5.starkModel`: complete `Exec.Stark.StarkModel` over `Fp5Model`.
* `GoldilocksExt5.soundness_verify`, `GoldilocksExt5.soundness_verifyBatch`,
  `GoldilocksExt5.soundness_verify_lookups`, `GoldilocksExt5.soundness_verifyBatch_lookups`:
  unconditional Horner-FRI STARK soundness theorems instantiated over `Fp5Model`.
-/

namespace Cryptix.CertiFRI.P3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle OracleComp

namespace Fp5Model

/-- The basis `(1, X, X^2, X^3, X^4)` of the quintic binomial extension `Fp[X] / (X^5 - 3)`. -/
def basis (k : ℕ) : Fp5Model :=
  match k with
  | 0 => 1
  | 1 => xElem
  | 2 => xElem * xElem
  | 3 => xElem * xElem * xElem
  | 4 => xElem * xElem * xElem * xElem
  | _ => 0

/-- The embedded base-field coordinates of an element of `Fp5Model` in basis
`(1, X, X^2, X^3, X^4)`. -/
def coord (y : Fp5Model) (k : ℕ) : Fp5Model :=
  match k with
  | 0 => embed y.c0
  | 1 => embed y.c1
  | 2 => embed y.c2
  | 3 => embed y.c3
  | 4 => embed y.c4
  | _ => 0

/-- `ExtData` for the quintic binomial extension `Fp5Model`. -/
def extData : ExtData Fp5Model where
  d := 5
  basis := basis
  coord := coord
  d_pos := by decide
  basis_zero := rfl
  sum_coord y := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    ext <;> simp [basis, coord, embed, xElem]

/-- Natural numbers embed into `Fp5Model` via the base-field embedding `embedHom`. -/
theorem natCast_eq_embedHom (n : ℕ) : (n : Fp5Model) = embedHom (n : GoldilocksField) := by
  induction n with
  | zero => exact (map_zero embedHom).symm
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, map_add, map_one, ih]

/-- Natural numbers below `Goldilocks.order` are distinct in `Fp5Model`. -/
theorem natCast_inj {a b : ℕ} (ha : a < Goldilocks.order) (hb : b < Goldilocks.order)
    (h : (a : Fp5Model) = (b : Fp5Model)) : a = b := by
  rw [natCast_eq_embedHom, natCast_eq_embedHom] at h
  have hbase : (a : GoldilocksField) = (b : GoldilocksField) := embedHom_injective h
  have hval := congrArg ZMod.val hbase
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval

/-- Natural numbers of at most `N < Goldilocks.order` are distinct in `Fp5Model`. -/
theorem natCast_inj_le {N : ℕ} (hNp : N < Goldilocks.order) (a b : ℕ) (ha : a ≤ N) (hb : b ≤ N)
    (h : (a : Fp5Model) = (b : Fp5Model)) : a = b :=
  natCast_inj (lt_of_le_of_lt ha hNp) (lt_of_le_of_lt hb hNp) h

/-- Two is not zero in `Fp5Model`. -/
theorem two_ne_zero : (2 : Fp5Model) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : Fp5Model) = ((0 : ℕ) : Fp5Model) := by simpa using h
  have := natCast_inj (a := 2) (b := 0) (by unfold Goldilocks.order; decide)
    (by unfold Goldilocks.order; decide) h'
  omega

end Fp5Model

namespace GoldilocksExt5

/-- **Complete `Exec.Stark.StarkModel` for `Goldilocks` and its quintic binomial extension
`GoldilocksExt5` over `Fp5Model` (`|Fp5Model| = p ^ 5 ≈ 2 ^ 320`).** -/
def starkModel : StarkModel Goldilocks GoldilocksExt5 Fp5Model where
  toFieldModel := goldilocksExt5_fieldModel
  extData := Fp5Model.extData
  degree_eq := rfl
  toBasis_size _ := rfl
  toBasis x k hk := by
    change k < 5 at hk
    interval_cases k <;> rfl
  ofBasis a ha := by
    change GoldilocksExt5.toModel (ExtensionOps.ofBasis a) =
      ∑ k ∈ Finset.range 5,
        goldilocksExt5_fieldModel.base.toModel (a.getD k 0) * Fp5Model.extData.basis k
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    change GoldilocksExt5.toModel
        ⟨a[0]?.getD Goldilocks.zero, a[1]?.getD Goldilocks.zero, a[2]?.getD Goldilocks.zero,
         a[3]?.getD Goldilocks.zero, a[4]?.getD Goldilocks.zero⟩ =
      Fp5Model.embedHom (Goldilocks.toZMod (a.getD 0 0)) * Fp5Model.basis 0 +
      Fp5Model.embedHom (Goldilocks.toZMod (a.getD 1 0)) * Fp5Model.basis 1 +
      Fp5Model.embedHom (Goldilocks.toZMod (a.getD 2 0)) * Fp5Model.basis 2 +
      Fp5Model.embedHom (Goldilocks.toZMod (a.getD 3 0)) * Fp5Model.basis 3 +
      Fp5Model.embedHom (Goldilocks.toZMod (a.getD 4 0)) * Fp5Model.basis 4
    have h0 : a.getD 0 0 = a[0]?.getD Goldilocks.zero := Array.getD_eq_getD_getElem?
    have h1 : a.getD 1 0 = a[1]?.getD Goldilocks.zero := Array.getD_eq_getD_getElem?
    have h2 : a.getD 2 0 = a[2]?.getD Goldilocks.zero := Array.getD_eq_getD_getElem?
    have h3 : a.getD 3 0 = a[3]?.getD Goldilocks.zero := Array.getD_eq_getD_getElem?
    have h4 : a.getD 4 0 = a[4]?.getD Goldilocks.zero := Array.getD_eq_getD_getElem?
    rw [h0, h1, h2, h3, h4]
    ext <;> simp [GoldilocksExt5.toModel, Fp5Model.basis, Fp5Model.embed, Fp5Model.xElem]
  generator k hk :=
    (goldilocks_twoAdicGenerator_isPrimitiveRoot k hk).map_of_injective Fp5Model.embedHom_injective
  generator_sq k hk := by
    change Fp5Model.embedHom (Goldilocks.toZMod (Goldilocks.twoAdicGenerator (k + 1))) ^ 2 =
      Fp5Model.embedHom (Goldilocks.toZMod (Goldilocks.twoAdicGenerator k))
    rw [← map_pow, goldilocks_twoAdicGenerator_sq k hk]
  shift_ne := fun h => by
    change Fp5Model.embedHom Goldilocks.generator.toZMod = 0 at h
    exact goldilocks_cosetShift_ne_zero
      (Fp5Model.embedHom_injective (h.trans (map_zero Fp5Model.embedHom).symm))

/-- The underlying `FieldModel` of `GoldilocksExt5.starkModel` is `goldilocksExt5_fieldModel`. -/
@[simp] theorem starkModel_toFieldModel :
    starkModel.toFieldModel = goldilocksExt5_fieldModel := rfl

/-- The extension degree of `GoldilocksExt5.starkModel` is `5`. -/
@[simp] theorem starkModel_extData_d : starkModel.extData.d = 5 := rfl

section HornerSoundness

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] {slots width : ℕ}
  (sys : System Goldilocks D) (B : Bounds) {δ : ℝ}

/-- **Soundness of `Stark.verify` (Horner FRI) over Goldilocks quintic extension `Fp5Model`.** -/
theorem soundness_verify (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ}
    (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order) (htwo : sys.maxLogDegree ≤ 32)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (SAns Goldilocks GoldilocksExt5 D Fp5Model slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttempt Goldilocks GoldilocksExt5 D) :
    prob (fun out l => ∃ f : ∀ x, SAns Goldilocks GoldilocksExt5 D Fp5Model slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyAccepts starkModel sys f (attempt out.1) = true ∧
          Covered B (attempt out.1) ∧
          Violates starkModel sys (1 - δ) l f (attempt out.1))
      (experiment starkModel sys adv attempt) [] ≤
      (Q + shardQueries sys 32 : ℕ) * starkErr starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + shardQueries sys 32 : ℕ) * ((Q + shardQueries sys 32 : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verify_ud starkModel sys B hδ hrate hfixed hheightOk hshards hN
    (Fp5Model.natCast_inj_le hNp) htwo hslots hcommit hquery hwidth hadv attempt

/-- **Soundness of `Stark.verifyBatch` (Horner FRI) over Goldilocks quintic extension
`Fp5Model`.** -/
theorem soundness_verifyBatch (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (SAns Goldilocks GoldilocksExt5 D Fp5Model slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttempt Goldilocks GoldilocksExt5 D) :
    prob (fun out l => ∃ f : ∀ x, SAns Goldilocks GoldilocksExt5 D Fp5Model slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchAccepts starkModel sys f (attempt out.1) = true ∧
          BatchCovered B (attempt out.1) ∧
          BatchViolates starkModel sys (1 - δ) l f (attempt out.1))
      (batchExperiment starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueries sys 32 : ℕ) * starkErr starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + B.shards * shardQueries sys 32 : ℕ) *
          ((Q + B.shards * shardQueries sys 32 : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verifyBatch_ud starkModel sys B hδ hrate hfixed hheightOk hN
    (Fp5Model.natCast_inj_le hNp) htwo hslots hcommit hquery hwidth hadv attempt

/-- **`Stark.verify` (Horner FRI) over `Fp5Model` only accepts balanced lookups.** -/
theorem soundness_verify_lookups (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hNp : N < Goldilocks.order) (htwo : sys.maxLogDegree ≤ 32)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (SAns Goldilocks GoldilocksExt5 D Fp5Model slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttempt Goldilocks GoldilocksExt5 D) :
    prob (fun out l => ∃ f : ∀ x, SAns Goldilocks GoldilocksExt5 D Fp5Model slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyAccepts starkModel sys f (attempt out.1) = true ∧
          Covered B (attempt out.1) ∧
          ¬ LookupsBalanced starkModel sys (1 - δ) B l (attempt out.1))
      (experiment starkModel sys adv attempt) [] ≤
      (Q + shardQueries sys 32 : ℕ) * starkErr starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + shardQueries sys 32 : ℕ) * ((Q + shardQueries sys 32 : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verify_lookups_ud starkModel sys B hδ hrate hplain Fp5Model.two_ne_zero hfixed
    hheightOk hshards hN (Fp5Model.natCast_inj_le hNp) htwo hslots hcommit hquery hwidth hadv
    attempt

/-- **`Stark.verifyBatch` (Horner FRI) over `Fp5Model` only accepts balanced lookups.** -/
theorem soundness_verifyBatch_lookups (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (SAns Goldilocks GoldilocksExt5 D Fp5Model slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttempt Goldilocks GoldilocksExt5 D) :
    prob (fun out l => ∃ f : ∀ x, SAns Goldilocks GoldilocksExt5 D Fp5Model slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchAccepts starkModel sys f (attempt out.1) = true ∧
          BatchCovered B (attempt out.1) ∧
          ¬ BatchLookupsBalanced starkModel sys (1 - δ) B l (attempt out.1))
      (batchExperiment starkModel sys B adv attempt) [] ≤
      (Q + B.shards * shardQueries sys 32 : ℕ) * starkErr starkModel sys B δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + B.shards * shardQueries sys 32 : ℕ) *
          ((Q + B.shards * shardQueries sys 32 : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verifyBatch_lookups_ud starkModel sys B hδ hrate hplain Fp5Model.two_ne_zero hfixed
    hheightOk hN (Fp5Model.natCast_inj_le hNp) htwo hslots hcommit hquery hwidth hadv attempt

end HornerSoundness

end GoldilocksExt5

end Cryptix.CertiFRI.P3
