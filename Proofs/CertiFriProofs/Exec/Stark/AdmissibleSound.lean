import CertiFri.Stark.Admissible
import CertiFriProofs.Exec.Stark.AdmissibleNum
import CertiFriProofs.Exec.Stark.Lookups
import CertiFriProofs.Exec.Stark.PcsSoundTensor
import CertiFriProofs.Exec.Stark.PrunedTensor

/-!
# What the checks of `CertiFri/Stark/Admissible.lean` prove

The executable checks on a verifying key and on the sizes of a batch
(`CertiFri.Stark.Admissible`) are stated there in terms of their own
definitions. This file turns a `true` result into the hypotheses the soundness
theorems take. The concrete `GoldilocksExt3` instances restated over these
checks are in `P3/GoldilocksExt3Checked.lean`.

## Contents

* `BatchBounds.toBounds`: the size bounds of a profile, as the proofs read them.
  `Admissible.constraintBound_eq`, `zetaBound_eq`, `cosetBound_eq`,
  `itemBound_eq`, `lenBound_eq`, `maxWidthBound_eq`, `maxOpeningsBound_eq`:
  the executable bounds are the bounds of the proofs, by definition.
* `Admissible.numericOk_sound`, `Profile.numericOk_sound`: the numeric check
  gives the size hypotheses `hC` and `hZ` of the Johnson instances, the lookup
  rounds within budget with the list factor `L`, `BoundsLE`, and the bound
  below the characteristic.
* `Admissible.openingOk_sound`: the width, opening and height hypotheses of the
  unique-decoding opening bound.
* `Admissible.singleOk_sound`: one circuit, whose lookups are plain if the key
  is admissible, and bounds of one shard.
* `Admissible.batchCoveredOk_sound`: a batch that passes the coverage check is
  `BatchCoveredPruned`.
* `Admissible.fixedOk_sound`, `heightOk_sound`, `lookupsPlainOk_sound`,
  `System.admissible_sound`: `System.FixedOk`, `System.HeightOk` and
  `Circuit.LookupsPlain` for every circuit.
-/

namespace CertiFri.Exec.Stark

open CertiFri.Stark CertiFri.Stark.Model

/-! ## The size bounds -/

/-- The size bounds of the proofs, read off those of a profile. -/
def _root_.CertiFri.Stark.BatchBounds.toBounds (B : BatchBounds) : Bounds where
  shards := B.shards
  claims := B.claims
  messages := B.messages
  len := B.len

section Checks

variable {F D : Type}

/-! ## The bounds of the executable side are those of the proofs -/

theorem _root_.CertiFri.Stark.Admissible.constraintBound_eq (sys : System F D) (d : ℕ) :
    Admissible.constraintBound sys d = constraintBound sys d :=
  rfl

theorem _root_.CertiFri.Stark.Admissible.zetaBound_eq (sys : System F D) :
    Admissible.zetaBound sys = zetaBound sys :=
  rfl

theorem _root_.CertiFri.Stark.Admissible.cosetBound_eq (sys : System F D) :
    Admissible.cosetBound sys = cosetBound sys :=
  rfl

theorem _root_.CertiFri.Stark.Admissible.itemBound_eq (sys : System F D) (B : BatchBounds) :
    Admissible.itemBound sys B = itemBound sys B.toBounds :=
  rfl

theorem _root_.CertiFri.Stark.Admissible.lenBound_eq (sys : System F D) (B : BatchBounds) :
    Admissible.lenBound sys B = lenBound sys B.toBounds :=
  rfl

theorem _root_.CertiFri.Stark.Admissible.maxWidthBound_eq (sys : System F D) (d : ℕ) :
    Admissible.maxWidthBound sys d = maxWidthBound sys d :=
  rfl

theorem _root_.CertiFri.Stark.Admissible.maxOpeningsBound_eq (sys : System F D) :
    Admissible.maxOpeningsBound sys = maxOpeningsBound sys :=
  rfl

/-! ## The numeric check -/

/-- **What the numeric check says**: the size hypotheses of the Johnson
instances (`hC`, `hZ`), the two lookup rounds within budget with the list
factor `L`, and `BoundsLE` at a number below the characteristic. -/
theorem _root_.CertiFri.Stark.Admissible.numericOk_sound {p d L : ℕ} {B : BatchBounds}
    {sys : System F D} (h : Admissible.numericOk p d L B sys = true) :
    4 * 2 ^ 128 * (L * (constraintBound sys d - 1)) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * zetaBound sys + cosetBound sys) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * (2 * itemBound sys B.toBounds)) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (L * (2 * itemBound sys B.toBounds * lenBound sys B.toBounds)) ≤
        3 * p ^ d ∧
      BoundsLE sys B.toBounds (Admissible.boundsMax sys B) ∧ Admissible.boundsMax sys B < p := by
  obtain ⟨hC, hZ, h0, h1, hp⟩ := Admissible.numericOk_spec h
  rw [Admissible.constraintBound_eq] at hC
  rw [Admissible.zetaBound_eq, Admissible.cosetBound_eq] at hZ
  rw [Admissible.itemBound_eq] at h0
  rw [Admissible.itemBound_eq, Admissible.lenBound_eq] at h1
  obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys B
  exact ⟨hC, hZ, h0, h1, ⟨hc, hl, hs, hcl, hm, hlen⟩, hp⟩

/-- `numericOk_sound` for the numeric check of a profile. -/
theorem _root_.CertiFri.Stark.Profile.numericOk_sound {P : Profile} {p d : ℕ}
    {sys : System F D} (h : P.numericOk p d sys = true) :
    4 * 2 ^ 128 * (P.listSize * (constraintBound sys d - 1)) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (P.listSize * zetaBound sys + cosetBound sys) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 * (P.listSize * (2 * itemBound sys P.bounds.toBounds)) ≤ 3 * p ^ d ∧
      4 * 2 ^ 128 *
          (P.listSize * (2 * itemBound sys P.bounds.toBounds * lenBound sys P.bounds.toBounds)) ≤
        3 * p ^ d ∧
      BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds) ∧
      Admissible.boundsMax sys P.bounds < p :=
  Admissible.numericOk_sound (L := P.listSize) (B := P.bounds) h

/-- **What the pinning check says**: the round of the pinning point of the
pinned batch verifier, `B.shards · circuits · C(L, 2) · 2 ^ maxLogDegree`
points, within budget. -/
theorem _root_.CertiFri.Stark.Admissible.pinningOk_sound {p d L : ℕ} {B : BatchBounds}
    {sys : System F D} (h : Admissible.pinningOk p d L B sys = true) :
    4 * 2 ^ 128 * (B.toBounds.shards * sys.circuits.size * (L.choose 2 * 2 ^ sys.maxLogDegree)) ≤
      3 * p ^ d := by
  have h' := Admissible.pinningOk_spec h
  rwa [← Nat.choose_two_right] at h'

/-- **What the main-width check says**: every circuit has a main column, the
hypothesis `hmainW` of the pinned theorems. -/
theorem _root_.CertiFri.Stark.Admissible.mainWidthOk_sound {sys : System F D}
    (h : Admissible.mainWidthOk sys = true) : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth :=
  fun c hc => Admissible.mainWidthOk_spec h c (Array.mem_toList_iff.mp hc)

/-- **What the opening check says**: the hypotheses `hW`, `hO` and `htwo` of
the unique-decoding opening bound. -/
theorem _root_.CertiFri.Stark.Admissible.openingOk_sound {d : ℕ} {sys : System F D}
    (h : Admissible.openingOk d sys = true) :
    maxWidthBound sys d ≤ 2 ^ 32 ∧ maxOpeningsBound sys ≤ 2 ^ 32 ∧ sys.maxLogDegree ≤ 32 :=
  Admissible.openingOk_spec h

/-! ## The size bounds of a batch -/

/-- **An accepted coverage check is coverage**: a batch that passes
`batchCoveredOk` is within the size bounds, as the soundness theorems state
it. -/
theorem _root_.CertiFri.Stark.Admissible.batchCoveredOk_sound {EF : Type} {B : BatchBounds}
    {a : BAttemptPruned F EF D} (h : Admissible.batchCoveredOk B a = true) :
    BatchCoveredPruned B.toBounds a := by
  obtain ⟨hs, hc, hm, hl⟩ := Admissible.batchCoveredOk_spec h
  exact ⟨hs, hc, hm, hl⟩

/-! ## The checks on the verifying key -/

theorem _root_.CertiFri.Stark.Admissible.fixedOk_sound {sys : System F D}
    (h : Admissible.fixedOk sys = true) : sys.FixedOk :=
  Admissible.fixedOk_spec h

theorem _root_.CertiFri.Stark.Admissible.heightOk_sound {sys : System F D}
    (h : Admissible.heightOk sys = true) : sys.HeightOk :=
  Admissible.heightOk_spec h

/-- The executable test of a plain node is `Node.Plain`. -/
theorem _root_.CertiFri.Stark.Admissible.nodeIsPlain_iff (n : Node F) :
    Admissible.nodeIsPlain n = true ↔ n.Plain := by
  cases n with
  | var col =>
    simp only [Admissible.nodeIsPlain, Node.Plain, bne_iff_ne, ne_eq]
  | pub _ =>
    simp [Admissible.nodeIsPlain, Node.Plain]
  | const _ | isFirstRow | isLastRow | isTransition | add _ _ | sub _ _ | mul _ _ | neg _ =>
    simp [Admissible.nodeIsPlain, Node.Plain]

theorem _root_.CertiFri.Stark.Admissible.circuitLookupsPlainOk_sound {c : Circuit F}
    (h : Admissible.circuitLookupsPlainOk c = true) : c.LookupsPlain := by
  obtain ⟨k, -, hnodes, hlookups⟩ := Admissible.circuitLookupsPlainOk_spec h
  exact ⟨k, fun i hi node hget =>
    (Admissible.nodeIsPlain_iff node).mp (hnodes i hi node hget), hlookups⟩

/-- **The lookups of every circuit are plain**, the hypothesis `hplain` of the
lookup theorems. -/
theorem _root_.CertiFri.Stark.Admissible.lookupsPlainOk_sound {sys : System F D}
    (h : Admissible.lookupsPlainOk sys = true) : ∀ c ∈ sys.circuits, c.LookupsPlain :=
  fun c hc => Admissible.circuitLookupsPlainOk_sound (Admissible.lookupsPlainOk_spec h c hc)

/-- **What an admissible key satisfies**: the hypotheses `hfixed`,
`hheightOk` and `hplain` of the soundness theorems. -/
theorem _root_.CertiFri.Stark.System.admissible_sound {sys : System F D}
    (h : sys.admissible = true) :
    sys.FixedOk ∧ sys.HeightOk ∧ ∀ c ∈ sys.circuits, c.LookupsPlain := by
  obtain ⟨hf, hh, hl⟩ := Admissible.admissible_spec h
  exact ⟨Admissible.fixedOk_sound hf, Admissible.heightOk_sound hh,
    Admissible.lookupsPlainOk_sound hl⟩

/-- **One circuit and one shard**, for an admissible key: the hypotheses
`hone`, `hplain` and `hshards` of the Johnson-regime lookup-balance
theorems. -/
theorem _root_.CertiFri.Stark.Admissible.singleOk_sound {B : BatchBounds} {sys : System F D}
    (hadm : sys.admissible = true) (h : Admissible.singleOk B sys = true) :
    sys.circuits.size = 1 ∧ (sys.circuits.getD 0 default).LookupsPlain ∧
      B.toBounds.shards = 1 := by
  obtain ⟨hone, hshards⟩ := Admissible.singleOk_spec h
  obtain ⟨-, -, hplain⟩ := System.admissible_sound hadm
  have hmem : sys.circuits.getD 0 default ∈ sys.circuits := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    exact Array.getElem_mem _
  exact ⟨hone, hplain _ hmem, hshards⟩

end Checks

end CertiFri.Exec.Stark
