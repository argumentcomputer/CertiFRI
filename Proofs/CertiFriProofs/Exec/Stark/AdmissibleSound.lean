import CertiFri.Stark.Admissible
import CertiFriProofs.Exec.Stark.AdmissibleNum
import CertiFriProofs.P3.GoldilocksExt3JohnsonStark

/-!
# What the checks of `CertiFri/Stark/Admissible.lean` prove

The executable checks on a verifying key and on the sizes of a batch
(`CertiFri.Stark.Admissible`) are stated there in terms of their own
definitions. This file turns a `true` result into the hypotheses the soundness
theorems take, and restates the concrete Johnson-regime instances with those
checks in place of their numeric and structural hypotheses.

## Contents

* `BatchBounds.toBounds`: the size bounds of a profile, as the proofs read them.
  `Admissible.constraintBound_eq`, `zetaBound_eq`, `cosetBound_eq`,
  `itemBound_eq`, `lenBound_eq`: the executable bounds are the bounds of the
  proofs, by definition.
* `Admissible.numericOk_sound`, `Profile.numericOk_sound`: the numeric check
  gives the size hypotheses `hC` and `hZ` of the Johnson instances, the lookup
  rounds within budget with the list factor `L`, `BoundsLE`, and the bound
  below the characteristic.
* `Admissible.batchCoveredOk_sound`: a batch that passes the coverage check is
  `BatchCoveredPruned`.
* `Admissible.fixedOk_sound`, `heightOk_sound`, `lookupsPlainOk_sound`,
  `System.admissible_sound`: `System.FixedOk`, `System.HeightOk` and
  `Circuit.LookupsPlain` for every circuit.
* `GoldilocksExt3.lookupRoundErr_le_128`: over `GoldilocksExt3`, the two
  lookup rounds of `roundErr`, multiplied by `L`, are within
  `(3 / 4) / 2 ^ 128`.
* `GoldilocksExt3.soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked` and
  the other `_checked` theorems: the Johnson-regime instances of
  `P3/GoldilocksExt3JohnsonStark.lean`, with `System.admissible` and
  `Admissible.numericOk` in place of `hfixed`, `hheightOk`, `hN`, `hNp`, `hC`
  and `hZ`.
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

end Checks

end CertiFri.Exec.Stark

namespace CertiFri.P3.GoldilocksExt3

open CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Exec CertiFri.Exec.Stark
  CertiFri.Oracle CertiFri.PcsRbr OracleComp CertiFri.P3.Exec

section LookupRounds

variable {D : Type}

/-- **The lookup rounds over `GoldilocksExt3`**: under the numeric check with
list size `L`, the errors of the two lookup rounds of the STARK (`β` and `γ`),
multiplied by `L`, are at most `(3 / 4) / 2 ^ 128`. -/
theorem lookupRoundErr_le_128 (sys : System Goldilocks D) {L : ℕ} {B : BatchBounds}
    (hnum : Admissible.numericOk Goldilocks.order 3 L B sys = true) (εpcs : ℝ) {i : ℕ}
    (hi : i < 2) :
    (L : ℝ) * roundErr starkModel sys B.toBounds εpcs i ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  obtain ⟨-, -, h0, h1, -, -⟩ := Admissible.numericOk_sound hnum
  have hpos : 0 < Fintype.card Fp3Model := Fintype.card_pos
  unfold roundErr
  split_ifs with hi0 hi1
  · exact mul_div_card_le_128 h0 Fp3Model.card_fp3Model hpos
  · exact mul_div_card_le_128 h1 Fp3Model.card_fp3Model hpos
  all_goals exact absurd hi (by omega)

end LookupRounds

section JohnsonStark

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : BatchBounds)

/-- `soundness_verifyBatchTensorPrunedSpongeJ_v6_569` with the checks of an
admissible key and the numeric check at `L = 5` in place of its structural and
numeric hypotheses. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked (s₀ : D)
    (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B.toBounds adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, -, -, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := CertiFri.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchTensorPrunedSpongeJ_v6_569 B.toBounds s₀ sys hbl hqn hqpow hfixed
    hheightOk hN hNp hC hZ hfslots hslots hcommit hquery hwidth hadv attempt

/-- `soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest64` with the checks
of an admissible key and the numeric check at `L = 5` in place of its
structural and numeric hypotheses. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest64_checked (s₀ : Digest64)
    (sys : System Goldilocks Digest64)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 ≤ 2 ^ 128)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest64) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest64 Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B.toBounds adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 := by
  obtain ⟨hC, hZ, -, -, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := CertiFri.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchTensorPrunedSpongeJ_v6_569_digest64 B.toBounds s₀ sys hbl hqn hqpow
    hfixed hheightOk hN hNp hC hZ hfslots hslots hcommit hquery hwidth hadv hQ attempt

/-- `soundness_verifyBatchTensorPrunedSpongeJ_v6_71` with the checks of an
admissible key and the numeric check at `L = 5` in place of its structural and
numeric hypotheses. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ_v6_71_checked (s₀ : D)
    (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (71 / 128) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ starkModel sys B.toBounds adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, -, -, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := CertiFri.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchTensorPrunedSpongeJ_v6_71 B.toBounds s₀ sys hbl hqn hqpow hfixed
    hheightOk hN hNp hC hZ hfslots hslots hcommit hquery hwidth hadv attempt

/-- `soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced`
with the checks of an admissible key and the numeric check at `L = 8` in place
of its structural and numeric hypotheses. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced_checked (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (77 / 256) l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, -, -, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := CertiFri.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced B.toBounds s₀ sys
    hfri hfixed hheightOk hN hNp hC hZ hfslots hslots hwidth hadv attempt

/-- `soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk`
with the checks of an admissible key and the numeric check at `L = 10` in place
of its structural and numeric hypotheses. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk_checked (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 B sys = true)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 D) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f (attempt out.1) = true ∧
            BatchCoveredPruned B.toBounds (attempt out.1) ∧
            BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (37 / 128) l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ starkModel sys hcap B.toBounds adv
        attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, -, -, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, -⟩ := CertiFri.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchTensorMultiArityPrunedSpongeJ_ultraCompact400KBZk B.toBounds s₀ sys
    hfri hfixed hheightOk hN hNp hC hZ hfslots hslots hwidth hadv attempt

end JohnsonStark

end CertiFri.P3.GoldilocksExt3
