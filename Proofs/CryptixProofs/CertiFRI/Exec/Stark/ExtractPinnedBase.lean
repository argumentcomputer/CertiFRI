import CryptixProofs.CertiFRI.Exec.Stark.ExtractPinned
import CryptixProofs.CertiFRI.Exec.Stark.BaseFieldStatement

/-!
# The pinned extractors select base-field tuples

The selection `pinnedSelect` (`Exec/Stark/ExtractPinned.lean`) takes, at every pair (shard,
active circuit) of a preamble, either a candidate (`PinnedCand`), whose first condition is
membership in the Johnson ball of the pair under the committed rows, or `0`. Under base-field
rows (`M.baseRows`), a member of the Johnson ball has base-field coefficients as soon as
`1 < θ * 2 ^ lb` and the trace height of the pair, with the blowup, exists in the field
(`inBall_coeff_mem_base`); `0` has base-field coefficients. So the selected family is a family of
base-field tuples (`TuplesBase`), with no further condition on the log or the challenges.

A family of base-field tuples that witnesses one of the statements over the extension gives,
for plain zeros, the plain statement of its stage-1 projections with base-field tables
(`exists_stageOneTables`). The lemmas `IntWitness.plainTables`, `FieldWitness.plainTables` and
`FieldWitness.plainTablesInt` state this for a single family of tuples, in the form the
extracted families use.

## Main results

* `tuplesBase_pinnedSelect`: the selection under base-field rows is a family of base-field
  tuples.
* `tuplesBase_extractPinnedFixed`: the same for the extractor `extractPinnedFixed`.
* `IntWitness.plainTables`, `StatementWitness.plainTables`: an integer witness of base-field
  tuples gives the plain witness of its stage-1 projections and base-field tables for them.
* `FieldWitness.plainTables`, `FieldWitness.plainTablesInt`: the same for a field witness, with
  balance in the field, or over the integers under the channel checks.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D]

/-! ## Base-field selections -/

section Select

variable {M : StarkModel F EF K} {sys : System F D} {com : Compiled.Committed K D} {θ : ℝ}
  {IP CP : Type} {proofs : Array (Proof F EF D IP CP)} {pinned : Array (Array (Array EF))}
  {z0 β γ : EF}

/-- **The selection under base-field rows is a family of base-field tuples**, for
`1 < θ * 2 ^ lb` and every trace height of the preamble, with the blowup, within the two-adic
subgroup: at a pair with a candidate it is a member of the Johnson ball of the pair under
base-field rows, and otherwise it is `0`. -/
theorem tuplesBase_pinnedSelect {pre : BatchPreamble F D}
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) :
    TuplesBase M pre (pinnedSelect M sys (M.baseRows com) θ proofs pinned z0 β γ pre) := by
  intro q hq i n
  by_cases hex : ∃ v, PinnedCand M sys (M.baseRows com) θ proofs pinned z0 β γ q v
  · exact inBall_coeff_mem_base (pinnedSelect_spec hq hex).1 hθ (htwo q hq) i n
  · obtain ⟨h, hdr, p⟩ := q
    have hh : pre.headers[h]? = some hdr := (mem_shardPairs_iff.mp hq).1
    have e : pinnedSelect M sys (M.baseRows com) θ proofs pinned z0 β γ pre h p = 0 := by
      simp only [pinnedSelect, hh]
      exact dite_eq_right_of_eq_false (eq_false hex)
    rw [e]
    exact ⟨0, by rw [M.base.map_zero]; exact (coeff_zero n).symm⟩

/-- **The extractor of the pinned batch verifier selects base-field tuples**, for
`1 < θ * 2 ^ lb` and every trace height of the preamble of the attempt, with the blowup, within
the two-adic subgroup. -/
theorem tuplesBase_extractPinnedFixed [DecidableEq D] [DecidableEq F] [DecidableEq EF]
    {fslots slots width : ℕ} {s₀ : D} {T : FixedTrace F} {multiArity : Bool}
    {l : Log (STAnsSponge F EF D K fslots slots width)} {a : D × PAttemptPruned F EF D}
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup)
    (htwo : ∀ q ∈ shardPairs a.2.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) :
    TuplesBase M a.2.batch.preamble (extractPinnedFixed s₀ M sys T θ multiArity l a) := by
  unfold extractPinnedFixed
  split
  · intro q _ i n
    exact ⟨0, by rw [M.base.map_zero]; exact (coeff_zero n).symm⟩
  · exact tuplesBase_pinnedSelect (sys := sys.withFixedCommit a.1) hθ htwo

end Select

/-! ## Plain witnesses with tables -/

section Plain

variable {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F} {B : BatchBounds}
  {pre : BatchPreamble F D} {R : Type} [CommRing R] {ι : F → R} {φ : R →+* K}

omit [Inhabited D] in
/-- **For plain zeros, an integer witness of base-field tuples gives the plain witness of its
stage-1 projections and base-field tables for them**, when every active circuit has the height of
its fixed trace and every trace height exists in the field. -/
theorem IntWitness.plainTables (hφ : Function.Injective φ)
    (hι : ∀ a, φ (ι a) = M.base.toModel a)
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : IntWitness M sys T B pre w) (hb : TuplesBase M pre w)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := F)) :
    ∃ t, PlainWitness M sys T B pre (fun h p => projTuple1 _ (w h p)) ∧
      StageOneTables M sys T ι pre (fun h p => projTuple1 _ (w h p)) t := by
  have hp := h.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables hφ hι hb.proj hp.2.1 hp.2.2.1 htwo
  exact ⟨t, hp, ht⟩

omit [Inhabited D] in
/-- `IntWitness.plainTables` for `StatementWitness`, which states the same conditions. -/
theorem StatementWitness.plainTables [DecidableEq D] [DecidableEq F] [DecidableEq EF]
    (hφ : Function.Injective φ) (hι : ∀ a, φ (ι a) = M.base.toModel a)
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : StatementWitness M sys T B pre w) (hb : TuplesBase M pre w)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := F)) :
    ∃ t, PlainWitness M sys T B pre (fun h p => projTuple1 _ (w h p)) ∧
      StageOneTables M sys T ι pre (fun h p => projTuple1 _ (w h p)) t :=
  IntWitness.plainTables (T := T) hφ hι h hb hplainC hT hheights htwo

omit [Inhabited D] in
/-- **For plain zeros, a field witness of base-field tuples gives the plain field witness of its
stage-1 projections and base-field tables for them**, when every active circuit has the height of
its fixed trace and every trace height exists in the field. -/
theorem FieldWitness.plainTables (hφ : Function.Injective φ)
    (hι : ∀ a, φ (ι a) = M.base.toModel a)
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : FieldWitness M sys T B pre w) (hb : TuplesBase M pre w)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := F)) :
    ∃ t, FieldWitnessPlain M sys T B pre (fun h p => projTuple1 _ (w h p)) ∧
      StageOneTables M sys T ι pre (fun h p => projTuple1 _ (w h p)) t := by
  have hp := h.plain hplainC hT hheights
  obtain ⟨t, ht⟩ := exists_stageOneTables hφ hι hb.proj hp.2.1 hp.2.2.1 htwo
  exact ⟨t, hp, ht⟩

omit [Inhabited D] in
/-- **With the channel checks, for plain zeros, a field witness of base-field tuples gives the
plain (integer) witness of its stage-1 projections and base-field tables for them.** -/
theorem FieldWitness.plainTablesInt {char : ℕ} [CharP K char] (hφ : Function.Injective φ)
    (hι : ∀ a, φ (ι a) = M.base.toModel a)
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : FieldWitness M sys T B pre w) (hb : TuplesBase M pre w)
    (hkey : balanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := F)) :
    ∃ t, PlainWitness M sys T B pre (fun h p => projTuple1 _ (w h p)) ∧
      StageOneTables M sys T ι pre (fun h p => projTuple1 _ (w h p)) t :=
  (h.toIntWitness hkey hstmt).plainTables hφ hι hb hplainC hT hheights htwo

end Plain

end Cryptix.CertiFRI.Exec.Stark
