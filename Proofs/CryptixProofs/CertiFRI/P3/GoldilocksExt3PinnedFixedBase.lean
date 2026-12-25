import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedFixedBase
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedFixedField

/-!
# The pinned batch verifier over `GoldilocksExt3` for a generated key, with base-field tuples

Concrete instance of `soundness_pinnedFixedFieldBase_sq`
(`Exec/Stark/SoundnessPinnedFixedBase.lean`) at the parameters of
`soundness_pinnedFixedField_v6_569_checked_sq` (`P3/GoldilocksExt3PinnedFixedField.lean`):
blowup `4`, at least `128` queries, query proof of work `20`, agreement `θ = 569 / 1024`
(`1 < θ * 4`), Johnson list bound `L = 5`, per-round error `(3 / 4) / 2 ^ 128`.

## Main result

* `soundness_pinnedFixedFieldBase_v6_569_checked_sq`: the bound of
  `soundness_pinnedFixedField_v6_569_checked_sq`, on the event that an accepted attempt within the
  bounds fails `BatchStatementHoldsFieldBase`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ}

/-- `soundness_pinnedFixedFieldBase_v6_569_checked_sq`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem soundness_pinnedFixedFieldBase_v6_569_checked_sqWith
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (s₀ : D) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAcceptsWith qlog s₀ starkModel sys T false f (attempt out.1) = true ∧
            BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
              (attempt out.1).2 ∧
            ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds false adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact soundness_pinnedFixedFieldBase_sqWith (qlog := qlog) s₀ starkModel sys T (569 / 1024) B false
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num)
    (by positivity) hfslots hslots hcommit hquery hwidth
    (fun d v hs => rbrSound_pcsTensorP_v6_569 (sys.withFixedCommit d) hbl hqn hqpow v hs)
    (fun d => roundErrP_le_128 (sys.withFixedCommit d) B.toBounds 5 hC hZ hβ hγ hpin)
    (by positivity) hT hadv hadvS attempt

/-- **The pinned batch verifier at `v6` over `GoldilocksExt3`, for a key generated from the
fixed traces `T`, with lookup balance in the field and base-field tuples, charging the squeeze
queries**: the hypotheses and the bound of `soundness_pinnedFixedField_v6_569_checked_sq`, on the
event that the verifier accepts an attempt `(d, a)` with `a` within the bounds, whose statement
with balance in the field and base-field tuples (`BatchStatementHoldsFieldBase`) does not
hold. -/
theorem soundness_pinnedFixedFieldBase_v6_569_checked_sq (s₀ : D) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) (B : BatchBounds)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hT : fixedTraceOk sys T = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T false f (attempt out.1) = true ∧
            BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
              (attempt out.1).2 ∧
            ¬ BatchStatementHoldsFieldBase starkModel sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds false adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_pinnedFixedFieldBase_v6_569_checked_sqWith (qlog := Stark.quotientLog) (s₀ := s₀)
    (sys := sys) (T := T) (B := B) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (hT := hT) (hfslots := hfslots) (hslots := hslots)
    (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS)
    (attempt := attempt) ..

end Cryptix.CertiFRI.P3.GoldilocksExt3
