import CryptixProofs.CertiFRI.P3.ByteZk
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Zk
import CryptixProofs.CertiFRI.Exec.TensorExec
import CryptixProofs.CertiFRI.Exec.SoundnessZk
import CryptixProofs.CertiFRI.Exec.Zk.V6ZkHvzk
import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkHeights
import CryptixProofs.CertiFRI.Theory.Oracle.SaltedHiding
import CryptixProofs.CertiFRI.Theory.Zk.FoldLift

/-!
# The shipped challenge decoding of the hiding verifier and its bad challenges

`P3/ByteZk.lean` states byte-level zero knowledge with a decoding `dec` of the transcript's
challenges into the algebraic challenges of the zero-knowledge model, left abstract. This file
defines that decoding from the challenges the hiding verifier itself draws, for the model of
several heights (`Exec/Zk/HidingHvzkHeights.lean`, `HChal`, `HGood`), and bounds the probability
of bad challenges.

## The challenges of the verifier

* `zkChallenges chal sys proof s`: the challenges `Stark.checkAfterChallengesTensorZk` draws from
  the state `s` reached after the lookup challenges: `α`, `ζ` (`Stark.mainChallenges`) and the
  tensor schedule, the folding challenges `β_i` and the query indices
  (`Fri.transcriptFromTensor` on the claims `Stark.openingClaimsZk` at `ζ`).
  `checkAfterChallengesTensorZk_eq` and `verifyTensorZk_eq` (both `rfl`) restate the verifier
  with every challenge it reads taken from `zkChallenges` (at `zkSingleState` for the
  single-proof verifier `Stark.verifyTensorZk`); `zkChallenges_schedule` and `sample_spec`: the
  schedule is `Fri.TensorSchedule.sample`, its weights the tensor expansions of its challenges.

## The decoding

* `decWeight t o col`: the opening weight of group `o` times the column weight of `col`.
  `toModel_reducedOpeningsTensor`: the reduced opening the verifier computes at level `j` of a
  query is `∑_{o, col} decWeight t oIdx col · (claimed − opened) / (z − x)` with `x` the decoded
  point `ldePoint nLog j index`; so the decoded weights are the multipliers of the verifier.
* `ldePoint nLog j index = 7 · ω^{rev}`: the base point at which the verifier reads level `j`
  (`toModel_cosetPoint`); `layerPts`: the distinct such points of the queries (`mem_layerPts`).
* `Layout`: public data placing each weight of the model in the claims (opening group within its
  height, column) and each height layer at its FRI level; `decH C WR L nLog c : HChal C WR`.

## Good decoded challenges (deterministic)

* `ldePoint_pow_ne_one`: `(7 · d) ^ 2^k ≠ 1` for `d` in the two-adic subgroup, `k ≤ 32`.
* `mem_range_of_pow_eq_one`: `ζ ^ 2^k = 1` with `k ≤ 32` puts `ζ` in the base field.
* `span_cR_of_not_algBad`: the randomizer weights `decWeight t oR i` span the extension over the
  base field when `1, r₀, r₁, r₀ r₁` do (`Exec.FpSpan3`) and the opening weight of `oR` is
  nonzero (`tensorWeight_lt_four`, `span_top_of_fpSpan3`).
* `hGood_decH`: for heights `2 ^ kN h ≤ 2^32`, denominators `X^N − 1` and the row counts,
  `HGood C (decH …)` holds when `ζ ∉ F` and the randomizer weights span; the query conditions
  (`xs_inj`, `xs_N`, `den_x`, `one_nmem`, the counts) hold for every challenge.
* `hGood_of_not_bad`: `¬ (AlgBad ∨ BetaBad)` of the sample `algSampleOf c` gives `HGood` and
  `β₀` off the conjugates of `ζ`.

## The bad-challenge bound (uniform challenges)

`AlgSample kOpen = K × (K × K) × (Fin kOpen → K) × K` holds `ζ`, `r₀, r₁`, the opening
challenges and `β₀`. `AlgBad oR`: `ζ ∈ F`, `¬ FpSpan3 (1, r₀, r₁, r₀ r₁)`, or a zero opening
weight of `oR`; `BetaBad`: `β₀` a root of `conjQuot F ζ`.

* `avg_algBad_le`: `Pr[AlgBad] ≤ 1/p² + 2/p² + kOpen/p³ = ByteZk.algBad kOpen`
  (`avg_mem_range`, `avg_not_fpSpan3_le` from `Exec.fp3_tensor4_span_failure_prob_le`,
  `avg_tensorWeight_eq_zero_le`).
* `avg_algBad_betaBad_le`: `Pr[AlgBad ∨ BetaBad] ≤ algBad kOpen + 2/p³`
  (`avg_conjQuot_root_le`).

## Not covered

That the shipped challenger produces `algSampleOf` with the uniform law of `AlgSample` (fresh
transcript digests and rejection sampling, parts (1) and (2) of `ByteZk.ShippedBadBound`); that
the layout `L` matches the claims of `Stark.openingClaimsZk` (a statement about the shape of the
proof); the decoding into the one-height `Zk.Hiding.Chal C WR m` of `ByteZk`, whose fixed `m` and
`Good.xs_inj` do not fit the shipped queries: independent query indices collide, which the
several-heights model absorbs by taking the distinct points.
-/

namespace Cryptix.CertiFRI.P3.DecodeZk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open Polynomial Module

/-! ## Indicators and averages -/

section Avg

/-- The indicator of a proposition. -/
noncomputable def ind (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  unfold ind
  split <;> norm_num

theorem ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 := by
  unfold ind
  simp [h]

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind
  by_cases hp : p
  · simp [hp, h hp]
  · simp only [hp, ↓reduceIte]
    split <;> norm_num

theorem ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  unfold ind
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem ind_exists_le {ι : Type*} [Fintype ι] (p : ι → Prop) :
    ind (∃ i, p i) ≤ ∑ i, ind (p i) := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    have h1 : ind (p i) = 1 := by unfold ind; simp [hi]
    calc ind (∃ i, p i) ≤ 1 := by unfold ind; split <;> norm_num
      _ = ind (p i) := h1.symm
      _ ≤ ∑ j, ind (p j) :=
        Finset.single_le_sum (f := fun j => ind (p j)) (fun j _ => ind_nonneg _)
          (Finset.mem_univ i)
  · rw [ind_of_not h]
    exact Finset.sum_nonneg fun j _ => ind_nonneg _

theorem avg_ind {R : Type*} [Fintype R] (p : R → Prop) [DecidablePred p] :
    avg (fun r => ind (p r)) = ((Finset.univ.filter p).card : ℝ) / Fintype.card R := by
  rw [← avg_indicator]
  refine congrArg avg (funext fun r => ?_)
  unfold ind
  by_cases h : p r <;> simp [h]

theorem avg_sum {R ι : Type*} [Fintype R] [Fintype ι] (g : ι → R → ℝ) :
    avg (fun r => ∑ i, g i r) = ∑ i, avg (g i) := by
  simp only [avg, Finset.sum_div]
  exact Finset.sum_comm

theorem avg_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℝ) :
    avg (fun x : A × B => f x.1) = avg f := by
  rw [avg_prod]
  simp only [avg_const]

theorem avg_snd {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] (f : B → ℝ) :
    avg (fun x : A × B => f x.2) = avg f := by
  rw [avg_prod]
  exact avg_const (avg f)

end Avg

/-! ## The bad algebraic challenges -/

section Bad

open Fp3Model

theorem order_pos : (0 : ℝ) < (Goldilocks.order : ℝ) := by
  exact_mod_cast (Fact.out : Nat.Prime Goldilocks.order).pos

theorem card_fp3Model_real : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
  rw [card_fp3Model]
  push_cast
  ring

/-- `ζ` uniform in the extension lies in the base field with probability `1 / p²`. -/
theorem avg_mem_range :
    avg (fun ζ : Fp3Model => ind (ζ ∈ (algebraMap GoldilocksField Fp3Model).range)) =
      1 / (Goldilocks.order : ℝ) ^ 2 := by
  classical
  have hset : (Finset.univ.filter fun ζ : Fp3Model =>
      ζ ∈ (algebraMap GoldilocksField Fp3Model).range) =
      Finset.univ.image (algebraMap GoldilocksField Fp3Model) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      RingHom.mem_range]
  rw [avg_ind, hset]
  exact fp3_baseField_prob_eq

/-- Two uniform column challenges `r₀, r₁` give tensor weights `1, r₀, r₁, r₀ r₁` that fail to
span the extension over the base field with probability at most `2 / p²`. -/
theorem avg_not_fpSpan3_le :
    avg (fun r : Fp3Model × Fp3Model =>
        ind (¬ Exec.FpSpan3 (![1, r.1, r.2, r.1 * r.2] : Fin 4 → Fp3Model))) ≤
      2 / (Goldilocks.order : ℝ) ^ 2 := by
  classical
  refine le_of_eq_of_le ?_ Exec.fp3_tensor4_span_failure_prob_le
  rw [avg_ind, Nat.card_eq_fintype_card (α := Fp3Model × Fp3Model), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- A uniform opening challenge vector gives the opening weight of a fixed group the value `0`
with probability at most `kOpen / p³`: the weight is a product of some of the challenges. -/
theorem avg_tensorWeight_eq_zero_le {kOpen : ℕ} (o : Fin (2 ^ kOpen)) :
    avg (fun r : Fin kOpen → Fp3Model => ind (tensorWeight r o = 0)) ≤
      kOpen / (Goldilocks.order : ℝ) ^ 3 := by
  classical
  have hle : ∀ r : Fin kOpen → Fp3Model,
      ind (tensorWeight r o = 0) ≤ ∑ b : Fin kOpen, ind (r b = 0) := by
    intro r
    refine (ind_mono fun h => ?_).trans (ind_exists_le fun b => r b = 0)
    unfold tensorWeight at h
    obtain ⟨b, -, hb⟩ := Finset.prod_eq_zero_iff.mp h
    refine ⟨b, ?_⟩
    split_ifs at hb with hbit
    · exact hb
    · exact absurd hb one_ne_zero
  refine (avg_mono hle).trans (le_of_eq ?_)
  rw [avg_sum]
  have hone : ∀ b : Fin kOpen,
      avg (fun r : Fin kOpen → Fp3Model => ind (r b = 0)) = 1 / (Goldilocks.order : ℝ) ^ 3 := by
    intro b
    rw [avg_apply_eval_fun b (fun x : Fp3Model => ind (x = 0)), avg_ind, card_fp3Model_real]
    rw [Finset.filter_eq' Finset.univ (0 : Fp3Model)]
    simp
  simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A nonzero polynomial of degree at most `2` has at most two roots. -/
theorem card_filter_eval_eq_zero_le {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    {q : L[X]} (hq0 : q ≠ 0) (hdeg : q.natDegree ≤ 2) :
    (Finset.univ.filter fun β : L => q.eval β = 0).card ≤ 2 := by
  calc (Finset.univ.filter fun β : L => q.eval β = 0).card ≤ q.roots.toFinset.card := by
        refine Finset.card_le_card fun β hβ => ?_
        rw [Finset.mem_filter] at hβ
        rw [Multiset.mem_toFinset, mem_roots hq0]
        exact hβ.2
    _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := card_roots' q
    _ ≤ 2 := hdeg

/-- The quotient of the minimal polynomial of `ζ` by `X - ζ` is nonzero, of degree at most `2`. -/
theorem conjQuot_ne_zero_natDegree_le (ζ : Fp3Model) :
    Zk.conjQuot GoldilocksField ζ ≠ 0 ∧ (Zk.conjQuot GoldilocksField ζ).natDegree ≤ 2 := by
  have hint : IsIntegral GoldilocksField ζ := Algebra.IsIntegral.isIntegral ζ
  have hmin0 : minpoly GoldilocksField ζ ≠ 0 := minpoly.ne_zero hint
  refine ⟨fun h => hmin0 ?_, ?_⟩
  · have h1 := Zk.map_minpoly_eq_mul_conjQuot GoldilocksField ζ
    rw [h, mul_zero, Polynomial.map_eq_zero] at h1
    exact h1
  · rw [Zk.natDegree_conjQuot]
    have : (minpoly GoldilocksField ζ).natDegree ≤ finrank GoldilocksField Fp3Model :=
      minpoly.natDegree_le ζ
    rw [finrank_fp3Model] at this
    omega

/-- For a fixed `ζ`, a uniform `β` is a root of the quotient of the minimal polynomial of `ζ`
by `X - ζ` (a conjugate of `ζ` other than `ζ` itself) with probability at most `2 / p³`. -/
theorem avg_conjQuot_root_le (ζ : Fp3Model) :
    avg (fun β : Fp3Model => ind ((Zk.conjQuot GoldilocksField ζ).eval β = 0)) ≤
      2 / (Goldilocks.order : ℝ) ^ 3 := by
  classical
  have hcard := card_filter_eval_eq_zero_le (conjQuot_ne_zero_natDegree_le ζ).1
    (conjQuot_ne_zero_natDegree_le ζ).2
  rw [avg_ind, card_fp3Model_real]
  have hcard' : ((Finset.univ.filter fun β : Fp3Model =>
      (Zk.conjQuot GoldilocksField ζ).eval β = 0).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hcard' (pow_nonneg order_pos.le 3)

/-- The algebraic challenges of the hiding verifier, as field elements: `ζ`, the first two
column challenges `r₀, r₁`, the `kOpen` opening challenges and the first folding challenge
`β₀`. Uniform samples of this type model the ideal challenger. -/
abbrev AlgSample (kOpen : ℕ) : Type :=
  Fp3Model × (Fp3Model × Fp3Model) × (Fin kOpen → Fp3Model) × Fp3Model

/-- **Bad algebraic challenges** for the randomizer opening group `oR`: `ζ` in the base field,
the tensor weights `1, r₀, r₁, r₀ r₁` of the randomizer columns not spanning the extension, or a
zero opening weight of the randomizer. -/
def AlgBad {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (s : AlgSample kOpen) : Prop :=
  s.1 ∈ (algebraMap GoldilocksField Fp3Model).range ∨
    ¬ Exec.FpSpan3 (![1, s.2.1.1, s.2.1.2, s.2.1.1 * s.2.1.2] : Fin 4 → Fp3Model) ∨
    tensorWeight s.2.2.1 oR = 0

/-- The extra bad event of several heights: `β₀` a conjugate of `ζ` other than `ζ`. -/
def BetaBad {kOpen : ℕ} (s : AlgSample kOpen) : Prop :=
  (Zk.conjQuot GoldilocksField s.1).eval s.2.2.2 = 0

/-- **The algebraic bad-challenge bound**: for uniform challenges,
`Pr[AlgBad] ≤ 1/p² + 2/p² + kOpen/p³ = algBad kOpen`. -/
theorem avg_algBad_le {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) :
    avg (fun s : AlgSample kOpen => ind (AlgBad oR s)) ≤ ByteZk.algBad kOpen := by
  have hle : ∀ s : AlgSample kOpen, ind (AlgBad oR s) ≤
      ind (s.1 ∈ (algebraMap GoldilocksField Fp3Model).range) +
        (ind (¬ Exec.FpSpan3 (![1, s.2.1.1, s.2.1.2, s.2.1.1 * s.2.1.2] : Fin 4 → Fp3Model)) +
          ind (tensorWeight s.2.2.1 oR = 0)) := by
    intro s
    exact (ind_or_le _ _).trans (add_le_add le_rfl (ind_or_le _ _))
  refine (avg_mono hle).trans ?_
  rw [avg_add, avg_add]
  have h1 : avg (fun s : AlgSample kOpen =>
      ind (s.1 ∈ (algebraMap GoldilocksField Fp3Model).range)) = 1 / (Goldilocks.order : ℝ) ^ 2 :=
    (avg_fst (B := (Fp3Model × Fp3Model) × (Fin kOpen → Fp3Model) × Fp3Model)
      (fun ζ : Fp3Model => ind (ζ ∈ (algebraMap GoldilocksField Fp3Model).range))).trans
      avg_mem_range
  have h2 : avg (fun s : AlgSample kOpen =>
      ind (¬ Exec.FpSpan3 (![1, s.2.1.1, s.2.1.2, s.2.1.1 * s.2.1.2] : Fin 4 → Fp3Model))) ≤
      2 / (Goldilocks.order : ℝ) ^ 2 := by
    refine le_of_eq_of_le ((avg_snd (A := Fp3Model)
      (fun t : (Fp3Model × Fp3Model) × (Fin kOpen → Fp3Model) × Fp3Model =>
        ind (¬ Exec.FpSpan3 (![1, t.1.1, t.1.2, t.1.1 * t.1.2] : Fin 4 → Fp3Model)))).trans
      (avg_fst (B := (Fin kOpen → Fp3Model) × Fp3Model) (fun r : Fp3Model × Fp3Model =>
        ind (¬ Exec.FpSpan3 (![1, r.1, r.2, r.1 * r.2] : Fin 4 → Fp3Model))))) ?_
    exact avg_not_fpSpan3_le
  have h3 : avg (fun s : AlgSample kOpen => ind (tensorWeight s.2.2.1 oR = 0)) ≤
      kOpen / (Goldilocks.order : ℝ) ^ 3 := by
    refine le_of_eq_of_le ((avg_snd (A := Fp3Model)
      (fun t : (Fp3Model × Fp3Model) × (Fin kOpen → Fp3Model) × Fp3Model =>
        ind (tensorWeight t.2.1 oR = 0))).trans ((avg_snd (A := Fp3Model × Fp3Model)
      (fun t : (Fin kOpen → Fp3Model) × Fp3Model => ind (tensorWeight t.1 oR = 0))).trans
      (avg_fst (B := Fp3Model) (fun r : Fin kOpen → Fp3Model => ind (tensorWeight r oR = 0)))))
      ?_
    exact avg_tensorWeight_eq_zero_le oR
  rw [h1]
  unfold ByteZk.algBad
  have hsplit : (3 : ℝ) / (Goldilocks.order : ℝ) ^ 2 =
      1 / (Goldilocks.order : ℝ) ^ 2 + 2 / (Goldilocks.order : ℝ) ^ 2 := by ring
  rw [hsplit]
  linarith

/-- **The bad-challenge bound with the multi-height condition on `β₀`**:
`Pr[AlgBad ∨ BetaBad] ≤ algBad kOpen + 2 / p³`. -/
theorem avg_algBad_betaBad_le {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) :
    avg (fun s : AlgSample kOpen => ind (AlgBad oR s ∨ BetaBad s)) ≤
      ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 := by
  refine (avg_mono fun s => ind_or_le _ _).trans ?_
  rw [avg_add]
  refine add_le_add (avg_algBad_le oR) ?_
  rw [avg_prod]
  refine (avg_mono fun ζ => le_of_eq_of_le ?_ (avg_conjQuot_root_le ζ)).trans
    (avg_const _).le
  exact (avg_snd (A := Fp3Model × Fp3Model) (fun t : (Fin kOpen → Fp3Model) × Fp3Model =>
      ind ((Zk.conjQuot GoldilocksField ζ).eval t.2 = 0))).trans
    (avg_snd (A := Fin kOpen → Fp3Model)
      (fun β : Fp3Model => ind ((Zk.conjQuot GoldilocksField ζ).eval β = 0)))

end Bad

/-! ## The challenges the hiding verifier draws -/

section Verifier

variable {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D]

/-- **The challenges of the hiding verifier after the lookup challenges**, drawn from the
challenger state `s` as `Stark.checkAfterChallengesTensorZk` draws them: `α` and `ζ`
(`Stark.mainChallenges`), then the tensor batching schedule, the folding challenges and the query
indices of the opening proof (`Fri.transcriptFromTensor`, on the claims `Stark.openingClaimsZk`
at `ζ`). -/
def zkChallenges (chal : Challenger σ F EF D) (sys : Stark.System F D)
    {InputProof CommitProof : Type} (proof : Stark.Proof F EF D InputProof CommitProof) (s : σ) :
    Stark.Challenges σ EF × Fri.TensorChallenges EF :=
  let ch := Stark.mainChallenges chal s proof
  let claims := Stark.openingClaimsZk sys proof ch.zeta
  (ch, Fri.transcriptFromTensor chal ch.state sys.fri (Fri.claimShape claims)
    (Fri.claimValues claims) proof.openingProof)

/-- **The hiding verifier runs on `zkChallenges`**: after the lookup challenges, the check of a
hiding proof is the check at `ζ`, the opening proof against the claims at `ζ` with the tensor
schedule, folding challenges and query indices of `zkChallenges`, and the constraints at `α`, `ζ`
of `zkChallenges`. -/
theorem checkAfterChallengesTensorZk_eq (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (chal : Challenger σ F EF D) (sys : Stark.System F D)
    (proof : Stark.Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) (s : σ)
    (beta gamma acc : EF) :
    Stark.checkAfterChallengesTensorZk inputMmcs friMmcs chal sys proof s beta gamma acc =
      let c := zkChallenges chal sys proof s
      let claims := Stark.openingClaimsZk sys proof c.1.zeta
      (Stark.zetaOkZk sys proof c.1.zeta
        && Stark.tensorCapOk sys.fri (Fri.claimShape claims)
        && (Fri.widthsUniform claims
          && (Fri.shapeOk (F := F) sys.fri (Fri.claimShape claims)
                (claims.map (·.commitment)) (Fri.claimPoints claims) (Fri.claimValues claims)
                proof.openingProof
            && Fri.verifyWithTensor inputMmcs friMmcs sys.fri (Fri.claimShape claims)
                (claims.map (·.commitment)) (Fri.claimPoints claims) (Fri.claimValues claims)
                proof.openingProof c.2))
        && Stark.constraintsOkZk sys proof beta gamma acc c.1.alpha c.1.zeta) :=
  rfl

/-- The state from which the hiding single-proof verifier `Stark.verifyTensorZk` draws
`zkChallenges`: after the first message and the lookup challenges. -/
def zkSingleState (chal : Challenger σ F EF D) (init : σ) (sys : Stark.System F D)
    (claims : Array (Array F)) {InputProof CommitProof : Type}
    (proof : Stark.Proof F EF D InputProof CommitProof) : σ :=
  (Stark.lookupChallenges chal (chal.observeAll init (Stark.firstMessage sys proof claims))).2.2

/-- **The hiding single-proof verifier runs on `zkChallenges` at `zkSingleState`.** -/
theorem verifyTensorZk_eq (hp : Stark.HidingParams) (inputMmcs : Mmcs F D)
    (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : Stark.System F D)
    (claims : Array (Array F))
    (proof : Stark.Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof) :
    Stark.verifyTensorZk hp inputMmcs friMmcs chal init sys claims proof =
      (Stark.shapeOkZk hp sys proof && Stark.residual proof == 0 &&
        let lc := Stark.lookupChallenges chal
          (chal.observeAll init (Stark.firstMessage sys proof claims))
        let acc := Stark.claimsAccumulator lc.1 lc.2.1 claims
        acc.1 && Stark.checkAfterChallengesTensorZk inputMmcs friMmcs chal sys proof
          (zkSingleState chal init sys claims proof) lc.1 lc.2.1 acc.2) :=
  rfl

/-- The tensor schedule of `zkChallenges` is sampled by `Fri.TensorSchedule.sample` after the
claimed values, for the widest matrix and the most opening groups of one height. -/
theorem zkChallenges_schedule (chal : Challenger σ F EF D) (sys : Stark.System F D)
    {InputProof CommitProof : Type} (proof : Stark.Proof F EF D InputProof CommitProof) (s : σ) :
    let c := zkChallenges chal sys proof s
    let claims := Stark.openingClaimsZk sys proof c.1.zeta
    c.2.schedule = (Fri.TensorSchedule.sample chal
      (chal.observeAll c.1.state ((Fri.claimValues claims).toList.map .ext))
      (Fri.maxWidth (Fri.claimShape claims))
      (Fri.maxOpeningsPerHeight sys.fri.logBlowup (Fri.claimShape claims))).1 :=
  rfl

omit [FieldOps F] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] in
/-- A sampled schedule expands its own challenges, `tensorNumChallenges` of each kind. -/
theorem sample_spec (chal : Challenger σ F EF D) (s : σ) (mw mo : ℕ) :
    let t := (Fri.TensorSchedule.sample chal s mw mo).1
    t.colWeights = Fri.tensorWeights t.colChallenges mw ∧
      t.openWeights = Fri.tensorWeights t.openChallenges mo ∧
      t.colChallenges.size = Fri.tensorNumChallenges mw ∧
      t.openChallenges.size = Fri.tensorNumChallenges mo := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [Fri.TensorSchedule.sample, List.size_toArray, Exec.length_sampleExtMany]
  · simp only [Fri.TensorSchedule.sample, List.size_toArray, Exec.length_sampleExtMany]

end Verifier

/-! ## The decoding -/

section Decode

/-- The weight by which the verifier multiplies column `col` of the `o`-th opening group of a
height in its reduced opening: the opening weight of the group times the column weight. -/
noncomputable def decWeight (t : Fri.TensorChallenges GoldilocksExt3) (o col : ℕ) : Fp3Model :=
  GoldilocksExt3.toModel (t.schedule.openWeights.getD o 0 * t.schedule.colWeights.getD col 0)

/-- The base-field point at which the verifier reads, at FRI level `j` of a first domain of
log size `nLog`, the query of index `index`: `7 · ω^{rev}`. -/
noncomputable def ldePoint (nLog j index : ℕ) : GoldilocksField :=
  Goldilocks.toZMod (TwoAdicOps.cosetShift * Fri.domainPoint (F := Goldilocks) nLog j (index >>> j))

/-- The distinct points at which the verifier reads level `j`. -/
noncomputable def layerPts (t : Fri.TensorChallenges GoldilocksExt3) (nLog j : ℕ) :
    Finset GoldilocksField :=
  (t.indices.toList.map (ldePoint nLog j)).toFinset

/-- Public data that places the objects of the algebraic model in the claims of the verifier:
the FRI level of each height layer, and for each weight of the model the opening group (its
index among the groups of its height, as `Fri.levelOpenings` lists them) and the column. -/
structure Layout (n w S P R : ℕ) where
  lvl : Fin (R + 1) → ℕ
  oZ : Fin n × Fin w → ℕ
  cZ : Fin n × Fin w → ℕ
  oZg : Fin n × Fin w → ℕ
  cZg : Fin n × Fin w → ℕ
  oS : Fin n × (Fin S × Fin 3) → ℕ
  cS : Fin n × (Fin S × Fin 3) → ℕ
  oM : Fin P × Fin 3 → ℕ
  cM : Fin P × Fin 3 → ℕ
  /-- The opening group of the randomizer (columns `0, …, W_R - 1`). -/
  oR : ℕ

open Zk.HidingHeights in
/-- **The shipped decoding.** From the challenges the verifier draws (`zkChallenges`): `ζ`; on
each layer the distinct query points of its level, enumerated in increasing order of the finset
enumeration; and every batching weight, `decWeight` at the group and column of the layout. -/
noncomputable def decH {σ : Type} {n w S P R : ℕ}
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (WR : ℕ) (L : Layout n w S P R) (nLog : ℕ)
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3) :
    HChal C WR where
  ζ := GoldilocksExt3.toModel c.1.zeta
  mq h := (layerPts c.2 nLog (L.lvl h)).card
  xs h ℓ := ((layerPts c.2 nLog (L.lvl h)).equivFin.symm ℓ).1
  wZ ci := decWeight c.2 (L.oZ ci) (L.cZ ci)
  wZg ci := decWeight c.2 (L.oZg ci) (L.cZg ci)
  wS cs := decWeight c.2 (L.oS cs) (L.cS cs)
  wM pj := decWeight c.2 (L.oM pj) (L.cM pj)
  cR i := decWeight c.2 L.oR i

/-- The query point of the verifier, read in `Fp3Model`, is the decoded base point. -/
theorem toModel_cosetPoint (nLog j index : ℕ) :
    GoldilocksExt3.toModel (Fri.cosetPoint (F := Goldilocks) nLog j (index >>> j)) =
      algebraMap GoldilocksField Fp3Model (ldePoint nLog j index) :=
  goldilocksExt3_fieldModel.embed _

/-- The decoded points of a layer are exactly the points the verifier reads there. -/
theorem mem_layerPts {t : Fri.TensorChallenges GoldilocksExt3} {nLog j : ℕ}
    {x : GoldilocksField} :
    x ∈ layerPts t nLog j ↔ ∃ index ∈ t.indices.toList, ldePoint nLog j index = x := by
  unfold layerPts
  rw [List.mem_toFinset, List.mem_map]

/-- **The decoded weights are the multipliers of the verifier.** At level `j` of a query, the
reduced opening of the verifier, read in `Fp3Model`, is the sum over the opening groups `o` of
the level (the `oIdx`-th of the level) and their columns `c` of
`decWeight t oIdx c · (claimed − opened) / (z − x)`, `x` the decoded query point. -/
theorem toModel_reducedOpeningsTensor (nLog rounds : ℕ) (levels : ℕ → List Fri.OpeningRef)
    (t : Fri.TensorChallenges GoldilocksExt3) (points values : Array GoldilocksExt3)
    (rows : Array (Array (Array Goldilocks))) (index : ℕ) (j : Fin (rounds + 1))
    (hw : ∀ o ∈ levels j, (Fri.claimedRow values o).size =
      (Fri.openedRow rows o.batch o.matrix).size) :
    GoldilocksExt3.toModel ((Fri.reducedOpeningsTensor (F := Goldilocks) nLog rounds levels
        t.schedule points values rows index).getD j 0) =
      ((levels j).zipIdx.map fun (o, oIdx) =>
        ∑ c : Fin (Fri.claimedRow values o).size, decWeight t oIdx c *
          ((GoldilocksExt3.toModel ((Fri.claimedRow values o).getD c 0) -
              algebraMap GoldilocksField Fp3Model
                (Goldilocks.toZMod ((Fri.openedRow rows o.batch o.matrix).getD c 0))) *
            (GoldilocksExt3.toModel (points.getD o.pointIdx 0) -
              algebraMap GoldilocksField Fp3Model (ldePoint nLog j index))⁻¹)).sum := by
  have hget : (Fri.reducedOpeningsTensor (F := Goldilocks) nLog rounds levels t.schedule points
      values rows index).getD j 0 =
      Fri.reducedOpeningTensor t.schedule
        (Fri.cosetPoint (F := Goldilocks) nLog j.val (index >>> j.val))
        ((levels j).zipIdx.map fun (o, oIdx) =>
          (oIdx, points.getD o.pointIdx 0, Fri.claimedRow values o,
            Fri.openedRow rows o.batch o.matrix)) := by
    simp [Fri.reducedOpeningsTensor, Array.getD, Nat.le_of_lt_succ j.isLt]
  rw [hget]
  have hsize : ∀ item ∈ ((levels j).zipIdx.map fun (o, oIdx) =>
      (oIdx, points.getD o.pointIdx 0, Fri.claimedRow values o,
        Fri.openedRow rows o.batch o.matrix)), item.2.2.1.size = item.2.2.2.size := by
    intro item hm
    obtain ⟨⟨o, oIdx⟩, hmem, rfl⟩ := List.mem_map.mp hm
    exact hw o (List.fst_mem_of_mem_zipIdx hmem)
  refine (Exec.toModel_reducedOpeningTensor goldilocksExt3_fieldModel _ _ _ hsize).trans ?_
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun ⟨o, oIdx⟩ _ => ?_)
  change GoldilocksExt3.toModel (t.schedule.openWeights.getD oIdx 0) * _ = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hx := toModel_cosetPoint nLog j.val index
  change GoldilocksExt3.toModel _ * (GoldilocksExt3.toModel _ * ((_ - Fp3Model.embedHom _) *
    (_ - GoldilocksExt3.toModel _)⁻¹)) = _
  rw [hx]
  unfold decWeight
  rw [GoldilocksExt3.toModel_mul, mul_assoc]
  rfl

end Decode

/-! ## Good decoded challenges -/

section Good

open Zk.HidingHeights

theorem order_sub_one : Goldilocks.order - 1 = 2 ^ 32 * (2 ^ 32 - 1) := by
  unfold Goldilocks.order
  norm_num

/-- An element `ζ` of the extension with `ζ ^ 2^k = 1`, `k ≤ 32`, lies in the base field: `2^k`
divides `p - 1`, so `ζ ^ p = ζ`, and the `p` elements of the base field are already all the
roots of `X^p - X`. -/
theorem mem_range_of_pow_eq_one {ζ : Fp3Model} {k : ℕ} (hk : k ≤ 32) (h : ζ ^ 2 ^ k = 1) :
    ζ ∈ (algebraMap GoldilocksField Fp3Model).range := by
  classical
  have hp1 : 1 < Goldilocks.order := (Fact.out : Nat.Prime Goldilocks.order).one_lt
  have hpk : Goldilocks.order = 2 ^ k * (2 ^ (32 - k) * (2 ^ 32 - 1)) + 1 := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk, ← order_sub_one]
    omega
  have hζp : ζ ^ Goldilocks.order = ζ := by
    rw [hpk, pow_succ, pow_mul, h, one_pow, one_mul]
  by_contra hζ
  have hP0 : (X ^ Goldilocks.order - X : Fp3Model[X]) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (R := Fp3Model) hp1
  have hroot : ∀ x : Fp3Model, x ^ Goldilocks.order = x →
      x ∈ (X ^ Goldilocks.order - X : Fp3Model[X]).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
    simp [hx]
  have hsub : insert ζ (Finset.univ.image (algebraMap GoldilocksField Fp3Model)) ⊆
      (X ^ Goldilocks.order - X : Fp3Model[X]).roots.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hroot _ hζp
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      refine hroot _ ?_
      rw [← map_pow, ZMod.pow_card]
  have hnot : ζ ∉ Finset.univ.image (algebraMap GoldilocksField Fp3Model) := fun hm => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hm
    exact hζ ⟨a, rfl⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, card_range_algebraMap_fp3Model] at h1
  have h2 : (X ^ Goldilocks.order - X : Fp3Model[X]).roots.toFinset.card ≤ Goldilocks.order :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (Polynomial.natDegree_X_pow_sub_X (R := Fp3Model) hp1).le)
  omega

theorem toZMod_generator : Goldilocks.toZMod Goldilocks.generator = 7 := by
  have h7 : Goldilocks.toZMod Goldilocks.generator = ((7 : ℕ) : GoldilocksField) := by
    unfold Goldilocks.generator
    rw [Goldilocks.toZMod_ofUInt64]
    rfl
  rw [h7]
  norm_num

/-- **The query points are never in a trace domain.** A decoded point `7 · d`, `d` in the
two-adic subgroup of order `2 ^ nLog`, has `(7 · d) ^ 2^k ≠ 1` for every `k ≤ 32`. -/
theorem ldePoint_pow_ne_one {nLog j index k : ℕ} (hn : nLog ≤ 32) (hk : k ≤ 32) :
    ldePoint nLog j index ^ 2 ^ k ≠ 1 := by
  have hg := goldilocks_twoAdicGenerator_isPrimitiveRoot nLog hn
  have hdp : Goldilocks.toZMod (Fri.domainPoint (F := Goldilocks) nLog j (index >>> j)) =
      (Goldilocks.toZMod (Goldilocks.twoAdicGenerator nLog) ^ 2 ^ j) ^
        reverseBitsLen (index >>> j) (nLog - j) :=
    (Exec.toModel_fieldPow goldilocks_refines _ _).trans
      (congrArg (· ^ _) (Exec.toModel_fieldPow goldilocks_refines _ _))
  have hd : (Goldilocks.toZMod (Fri.domainPoint (F := Goldilocks) nLog j (index >>> j))) ^
      2 ^ 32 = 1 := by
    rw [hdp, ← pow_mul, ← pow_mul]
    exact (hg.pow_eq_one_iff_dvd _).mpr
      (Dvd.dvd.mul_left (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 hn) _) _)
  have hl : ldePoint nLog j index =
      7 * Goldilocks.toZMod (Fri.domainPoint (F := Goldilocks) nLog j (index >>> j)) := by
    unfold ldePoint
    rw [Goldilocks.toZMod_mul]
    exact congrArg (· * _) toZMod_generator
  rw [hl]
  exact Exec.goldilocks_coset_disjoint_from_trace hk hd

/-- The number of decoded points of a level is at most the number of queries. -/
theorem card_layerPts_le (t : Fri.TensorChallenges GoldilocksExt3) (nLog j : ℕ) :
    (layerPts t nLog j).card ≤ t.indices.size := by
  unfold layerPts
  refine (List.toFinset_card_le _).trans ?_
  simp

/-- **Small tensor weights.** With at least two challenges, the weights `0, 1, 2, 3` are
`1, r₀, r₁, r₀ r₁`. -/
theorem tensorWeight_lt_four {L : Type*} [CommSemiring L] {k : ℕ} (hk : 2 ≤ k) (r : Fin k → L)
    (i : Fin 4) (hik : i.val < 2 ^ k) :
    tensorWeight r ⟨i.val, hik⟩ = (![1, r ⟨0, by omega⟩, r ⟨1, by omega⟩,
      r ⟨0, by omega⟩ * r ⟨1, by omega⟩] : Fin 4 → L) i := by
  unfold tensorWeight
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rw [← Finset.prod_subset (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)))
    (fun b _ hb => ?_), Finset.prod_pair h01]
  · fin_cases i <;> simp <;> intro h <;> exact absurd h (by decide)
  · have hb2 : 2 ≤ b.val := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hb
      omega
    have hlt : i.val < 2 ^ b.val :=
      lt_of_lt_of_le i.isLt ((Nat.pow_le_pow_right (by norm_num) hb2).trans' (by norm_num))
    simp [Nat.testBit_eq_false_of_lt hlt]

/-- Four weights `u · v i` with `u ≠ 0` and `v` spanning the extension span it. -/
theorem span_top_of_fpSpan3 {WR : ℕ} (hWR : 4 ≤ WR) (cR : Fin WR → Fp3Model) {u : Fp3Model}
    (hu : u ≠ 0) {v : Fin 4 → Fp3Model} (hv : Exec.FpSpan3 v)
    (hcR : ∀ i : Fin 4, cR ⟨i.val, by omega⟩ = u * v i) :
    Submodule.span GoldilocksField (Set.range cR) = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨a, ha⟩ := hv (u⁻¹ * y)
  have hy : y = ∑ i : Fin 4, a i • cR ⟨i.val, by omega⟩ := by
    simp only [hcR, Fp3Model.smul_def']
    calc y = u * (u⁻¹ * y) := by rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
      _ = u * ∑ i : Fin 4, Fp3Model.embed (a i) * v i := by rw [ha]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
  rw [hy]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- At least two column challenges for at least four columns. -/
theorem two_le_tensorNumChallenges {mw : ℕ} (h : 4 ≤ mw) : 2 ≤ Fri.tensorNumChallenges mw := by
  unfold Fri.tensorNumChallenges
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  have : 1 ≤ Nat.log2 (mw - 1) := (Nat.le_log2 (by omega)).mpr (by omega)
  omega

/-- The algebraic sample of the decoded challenges: `ζ`, the first two column challenges, the
opening challenges and the first folding challenge, read in `Fp3Model`. -/
noncomputable def algSampleOf {σ : Type}
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3) :
    AlgSample c.2.schedule.openChallenges.size :=
  (GoldilocksExt3.toModel c.1.zeta,
    (GoldilocksExt3.toModel (c.2.schedule.colChallenges.getD 0 0),
      GoldilocksExt3.toModel (c.2.schedule.colChallenges.getD 1 0)),
    fun b => GoldilocksExt3.toModel c.2.schedule.openChallenges[b.val],
    GoldilocksExt3.toModel (c.2.betas.getD 0 0))

/-- **The randomizer weights span the extension** when the algebraic sample is not bad: the
schedule is sampled (`Fri.TensorSchedule.sample`) for at least `W_R ≥ 4` columns, and the
randomizer group `oR` is one of the opening groups. -/
theorem span_cR_of_not_algBad {σ D : Type} (chal : Challenger σ Goldilocks GoldilocksExt3 D)
    (s : σ) {mw mo WR : ℕ}
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3)
    (hsched : c.2.schedule = (Fri.TensorSchedule.sample chal s mw mo).1) (hWR : 4 ≤ WR)
    (hmw : WR ≤ mw) {oR : ℕ} (hoR : oR < mo)
    (hbad : ∀ h : oR < 2 ^ c.2.schedule.openChallenges.size, ¬ AlgBad ⟨oR, h⟩ (algSampleOf c)) :
    Submodule.span GoldilocksField (Set.range fun i : Fin WR => decWeight c.2 oR i) = ⊤ := by
  obtain ⟨hcolW, hopenW, hcolS, hopenS⟩ := sample_spec chal s mw mo
  rw [← hsched] at hcolW hopenW hcolS hopenS
  have hoR' : oR < 2 ^ c.2.schedule.openChallenges.size := by
    rw [hopenS]
    exact lt_two_pow_tensorNumChallenges hoR
  have hk : 2 ≤ c.2.schedule.colChallenges.size := by
    rw [hcolS]
    exact two_le_tensorNumChallenges (by omega)
  have hgood := hbad hoR'
  simp only [AlgBad, not_or] at hgood
  obtain ⟨-, hspan, hw⟩ := hgood
  have hu : GoldilocksExt3.toModel (c.2.schedule.openWeights.getD oR 0) =
      tensorWeight (fun b : Fin c.2.schedule.openChallenges.size =>
        GoldilocksExt3.toModel c.2.schedule.openChallenges[b.val]) ⟨oR, hoR'⟩ := by
    rw [hopenW]
    exact Exec.toModel_tensorWeights_getD goldilocksExt3_refines _ mo oR hoR hoR'
  refine span_top_of_fpSpan3 hWR _ (u := GoldilocksExt3.toModel
    (c.2.schedule.openWeights.getD oR 0)) (hu ▸ hw) (not_not.mp hspan) fun i => ?_
  have hi : i.val < 2 ^ c.2.schedule.colChallenges.size :=
    lt_of_lt_of_le i.isLt ((Nat.pow_le_pow_right (by norm_num) hk).trans' (by norm_num))
  have hcol : GoldilocksExt3.toModel (c.2.schedule.colWeights.getD i.val 0) =
      tensorWeight (fun b : Fin c.2.schedule.colChallenges.size =>
        GoldilocksExt3.toModel c.2.schedule.colChallenges[b.val]) ⟨i.val, hi⟩ := by
    rw [hcolW]
    exact Exec.toModel_tensorWeights_getD goldilocksExt3_refines _ mw i.val (by omega) hi
  show GoldilocksExt3.toModel (_ * _) = _
  rw [GoldilocksExt3.toModel_mul, hcol, tensorWeight_lt_four hk]
  have h0 : c.2.schedule.colChallenges.getD 0 0 = c.2.schedule.colChallenges[0] := by
    unfold Array.getD
    split
    · rfl
    · omega
  have h1 : c.2.schedule.colChallenges.getD 1 0 = c.2.schedule.colChallenges[1] := by
    unfold Array.getD
    split
    · rfl
    · omega
  simp only [algSampleOf, h0, h1]

/-- **Good decoded challenges.** For a batch whose layers have heights `2 ^ kN h`, `kN h ≤ 32`,
denominators `X ^ N - 1`, and enough rows for the queries (`hcount`, `hmask`, `q` the number of
queries), the decoding `decH` of the challenges of the verifier is `HGood` as soon as `ζ` is
outside the base field and the randomizer weights span the extension: the query conditions hold
for every challenge. -/
theorem hGood_decH {σ : Type} {n w S P R : ℕ}
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (WR : ℕ) (L : Layout n w S P R) (nLog : ℕ)
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3)
    (kN : Fin (R + 1) → ℕ) (hN : ∀ h, C.N h = 2 ^ kN h) (hk : ∀ h, kN h ≤ 32) (hn : nLog ≤ 32)
    (hDen : ∀ i, C.Den i = X ^ C.N (C.lay i) - 1)
    (hcount : ∀ h, 2 * 3 + 2 * c.2.indices.size ≤ C.N h)
    (hmask : 3 + (R + 1) * c.2.indices.size + 1 ≤ 2 * C.N C.lm)
    (hζ : GoldilocksExt3.toModel c.1.zeta ∉ (algebraMap GoldilocksField Fp3Model).range)
    (hspan : Submodule.span GoldilocksField
      (Set.range fun i : Fin WR => decWeight c.2 L.oR i) = ⊤) :
    HGood C (decH C WR L nLog c) := by
  set ch := decH C WR L nLog c
  have hmq : ∀ h, ch.mq h ≤ c.2.indices.size := fun h => card_layerPts_le _ _ _
  have hxsN : ∀ h ℓ, ch.xs h ℓ ^ C.N h ≠ 1 := by
    intro h ℓ
    obtain ⟨idx, -, hidx⟩ := mem_layerPts.mp
      ((layerPts c.2 nLog (L.lvl h)).equivFin.symm ℓ).2
    change ((layerPts c.2 nLog (L.lvl h)).equivFin.symm ℓ).1 ^ C.N h ≠ 1
    rw [← hidx, hN h]
    exact ldePoint_pow_ne_one hn (hk h)
  have hζN : ∀ h, ch.ζ ^ C.N h ≠ 1 := fun h h1 =>
    hζ (mem_range_of_pow_eq_one (hk h) (by rw [← hN h]; exact h1))
  have hM : MPts ch ⊆ Finset.univ.biUnion fun h => Finset.univ.image (ch.xs h) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_biUnion.mpr ⟨C.lm, Finset.mem_univ _, hx⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨C.lay i, Finset.mem_univ _, hi⟩
  have hMcard : (MPts ch).card ≤ (R + 1) * c.2.indices.size := by
    refine (Finset.card_le_card hM).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ h : Fin (R + 1), (Finset.univ.image (ch.xs h)).card
        ≤ ∑ _h : Fin (R + 1), c.2.indices.size :=
          Finset.sum_le_sum fun h _ => Finset.card_image_le.trans (by simpa using hmq h)
      _ = (R + 1) * c.2.indices.size := by simp
  refine
    { ζ_out := hζ
      ζ_N := hζN
      xs_inj := fun h => Subtype.val_injective.comp (Equiv.injective _)
      xs_N := hxsN
      den_ζ := fun i => ?_
      den_x := fun i ℓ => ?_
      span := hspan
      count := fun h => ?_
      one_nmem := fun h1 => ?_
      mask_count := ?_ }
  · rw [hDen i]
    simp only [map_sub, map_pow, aeval_X, map_one]
    exact sub_ne_zero.mpr (hζN _)
  · rw [hDen i]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    exact sub_ne_zero.mpr (hxsN _ ℓ)
  · rw [finrank_fp3Model]
    have hc : (ptSetL ch h).card ≤ 2 * c.2.indices.size := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 := (Finset.card_image_le (s := Finset.univ) (f := ch.xs h)).trans
        ((le_of_eq (by simp)).trans (hmq h))
      have h2 := (Finset.card_image_le (s := Finset.univ)
        (f := fun ℓ => C.g h * ch.xs h ℓ)).trans ((le_of_eq (by simp)).trans (hmq h))
      omega
    have := hcount h
    omega
  · obtain ⟨h, -, hx⟩ := Finset.mem_biUnion.mp (hM h1)
    obtain ⟨ℓ, -, hℓ⟩ := Finset.mem_image.mp hx
    exact hxsN h ℓ (by rw [hℓ, one_pow])
  · rw [finrank_fp3Model]
    omega

/-- **Good decoded challenges from a good sample**: if the algebraic sample of the verifier's
challenges is neither `AlgBad` nor `BetaBad`, the decoding is `HGood` and the first folding
challenge is not a conjugate of `ζ` other than `ζ` (the condition of
`hiding_hvzk_heights_fri`). -/
theorem hGood_of_not_bad {σ D : Type} {n w S P R : ℕ}
    (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (WR : ℕ) (L : Layout n w S P R)
    (nLog : ℕ) (chal : Challenger σ Goldilocks GoldilocksExt3 D) (s : σ) {mw mo : ℕ}
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3)
    (hsched : c.2.schedule = (Fri.TensorSchedule.sample chal s mw mo).1) (hWR : 4 ≤ WR)
    (hmw : WR ≤ mw) (hoR : L.oR < mo)
    (kN : Fin (R + 1) → ℕ) (hN : ∀ h, C.N h = 2 ^ kN h) (hk : ∀ h, kN h ≤ 32) (hn : nLog ≤ 32)
    (hDen : ∀ i, C.Den i = X ^ C.N (C.lay i) - 1)
    (hcount : ∀ h, 2 * 3 + 2 * c.2.indices.size ≤ C.N h)
    (hmask : 3 + (R + 1) * c.2.indices.size + 1 ≤ 2 * C.N C.lm)
    (hbad : ∀ h : L.oR < 2 ^ c.2.schedule.openChallenges.size,
      ¬ (AlgBad ⟨L.oR, h⟩ (algSampleOf c) ∨ BetaBad (algSampleOf c))) :
    HGood C (decH C WR L nLog c) ∧
      (Zk.conjQuot GoldilocksField (decH C WR L nLog c).ζ).eval
        (GoldilocksExt3.toModel (c.2.betas.getD 0 0)) ≠ 0 := by
  have hoR' : L.oR < 2 ^ c.2.schedule.openChallenges.size := by
    obtain ⟨-, -, -, hopenS⟩ := sample_spec chal s mw mo
    rw [hsched, hopenS]
    exact lt_two_pow_tensorNumChallenges hoR
  have hb := hbad hoR'
  rw [not_or] at hb
  refine ⟨hGood_decH C WR L nLog c kN hN hk hn hDen hcount hmask
    (fun h => hb.1 (Or.inl h))
    (span_cR_of_not_algBad chal s c hsched hWR hmw hoR fun _ => hb.1), hb.2⟩

end Good

end Cryptix.CertiFRI.P3.DecodeZk
