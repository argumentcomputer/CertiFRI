import CryptixProofs.CertiFRI.Theory.Oracle.FiatShamir
import CryptixProofs.CertiFRI.Theory.PcsRbr.Grinding
import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model
import CryptixProofs.CertiWHIR.Theory.Multilinear
import CryptixProofs.CertiWHIR.Theory.Sumcheck
import CryptixProofs.CertiWHIR.Theory.WhirMCA

/-!
# Multi-Round WHIR Round-by-Round Knowledge Soundness (`≤ (3 / 4) / 2 ^ 261`)

Composes:
* `Cryptix.CertiWHIR.WhirMCA` (pure-`Nat` dyadic Johnson ladder certs `v7JWhirLadder`,
  `v7JZkWhirLadder`, `cdhz25WhirLadder`, `cdhz25ZkWhirLadder`, unconditional multi-column
  curve MCA `whir_col_mca_fp5`, odd-char line-fold MCA `whir_round_mca_fp5`, and OOD
  list-uniqueness `L_0 → ≤ 1` for `d ≤ 2^21`),
* `Cryptix.CertiWHIR.Sumcheck` (degree-2 odd-char WHIR folding sumcheck, error `≤ 2 / |Fp5Model|`),
* `P0-1.1` strict ZOOK Fiat-Shamir claim peeling (`.batch 2` for `zookRho` strictly AFTER
  `maskTarget` is observed, followed by `.batch 200` for `batchGamma` across `C` columns),
* `qpow = 28` proof-of-work grinding on every shift-query round (`(thrHi / n)^q / 2^qpow ≤ (3/4) / 2^261`),
into complete multi-round `Cryptix.CertiFRI.Oracle.RbrSound` theorems over `Fp5Model` —
both on general `WhirMsg Fp5Model` AND on the concrete finite bounded message type
`WhirMsgFin lad` (`[Fintype (WhirMsgFin lad)]`, `[DecidableEq (WhirMsgFin lad)]`) used by
concrete QROM lifting in `Cryptix.CertiWHIR.Qrom`!
-/

namespace Cryptix.CertiWHIR.WhirRbr

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.PcsRbr Cryptix.CertiWHIR.Multilinear
  Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.WhirMCA

/-! ## 1. WHIR Round Schedule & Step Challenge / Message Types -/

/-- The kinds of public-coin verifier steps in a multi-round WHIR / WHIR-ZK protocol. -/
inductive WhirStepKind where
  /-- Out-of-domain sample collapsing a candidate list of size `≤ L` (degree `< d`) to `≤ 1`. -/
  | ood (L d : ℕ)
  /-- Random-linear constraint batching combining `K` claims (`zookRho`, `batchGamma`, `combRand`, `shiftRand`). -/
  | batch (K : ℕ)
  /-- Multi-column Round-0 curve MCA step (`m` columns on domain certified by `rc`). -/
  | colMca (rc : WhirRoundCert) (m : ℕ)
  /-- One degree-2 odd-characteristic WHIR folding sumcheck round. -/
  | sumcheck
  /-- One odd-characteristic binary-fold MCA step on domain `L_i` certified by `rc`. -/
  | fold (rc : WhirRoundCert)
  /-- One shift-query + PoW grinding step (`q = rc.numQueries`, `qpow = rc.qpow`). -/
  | queryPow (rc : WhirRoundCert)
  deriving DecidableEq, Repr

/-- Exact public-coin step schedule derived from a `WhirLadderCert`, matching every
Fiat-Shamir challenge step of `verifyTransparentMulti` and `verifyZkMulti` in order:
1. ZOOK `zookRho` masking batch (`.batch 2`, strictly after `maskTarget` is observed!),
2. Column `batchGamma` claim batch (`.batch 200`),
3. Round-0 curve-MCA peeling for `ρ` (`.colMca rc0 2`) and `γ` (`.colMca rc0 20`),
4. Round-0 OOD list-uniqueness (`oodSamples` × `.ood 200 (2^initLogMsg)`) + `combRand` (`.batch 200`),
5. Per-round `foldK` sumcheck + `foldK` fold-MCA + `queryPow` + `oodSamples` OOD + `shiftRand`,
6. Terminal `logFinalPolyLen` sumcheck rounds. -/
def whirSchedule (lad : WhirLadderCert) : List WhirStepKind :=
  [.batch 2, .batch 200] ++
  (match lad.rounds with
   | rc0 :: _ => [.colMca rc0 2, .colMca rc0 20]
   | [] => []) ++
  List.replicate lad.oodSamples (.ood 200 (2 ^ lad.initLogMsg)) ++
  [.batch 200] ++
  lad.rounds.flatMap (fun rc =>
    List.replicate lad.foldK .sumcheck ++
    List.replicate lad.foldK (.fold rc) ++
    [.queryPow rc] ++
    List.replicate lad.oodSamples (.ood 200 rc.cert.d) ++
    [.batch 200]) ++
  List.replicate lad.logFinalPolyLen .sumcheck

/-- Challenge type of a single WHIR step kind. -/
abbrev StepChal (F : Type) : WhirStepKind → Type
  | .queryPow rc => GrindChal (fun _ => rc.qpow) (fun _ => Fin rc.numQueries → Fin rc.cert.n) 0
  | _ => F

instance (F : Type) [Fintype F] (s : WhirStepKind) : Fintype (StepChal F s) := by
  cases s <;> dsimp only [StepChal] <;> infer_instance

instance (F : Type) [Nonempty F] (s : WhirStepKind) : Nonempty (StepChal F s) := by
  cases s with
  | queryPow rc =>
    have : Nonempty (Fin rc.cert.n) := ⟨⟨0, WhirCert.n_pos (c := rc.cert)⟩⟩
    exact ⟨⟨⟨0, Nat.two_pow_pos _⟩, fun _ => Classical.arbitrary _⟩⟩
  | ood _ _ | batch _ | colMca _ _ | sumcheck | fold _ =>
    dsimp only [StepChal]; infer_instance

instance (F : Type) [DecidableEq F] (s : WhirStepKind) : DecidableEq (StepChal F s) := by
  cases s <;> dsimp only [StepChal] <;> infer_instance

/-- Challenge type at step `i` of `sched`. -/
def WhirChal (F : Type) (sched : List WhirStepKind) (i : ℕ) : Type :=
  match sched[i]? with
  | some s => StepChal F s
  | none => F

instance (F : Type) [Fintype F] (sched : List WhirStepKind) (i : ℕ) :
    Fintype (WhirChal F sched i) := by
  unfold WhirChal
  cases sched[i]? <;> infer_instance

instance (F : Type) [Nonempty F] (sched : List WhirStepKind) (i : ℕ) :
    Nonempty (WhirChal F sched i) := by
  unfold WhirChal
  cases sched[i]? <;> infer_instance

instance (F : Type) [DecidableEq F] (sched : List WhirStepKind) (i : ℕ) :
    DecidableEq (WhirChal F sched i) := by
  unfold WhirChal
  cases sched[i]? <;> infer_instance

/-- Prover message payload for one WHIR step over a semiring `F`. -/
inductive WhirMsg (F : Type) [Semiring F] where
  /-- OOD step: candidate polynomial list (size `≤ L`, degree `< d`). -/
  | ood (cands : List F[X])
  /-- Constraint-batching step: discrepancy coefficients for `K` constraints. -/
  | batch (discrep : List F)
  /-- Round-0 multi-column curve-MCA step: domain `D` and `m` committed words. -/
  | colMca (m : ℕ) (D : Finset F) (u : Fin m → F → F)
  /-- Sumcheck step: degree-2 polynomial `h`, claimed sum `σ`, and target honest polynomial `H`. -/
  | sumcheck (σ : F) (h H : F[X])
  /-- Odd-char fold MCA step: domain `D` and received pair `(u₀, u₁)`. -/
  | fold (D : Finset F) (u₀ u₁ : F → F)
  /-- PoW + shift-query step: index subset `B` of size `≤ thrHi`. -/
  | queryPow (n : ℕ) (B : Finset (Fin n))
  /-- Terminal / auxiliary message (root, residual polynomial coefficients). -/
  | aux

/-! ## 2. Per-Step Bad-Event Bounds (`≤ (3 / 4) / 2 ^ 261` over `Fp5Model`) -/

/-- Exact PoW + shift-query bad-event bound. -/
theorem fractionLE_queryPow_step {n q qpow : ℕ} (hn : 0 < n) (B : Finset (Fin n)) :
    FractionLE
      (fun c : GrindChal (fun _ => qpow) (fun _ => Fin q → Fin n) 0 =>
        c.1.val = 0 ∧ ∀ t : Fin q, c.2 t ∈ B)
      (((B.card : ℝ) / n) ^ q / (2 : ℝ) ^ qpow) := by
  let S : Finset (GrindChal (fun _ => qpow) (fun _ => Fin q → Fin n) 0) :=
    ({⟨0, Nat.two_pow_pos qpow⟩} : Finset (Fin (2 ^ qpow))) ×ˢ
      Fintype.piFinset (fun _ : Fin q => B)
  refine ⟨S, ?_, ?_⟩
  · have hScard : S.card = B.card ^ q := by
      simp [S, Fintype.card_piFinset]
    have hUcard : Fintype.card (GrindChal (fun _ => qpow) (fun _ => Fin q → Fin n) 0) =
        2 ^ qpow * n ^ q := by
      simp [GrindChal, Fintype.card_prod]
    rw [hScard, hUcard, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hn_r : (0 : ℝ) < n := by exact_mod_cast hn
    have h2_r : (0 : ℝ) < (2 : ℝ) ^ qpow := by positivity
    rw [div_pow, div_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos (pow_pos hn_r q) h2_r)]
    exact le_of_eq (by ring)
  · rintro ⟨w, qs⟩ ⟨hw, hqs⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (Fin.ext hw), ?_⟩
    exact Fintype.mem_piFinset.mpr hqs

/-- Exact `2^261` bound for the PoW + shift-query step from a checked `WhirRoundCert`. -/
theorem fractionLE_queryPow_cert {rc : WhirRoundCert} (hrc : rc.OK)
    (B : Finset (Fin rc.cert.n)) (hB : B.card ≤ rc.cert.thrHi) :
    FractionLE
      (fun c : GrindChal (fun _ => rc.qpow) (fun _ => Fin rc.numQueries → Fin rc.cert.n) 0 =>
        c.1.val = 0 ∧ ∀ t : Fin rc.numQueries, c.2 t ∈ B)
      ((3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  have h1 := fractionLE_queryPow_step (n := rc.cert.n) (q := rc.numQueries) (qpow := rc.qpow)
    (WhirCert.n_pos (c := rc.cert)) B
  have hmono : ((B.card : ℝ) / rc.cert.n) ^ rc.numQueries / (2 : ℝ) ^ rc.qpow ≤
      ((rc.cert.thrHi : ℝ) / rc.cert.n) ^ rc.numQueries / (2 : ℝ) ^ rc.qpow := by
    gcongr
  exact h1.mono_right (hmono.trans (WhirRoundCert.query_err_le_261 hrc))

set_option maxRecDepth 4000 in
private theorem nat_div_card_fp5_le_261 {m : ℕ} (hm : m ≤ 200) :
    (m : ℝ) / Fintype.card Fp5Model ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 := by
  have hcardF : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcardF]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 261 := pow_pos (by norm_num) 261
  rw [hcardF, div_le_div_iff₀ hP hT]
  have hstep : 4 * (2 ^ 131 * 2 ^ 130) * 200 ≤ 3 * Goldilocks.order ^ 5 := by
    unfold Goldilocks.order; decide +kernel
  have hnat : 4 * 2 ^ 261 * m ≤ 3 * Goldilocks.order ^ 5 := by
    have hpow : (2 : ℕ) ^ 261 = 2 ^ 131 * 2 ^ 130 := by rw [← pow_add]
    rw [hpow]
    exact (Nat.mul_le_mul_left _ hm).trans hstep
  have hr : (4 : ℝ) * (2 : ℝ) ^ 261 * (m : ℝ) ≤ 3 * (Goldilocks.order : ℝ) ^ 5 := by
    exact_mod_cast hnat
  generalize (2 : ℝ) ^ 261 = T at hr ⊢
  linarith

set_option maxRecDepth 4000 in
/-- Exact `2^261` bound for random-linear batching of `K ≤ 200` constraints over `Fp5Model`. -/
theorem fractionLE_batch_fp5 {K : ℕ} (hK : K ≤ 200) (discrep : Fin K → Fp5Model)
    (hnonzero : ∃ j : Fin K, discrep j ≠ 0) :
    FractionLE (fun γ : Fp5Model => ∑ j : Fin K, discrep j * γ ^ j.val = 0)
      ((3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  let p : Fp5Model[X] := ∑ j : Fin K, C (discrep j) * X ^ j.val
  have hp_ne : p ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hnonzero
    intro h0
    have hc : p.coeff j₀.val = 0 := by rw [h0, coeff_zero]
    rw [finsetSum_coeff] at hc
    simp_rw [coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single j₀] at hc
    · simp at hc; exact hj₀ hc
    · intro j _ hj; simp [show j₀.val ≠ j.val from fun h => hj (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hp_deg : p.natDegree ≤ 200 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    calc (C (discrep j) * X ^ j.val).natDegree
        ≤ (C (discrep j)).natDegree + (X ^ j.val).natDegree := natDegree_mul_le
      _ ≤ 0 + j.val := add_le_add (by simp) (natDegree_X_pow_le _)
      _ ≤ 200 := by omega
  have hcard : p.roots.toFinset.card ≤ 200 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hp_deg)
  have hfrac : FractionLE (fun γ : Fp5Model => p.eval γ = 0)
      ((200 : ℝ) / Fintype.card Fp5Model) := by
    refine ⟨p.roots.toFinset, ?_, fun γ hγ =>
      Multiset.mem_toFinset.mpr ((mem_roots hp_ne).mpr hγ)⟩
    have hpos : (0 : ℝ) < Fintype.card Fp5Model := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_mul_cancel₀ _ hpos.ne']
    exact_mod_cast hcard
  refine (hfrac.mono_left ?_).mono_right (nat_div_card_fp5_le_261 (m := 200) le_rfl)
  intro γ hγ
  change (∑ j : Fin K, C (discrep j) * X ^ j.val).eval γ = 0
  rw [eval_finsetSum]
  simpa [eval_mul, eval_C, eval_pow, eval_X] using hγ

/-- Exact `2^261` bound for one degree-2 WHIR sumcheck step over `Fp5Model`. -/
theorem fractionLE_whir_sumcheck_fp5 {σ : Fp5Model} {h H : Fp5Model[X]}
    (hH : H.natDegree ≤ 2) (hh : h.natDegree ≤ 2)
    (hcheck : h.eval 0 + h.eval 1 = σ) (hviol : σ ≠ H.eval 0 + H.eval 1) :
    FractionLE (fun α : Fp5Model => h.eval α = H.eval α) ((3 / 4 : ℝ) / (2 : ℝ) ^ 261) :=
  (fractionLE_sumcheck_round hH hh hcheck hviol).mono_right
    (nat_div_card_fp5_le_261 (m := 2) (by decide))

/-! ## 3. Multi-Round WHIR RBR State Function & Headline Soundness Theorem -/

/-- Validity condition for a single WHIR step targeting `(3 / 4) / 2 ^ 261`. -/
def stepOk261 : WhirStepKind → Prop
  | .ood L d => L ≤ 200 ∧ d ≤ 2 ^ 21
  | .batch K => K ≤ 200
  | .colMca rc m => rc.colMcaOK m
  | .sumcheck => True
  | .fold rc => rc.OK
  | .queryPow rc => rc.OK

/-- Exact bad-challenge predicate for one WHIR step kind `s`, given message `m` and `c : StepChal`. -/
def stepBad : (s : WhirStepKind) → WhirMsg Fp5Model → StepChal Fp5Model s → Prop
  | .ood L d, .ood cands, (z : Fp5Model) =>
      let S := cands.toFinset
      S.card ≤ L ∧ (∀ p ∈ S, p.natDegree < d) ∧
        ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ p.eval z = q.eval z
  | .batch K, .batch discrep, (γ : Fp5Model) =>
      discrep.length ≤ K ∧ (∃ x ∈ discrep, x ≠ 0) ∧
        ∑ j : Fin discrep.length, discrep[j.val] * γ ^ j.val = 0
  | .colMca rc m, .colMca m' D u, (β : Fp5Model) =>
      if hm : m' = m then
        let u' : Fin m → Fp5Model → Fp5Model := hm ▸ u
        D.card = rc.cert.n ∧
          ∃ p : Fp5Model[X], p.degree < rc.cert.d ∧
            ∃ B ⊆ D, rc.cert.thrLo ≤ B.card ∧
              (∀ x ∈ B, ∑ k : Fin m, β ^ (k : ℕ) * u' k x = p.eval x) ∧
              ¬ ∃ v : Fin m → Fp5Model[X], (∀ k, (v k).degree < rc.cert.d) ∧
                ∀ k, ∀ x ∈ B, u' k x = (v k).eval x
      else False
  | .sumcheck, .sumcheck σ hPoly HPoly, (α : Fp5Model) =>
      HPoly.natDegree ≤ 2 ∧ hPoly.natDegree ≤ 2 ∧
        hPoly.eval 0 + hPoly.eval 1 = σ ∧
        σ ≠ HPoly.eval 0 + HPoly.eval 1 ∧
        hPoly.eval α = HPoly.eval α
  | .fold rc, .fold D u₀ u₁, (α : Fp5Model) =>
      D.card = rc.cert.n ∧
        ∃ p : Fp5Model[X], p.degree < rc.cert.d ∧
          ∃ B ⊆ D, rc.cert.thrLo ≤ B.card ∧
            (∀ x ∈ B, (1 - α) * u₀ x + α * u₁ x = p.eval x) ∧
            ¬ ∃ v₀ v₁ : Fp5Model[X], v₀.degree < rc.cert.d ∧ v₁.degree < rc.cert.d ∧
              ∀ x ∈ B, u₀ x = v₀.eval x ∧ u₁ x = v₁.eval x
  | .queryPow rc, .queryPow n B, c =>
      if hn : n = rc.cert.n then
        let B' : Finset (Fin rc.cert.n) := hn ▸ B
        B'.card ≤ rc.cert.thrHi ∧ c.1.val = 0 ∧ ∀ t, c.2 t ∈ B'
      else False
  | _, _, _ => False

private theorem eps261_nonneg : (0 : ℝ) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 261 :=
  div_nonneg (by norm_num) (pow_nonneg (by norm_num) 261)

/-- Per-step `FractionLE` bound for every valid WHIR step kind. -/
theorem fractionLE_stepBad {s : WhirStepKind} (hsok : stepOk261 s) (m : WhirMsg Fp5Model) :
    FractionLE (stepBad s m) ((3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  cases s with
  | ood L d =>
    cases m with
    | ood cands =>
      dsimp only [stepOk261] at hsok
      by_cases hpre : cands.toFinset.card ≤ L ∧ ∀ p ∈ cands.toFinset, p.natDegree < d
      · have h1 := whir_ood_list_unique cands.toFinset hpre.2
        have h2 := whir_ood_list_unique_fp5_le_261 (hpre.1.trans hsok.1) hsok.2
        exact (h1.mono_right h2).mono_left fun z hz => hz.2.2
      · exact (FractionLE.false.mono_right eps261_nonneg).mono_left fun z hz =>
          hpre ⟨hz.1, hz.2.1⟩
    | batch _ | colMca _ _ _ | sumcheck _ _ _ | fold _ _ _ | queryPow _ _ | aux =>
      exact FractionLE.false.mono_right eps261_nonneg
  | batch K =>
    cases m with
    | batch discrep =>
      dsimp only [stepOk261] at hsok
      by_cases hpre : discrep.length ≤ K ∧ ∃ x ∈ discrep, x ≠ 0
      · obtain ⟨x, hx, hxne⟩ := hpre.2
        obtain ⟨j, hj⟩ := List.mem_iff_getElem.mp hx
        have hnz : ∃ j' : Fin discrep.length, discrep[j'.val] ≠ 0 :=
          ⟨⟨j, hj.choose⟩, by simpa [hj.choose_spec] using hxne⟩
        have h1 := fractionLE_batch_fp5 (hpre.1.trans hsok) (fun j' => discrep[j'.val]) hnz
        exact h1.mono_left fun γ hγ => hγ.2.2
      · exact (FractionLE.false.mono_right eps261_nonneg).mono_left fun γ hγ =>
          hpre ⟨hγ.1, hγ.2.1⟩
    | ood _ | colMca _ _ _ | sumcheck _ _ _ | fold _ _ _ | queryPow _ _ | aux =>
      exact FractionLE.false.mono_right eps261_nonneg
  | colMca rc mCol =>
    cases m with
    | colMca m' D u =>
      dsimp only [stepOk261] at hsok
      by_cases hm : m' = mCol
      · subst hm
        by_cases hpre : D.card = rc.cert.n
        · have h1 := whir_col_mca_fp5 rc m' hsok D hpre u
          exact h1.mono_left fun β hβ => by
            simp only [stepBad, ↓reduceDIte] at hβ
            exact hβ.2
        · exact (FractionLE.false.mono_right eps261_nonneg).mono_left fun β hβ => by
            simp only [stepBad, ↓reduceDIte] at hβ
            exact hpre hβ.1
      · exact (FractionLE.false.mono_right eps261_nonneg).mono_left fun β hβ => by
          have : stepBad (.colMca rc mCol) (.colMca m' D u) β = False := by simp [stepBad, hm]
          rwa [this] at hβ
    | ood _ | batch _ | sumcheck _ _ _ | fold _ _ _ | queryPow _ _ | aux =>
      exact FractionLE.false.mono_right eps261_nonneg
  | sumcheck =>
    cases m with
    | sumcheck σ hPoly HPoly =>
      by_cases hpre : HPoly.natDegree ≤ 2 ∧ hPoly.natDegree ≤ 2 ∧
          hPoly.eval 0 + hPoly.eval 1 = σ ∧ σ ≠ HPoly.eval 0 + HPoly.eval 1
      · have h1 := fractionLE_whir_sumcheck_fp5 hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2
        exact h1.mono_left fun α hα => hα.2.2.2.2
      · exact (FractionLE.false.mono_right eps261_nonneg).mono_left fun α hα =>
          hpre ⟨hα.1, hα.2.1, hα.2.2.1, hα.2.2.2.1⟩
    | ood _ | batch _ | colMca _ _ _ | fold _ _ _ | queryPow _ _ | aux =>
      exact FractionLE.false.mono_right eps261_nonneg
  | fold rc =>
    cases m with
    | fold D u₀ u₁ =>
      dsimp only [stepOk261] at hsok
      by_cases hpre : D.card = rc.cert.n
      · have h1 := whir_round_mca_fp5 rc hsok D hpre u₀ u₁
        exact h1.mono_left fun α hα => hα.2
      · exact (FractionLE.false.mono_right eps261_nonneg).mono_left fun α hα => hpre hα.1
    | ood _ | batch _ | colMca _ _ _ | sumcheck _ _ _ | queryPow _ _ | aux =>
      exact FractionLE.false.mono_right eps261_nonneg
  | queryPow rc =>
    cases m with
    | queryPow n B =>
      dsimp only [stepOk261] at hsok
      by_cases hn : n = rc.cert.n
      · subst hn
        have hstepEq : ∀ c, stepBad (.queryPow rc) (.queryPow rc.cert.n B) c ↔
            B.card ≤ rc.cert.thrHi ∧ c.1.val = 0 ∧ ∀ t, c.2 t ∈ B := fun c => by
          simp [stepBad]
        by_cases hB : B.card ≤ rc.cert.thrHi
        · exact (fractionLE_queryPow_cert hsok B hB).mono_left fun c hc => ((hstepEq c).mp hc).2
        · exact (FractionLE.false.mono_right eps261_nonneg).mono_left fun c hc =>
            hB ((hstepEq c).mp hc).1
      · exact (FractionLE.false.mono_right eps261_nonneg).mono_left fun c hc => by
          have : stepBad (.queryPow rc) (.queryPow n B) c = False := by simp [stepBad, hn]
          rwa [this] at hc
    | ood _ | batch _ | colMca _ _ _ | sumcheck _ _ _ | fold _ _ _ | aux =>
      exact FractionLE.false.mono_right eps261_nonneg

/-- Step-`i` bad-challenge predicate on `WhirChal Fp5Model sched i`. -/
def whirStepBad (sched : List WhirStepKind) (i : ℕ) (m : WhirMsg Fp5Model)
    (c : WhirChal Fp5Model sched i) : Prop :=
  match h : sched[i]? with
  | some s => stepBad s m (cast (by unfold WhirChal; rw [h]) c)
  | none => False

/-- Transport `FractionLE` across a type equality `α = β`. -/
private theorem fractionLE_cast {α β : Type} [iα : Fintype α] [iβ : Fintype β] (heq : α = β)
    {p : β → Prop} {ε : ℝ} (h : FractionLE p ε) :
    FractionLE (fun a : α => p (cast heq a)) ε := by
  subst heq
  cases Subsingleton.elim iα iβ
  exact h

/-- Transcript-indexed WHIR RBR state function: a transcript `t` is doomed iff none of its
steps triggered `whirStepBad`. -/
def whirDoomed (sched : List WhirStepKind) :
    ∀ i, Transcript (WhirMsg Fp5Model) (WhirChal Fp5Model sched) i → Prop
  | _, .nil => True
  | _, .snoc (i := i) t m c => whirDoomed sched i t ∧ ¬ whirStepBad sched i m c

/-- The empty WHIR transcript starts doomed. -/
theorem whirDoomed_nil (sched : List WhirStepKind) : whirDoomed sched 0 .nil := trivial

/-- Validity condition for every step in a WHIR schedule targeting `(3 / 4) / 2 ^ 261`. -/
def schedOk261 (sched : List WhirStepKind) : Prop :=
  ∀ s ∈ sched, stepOk261 s

theorem schedOk261_whirSchedule {lad : WhirLadderCert} (hlad : lad.OK)
    (hinit : lad.initLogMsg ≤ 21) (hdeg : ∀ rc ∈ lad.rounds, rc.cert.d ≤ 2 ^ 21)
    (hcol : ∀ rc0 rest, lad.rounds = rc0 :: rest → rc0.colMcaOK 2 ∧ rc0.colMcaOK 20) :
    schedOk261 (whirSchedule lad) := by
  intro s hs
  simp only [whirSchedule, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate, List.mem_flatMap] at hs
  rcases hs with (((((rfl | rfl) | hmca) | ⟨_, rfl⟩) | rfl) | ⟨rc, hrc, hs'⟩) | ⟨_, rfl⟩
  · change 2 ≤ 200; decide
  · exact le_rfl
  · cases hrounds : lad.rounds with
    | nil => simp [hrounds] at hmca
    | cons rc0 rest =>
      simp only [hrounds, List.mem_cons, List.not_mem_nil, or_false] at hmca
      rcases hmca with rfl | rfl
      · exact (hcol rc0 rest hrounds).1
      · exact (hcol rc0 rest hrounds).2
  · exact ⟨le_rfl, Nat.pow_le_pow_right two_pos hinit⟩
  · exact le_rfl
  · rcases hs' with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl)
    · trivial
    · exact (hlad.2.2 rc hrc).2
    · exact (hlad.2.2 rc hrc).2
    · exact ⟨le_rfl, hdeg rc hrc⟩
    · exact le_rfl
  · trivial

/-- **Multi-Round WHIR RBR Knowledge Soundness over `Fp5Model` (`rbrSound_whir_johnson_fp5`).** -/
theorem rbrSound_whir_johnson_fp5 (lad : WhirLadderCert) (hlad : lad.OK)
    (hinit : lad.initLogMsg ≤ 21) (hdeg : ∀ rc ∈ lad.rounds, rc.cert.d ≤ 2 ^ 21)
    (hcol : ∀ rc0 rest, lad.rounds = rc0 :: rest → rc0.colMcaOK 2 ∧ rc0.colMcaOK 20) :
    RbrSound (whirSchedule lad).length (whirDoomed (whirSchedule lad))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  have hok := schedOk261_whirSchedule hlad hinit hdeg hcol
  intro i hi t m hd
  have hstep : FractionLE (whirStepBad (whirSchedule lad) i m)
      ((3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
    have hs : (whirSchedule lad)[i]? = some (whirSchedule lad)[i] :=
      List.getElem?_eq_getElem hi
    have hsmem : (whirSchedule lad)[i] ∈ whirSchedule lad := List.mem_of_getElem? hs
    have hbad := fractionLE_stepBad (hok _ hsmem) m
    have hteq : WhirChal Fp5Model (whirSchedule lad) i = StepChal Fp5Model (whirSchedule lad)[i] := by
      unfold WhirChal; rw [hs]
    have hcast := fractionLE_cast hteq hbad
    refine hcast.mono_left fun c hc => ?_
    unfold whirStepBad at hc
    split at hc
    · rename_i s' hs'
      have hss : s' = (whirSchedule lad)[i] := Option.some.inj (hs'.symm.trans hs)
      subst hss
      exact hc
    · exact hc.elim
  refine hstep.mono_left fun c hnot => ?_
  by_contra hnb
  exact hnot ⟨hd, hnb⟩

/-! ## 4. Concrete Finite Bounded Message Type `WhirMsgFin` for QROM Lifting -/

/-- Build a polynomial of degree `< b` from a coefficient vector `Fin b → Fp5Model`. -/
noncomputable def polyOfFinVec {b : ℕ} (v : Fin b → Fp5Model) : Fp5Model[X] :=
  ∑ j : Fin b, C (v j) * X ^ j.val

/-- Concrete finite bounded WHIR message type for a ladder `lad` (`Fintype` & `DecidableEq`),
used directly in `Cryptix.CertiWHIR.Qrom` to construct the finite QROM query domain `WhirQromX`. -/
inductive WhirMsgFin (lad : WhirLadderCert) where
  | ood (cands : Finset (Fin (2 ^ lad.initLogMsg) → Fp5Model))
  | batch (len : Fin 201) (discrep : Fin len.val → Fp5Model)
  | colMca (m : Fin 26) (D : Finset Fp5Model) (u : Fin m.val → Fp5Model → Fp5Model)
  | sumcheck (σ : Fp5Model) (h H : Fin 3 → Fp5Model)
  | fold (D : Finset Fp5Model) (u₀ u₁ : Fp5Model → Fp5Model)
  | queryPow (rIdx : Fin lad.rounds.length) (B : Finset (Fin (lad.rounds[rIdx.val]).cert.n))
  | aux

noncomputable instance (lad : WhirLadderCert) : DecidableEq (WhirMsgFin lad) :=
  Classical.decEq _

/-- Explicit finite code type equivalent to `WhirMsgFin lad`. -/
abbrev WhirMsgFinCode (lad : WhirLadderCert) : Type :=
  Finset (Fin (2 ^ lad.initLogMsg) → Fp5Model) ⊕
  (Σ len : Fin 201, Fin len.val → Fp5Model) ⊕
  (Σ m : Fin 26, Finset Fp5Model × (Fin m.val → Fp5Model → Fp5Model)) ⊕
  (Fp5Model × (Fin 3 → Fp5Model) × (Fin 3 → Fp5Model)) ⊕
  (Finset Fp5Model × (Fp5Model → Fp5Model) × (Fp5Model → Fp5Model)) ⊕
  (Σ rIdx : Fin lad.rounds.length, Finset (Fin (lad.rounds[rIdx.val]).cert.n)) ⊕
  Unit

noncomputable def whirMsgFinEquiv (lad : WhirLadderCert) : WhirMsgFin lad ≃ WhirMsgFinCode lad where
  toFun
    | .ood c => .inl c
    | .batch l d => .inr (.inl ⟨l, d⟩)
    | .colMca m D u => .inr (.inr (.inl ⟨m, D, u⟩))
    | .sumcheck σ h H => .inr (.inr (.inr (.inl (σ, h, H))))
    | .fold D u₀ u₁ => .inr (.inr (.inr (.inr (.inl (D, u₀, u₁)))))
    | .queryPow r B => .inr (.inr (.inr (.inr (.inr (.inl ⟨r, B⟩)))))
    | .aux => .inr (.inr (.inr (.inr (.inr (.inr ())))))
  invFun
    | .inl c => .ood c
    | .inr (.inl ⟨l, d⟩) => .batch l d
    | .inr (.inr (.inl ⟨m, D, u⟩)) => .colMca m D u
    | .inr (.inr (.inr (.inl (σ, h, H)))) => .sumcheck σ h H
    | .inr (.inr (.inr (.inr (.inl (D, u₀, u₁))))) => .fold D u₀ u₁
    | .inr (.inr (.inr (.inr (.inr (.inl ⟨r, B⟩))))) => .queryPow r B
    | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => .aux
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | _ | _ | _ <;> rfl

noncomputable instance (lad : WhirLadderCert) : Fintype (WhirMsgFin lad) :=
  Fintype.ofEquiv (WhirMsgFinCode lad) (whirMsgFinEquiv lad).symm

/-- Canonical embedding of finite bounded messages into `WhirMsg Fp5Model`. -/
noncomputable def WhirMsgFin.toWhirMsg {lad : WhirLadderCert} :
    WhirMsgFin lad → WhirMsg Fp5Model
  | .ood cands => .ood (cands.toList.map polyOfFinVec)
  | .batch _ discrep => .batch (List.ofFn discrep)
  | .colMca m D u => .colMca m.val D u
  | .sumcheck σ h H => .sumcheck σ (polyOfFinVec h) (polyOfFinVec H)
  | .fold D u₀ u₁ => .fold D u₀ u₁
  | .queryPow rIdx B => .queryPow (lad.rounds[rIdx.val]).cert.n B
  | .aux => .aux

/-- Finite-message WHIR RBR state function: doomed iff no step triggered `whirStepBad`. -/
def whirDoomedFin (lad : WhirLadderCert) :
    ∀ i, Transcript (WhirMsgFin lad) (WhirChal Fp5Model (whirSchedule lad)) i → Prop
  | _, .nil => True
  | _, .snoc (i := i) t m c =>
      whirDoomedFin lad i t ∧ ¬ whirStepBad (whirSchedule lad) i m.toWhirMsg c

theorem whirDoomedFin_nil (lad : WhirLadderCert) : whirDoomedFin lad 0 .nil := trivial

/-- **Finite-Message Multi-Round WHIR RBR Soundness over `Fp5Model`.** -/
theorem rbrSound_whir_johnson_fp5_fin (lad : WhirLadderCert) (hlad : lad.OK)
    (hinit : lad.initLogMsg ≤ 21) (hdeg : ∀ rc ∈ lad.rounds, rc.cert.d ≤ 2 ^ 21)
    (hcol : ∀ rc0 rest, lad.rounds = rc0 :: rest → rc0.colMcaOK 2 ∧ rc0.colMcaOK 20) :
    RbrSound (whirSchedule lad).length (whirDoomedFin lad)
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
  have hok := schedOk261_whirSchedule hlad hinit hdeg hcol
  intro i hi t m hd
  have hstep : FractionLE (whirStepBad (whirSchedule lad) i m.toWhirMsg)
      ((3 / 4 : ℝ) / (2 : ℝ) ^ 261) := by
    have hs : (whirSchedule lad)[i]? = some (whirSchedule lad)[i] :=
      List.getElem?_eq_getElem hi
    have hsmem : (whirSchedule lad)[i] ∈ whirSchedule lad := List.mem_of_getElem? hs
    have hbad := fractionLE_stepBad (hok _ hsmem) m.toWhirMsg
    have hteq : WhirChal Fp5Model (whirSchedule lad) i = StepChal Fp5Model (whirSchedule lad)[i] := by
      unfold WhirChal; rw [hs]
    have hcast := fractionLE_cast hteq hbad
    refine hcast.mono_left fun c hc => ?_
    unfold whirStepBad at hc
    split at hc
    · rename_i s' hs'
      have hss : s' = (whirSchedule lad)[i] := Option.some.inj (hs'.symm.trans hs)
      subst hss
      exact hc
    · exact hc.elim
  refine hstep.mono_left fun c hnot => ?_
  by_contra hnb
  exact hnot ⟨hd, hnb⟩

/-! ## 5. Locked Preset Instantiations (`v7-J`, `v7-J .zk`, `CDHZ25`, `CDHZ25 .zk`) -/

/-- Locked transparent `v7-J` `[100, 70, 54, 44]` RBR soundness. -/
theorem rbrSound_whir_v7J_fp5 :
    RbrSound (whirSchedule v7JWhirLadder).length (whirDoomed (whirSchedule v7JWhirLadder))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) :=
  rbrSound_whir_johnson_fp5 v7JWhirLadder v7JWhirLadder_ok (by decide)
    (by intro rc hrc; simp only [v7JWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hrc
        rcases hrc with rfl | rfl | rfl | rfl <;> decide)
    (by intro rc0 rest h; injection h with h1 _; subst h1
        exact ⟨v7JRound0_colMca2_ok, v7JRound0_colMca20_ok⟩)

theorem rbrSound_whir_v7J_fp5_fin :
    RbrSound (whirSchedule v7JWhirLadder).length (whirDoomedFin v7JWhirLadder)
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) :=
  rbrSound_whir_johnson_fp5_fin v7JWhirLadder v7JWhirLadder_ok (by decide)
    (by intro rc hrc; simp only [v7JWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hrc
        rcases hrc with rfl | rfl | rfl | rfl <;> decide)
    (by intro rc0 rest h; injection h with h1 _; subst h1
        exact ⟨v7JRound0_colMca2_ok, v7JRound0_colMca20_ok⟩)

/-- Locked MSB-blinded `v7-J` `v7-zk` `[84, 61, 49, 41]` RBR soundness. -/
theorem rbrSound_whir_v7J_zk_fp5 :
    RbrSound (whirSchedule v7JZkWhirLadder).length (whirDoomed (whirSchedule v7JZkWhirLadder))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) :=
  rbrSound_whir_johnson_fp5 v7JZkWhirLadder v7JZkWhirLadder_ok (by decide)
    (by intro rc hrc; simp only [v7JZkWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hrc
        rcases hrc with rfl | rfl | rfl | rfl <;> decide)
    (by intro rc0 rest h; injection h with h1 _; subst h1
        exact ⟨v7JZkRound0_colMca2_ok, v7JZkRound0_colMca20_ok⟩)

theorem rbrSound_whir_v7J_zk_fp5_fin :
    RbrSound (whirSchedule v7JZkWhirLadder).length (whirDoomedFin v7JZkWhirLadder)
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) :=
  rbrSound_whir_johnson_fp5_fin v7JZkWhirLadder v7JZkWhirLadder_ok (by decide)
    (by intro rc hrc; simp only [v7JZkWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hrc
        rcases hrc with rfl | rfl | rfl | rfl <;> decide)
    (by intro rc0 rest h; injection h with h1 _; subst h1
        exact ⟨v7JZkRound0_colMca2_ok, v7JZkRound0_colMca20_ok⟩)

/-- Locked transparent `CDHZ25` `[106, 73, 56, 46]` RBR soundness. -/
theorem rbrSound_whir_cdhz25_fp5 :
    RbrSound (whirSchedule cdhz25WhirLadder).length (whirDoomed (whirSchedule cdhz25WhirLadder))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) :=
  rbrSound_whir_johnson_fp5 cdhz25WhirLadder cdhz25WhirLadder_ok (by decide)
    (by intro rc hrc; simp only [cdhz25WhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hrc
        rcases hrc with rfl | rfl | rfl | rfl <;> decide)
    (by intro rc0 rest h; injection h with h1 _; subst h1
        exact ⟨cdhz25Round0_colMca2_ok, cdhz25Round0_colMca20_ok⟩)

theorem rbrSound_whir_cdhz25_fp5_fin :
    RbrSound (whirSchedule cdhz25WhirLadder).length (whirDoomedFin cdhz25WhirLadder)
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) :=
  rbrSound_whir_johnson_fp5_fin cdhz25WhirLadder cdhz25WhirLadder_ok (by decide)
    (by intro rc hrc; simp only [cdhz25WhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hrc
        rcases hrc with rfl | rfl | rfl | rfl <;> decide)
    (by intro rc0 rest h; injection h with h1 _; subst h1
        exact ⟨cdhz25Round0_colMca2_ok, cdhz25Round0_colMca20_ok⟩)

/-- Locked MSB-blinded `CDHZ25` `v7-zk` `[86, 63, 50, 41]` RBR soundness. -/
theorem rbrSound_whir_cdhz25_zk_fp5 :
    RbrSound (whirSchedule cdhz25ZkWhirLadder).length (whirDoomed (whirSchedule cdhz25ZkWhirLadder))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) :=
  rbrSound_whir_johnson_fp5 cdhz25ZkWhirLadder cdhz25ZkWhirLadder_ok (by decide)
    (by intro rc hrc; simp only [cdhz25ZkWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hrc
        rcases hrc with rfl | rfl | rfl | rfl <;> decide)
    (by intro rc0 rest h; injection h with h1 _; subst h1
        exact ⟨cdhz25ZkRound0_colMca2_ok, cdhz25ZkRound0_colMca20_ok⟩)

theorem rbrSound_whir_cdhz25_zk_fp5_fin :
    RbrSound (whirSchedule cdhz25ZkWhirLadder).length (whirDoomedFin cdhz25ZkWhirLadder)
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 261) :=
  rbrSound_whir_johnson_fp5_fin cdhz25ZkWhirLadder cdhz25ZkWhirLadder_ok (by decide)
    (by intro rc hrc; simp only [cdhz25ZkWhirLadder, List.mem_cons, List.not_mem_nil, or_false] at hrc
        rcases hrc with rfl | rfl | rfl | rfl <;> decide)
    (by intro rc0 rest h; injection h with h1 _; subst h1
        exact ⟨cdhz25ZkRound0_colMca2_ok, cdhz25ZkRound0_colMca20_ok⟩)

end Cryptix.CertiWHIR.WhirRbr
