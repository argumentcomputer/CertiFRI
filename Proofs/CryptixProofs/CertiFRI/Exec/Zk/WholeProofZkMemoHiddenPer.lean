import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoPerRecordAgreePer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoHidden

/-!
# The hidden-key bound from the salt-ideal hybrid, per-circuit widths and slices

`hiddenUnhit_of_saltIdeal` and `hiddenUnhit_agree_of_saltIdeal` of `WholeProofZkMemoHidden.lean` for
the model `HCircuitPer`. The salt counting reads the circuit only through the type of the
prover's randomness.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.P3.ByteZk (progRun)
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Zk.HidingHeights hiding accs assemble colCore cols colView coreAcc coreCols coreHyb
  coreHyb_uniform coreMask corePre corePre_coreHyb coreSlices coreSlices_coreHyb FriRest HChal
  HCore HGood HHonest HRand HShapeOk HView hyb1 hyb1_eq_hyb2 hyb2 hyb2_eq_assemble lift1
  lift1_agree lift1_spec lift2 lift2_agree lift2_spec maskAcc_uniform maskCore mask_eval_uniform
  masks maskView mem_MPts_c mem_MPts_lm mem_ptSetL_gx mem_ptSetL_x MPts natDegree_realW_lt
  natDegree_simW_lt natDegree_witW_lt Opn pow_ne_one_of_mem_ptSetL Pre ptSetL ptView quot
  quot_mul_den Rand real_eq_hyb1 realPre realView realW roll_agree rollDeg rollPts simFri simW
  slices sliceView tailCore top_residue tvCol_uniform UVec witW xAcc xCols xMasks XRand xSlices zg
open Cryptix.CertiFRI.Zk.HidingHeightsMask hiding assembleM coreAccM coreColsM coreHybM coreHyb_uniformM
  coreMaskAt coreMaskM corePre_coreHybM corePreM coreSlices_coreHybM coreSlicesM HCoreM HGoodM
  hyb1_eq_hyb2M hyb2_eq_assembleM lift1_agreeM lift2_agreeM maskAcc_uniformM maskCoreM
  mask_eval_uniformM mem_MPtsP_c mem_MPtsP_lm MPtsP MPtsP_subset numAtM_coreMaskAt
  pow_ne_one_of_mem_ptSetLM ReadsOnly real_eq_hyb1M roll_agreeM top_residueM tvCol_uniformM
open Cryptix.CertiFRI.Zk.HidingHeightsPer Cryptix.CertiFRI.Zk.HidingHeightsPerMask

section Count

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR nF H L B : ℕ} {Cf : Type} {β : Type}
variable (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

/-- **The structural half of `HiddenUnhit`.** At every randomness and stream there is a set `K`
of at most `U` salt coordinates such that, on two tables `σ` and `mixOn K σ τ` both good, the
layout bytes and the middle log agree, and every hidden key at `σ` carries the salt of `σ` at a
coordinate of `K`. -/
def SaltIdealP (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (Good : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Prop)
    (U : ℕ) (Leaf : DomainSep.KeyedInput → SaltCoord nF H L → Wire.Salt → Prop) : Prop :=
  ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ r ω, ∃ K : Finset (SaltCoord nF H L), K.card ≤ U ∧ ∀ σ τ,
      Good s wt r σ ω → Good s wt r (mixOn K σ τ) ω →
        (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1 =
            (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r (mixOn K σ τ) ω).1 ∧
          M s wt r σ ω = M s wt r (mixOn K σ τ) ω ∧
          ∀ x, H₁ s wt r σ ω x ∨ H₂ s wt r σ ω x → ∃ k ∈ K, Leaf x k (saltAt σ k)

/-- **One side at fixed randomness and stream.** For bytes `π` and a middle log `M` that do not
change from `σ` to `mixOn K σ τ` on the good event, the probability of hitting a key that is
hidden only on the good event and then carries a salt of `σ` at `K` is at most the probability of
a bad table plus `(Q2 + Mlog) · |K| / |Salt|`. -/
theorem avg_prob_side_le {Q2 Mlog : ℕ} (K : Finset (SaltCoord nF H L))
    (Leaf : DomainSep.KeyedInput → SaltCoord nF H L → Wire.Salt → Prop)
    (huniq : ∀ x k a b, Leaf x k a → Leaf x k b → a = b)
    (Good : SaltRnd nF H L → Prop) (π : SaltRnd nF H L → ByteArray)
    (Ml : SaltRnd nF H L → Log ByteAns) (Hd : SaltRnd nF H L → DomainSep.KeyedInput → Prop)
    (D : ByteArray → OracleComp ByteAns Bool) (hD : ∀ π, (D π).QueryBound Q2)
    (hMl : ∀ σ, (Ml σ).length ≤ Mlog) (hG : ∀ σ x, Hd σ x → Good σ)
    (hid : ∀ σ τ, Good σ → Good (mixOn K σ τ) →
      π σ = π (mixOn K σ τ) ∧ Ml σ = Ml (mixOn K σ τ) ∧
        ∀ x, Hd σ x → ∃ k ∈ K, Leaf x k (saltAt σ k)) :
    avg (fun σ => prob (fun _ L' => ∃ x ∈ L'.keys, Hd σ x) (D (π σ)) (Ml σ)) ≤
      avg (fun σ => DecodeZk.ind (¬ Good σ)) +
        ((Q2 : ℝ) + Mlog) * ((K.card : ℝ) / Fintype.card Wire.Salt) := by
  set δ : ℝ := (K.card : ℝ) / Fintype.card Wire.Salt with hδ
  have hδ0 : 0 ≤ δ := by positivity
  let g : SaltRnd nF H L → SaltRnd nF H L → ℝ := fun σ' τ' =>
    DecodeZk.ind (¬ Good σ') +
      prob (fun _ L' => ∃ x ∈ L'.keys, ∃ k ∈ K, Leaf x k (saltAt τ' k)) (D (π σ')) (Ml σ')
  -- pointwise, through the resampled table
  have hpt : ∀ σ τ, prob (fun _ L' => ∃ x ∈ L'.keys, Hd σ x) (D (π σ)) (Ml σ) ≤
      g (mixOn K σ τ) (mixOn K τ σ) := by
    intro σ τ
    have hp0 := prob_nonneg (fun _ L' => ∃ x ∈ L'.keys, ∃ k ∈ K,
      Leaf x k (saltAt (mixOn K τ σ) k)) (D (π (mixOn K σ τ))) (Ml (mixOn K σ τ))
    by_cases hg : Good σ
    · by_cases hg' : Good (mixOn K σ τ)
      · obtain ⟨hπ, hM, hk⟩ := hid σ τ hg hg'
        simp only [g, DecodeZk.ind_of_not (not_not.mpr hg'), zero_add]
        rw [hπ, hM]
        refine prob_mono (fun _ L' ⟨x, hx, hH⟩ => ?_) _ _
        obtain ⟨k, hkK, hl⟩ := hk x hH
        exact ⟨x, hx, k, hkK, by rwa [saltAt_mixOn_mem hkK]⟩
      · simp only [g, ind_eq_one hg']
        linarith [prob_le_one (fun _ L' => ∃ x ∈ L'.keys, Hd σ x) (D (π σ)) (Ml σ)]
    · have h0 : prob (fun _ L' => ∃ x ∈ L'.keys, Hd σ x) (D (π σ)) (Ml σ) = 0 :=
        prob_eq_zero_of_outcome fun _ _ _ ⟨x, _, hH⟩ => hg (hG σ x hH)
      rw [h0]
      exact add_nonneg (DecodeZk.ind_nonneg _) hp0
  -- the inner average over the resampled salts
  have hin : ∀ σ, avg (fun τ => prob (fun _ L' => ∃ x ∈ L'.keys, ∃ k ∈ K,
      Leaf x k (saltAt τ k)) (D (π σ)) (Ml σ)) ≤ ((Q2 : ℝ) + Mlog) * δ := by
    intro σ
    have key := avg_prob_hidden_le (X := DomainSep.KeyedInput) (Y := ByteAns)
      (Ω := SaltRnd nF H L) (fun τ x => ∃ k ∈ K, Leaf x k (saltAt τ k)) hδ0
      (fun x => by
        rw [← DecodeZk.avg_ind]
        exact avg_ind_exists_salt_le K (Leaf x) (huniq x)) (hD (π σ)) (Ml σ)
    refine key.trans ?_
    have := hMl σ
    have hle : ((Q2 : ℝ) + (Ml σ).length) ≤ Q2 + Mlog := by
      have : ((Ml σ).length : ℝ) ≤ Mlog := by exact_mod_cast this
      linarith
    exact mul_le_mul_of_nonneg_right hle hδ0
  calc avg (fun σ => prob (fun _ L' => ∃ x ∈ L'.keys, Hd σ x) (D (π σ)) (Ml σ))
      ≤ avg (fun σ => avg (fun τ => g (mixOn K σ τ) (mixOn K τ σ))) := by
        refine avg_mono fun σ => ?_
        rcases isEmpty_or_nonempty (SaltRnd nF H L) with he | _
        · exact (he.false σ).elim
        rw [← avg_const (R := SaltRnd nF H L)
          (prob (fun _ L' => ∃ x ∈ L'.keys, Hd σ x) (D (π σ)) (Ml σ))]
        exact avg_mono fun τ => hpt σ τ
    _ = avg (fun σ => avg (fun τ => g σ τ)) := avg_mixOn K g
    _ = avg (fun σ => DecodeZk.ind (¬ Good σ) + avg (fun τ => prob (fun _ L' => ∃ x ∈ L'.keys,
          ∃ k ∈ K, Leaf x k (saltAt τ k)) (D (π σ)) (Ml σ))) := by
        refine congrArg avg (funext fun σ => ?_)
        simp only [g]
        rw [avg_add]
        rcases isEmpty_or_nonempty (SaltRnd nF H L) with he | _
        · exact (he.false σ).elim
        rw [avg_const]
    _ ≤ avg (fun σ => DecodeZk.ind (¬ Good σ) + ((Q2 : ℝ) + Mlog) * δ) :=
        avg_mono fun σ => add_le_add le_rfl (hin σ)
    _ ≤ avg (fun σ => DecodeZk.ind (¬ Good σ)) + ((Q2 : ℝ) + Mlog) * δ := by
        rw [avg_add]
        exact add_le_add le_rfl (avg_const_le (R := SaltRnd nF H L) (by positivity))

/-- **`HiddenUnhit` from its structural half**: the loss is `hiddenLoss Q2 Mlog U` plus twice
the probability `εG` of a bad run. -/
theorem hiddenUnhit_of_saltIdeal (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (Good : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Prop)
    {U Q2 Mlog : ℕ} {εG : ℝ} (Leaf : DomainSep.KeyedInput → SaltCoord nF H L → Wire.Salt → Prop)
    (huniq : ∀ x k a b, Leaf x k a → Leaf x k b → a = b)
    (hideal : SaltIdealP C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub M H₁ H₂ Good U Leaf)
    (hG₁ : ∀ s wt r σ ω x, H₁ s wt r σ ω x → Good s wt r σ ω)
    (hG₂ : ∀ s wt r σ ω x, H₂ s wt r σ ω x → Good s wt r σ ω)
    (hMl : ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
      ∀ r σ ω, (M s wt r σ ω).length ≤ Mlog)
    (hgood : ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
        DecodeZk.ind (¬ Good s wt r σω.1 σω.2))) ≤ εG) :
    HiddenUnhit C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub M H₁ H₂ Q2
      (hiddenLoss Q2 Mlog U + 2 * εG) := by
  intro s wt hprem D hD
  set δ : ℝ := (U : ℝ) / Fintype.card Wire.Salt with hδ
  have hpt : ∀ (ω : Fin B → Digest) (r : Rand C₀ WR),
      avg (fun σ : SaltRnd nF H L =>
        prob (fun _ L' => ∃ x ∈ L'.keys, H₁ s wt r σ ω x)
            (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1) (M s wt r σ ω) +
          prob (fun _ L' => ∃ x ∈ L'.keys, H₂ s wt r σ ω x)
            (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1) (M s wt r σ ω)) ≤
        avg (fun σ : SaltRnd nF H L => 2 * DecodeZk.ind (¬ Good s wt r σ ω) +
          hiddenLoss Q2 Mlog U) := by
    intro ω r
    obtain ⟨K, hK, hid⟩ := hideal s wt hprem r ω
    have hKδ : ((Q2 : ℝ) + Mlog) * ((K.card : ℝ) / Fintype.card Wire.Salt) ≤
        ((Q2 : ℝ) + Mlog) * δ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hK) (Nat.cast_nonneg _)
    have side := fun (Hd : SaltRnd nF H L → DomainSep.KeyedInput → Prop)
        (hGd : ∀ σ x, Hd σ x → Good s wt r σ ω)
        (hHd : ∀ σ x, Hd σ x → H₁ s wt r σ ω x ∨ H₂ s wt r σ ω x) =>
      avg_prob_side_le K Leaf huniq (fun σ => Good s wt r σ ω)
        (fun σ => (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1)
        (fun σ => M s wt r σ ω) Hd D hD (fun σ => hMl s wt hprem r σ ω) hGd
        (fun σ τ hg hg' => by
          obtain ⟨h1, h2, h3⟩ := hid σ τ hg hg'
          exact ⟨h1, h2, fun x hx => h3 x (hHd σ x hx)⟩)
    have s₁ := side (fun σ x => H₁ s wt r σ ω x) (fun σ x h => hG₁ s wt r σ ω x h)
      (fun _ _ h => Or.inl h)
    have s₂ := side (fun σ x => H₂ s wt r σ ω x) (fun σ x h => hG₂ s wt r σ ω x h)
      (fun _ _ h => Or.inr h)
    rw [avg_add, avg_add, ByteZk.avg_const_mul' 2 (fun σ => DecodeZk.ind (¬ Good s wt r σ ω))]
    have hc : avg (fun _ : SaltRnd nF H L => hiddenLoss Q2 Mlog U) = hiddenLoss Q2 Mlog U := by
      rcases isEmpty_or_nonempty (SaltRnd nF H L) with he | _
      · exact absurd (he.false (fun _ _ _ => default)) id
      exact avg_const _
    rw [hc]
    unfold hiddenLoss
    linarith
  calc avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
        prob (fun _ L' => ∃ x ∈ L'.keys, H₁ s wt r σω.1 σω.2 x)
            (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (M s wt r σω.1 σω.2) +
          prob (fun _ L' => ∃ x ∈ L'.keys, H₂ s wt r σω.1 σω.2 x)
            (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (M s wt r σω.1 σω.2)))
      = avg (fun ω : Fin B → Digest => avg (fun r : Rand C₀ WR => avg (fun σ : SaltRnd nF H L =>
          prob (fun _ L' => ∃ x ∈ L'.keys, H₁ s wt r σ ω x)
              (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1) (M s wt r σ ω) +
            prob (fun _ L' => ∃ x ∈ L'.keys, H₂ s wt r σ ω x)
              (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1)
              (M s wt r σ ω)))) :=
        avg_salts_inner (fun σ ω r =>
          prob (fun _ L' => ∃ x ∈ L'.keys, H₁ s wt r σ ω x)
              (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1) (M s wt r σ ω) +
            prob (fun _ L' => ∃ x ∈ L'.keys, H₂ s wt r σ ω x)
              (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1) (M s wt r σ ω))
    _ ≤ avg (fun ω : Fin B → Digest => avg (fun r : Rand C₀ WR => avg (fun σ : SaltRnd nF H L =>
          2 * DecodeZk.ind (¬ Good s wt r σ ω) + hiddenLoss Q2 Mlog U))) :=
        avg_mono fun ω => avg_mono fun r => hpt ω r
    _ = avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
          2 * DecodeZk.ind (¬ Good s wt r σω.1 σω.2) + hiddenLoss Q2 Mlog U)) :=
        (avg_salts_inner (fun σ ω r =>
          2 * DecodeZk.ind (¬ Good s wt r σ ω) + hiddenLoss Q2 Mlog U)).symm
    _ ≤ hiddenLoss Q2 Mlog U + 2 * εG := by
        have h0 := hiddenLoss_nonneg Q2 Mlog U
        have e1 : ∀ σω : SaltRnd nF H L × (Fin B → Digest),
            avg (fun r : Rand C₀ WR => 2 * DecodeZk.ind (¬ Good s wt r σω.1 σω.2) +
              hiddenLoss Q2 Mlog U) ≤
            2 * avg (fun r : Rand C₀ WR => DecodeZk.ind (¬ Good s wt r σω.1 σω.2)) +
              hiddenLoss Q2 Mlog U := by
          intro σω
          rw [avg_add, ByteZk.avg_const_mul']
          exact add_le_add le_rfl (avg_const_le (R := Rand C₀ WR) h0)
        refine (avg_mono e1).trans ?_
        rw [avg_add, ByteZk.avg_const_mul']
        have := hgood s wt hprem
        have := avg_const_le (R := SaltRnd nF H L × (Fin B → Digest)) h0
        linarith

end Count

/-! ## The middle log of agreeing entries -/

section Agree

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR nF H L B : ℕ} {Cf : Type} {β : Type}
variable (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

/-- **All three stream runs are fresh** except with the sum of their freshness losses. -/
theorem avg_not_goodP_le (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {εr εd εl : ℝ}
    (hr : RealFresh Rel C₀ pk fuel algOf nF H L B εr)
    (hd : DummyFresh Rel pk fuel dummy nF H L B εd)
    (hl : LayoutFresh C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B εl)
    (s : KStmt) (wt : WitBG n w P)
    (hprem : CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt) :
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
      DecodeZk.ind (¬ GoodP C₀ NumOf pk fuel algOf dummy toC dec V lay s wt r σω.1 σω.2))) ≤
      εr + εd + εl := by
  have h1 := hr s wt hprem.1
  have h2 := hd s wt hprem.1
  have h3 := hl s wt hprem
  have hdd : avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun _ : Rand C₀ WR =>
      DecodeZk.ind (¬ ProgFresh (codeK pk fuel s dummy (saltsOf σω.1)) [] (List.ofFn σω.2)))) ≤
      εd :=
    (avg_mono fun _ => avg_const_le (DecodeZk.ind_nonneg _)).trans h2
  refine (avg_mono fun σω => avg_mono fun r => ind_not_and3_le _ _ _).trans ?_
  simp only [avg_add]
  linarith

/-- **`HiddenUnhit` at the middle log `agreeLogP` and the hidden keys `hidP₁`, `hidP₂`**, from
the structural half at the good event `GoodP`, with the loss
`hiddenLoss Q2 Mlog U + 2 · (εr + εd + εl)`, `Mlog` a query bound of the real code. -/
theorem hiddenUnhit_agree_of_saltIdeal (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {U Q2 Mlog : ℕ} {εr εd εl : ℝ}
    (Leaf : DomainSep.KeyedInput → SaltCoord nF H L → Wire.Salt → Prop)
    (huniq : ∀ x k a b, Leaf x k a → Leaf x k b → a = b)
    (hideal : SaltIdealP C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub
      (agreeLogP (B := B) C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₁ C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₂ C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (GoodP C₀ NumOf pk fuel algOf dummy toC dec V lay) U Leaf)
    (hq : ∀ s wt r (σ : SaltRnd nF H L),
      (codeK pk fuel s (algOf wt r) (saltsOf σ)).QueryBound Mlog)
    (hr : RealFresh Rel C₀ pk fuel algOf nF H L B εr)
    (hd : DummyFresh Rel pk fuel dummy nF H L B εd)
    (hl : LayoutFresh C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B εl) :
    HiddenUnhit (nF := nF) (H := H) (L := L) (B := B) C₀ NumOf Rel pk fuel algOf dummy toC dec
      V lay pub (agreeLogP C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₁ C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₂ C₀ NumOf pk fuel algOf dummy toC dec V lay) Q2
      (hiddenLoss Q2 Mlog U + 2 * (εr + εd + εl)) := by
  refine hiddenUnhit_of_saltIdeal C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub _ _ _
    (GoodP C₀ NumOf pk fuel algOf dummy toC dec V lay) Leaf huniq hideal
    (fun _ _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.1) ?_
    (fun s wt hprem => avg_not_goodP_le C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub
      hr hd hl s wt hprem)
  intro s wt _ r σ ω
  have h1 := (agreeLog_sublist_left (realRun C₀ pk fuel algOf s wt r σ ω).2
    (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).2).length_le
  have h2 := progRun_length_le (hq s wt r σ) [] (List.ofFn ω)
  simp only [List.length_nil, zero_add] at h2
  exact h1.trans h2

end Agree

end Cryptix.CertiFRI.Zk.WholeProofPer
