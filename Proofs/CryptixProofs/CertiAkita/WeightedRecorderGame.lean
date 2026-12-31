import CryptixProofs.CertiAkita.WeightedRecorderSound

/-!
# Recording error for a bounded verifier over the WHIR hash oracle

Use the standard reversible-verifier recording theorem on the sure
event. Every classical replay has a consistent set of answers. The
probability that the compressed database lacks a matching execution
is therefore at most the recording loss. Charge primary digest
collisions separately using the actual WHIR observation.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom
open scoped Classical

attribute [local irreducible] AllQueriesInDb

abbrev Adv (W : Type*) := WhirQromX × (WhirQromY × W)
abbrev Saved (W : Type*) (Nv : ℕ) := VerState WhirQromX WhirQromY W Nv
abbrev Outcome (W : Type*) (Nv : ℕ) := COState (Saved W Nv) WhirQromX WhirQromY

private theorem total {S : Type*} [Fintype S] {ψ : QState S} (hψ : IsUnitState ψ) :
    measProb (fun _ => True) ψ = 1 := by
  rw [measProb,show proj (fun _ => True) ψ = ψ from funext fun _ => by simp [proj]]
  exact hψ

private theorem disjoint {S : Type*} [Fintype S] {ψ : QState S} (hψ : IsUnitState ψ)
    (P G : S → Prop) [DecidablePred P] [DecidablePred G] (apart : ∀ s, G s → ¬ P s) :
    measProb P ψ + measProb G ψ ≤ 1 := by
  change sqNorm (proj P ψ) + sqNorm (proj G ψ) ≤ 1
  refine le_trans ?_ (le_of_eq (show sqNorm ψ = 1 from hψ))
  rw [sqNorm,sqNorm,sqNorm,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun s _ => ?_)
  by_cases hg : G s
  · simp [proj,hg,apart s hg]
  · by_cases hp : P s <;> simp [proj,hg,hp]

variable {W : Type*} [Fintype W] (comp : Adv W → WhirComp Unit)
  {advU : ℕ → QState (Adv W) → QState (Adv W)} (hAdvU : ∀ k, IsUnitary (advU k))
  {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀) (Q Nv : ℕ)

def experiment : QState (Outcome W Nv) :=
  liftAdv (verFinalOfComp whirX0 Nv)
    (runAlg (verCOAlg comp whirOpY whirX0 whirY0 hAdvU hψ Q Nv) (Q+Nv))

def Consistent (s : Saved W Nv) : Prop :=
  ∃ H : Answers,
    (∀ k : Fin Nv, verTrX s k =
      nextQueryAt (trYFun whirY0 (verTrY s)) k.val (comp (verSavedAdv s))) ∧
    (∀ k : Fin Nv, verTrY s k = H ((verTrX s k).getD whirX0))

def Missing (st : Outcome W Nv) : Prop :=
  ¬ ∃ H : Answers, AllQueriesInDb H st.2 (comp (verSavedAdv st.1))

omit [Fintype W] in
private theorem consistent_stored (cost : ∀ a, (comp a).QueryBound Nv)
    (st : Outcome W Nv) (hc : Consistent comp Nv st.1)
    (stored : ∀ (k : Fin Nv) (x : WhirQromX), verTrX st.1 k = some x →
      st.2 x = some (verTrY st.1 k)) : ¬ Missing comp Nv st := by
  obtain ⟨H,queries,answers⟩ := hc
  intro missing
  apply missing
  refine ⟨H,allQueriesInDb_of_verTrace (cost _) (ans := trYFun whirY0 (verTrY st.1)) ?_⟩
  intro k hk x q
  let i : Fin Nv := ⟨k,hk⟩
  have hx : verTrX st.1 i = some x := (queries i).trans q
  have hy := answers i
  rw [hx,Option.getD_some] at hy
  exact ⟨by simp [trYFun,hk,i,hy],(stored i x hx).trans (congrArg some hy)⟩

theorem recording_error (cost : ∀ a, (comp a).QueryBound Nv) :
    measProb (Missing comp Nv) (experiment comp hAdvU hψ Q Nv) ≤
      2 * (Nv : ℝ) / (Fintype.card WhirQromY : ℝ) := by
  have good := stdQro_classicalVerifier_recording_bound comp whirOpY whirX0 whirY0
    whirOpY_zero hAdvU hψ Q Nv (fun _ _ => True) (Consistent comp Nv) (by
      intro a H _
      have hs := verFullPerm_spec comp whirOpY whirX0 whirY0 whirOpY_zero Nv H a
      refine ⟨H,?_,hs.2.2⟩
      rw [hs.1]
      exact hs.2.1)
  have whole := measProb_stdRun_eq_avg hAdvU (isUnitary_permOracleV whirOpY) ψ₀ Q
    (fun _ => True)
  rw [← whole,total (isUnitState_stdRun hAdvU (isUnitary_permOracleV whirOpY) hψ Q)] at good
  have unit : IsUnitState (experiment comp hAdvU hψ Q Nv) :=
    (isUnitary_liftAdv (isUnitary_verFinalOfComp whirX0 Nv)).preserve_unit (runAlg_unit _ _)
  have parts := disjoint unit (Missing comp Nv)
    (fun st => Consistent comp Nv st.1 ∧ ∀ (k : Fin Nv) x,
      verTrX st.1 k = some x → st.2 x = some (verTrY st.1 k))
    (fun st g => consistent_stored comp Nv cost st g.1 g.2)
  unfold experiment at parts ⊢
  exact le_of_add_le_add_right ((parts.trans good).trans (le_of_eq (add_comm ..)))

theorem collision_error :
    measProb (fun st => DbHasCollision whirObs st.2) (experiment comp hAdvU hψ Q Nv) ≤
      16 * ((Q+Nv : ℕ) : ℝ)^3 / 2^512 := by
  unfold experiment
  rw [Cryptix.CertiWHIR.Qrom.measProb_db_liftAdv (isUnitary_verFinalOfComp whirX0 Nv) (DbHasCollision whirObs)]
  have h := compressed_oracle_collision_bound whirObs whirObs_fractionLE
    (isUnitary_permOracleV whirOpY) (verCOAlg comp whirOpY whirX0 whirY0 hAdvU hψ Q Nv)
    (fun _ => rfl) (Q+Nv)
  simpa only [card_digest64,Nat.cast_pow,Nat.cast_ofNat] using h

end Cryptix.CertiAkita.BlindedHop.Weighted
