import CryptixProofs.CertiAkita.WeightedFoldMarker

/-!
# Compressed-oracle bound for setup and subfold reconstruction

The line and sum-check bad answers form a single event at each of
the last three absorptions. Their rate fits the same global estimate
as the first two absorptions. The experiment retains both collision
and changing-database charges.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom
open scoped Classical

private theorem current_range {scope : Scope} {D : Table} {x : WhirQromX}
    {pair : Steps.Start × StepTarget} (read : Steps.current scope D x = some pair) :
    ∃ r s b, absorbKeyInfoOfOpt (some x) = some (r,s,b) ∧ 1 ≤ r.toNat ∧ r.toNat ≤ 5 := by
  obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨r,s,b⟩,key,h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨r,s,b,key,?_⟩
  dsimp only at h
  split at h
  · omega
  · cases h

theorem mark_round_le {scope : Scope} {D : Table} {x : WhirQromX} {y : WhirQromY}
    (bad : joint scope D x y) :
    ∃ r s b, absorbKeyInfoOfOpt (some x) = some (r,s,b) ∧ 1 ≤ r.toNat ∧ r.toNat ≤ 5 := by
  rcases bad with ((h|⟨_,_,h,_⟩)|⟨_,_,_,h,_⟩)
  · unfold mark at h
    split at h
    · exact h.elim
    next r s b key =>
      refine ⟨r,s,b,key,?_⟩
      split at h
      · subst r; decide
      · split at h
        · subst r; decide
        · exact h.elim
  · exact current_range h
  · exact current_range h

variable {W : Type*} (scope : Scope) (input : Adv W → Input) [Fintype W]
  {advU : ℕ → QState (Adv W) → QState (Adv W)} (hAdvU : ∀ k, IsUnitary (advU k))
  {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀) (Q Nv : ℕ)

theorem joint_error (hN : Q+Nv ≤ 2^128) :
    measProb (fun st => Trouble (joint scope) st.2) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (49/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  unfold experiment
  rw [Cryptix.CertiWHIR.Qrom.measProb_db_liftAdv (isUnitary_verFinalOfComp whirX0 Nv)
    (Trouble (joint scope))]
  exact (progress (stable_joint scope) (by positivity : (0:ℝ) ≤ (3/4)/2^259)
    (joint_rate scope) (isUnitary_permOracleV whirOpY)
    (verCOAlg (programOf input) whirOpY whirX0 whirY0 hAdvU hψ Q Nv)
    (fun _ => rfl) (Q+Nv)).trans (Steps.budget (Q+Nv) hN)

end Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker
