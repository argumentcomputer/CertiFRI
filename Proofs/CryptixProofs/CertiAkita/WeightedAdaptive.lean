import CryptixProofs.CertiAkita.WeightedCompleteBound
import CryptixProofs.CertiAkita.WeightedAdaptiveSeedAligned

/-!
# Adaptive points and targets in the weighted M22 experiment

The initialization digest and its recorded preimage recover the
evaluation point and targets. Only the sparse weights need a separate
rule, fixed before the experiment. The other mask fields and the proof
are adversarial inputs. No conditioning on acceptance is used.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom
open scoped Classical

def Matches (policy : Policy) (i : Input) := policy i.point i.targets = i.em.msbWeights

theorem of_accept (policy : Policy) {D : Table} {i : Input} {H : Answers}
    {root : Digest64} {mask : EF}
    (clean : ¬ Trouble (Complete.sourceMark (scope policy)) D) (matchWeights : Matches policy i)
    (run : verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params i.point i.targets
      (some i.em) i.proof = some (root,mask))
    (keys : AllQueriesInDb H D (recorder i.point i.targets i.em i.proof)) :
    ValidOpening D i root mask := by
  have nc : ¬DbHasCollision whirObs D := fun h => clean (.inl h)
  exact Complete.from_source clean (aligned policy nc matchWeights run keys) run keys

variable {W : Type*} (policy : Policy) (input : Adv W → Input)

def Covered (Nv : ℕ) (st : Outcome W Nv) :=
  Forgery input Nv st ∧ Matches policy (input (verSavedAdv st.1))

def Mismatch (Nv : ℕ) (st : Outcome W Nv) :=
  let i := input (verSavedAdv st.1)
  ∃ root mask, verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 st.2) cert.params
      i.point i.targets (some i.em) i.proof = some (root,mask) ∧ ¬Matches policy i

theorem detected (Nv : ℕ) (st : Outcome W Nv) (bad : Covered policy input Nv st) :
    Trouble (Complete.sourceMark (scope policy)) st.2 ∨ Missing (programOf input) Nv st := by
  obtain ⟨⟨root,mask,pass,fake⟩,ok⟩ := bad
  apply or_iff_not_imp_left.mpr
  intro clean
  rintro ⟨H,keys⟩
  exact fake (of_accept policy clean ok pass keys)

theorem classify (Nv : ℕ) (st : Outcome W Nv) (bad : Forgery input Nv st) :
    Mismatch policy input Nv st ∨ Covered policy input Nv st := by
  by_cases h : Matches policy (input (verSavedAdv st.1))
  · exact .inr ⟨bad,h⟩
  · obtain ⟨root,mask,pass,_⟩ := bad
    exact .inl ⟨root,mask,pass,h⟩

variable [Fintype W] {advU : ℕ → QState (Adv W) → QState (Adv W)}
  (hAdvU : ∀ k, IsUnitary (advU k)) {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀)
  (Q Nv : ℕ)

theorem covered_bound (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    measProb (Covered policy input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 :=
  Complete.source_bound input hAdvU hψ Q Nv (stable_scope policy)
    (detected policy input Nv) hNv hN

theorem reduction (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    let run := experiment (programOf input) hAdvU hψ Q Nv
    measProb (Forgery input Nv) run ≤ measProb (Mismatch policy input Nv) run +
      (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  intro run
  exact (measProb_le_add_of_imp (classify policy input Nv) run).trans
    (add_le_add le_rfl (covered_bound policy input hAdvU hψ Q Nv hNv hN))

theorem opening_bound (weights : ∀ a, Matches policy (input a))
    (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    measProb (Forgery input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 :=
  le_trans (measProb_mono (fun st bad => ⟨bad,weights (verSavedAdv st.1)⟩) _)
    (covered_bound policy input hAdvU hψ Q Nv hNv hN)

theorem opening_at_64 (weights : ∀ a, Matches policy (input a))
    (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^64) :
    measProb (Forgery input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      (50/64 : ℝ) / 2^128 := by
  have cap : ((Q+Nv:ℕ):ℝ) ≤ 2^64 := by exact_mod_cast hN
  refine (opening_bound policy input hAdvU hψ Q Nv weights hNv (hN.trans (by decide))).trans ?_
  calc
    _ ≤ (50/64:ℝ) * (2^64 / 2^128)^2 := by gcongr
    _ = _ := by norm_num

end Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive
