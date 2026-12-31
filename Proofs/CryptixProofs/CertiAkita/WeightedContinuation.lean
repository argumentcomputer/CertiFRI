import CryptixProofs.CertiAkita.WeightedUpdateBound

/-!
# The remaining weighted opening event

The target has twenty low-degree columns and one mask polynomial on
the same agreement set. Every polynomial gives both its ordinary value
and its weighted high-half value. The residual asks for just one
round-zero polynomial before those columns have been separated. It must
agree on enough positions and satisfy the third actual folded claim.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Exec.Refines
open scoped Classical

attribute [local irreducible] AllQueriesInDb dbExtractZkCols dbExtractZkMaskCol
  fromDb dom rc verifyWhirZkWithWeightWith

def ValidOpening (D : Table) (i : Input) (root : Digest64) (mask : EF) : Prop :=
  ∃ B : Finset Fp5Model, B ⊆ dom ∧ rc.cert.thrLo ≤ B.card ∧
    (fromDb D root i.point i.targets i.em mask).ValidOn B

def Continued (a : Instance) (ρ γ : EF) (u : Updates) (w : (Fin 23 → Bool) → Fp5Model) :=
  ∃ (P : Fp5Model[X]) (B : Finset Fp5Model), B ⊆ dom ∧ rc.cert.thrLo ≤ B.card ∧
    P.degree < rc.cert.d ∧ (∀ z ∈ B, a.word ρ.toModel γ.toModel z = P.eval z) ∧
    u.finalClaim w P

/-- The verifier cannot choose an arbitrary prefix for the remaining
event. It starts with the supplied proof and follows the actual
challenge order, reads and updates, including the same root and mask. -/
def Stopped (H : Answers) (D : Table) (i : Input) (root : Digest64) (mask : EF) : Prop :=
  let a := fromDb D root i.point i.targets i.em mask
  ∃ (c : TwoCursor) (t : V7Challenger) (ρ γ β ξ claim : EF) (oods : Array (EF × EF)) (u : Updates),
    InitialTranscript D i.point i.targets i.em i.proof root mask c t ρ γ β ξ oods ∧
    proofRoot0 i.proof = some root ∧ ChMeta t 2 t.state .empty ∧
    FirstRound H D c t claim ∧ AllQueriesInDb H D (qWhirCoreGen (context i.point i.targets) c t 25) ∧
    oods.size = 2 ∧ u.Replay D c t claim ∧
    claim.toModel = a.ordinaryTarget ρ.toModel γ.toModel +
      β.toModel*a.highTarget ρ.toModel γ.toModel + ξ.toModel*(oods[0]!).2.toModel +
        ξ.toModel^2*(oods[1]!).2.toModel ∧
    ¬Continued a ρ γ u (initialWeight a.x a.w β.toModel ξ.toModel
      (oods[0]!).1.toModel (oods[1]!).1.toModel)

theorem stop_or_open {H : Answers} {D : Table} {i : Input} {root : Digest64} {mask : EF}
    (run : ThroughThree H D i.point i.targets i.em i.proof root mask) :
    Stopped H D i root mask ∨ ValidOpening D i root mask := by
  obtain ⟨c,t,ρ,γ,β,ξ,claim,oods,u,init,hroot,metaT,first,rest,len,replay,scalar,back⟩ := run
  apply or_iff_not_imp_left.mpr
  intro no
  let a := fromDb D root i.point i.targets i.em mask
  let w := initialWeight a.x a.w β.toModel ξ.toModel (oods[0]!).1.toModel (oods[1]!).1.toModel
  have cont : Continued a ρ γ u w := by
    by_contra missing
    exact no ⟨c,t,ρ,γ,β,ξ,claim,oods,u,init,hroot,metaT,first,rest,len,replay,scalar,missing⟩
  obtain ⟨P,B,sub,large,deg,agree,out⟩ := cont
  exact ⟨B,sub,large,(back P B sub large deg agree out).1⟩

variable {W : Type*} (scope : Scope) (input : Adv W → Input)

def Forgery (Nv : ℕ) (st : Outcome W Nv) : Prop :=
  let i := input (verSavedAdv st.1)
  ∃ root mask, verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 st.2) cert.params
      i.point i.targets (some i.em) i.proof = some (root,mask) ∧
    ¬ValidOpening st.2 i root mask

def Residual (Nv : ℕ) (st : Outcome W Nv) : Prop :=
  let i := input (verSavedAdv st.1)
  ∃ root mask, verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 st.2) cert.params
      i.point i.targets (some i.em) i.proof = some (root,mask) ∧
    ∃ H, Stopped H st.2 i root mask

theorem forgery_cases (Nv : ℕ) (st : Outcome W Nv) (bad : Forgery input Nv st) :
    Residual input Nv st ∨ MissingThree input Nv st := by
  obtain ⟨root,mask,pass,no⟩ := bad
  apply or_iff_not_imp_left.mpr
  intro clean
  refine ⟨root,mask,pass,?_⟩
  rintro ⟨H,three⟩
  exact clean ⟨root,mask,pass,H,(stop_or_open (i := input (verSavedAdv st.1)) three).resolve_right no⟩

variable [Fintype W] {advU : ℕ → QState (Adv W) → QState (Adv W)}
  (hAdvU : ∀ k, IsUnitary (advU k)) {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀)
  (Q Nv : ℕ)

theorem forgery_bound (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    let run := experiment (programOf input) hAdvU hψ Q Nv
    measProb (Forgery input Nv) run ≤
      measProb (Residual input Nv) run + measProb (ScopeError scope input Nv) run +
        (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  intro run
  rw [add_assoc]
  exact (measProb_le_add_of_imp (forgery_cases input Nv) run).trans
    (add_le_add le_rfl (three_bound scope input hAdvU hψ Q Nv hNv hN))

theorem fixed_forgery_bound (p : Parameters)
    (fixed : ∀ a, p = ⟨(input a).point,(input a).targets,(input a).em.msbWeights⟩)
    (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q+Nv ≤ 2^128) :
    let run := experiment (programOf input) hAdvU hψ Q Nv
    measProb (Forgery input Nv) run ≤ measProb (Residual input Nv) run +
      (50/64 : ℝ) * (((Q+Nv:ℕ):ℝ) / 2^128)^2 := by
  intro run
  exact (measProb_le_add_of_imp (forgery_cases input Nv) run).trans
    (add_le_add le_rfl (three_fixed input hAdvU hψ Q Nv p fixed hNv hN))

end Cryptix.CertiAkita.BlindedHop.Weighted
