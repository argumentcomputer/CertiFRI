import CryptixProofs.CertiAkita.WeightedAlgebraRounds
import CryptixProofs.CertiAkita.WeightedRecorderLinkReady

/-!
# The weighted M22 opening after the first three sum-check steps

Each tested value is reconstructed from the initial scalar and the
preceding messages and coordinates. The current coefficients enter
the test before its answer is supplied. No subsequent coordinates are
inspected. Replaying the recorded steps identifies these tests with
the verifier's claims.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Multilinear Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI Cryptix.CertiWHIR.WhirMCA
open Cryptix.CertiFRI.Qrom
open scoped Classical


structure StepTarget where
  remaining : ℕ
  st : Stage (remaining + 1)
  v : EF
  a : EF
  b : EF

def StepTarget.bad (r : StepTarget) (L : Finset Fp5Model[X]) := r.st.bad L r.v r.a r.b

theorem StepTarget.rate (r : StepTarget) (s : Instance) (ρ γ : Fp5Model) :
    FractionLE (r.bad (s.candidates ρ γ)) (1/(2:ℝ)^313) :=
  Stage.bad_rate _ (s.candidate_size ρ γ) _ _ _

namespace Updates

def advance (v a b α : EF) := sumcheckEvalDeg2 a (sumcheckRecoverC1 v a b) b α

/-- The signature of each of the three cases admits only the previous
coordinates and the messages up to and including the current step. -/
def step₀ (w : (Fin 23 → Bool) → Fp5Model) (v a b : EF) : StepTarget :=
  ⟨22,Stage.start w,v,a,b⟩

def step₁ (w : (Fin 23 → Bool) → Fp5Model) (v a b α c d : EF) : StepTarget :=
  ⟨21,(Stage.start w).update α,advance v a b α,c,d⟩

def step₂ (w : (Fin 23 → Bool) → Fp5Model) (v a b α c d β e f : EF) : StepTarget :=
  ⟨20,((Stage.start w).update α).update β,advance (advance v a b α) c d β,e,f⟩

variable (u : Updates) (w : (Fin 23 → Bool) → Fp5Model) (v : EF)

def project : Fin 3 → StepTarget
  | ⟨0,_⟩ => step₀ w v (u.c₀ 0) (u.c₂ 0)
  | ⟨1,_⟩ => step₁ w v (u.c₀ 0) (u.c₂ 0) (u.alpha 0) (u.c₀ 1) (u.c₂ 1)
  | ⟨2,_⟩ => step₂ w v (u.c₀ 0) (u.c₂ 0) (u.alpha 0) (u.c₀ 1) (u.c₂ 1) (u.alpha 1) (u.c₀ 2) (u.c₂ 2)

theorem project_eq {D : Table} {c : TwoCursor} {t : V7Challenger}
    (h : u.Replay D c t v) (L : Finset Fp5Model[X]) (j : Fin 3) :
    (u.project w v j).bad L = u.badStep L w j := by
  have next (i : Fin 3) :
      u.value i.succ = advance (u.value i.castSucc) (u.c₀ i) (u.c₂ i) (u.alpha i) := by
    obtain ⟨_,_,_,_,_,_,_,e⟩ := h.2.2.2.2.1 i
    exact e
  have p : u.value 1 = advance v (u.c₀ 0) (u.c₂ 0) (u.alpha 0) := by
    rw [← h.2.2.1]
    exact next 0
  have q : u.value 2 = advance (u.value 1) (u.c₀ 1) (u.c₂ 1) (u.alpha 1) := next 1
  rcases j with ⟨j,hj⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · rw [badStep,h.2.2.1]; rfl
  · rw [badStep,p]; rfl
  · rw [badStep,q,p]; rfl

def Hit (s : Instance) (ρ γ : Fp5Model) (D : Table) : Prop :=
  ∃ (j : Fin 3) (msg y : WhirQromY),
    D (scHashKey (u.c₀ j) (u.c₂ j)) = some msg ∧
    D (absorb1Key (2 + (j.val+1).toUInt64) (u.ch j.castSucc).state (msg 0)) = some y ∧
    (u.project w v j).bad (s.candidates ρ γ) y

attribute [local irreducible] Instance.candidates

theorem backward_or_hit {D : Table} {c : TwoCursor} {t : V7Challenger}
    (run : u.Replay D c t v) {s : Instance} {ρ γ : Fp5Model} {P : Fp5Model[X]}
    (mem : P ∈ s.candidates ρ γ) (out : u.finalClaim w P) :
    whirClaimSum w (polyTable 23 P) = v.toModel ∨ u.Hit w v s ρ γ D := by
  apply or_iff_not_imp_left.mpr
  intro wrong
  obtain ⟨j,msg,y,m,k,hit⟩ := u.discrepancy (s.candidates ρ γ) w run (P := P) mem out wrong
  exact ⟨j,msg,y,m,k,by rw [u.project_eq w v run];exact hit⟩

end Updates

attribute [local irreducible] dbExtractZkCols dbExtractZkMaskCol rc dom fromDb

/-- The remaining algebraic premise is the inner product for the same
polynomial and weight both folded through the three observed αs. An
exception must be a bad response at a key present in the database. -/
theorem Ready.after_three {H : Answers} {D : Table} {point targets : Array EF}
    {em : ExtraMaskOpening} {proof : ByteArray} {root : Digest64} {mask : EF}
    (h : Ready H D point targets em proof root mask) (nc : ¬DbHasCollision whirObs D)
    (ht : targets.size = 20) (hd : em.rDots.size = 20) (hw : em.msbWeights.size ≤ 2^22) :
    let s := fromDb D root point targets em mask
    ∃ (c : TwoCursor) (t : V7Challenger) (ρ γ β ξ claim : EF) (oods : Array (EF × EF)) (u : Updates),
      proofRoot0 proof = some root ∧ ChMeta t 2 t.state .empty ∧ FirstRound H D c t claim ∧
      oods.size = 2 ∧ u.Replay D c t claim ∧
      claim.toModel = s.ordinaryTarget ρ.toModel γ.toModel +
        β.toModel*s.highTarget ρ.toModel γ.toModel + ξ.toModel*(oods[0]!).2.toModel +
          ξ.toModel^2*(oods[1]!).2.toModel ∧
      let w := initialWeight s.x s.w β.toModel ξ.toModel (oods[0]!).1.toModel (oods[1]!).1.toModel
      ∀ (P : Fp5Model[X]) (B : Finset Fp5Model), B ⊆ dom → rc.cert.thrLo ≤ B.card →
        P.degree < rc.cert.d → (∀ z ∈ B, s.word ρ.toModel γ.toModel z = P.eval z) →
        u.finalClaim w P →
        (s.ValidOn B ∧ P.eval (oods[0]!).1.toModel = (oods[0]!).2.toModel ∧
          P.eval (oods[1]!).1.toModel = (oods[1]!).2.toModel) ∨
        u.Hit w claim s ρ.toModel γ.toModel D := by
  obtain ⟨c,t,ρ,γ,β,ξ,claim,oods,root₀,hm,first,sz,eq,back⟩ := h.recover ht hd hw
  obtain ⟨u,run⟩ := first_updates nc hm first
  refine ⟨c,t,ρ,γ,β,ξ,claim,oods,u,root₀,hm,first,sz,run,
    scalar_eq D root point targets em mask ρ γ β ξ claim oods ht hd sz eq,?_⟩
  intro w P B sub large deg agree out
  have mem : P ∈ (fromDb D root point targets em mask).candidates ρ.toModel γ.toModel := by
    rw [Instance.candidates,mem_singleJohnsonList]
    exact ⟨deg,large.trans (Finset.card_le_card fun z hz => Finset.mem_filter.mpr
      ⟨sub hz,agree z hz⟩)⟩
  exact (u.backward_or_hit w claim run mem out).imp_left (back P B sub large deg agree)

end Cryptix.CertiAkita.BlindedHop.Weighted
