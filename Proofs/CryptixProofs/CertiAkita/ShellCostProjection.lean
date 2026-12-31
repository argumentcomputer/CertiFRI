import CryptixProofs.CertiAkita.ShellCostVerifier
import CryptixProofs.CertiAkita.DistinctReadout

/-!
# Computing and uncomputing the shell verifier

A projection reads only the verifier bit, the measured ticket equality
and the designated answer. All other packet data stay coherent. After
the inverse verifier the entire verifier register is clean, even on an
unnormalized postselection branch.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open ShellTicket
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Qrom
open Qrom.Reprogram
open scoped Classical

variable {p : Plan} {W B R : Type} [Fintype W]
  (packet : W → B) (choose : B → Lane p) (test : B → ScalarProgram p Bool)
  (answer : Digest64 → B → R) (Nv : ℕ) (x : Lane p)
  (d : Digest64) (a : R) (H : ShellTicket.Table p)

def attach (ψ : Vec p W) : Vec p (W × Scratch p Nv) :=
  euclidean (liftAdvInit x Digest64.zero Nv ψ.ofLp)

def detach (v : Vec p (W × Scratch p Nv)) : Vec p W :=
  euclidean fun t => v (blank Nv x t)

omit [Fintype W] in
theorem detach_attach (ψ : Vec p W) : detach Nv x (attach Nv x ψ) = ψ := by
  ext t
  simp [attach,detach,blank,euclidean,liftAdvInit]

private theorem lift_norm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (u : X) (v : Y) (ψ : QState (X × Y × W)) :
    sqNorm (liftAdvInit u v Nv ψ) = sqNorm ψ := by
  rw [sqNorm,sqNorm,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single_of_mem (verRegInit u v Nv) (Finset.mem_univ _)]
  · simp [liftAdvInit]
  · intro z _ ne
    simp [liftAdvInit,ne]

theorem attach_sq (ψ : Vec p W) : ‖attach Nv x ψ‖^2 = ‖ψ‖^2 := by
  rw [attach,euclidean_sq,lift_norm,EuclideanSpace.norm_sq_eq]
  rfl

omit [Fintype W] in
private theorem keep_attach (u : Extended p W Nv → Prop) (v : Register p W → Prop)
    (eq : ∀ t, u (blank Nv x t) ↔ v t) (ψ : Vec p W) :
    keep u (attach Nv x ψ) = attach Nv x (keep v ψ) := by
  ext ⟨k,y,w,reg⟩
  by_cases clean : reg = verRegInit x Digest64.zero Nv
  · subst reg
    have h := eq (k,y,w)
    simp only [blank] at h
    simp [attach,keep,euclidean,liftAdvInit,proj,h]
  · by_cases yes : u (k,y,w,reg) <;> simp [attach,keep,euclidean,liftAdvInit,proj,clean,yes]

private theorem keep_perm {S : Type} (π : Equiv.Perm S) (ok : S → Prop) (ψ : Quantum.State S) :
    keep ok (euclidean (permUnitary π ψ.ofLp)) =
      euclidean (permUnitary π (keep (fun t => ok (π t)) ψ).ofLp) := by
  ext t
  by_cases yes : ok t <;> simp [keep,euclidean,proj,permUnitary,yes]

omit [Fintype W] in
/-- All tests here use saved registers only. -/
def observed (s : Extended p W Nv) :=
  let t := verSavedAdv s
  let b := packet t.2.2
  (choose b = x ∧ (routed packet test t).run (recorded Nv s) = true) ∧ answer d b = a

def selectedReply (t : Register p W) :=
  let b := packet t.2.2
  pass p choose (predicate test) H x d b ∧ answer d b = a

omit [Fintype W] in
theorem observed_iff (budget : ∀ b, (test b).QueryBound Nv) (t : Register p W) :
    observed packet choose test answer Nv x d a
        (permutation packet test Nv x (Function.update H x d) (blank Nv x t)) ↔
      selectedReply packet choose test answer x d a H t := by
  unfold observed selectedReply
  dsimp only
  rw [saved, recorded_run packet test Nv x budget, routed_run]
  rfl

def verifyAndKeep (ψ : Vec p W) :=
  keep (observed packet choose test answer Nv x d a)
    ((verifier packet test Nv x d).eval H (attach Nv x ψ))

theorem checked_state (budget : ∀ b, (test b).QueryBound Nv) (ψ : Vec p W) :
    verifyAndKeep packet choose test answer Nv x d a H ψ =
      (verifier packet test Nv x d).eval H
        (attach Nv x (keep (selectedReply packet choose test answer x d a H) ψ)) := by
  rw [verifyAndKeep,attach,verifier_eval,attach,verifier_eval]
  exact (keep_perm _ _ (attach Nv x ψ)).trans
    (congrArg (fun u => euclidean (permUnitary _ u.ofLp))
      (keep_attach Nv x _ _ (observed_iff packet choose test answer Nv x d a H budget) ψ))

theorem restored (budget : ∀ b, (test b).QueryBound Nv) (ψ : Vec p W) :
    (verifier packet test Nv x d).reverse.eval H
        (verifyAndKeep packet choose test answer Nv x d a H ψ) =
      attach Nv x (keep (selectedReply packet choose test answer x d a H) ψ) := by
  rw [checked_state packet choose test answer Nv x d a H budget, Circuit.undo]

theorem verification_mass (budget : ∀ b, (test b).QueryBound Nv) (ψ : Vec p W) :
    ‖verifyAndKeep packet choose test answer Nv x d a H ψ‖^2 =
      ‖keep (selectedReply packet choose test answer x d a H) ψ‖^2 := by
  rw [checked_state packet choose test answer Nv x d a H budget,
    LinearIsometryEquiv.norm_map,attach_sq]

end Cryptix.CertiAkita.Shallow.ShellCost
