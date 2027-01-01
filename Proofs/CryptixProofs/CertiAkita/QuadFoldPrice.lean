import CryptixProofs.CertiAkita.QuadFoldProblem
import CryptixProofs.CertiAkita.QuadShellCancel

/-!
# One selected lane prices a false first-fold equation

A comparison is fixed per seed after conditioning on the non-lane
oracle. Its first differing partial selects one lane. Once every
other lane is fixed, cancellation permits at most one signed vector
there. The choice of the packet and seed is still adaptive.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadFold

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkDigest (Space blake payload put put_size)
open LinkPath (Hash)
open QuadPath (channel)
open QuadRoot (Profile Packet Key Row)
open QuadProduct (encodeRow encodeRow_size)
open QuadField (F K L model)
open WideAir (Public)
open QuadShell (Challenge Valid)
open QuadLane (Pick Target rest mask draw index)
open QuadTrace (convolution)
open QuadPartial (Partial liftCarrier)
open Qrom (Prover probability xor)
open scoped Classical

namespace Problem
variable {p : Problem} {H : Hash} {d : Digest64}

theorem unique (bad : p.reported ≠ p.honest) {u v : Challenge}
    (hu : p.Solves H d u) (hv : p.Solves H d v) : u = v := by
  have equal : p.term p.choose u = p.term p.choose v :=
    add_right_cancel (hu.2.trans hv.2.symm)
  by_contra ne
  exact p.chosen bad (QuadShell.cancel hu.1 hv.1 ne equal)

def predicted (p : Problem) (H : Hash) (d : Digest64) : Challenge :=
  @dite Challenge (∃ v, p.Solves H d v) (Classical.propDecidable _)
    (fun hit => Classical.choose hit) (fun _ => Vector.replicate 256 0)

theorem predicted_eq (bad : p.reported ≠ p.honest) {v : Challenge}
    (hit : p.Solves H d v) : v = p.predicted H d := by
  have ex : ∃ u, p.Solves H d u := ⟨v,hit⟩
  rw [predicted,dite_eq_left ex]
  exact unique bad hit (Classical.choose_spec ex)

theorem others_masked (p : Problem) (H : Hash) (d : Digest64) (pick : Pick)
    (sel : pick (rest H) d = index p.profile p.choose) :
    p.others (mask pick H) d = p.others H d := by
  unfold others
  refine Finset.sum_congr rfl fun i hi => ?_
  have ne : index p.profile i ≠ pick (rest H) d := by
    rw [sel]
    intro eq
    exact (Finset.mem_erase.mp hi).1 (Fin.ext (congrArg (fun z : Fin 2048 => z.val) eq))
  unfold drawAt draw
  rw [QuadLane.mask_other pick H d _ ne]

theorem hit (p : Problem) (H : Hash) (d : Digest64) (pick : Pick)
    (sel : pick (rest H) d = index p.profile p.choose)
    (bad : p.reported ≠ p.honest) (agree : p.Folded H d) :
    draw H d (pick (rest H) d) = p.predicted (mask pick H) d := by
  rw [sel]
  apply predicted_eq bad
  have h := p.solves (p.vanishes agree)
  exact ⟨h.1,by rw [others_masked p H d pick sel]; exact h.2⟩

end Problem

abbrev Book := Hash → Digest64 → Problem

def pick (P : Book) : Pick := fun G d =>
  let p := P G d
  index p.profile p.choose

def target (P : Book) (G : Hash) : Target :=
  fun d _ => (P (rest G) d).predicted G d

def Predicted (P : Book) (d : Digest64) (H : Hash) :=
  let i := pick P (rest H) d
  draw H d i = target P (mask (pick P) H) d i

theorem predicted {P : Book} {d : Digest64} {H : Hash} (p : Problem)
    (set : P (rest H) d = p)
    (bad : p.reported ≠ p.honest) (agree : p.Folded H d) : Predicted P d H := by
  have sel : pick P (rest H) d = index p.profile p.choose :=
    congrArg (fun u : Problem => index u.profile u.choose) set
  simp only [Predicted,target,QuadLane.rest_mask,set]
  exact p.hit H d (pick P) sel bad agree

def selected (A : WhirHashOracle) (x : Public) (b : Packet) (H : Hash) : Digest64 :=
  ((issue A H x b).map Issue.challenge).getD default

theorem rest_oracle (H : Hash) : oracle (rest H) = oracle H := by
  funext s
  unfold oracle
  split
  · rename_i h
    rw [QuadLane.fold_rest H (z := address s h) rfl]
  · rfl

theorem issue_rest (A : WhirHashOracle) (H : Hash) (x : Public) (b : Packet) :
    issue A (rest H) x b = issue A H x b := by
  rw [issue,issue,QuadLane.root_rest,QuadLane.channel_rest,rest_oracle]

theorem predicted_bound {W : Type} [Fintype W] (A : WhirHashOracle) (x : Public)
    (P : Book) (bytes : W → Packet) (C : Prover Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H => Predicted P (selected A x (bytes w) H) H) ≤
      QuadLane.price Q := by
  have h := QuadLane.masked_bound (pick P) (target P) (fun w => selected A x (bytes w)) C Q
  simpa only [Predicted,selected,issue_rest] using h

end Cryptix.CertiAkita.QuadFold
