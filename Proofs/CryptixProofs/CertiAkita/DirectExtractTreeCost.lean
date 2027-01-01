import CryptixProofs.CertiAkita.DirectExtractTreeClient
import CryptixProofs.CertiAkita.DirectExtractMeterTape

/-!
# Two physical substitutions and the total preparation cap

The second lane's original answer can be fetched from the unchanged
oracle. Neither replacement requires copying a quantum state.
With two cached masks each basis call uses one physical XOR and
two clean correction ladders. The charge of preparing the masks
belongs to the enclosing controller.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Extract.Tree

open Shallow.ShellAdvantage.Shared
open Shallow.ShellJoint (fiber)
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Qrom (measProb sqNorm proj)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (Prover probability)
open scoped Classical


open Cryptix.CertiFRI.Qrom
open ExtractMeter (banks encode Refresh fetch query query_exact Tape Reg keyWidth)
open ExtractMeter.Compare (blank)
open Meter (Step)

variable {W J K : Type}

def double (H : Hash) (parent branch : Refresh) (z : Space) (y : Digest64) :=
  let a := query H parent z y
  let b := banks (encode z) (encode branch.key) branch.old branch.fresh a.1
  (b.1,a.2,b.2)

attribute [local irreducible] ExtractMeter.banks ExtractMeter.Compare.blank ExtractMeter.encode

theorem cache_second (H : Hash) (x y : Space) (d e : Digest64) (ne : x ≠ y) :
    fetch H y e = fetch (Function.update H x d) y e := by
  rw [fetch,fetch,Function.update_of_ne ne.symm]

theorem double_exact (H : Hash) (x y : Space) (d e : Digest64) (ne : x ≠ y)
    (z : Space) (a : Digest64) :
    double H (fetch H x d) (fetch H y e) z a =
      (Qrom.xor (Function.update (Function.update H x d) y e z) a,blank keyWidth,blank keyWidth) := by
  rw [double,query_exact,cache_second H x y d e ne]
  have second := query_exact (Function.update H x d) y e z a
  rw [query] at second
  exact congrArg (fun z => (z.1,blank keyWidth,z.2)) second

def applyDouble (H : Hash) (r c : Refresh) (ψ : QState (Reg W)) : QState (Reg W) :=
  fun s => ψ (s.1,(double H r c s.1 s.2.1).1,s.2.2)

theorem apply_exact (H : Hash) (x y : Space) (d e : Digest64) (ne : x ≠ y) :
    applyDouble (W := W) H (fetch H x d) (fetch H y e) =
    Qrom.Reprogram.ask Qrom.xor (Function.update (Function.update H x d) y e) := by
  funext ψ s
  rw [applyDouble,double_exact H x y d e ne]
  rfl

theorem unitary [Fintype W] (H : Hash) (x y : Space) (d e : Digest64) (ne : x ≠ y) :
    IsUnitary (applyDouble (W := W) H (fetch H x d) (fetch H y e)) := by
  rw [apply_exact H x y d e ne]
  exact Qrom.Reprogram.ask_unitary ..

def step (H : Hash) (r c : Refresh) :
    Step Space Digest64 W → QState (Reg W) → QState (Reg W)
  | .call => applyDouble H r c
  | .gate g => g.run

def run (H : Hash) (r c : Refresh) (ops : Tape W) (ψ : QState (Reg W)) :=
  ops.foldl (fun v u => step H r c u v) ψ

theorem branch_tape [Fintype W] (C : Plan W J K) (H : Hash) (j : J)
    (i : Fin (C.first j).width) (k : K) (h : Fin (C.second (j,k)).width)
    (d e : Digest64) (ops : Tape W) (ψ : QState (Reg W)) :
    let x := (C.first j).addr i
    let y := (C.second (j,k)).addr h
    run H (fetch H x d) (fetch H y e) ops ψ =
      Step.exec Qrom.xor (Function.update (Function.update H x d) y e) ops ψ := by
  intro x y
  have same : step (W := W) H (fetch H x d) (fetch H y e) =
      Step.run Qrom.xor (Function.update (Function.update H x d) y e) := by
    funext g
    cases g with
    | call => exact apply_exact H x y d e (disjoint C j (j,k) i h)
    | gate g => rfl
  rw [run,same]
  rfl

def ticks (n : ℕ) : Tape W → ℕ
  | [] => 0
  | .call :: ops => 1 + 2*(2*n + 2*512) + ticks n ops
  | .gate _ :: ops => 1 + ticks n ops

theorem timing (ops : Tape W) (n : ℕ) :
    ticks n ops = ops.length + Step.calls ops * (2*(2*n + 2*512)) := by
  induction ops with
  | nil => simp [ticks,Step.calls]
  | cons u ops ih =>
    cases u with
    | gate g =>
      simp only [ticks,ih,List.length_cons,show Step.calls (.gate g :: ops) = Step.calls ops by
        simp [Step.calls]]
      omega
    | call =>
      simp only [ticks,ih,List.length_cons,show Step.calls (.call :: ops) = Step.calls ops+1 by
        simp [Step.calls],Nat.add_mul]
      omega

/-- The full retry variant can expand a child on the anchor and
on each of the S attempts. The retained-only variant can expand
one on the anchor and at most m more, even upon failure. -/
def expansions (fast : Bool) (m S : ℕ) := if fast then m+1 else S+1

def runs (fast : Bool) (m S R : ℕ) := 1+S+expansions fast m S * R

def calls (fast : Bool) (m n S R cap : ℕ) :=
  runs fast m S R * cap + m + expansions fast m S * n

theorem history {fast : Bool} {m n S R cap a b : ℕ} (parent : Fin a → ℕ)
    (length : Fin b → ℕ) (cached : Fin b → ℕ) (child : ∀ i, Fin (length i) → ℕ)
    (attempts : a ≤ 1+S) (expand : b ≤ expansions fast m S)
    (depth : ∀ i, length i ≤ R) (width : ∀ i, cached i ≤ n)
    (root : ∀ i, parent i ≤ cap) (sub : ∀ i j, child i j ≤ cap) :
    (∑ i, parent i) + m + (∑ i, (cached i + ∑ j, child i j)) ≤ calls fast m n S R cap := by
  have cost {k : ℕ} (f : Fin k → ℕ) (h : ∀ i, f i ≤ cap) : (∑ i, f i) ≤ k*cap := by
    have each := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using each
  have first := (cost parent root).trans (Nat.mul_le_mul_right cap attempts)
  have both := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Nat.add_le_add (width i) ((cost (child i) (sub i)).trans (Nat.mul_le_mul_right cap (depth i)))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at both
  have limit := both.trans (Nat.mul_le_mul_right _ expand)
  refine (Nat.add_le_add (Nat.add_le_add first (le_refl m)) limit).trans_eq ?_
  unfold calls runs
  ring

theorem calibrated_runs (m d k : ℕ) :
    runs true m (2*d*k) (2*d*k) = 1 + 2*d*k*(m+2) := by
  simp only [runs,expansions,ite_true]
  ring

end Cryptix.CertiAkita.Direct.Extract.Tree
