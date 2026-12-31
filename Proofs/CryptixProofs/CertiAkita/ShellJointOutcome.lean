import CryptixProofs.CertiAkita.ShellJointRepeat

/-!
# What the joint trial outputs

The successful records have exactly three disjoint possibilities.
Canonical recovery returns the unique balanced source explaining
every recorded response. A failed digit recoding forbids such a
source. The third alternative validates an explicit signed matrix
difference between a recorded value and the recovered prediction.
All probabilities use the raw unconditioned trial masses.
-/

namespace Cryptix.CertiAkita.Shallow.ShellJoint

open Fp128 Fp128.UnitShell
open Fp128.UnitShell.Recover (Digests)
open ShellTicket (Rows factor rate)
open Cryptix.CertiFRI.Oracle.Program

variable {u : Profile} {h m b r radius depth ht : ℕ}
  {A : RingMatrix q (h*u.d) r (depth*b)} {images : Grid u h m r}
  {base : Digests m} {t : Transcript u h m (depth*b)}

/-- Scoring uses only the public matrix and concrete signed
differences of the retained records. -/
def conflict (radius depth : ℕ) (A : RingMatrix q (h*u.d) r (depth*b))
    (base : Digests m) (ht : ℕ) (t : Transcript u h m (depth*b)) :=
  canonical radius depth (blocks t) &&
    decide (∃ i s, Bind.validate A (ht + Bind.foldHeight u m radius)
      (difference base t i s) = true)

noncomputable def flag (yes : Bool) : ℝ := if yes then 1 else 0

attribute [local irreducible] Bind.validate Bind.recoded Bind.difference Recover.fold

theorem partition (ok : Checked A images base ht t) (pos : 0 < radius)
    (room : 2*radius < q) (cover : q ≤ (2*radius)^depth) :
    flag (recover? radius depth A images base ht t).isSome +
    flag (!canonical radius depth (blocks t)) +
    flag (conflict radius depth A base ht t) = 1 := by
  cases h : recover? radius depth A images base ht t with
  | some source =>
    have forced := ok.forced ((recover_iff pos cover).mp h).2.2
    have good : canonical radius depth (blocks t) = true := by
      rw [canonical_iff,forced,decode_encode radius depth pos cover]
    have same : Matches base t (blocks t) := by
      rw [forced]
      exact ((recover_iff pos cover).mp h).2.2
    have none : conflict radius depth A base ht t = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨i,s,hit⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2
      obtain ⟨⟨j,k,ne⟩,_⟩ := (Bind.validate_iff ..).mp hit
      apply ne
      rw [difference,same,Bind.difference,get_ofFn,get_ofFn,sub_self]
    simp only [flag,good,none,Option.isSome_some,Bool.not_true,Bool.false_eq_true,ite_false,
      ite_true,add_zero]
  | none =>
    rcases (failure ok pos room cover h).2 with bad | ⟨good,_,hit⟩
    · obtain ⟨i,bad⟩ := bad
      have lost : canonical radius depth (blocks t) = false := by
        apply Bool.eq_false_iff.mpr
        intro good
        exact Bool.false_ne_true (bad.symm.trans (of_decide_eq_true good i))
      simp [conflict,lost,flag]
    · have yes : conflict radius depth A base ht t = true :=
        Bool.and_eq_true_iff.mpr ⟨good,decide_eq_true hit⟩
      simp [flag,yes,good]

/-- The public layout describes how to interpret the matrix's
column dimension. It contains no table or source opening. -/
structure Layout {u : Profile} (s : Rows u) where
  radius : ℕ
  depth : ℕ
  width : ℕ
  shape : s.n = depth * width
  positive : 0 < radius
  room : 2*radius < q
  cover : q ≤ (2*radius)^depth

namespace Layout

variable {s : Rows u} (L : Layout s)

def matrix : RingMatrix q (s.h*u.d) s.r (L.depth*L.width) :=
  L.shape ▸ s.A

def view (a : Transcript u s.h s.m s.n) : Transcript u s.h s.m (L.depth*L.width) :=
  L.shape ▸ a

theorem checked {a : Transcript u s.h s.m s.n} {d : Digests s.m}
    (ok : Checked s.A s.images d ht a) :
    Checked L.matrix s.images d ht (L.view a) := by
  have convert {n : ℕ} (eq : s.n = n) :
      Checked (eq ▸ s.A : RingMatrix q (s.h*u.d) s.r n) s.images d ht
        (eq ▸ a : Transcript u s.h s.m n) := by
    cases eq
    exact ok
  exact convert L.shape

end Layout
noncomputable section
namespace Machine

variable {p : Plan} {B W : Type} [Fintype W]
  (M : Machine p B W) (v : Site p) (L : Layout (M.rows v))

def output (H : ShellTicket.Table p) (a : M.Log v) :=
  recover? L.radius L.depth L.matrix (M.rows v).images (M.base H v) (M.limits v)
    (L.view (entry ∘ a))

def badDigits (_ : ShellTicket.Table p) (a : M.Log v) :=
  !canonical L.radius L.depth (blocks (L.view (entry ∘ a)))

def validates (H : ShellTicket.Table p) (a : M.Log v) :=
  conflict L.radius L.depth L.matrix (M.base H v) (M.limits v) (L.view (entry ∘ a))

def recovered (H : ShellTicket.Table p) (a : M.Log v) :=
  (M.output v L H a).isSome

def score (R : ℕ) (test : ShellTicket.Table p → M.Log v → Bool) :=
  avg fun H => ∑ a, M.repeated H v R a * flag (test H a)

theorem exact_source {H : ShellTicket.Table p} {a : M.Log v}
    {x : Grid (atSite p v) (M.rows v).h (M.rows v).m L.width}
    (yes : M.output v L H a = some x) :
    let t := L.view (entry ∘ a)
    let s := M.rows v
    Opens L.radius L.depth L.matrix s.images (M.base H v) t x ∧
      ∀ y, Opens L.radius L.depth L.matrix s.images (M.base H v) t y → x = y := by
  obtain ⟨ok,hx⟩ := (recover_iff L.positive L.cover).mp yes
  exact ⟨hx,fun _ hy => unique L.positive L.cover ok hx hy⟩

variable (cost : M.Budget)
include cost

theorem total_split (R : ℕ) :
    M.total v R =
      M.score v R (M.recovered v L) + M.score v R (M.badDigits v L) +
      M.score v R (M.validates v L) := by
  unfold score total
  rw [←avg_add,←avg_add]
  refine congrArg avg (funext fun H => ?_)
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [←mul_add,←mul_add]
  by_cases zero : M.repeated H v R a = 0
  · rw [zero,zero_mul]
  have ok := L.checked (M.checked H v cost a (M.repeat_support H v R a zero))
  have eq : flag (M.recovered v L H a) + flag (M.badDigits v L H a) +
      flag (M.validates v L H a) = 1 := partition ok L.positive L.room L.cover
  rw [eq,mul_one]

/-- The original common-packet success is charged to checked matrix
witnesses, bad recodings or exact joint outputs. The last two terms
remain genuine outcomes of the postprocessing. -/
theorem alternatives {η g : ℝ} (pos : 0 < η) (ng : 0 ≤ g) (sg : g ≤ 1) (R : ℕ)
    (enough : 2*(M.rows v).m ≤ (R:ℝ)*g^3) :
    M.acceptance v ≤ (M.rows v).m * (factor M.Q * (rate + g + η)) +
      M.evidence v / η^2 +
      2 * (M.score v R (M.recovered v L) + M.score v R (M.badDigits v L) +
        M.score v R (M.validates v L)) := by
  rw [←M.total_split v L cost R]
  exact M.amplified v cost ng sg R enough pos

end Machine
end
end Cryptix.CertiAkita.Shallow.ShellJoint
