import CryptixProofs.CertiAkita.LinkLiftRate
import CryptixProofs.CertiAkita.LinkSignPinned

/-!
# Fixed-matrix interactive link conditions

The sign pairs are drawn before the coefficient table is supplied.
The two evaluation points follow the coefficient table. Signed probe
reports may even depend on those two points. The power challenge comes
last. The matrix X is fixed before any of these choices.

These definitions describe a uniform interactive experiment only.
No transcript, sumcheck or commitment verification is assumed here.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCombined

open Cryptix.CertiFRI.P3 (Fp5Model)
open LinkSign (K Signs claimed observed mix Bad Good Wrong)
open LinkLift (Diagonals Bounded table evalAt)


abbrev Prefix (I J L : Type) := Signs I J × (L × L)
abbrev Sample (I J L : Type) := Prefix I J L × L

structure Claims (I J L : Type) where
  a : Signs I J → I → Fp5Model
  b : Signs I J → J → Fp5Model
  moments : Signs I J → Diagonals
  reports : Prefix I J L → Fin 704 → ℤ

variable {I J L : Type} [Fintype I] [Fintype J]

def actual (X : I → J → K) (c : Claims I J L) (s : Signs I J) : Diagonals :=
  table X (c.a s) (c.b s)

def Correct (X : I → J → K) (c : Claims I J L) (u : Prefix I J L) : Prop :=
  (∀ i j, LinkSign.Small (4 * X i j)) ∧
  c.moments u.1 = actual X c u.1 ∧
  ∀ i, c.reports u i = (observed X u.1 i).valMinAbs

theorem Correct.reduce {X : I → J → K} {c : Claims I J L} {u : Prefix I J L}
    (h : Correct X c u) :
    LinkLift.reduce (c.moments u.1) = LinkLift.weighted X (c.a u.1) (c.b u.1) := by
  rw [h.2.1,actual,LinkLift.table_reduce]

omit [Fintype I] [Fintype J] in
theorem small_cells {X : I → J → K} (h : ¬ Bad X) :
    ∀ i j, LinkSign.Small (4 * X i j) :=
  fun i j => (LinkSign.small_iff _).mpr (LinkSign.all_centered h i j)

def SignMiss (X : I → J → K) (s : Signs I J) : Prop :=
  Bad X ∧ ∀ j, Good X (s j)

variable [Field L]

def MomentMiss (X : I → J → K) (c : Claims I J L) (u : Prefix I J L) : Prop :=
  ¬ Bad X ∧ Bounded (c.moments u.1) ∧ c.moments u.1 ≠ actual X c u.1 ∧
    evalAt (c.moments u.1) u.2.1 u.2.2 = evalAt (actual X c u.1) u.2.1 u.2.2

def Equality (φ : K →+* L) (X : I → J → K) (c : Claims I J L)
    (u : Prefix I J L) (w : L) : Prop :=
  mix (evalAt (c.moments u.1) u.2.1 u.2.2) (φ ∘ claimed (c.reports u)) w =
    mix (evalAt (actual X c u.1) u.2.1 u.2.2) (φ ∘ observed X u.1) w

def Accept (φ : K →+* L) (X : I → J → K) (c : Claims I J L) (x : Sample I J L) : Prop :=
  Bounded (c.moments x.1.1) ∧ (∀ i, (c.reports x.1 i).natAbs ≤ 2^83) ∧ Equality φ X c x.1 x.2

def Miss (φ : K →+* L) (X : I → J → K) (c : Claims I J L) (x : Sample I J L) : Prop :=
  Accept φ X c x ∧ ¬ Correct X c x.1

theorem correct_of_checks {φ : K →+* L} {X : I → J → K} {c : Claims I J L}
    {x : Sample I J L} (accepted : Accept φ X c x)
    (signs : ¬ SignMiss X x.1.1) (moments : ¬ MomentMiss X c x.1)
    (reports : ¬ Wrong X x.1.1 (c.reports x.1)) : Correct X c x.1 := by
  obtain ⟨bd,bs,mixed⟩ := accepted
  have good := LinkSign.correct_good bs reports
  have ok : ¬ Bad X := fun bad => signs ⟨bad,good⟩
  have same : claimed (c.reports x.1) = observed X x.1.1 := by
    funext i
    by_contra ne
    exact reports ⟨i,ne⟩
  unfold Equality mix at mixed
  rw [same] at mixed
  refine ⟨small_cells ok,?_,?_⟩
  · by_contra wrong
    exact moments ⟨ok,bd,wrong,add_right_cancel mixed⟩
  · intro i
    have range : (c.reports x.1 i).natAbs ≤ 2^85 := (bs i).trans (by decide)
    exact (LinkSign.centered range (congrFun same i)).symm

end Cryptix.CertiAkita.LinkCombined
