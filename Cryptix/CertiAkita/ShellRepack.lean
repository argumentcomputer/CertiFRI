import Cryptix.CertiAkita.ShellRepackShape

/-!
# Checked transitions between public shell comparisons

The same measured digests fold both tables. A public step fixes the
target layout and balanced alphabet. Every target coefficient must
match the re-encoded previous output. This is a relation on public
tables only. It supplies no statement about a private opening.
-/

namespace Cryptix.CertiAkita.Shallow.ShellRepack

open Fp128.UnitShell
open ShellMessageMatrix (Batch)

variable {a b : Profile}

def Ready (b : Profile) (j : Step) (A : Batch a) : Prop :=
  j.check = true ∧ j.count ≤ 2^64 ∧ 0 < j.stride ∧
    j.depth*A.width*(A.stride*a.d) = j.count*j.width*(j.stride*b.d)

instance (b : Profile) (j : Step) (A : Batch a) : Decidable (Ready b j A) := by
  unfold Ready
  infer_instance

def link (j : Step) (A : Batch a) (ds : Recover.Digests A.count)
    (B : Batch b) : Bool :=
  if Ready b j A ∧ B.count = j.count ∧ B.stride = j.stride ∧ B.width = j.width then
    (stream B.lhs).toArray == (digits j (Recover.fold a A.stride ds A.lhs)).toArray &&
    (stream B.rhs).toArray == (digits j (Recover.fold a A.stride ds A.rhs)).toArray
  else false

def make (b : Profile) (j : Step) (A : Batch a) (ds : Recover.Digests A.count)
    (ok : Ready b j A) : Batch b :=
  ⟨j.count,j.stride,j.width,ok.2.1,ok.2.2.1,
    pack b j (Recover.fold a A.stride ds A.lhs) ok.2.2.2,
    pack b j (Recover.fold a A.stride ds A.rhs) ok.2.2.2⟩

def generate? (b : Profile) (j : Step) (A : Batch a)
    (ds : Recover.Digests A.count) : Option (Batch b) :=
  if ok : Ready b j A then some (make b j A ds ok) else none

theorem link_iff (j : Step) (A : Batch a) (ds : Recover.Digests A.count) (B : Batch b) :
    link j A ds B = true ↔
      (Ready b j A ∧ B.count = j.count ∧ B.stride = j.stride ∧ B.width = j.width) ∧
      (stream B.lhs).toArray = (digits j (Recover.fold a A.stride ds A.lhs)).toArray ∧
      (stream B.rhs).toArray = (digits j (Recover.fold a A.stride ds A.rhs)).toArray := by
  rw [link]
  split
  · next shape => rw [and_iff_right shape,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  · next bad => exact iff_of_false (by decide) (fun h => bad h.1)

theorem honest (j : Step) (A : Batch a) (ds : Recover.Digests A.count) (ok : Ready b j A) :
    link j A ds (make b j A ds ok) = true :=
  (link_iff ..).mpr ⟨⟨ok,rfl,rfl,rfl⟩,stream_pack ..,stream_pack ..⟩

theorem generate_iff (b : Profile) (j : Step) (A : Batch a) (ds : Recover.Digests A.count)
    (B : Batch b) : generate? b j A ds = some B ↔ link j A ds B = true := by
  rw [generate?]
  split
  · next valid =>
    constructor
    · intro eq
      cases Option.some.inj eq
      exact honest ..
    · intro checked
      cases B with
      | mk count stride width fits pos lhs rhs =>
        obtain ⟨⟨_,size,step,cols⟩,left,right⟩ := (link_iff ..).mp checked
        dsimp only at size step cols left right
        subst count
        subst stride
        subst width
        have l := stream_injective (left.trans
          (stream_pack b j (Recover.fold a A.stride ds A.lhs) valid.2.2.2).symm)
        have r := stream_injective (right.trans
          (stream_pack b j (Recover.fold a A.stride ds A.rhs) valid.2.2.2).symm)
        rw [l,r]
        rfl
  · next bad =>
    exact iff_of_false (by intro eq;cases eq) (fun h => bad ((link_iff ..).mp h).1.1)

variable {j : Step} {A : Batch a} {ds : Recover.Digests A.count} {B : Batch b}

theorem reflects (ok : link j A ds B = true) (eq : B.lhs = B.rhs) :
    Recover.fold a A.stride ds A.lhs = Recover.fold a A.stride ds A.rhs := by
  obtain ⟨shape,x,y⟩ := (link_iff ..).mp ok
  rw [eq] at x
  exact digits_injective (j.check_iff.mp shape.1.1) (x.symm.trans y)

theorem preserves (ok : link j A ds B = true)
    (eq : Recover.fold a A.stride ds A.lhs = Recover.fold a A.stride ds A.rhs) :
    B.lhs = B.rhs := by
  obtain ⟨_,x,y⟩ := (link_iff ..).mp ok
  rw [eq] at x
  exact stream_injective (x.trans y.symm)

theorem equal_iff (ok : link j A ds B = true) :
    B.lhs = B.rhs ↔ Recover.fold a A.stride ds A.lhs = Recover.fold a A.stride ds A.rhs :=
  ⟨reflects ok,preserves ok⟩

end Cryptix.CertiAkita.Shallow.ShellRepack
