import CryptixProofs.CertiAkita.ShellJoint
import CryptixProofs.CertiAkita.ShellBindHeight

/-!
# Canonical source recovery and checked incompatibilities

The recovered quotients determine the only possible balanced source.
A rejected transcript either contains an unrecodeable modular block,
or a recorded response differs from the recovered table's prediction.
In the latter case the exact signed difference passes the public
matrix validator at a bound derived from the two response heights.
-/

namespace Cryptix.CertiAkita.Shallow.ShellJoint

open Fp128 Fp128.UnitShell
open Fp128.UnitShell.Recover (Digests)
open Cryptix.CertiBlake2b (Digest64)

variable {u : Profile} {h m n b r : ℕ}
  (radius depth : ℕ)

def encode (x : Grid u h m b) : Grid u h m (depth*b) :=
  Vector.ofFn fun i => Bind.encode radius depth (x.get i)

def decode (y : Grid u h m (depth*b)) : Grid u h m b :=
  Vector.ofFn fun i => Bind.decode radius depth (y.get i)

def canonical (y : Grid u h m (depth*b)) : Bool :=
  decide (∀ i, Bind.recoded radius depth (y.get i) = true)

theorem canonical_iff (y : Grid u h m (depth*b)) :
    canonical radius depth y = true ↔ encode radius depth (decode radius depth y) = y := by
  rw [canonical,decide_eq_true_eq]
  constructor
  · intro all
    apply Vector.ext
    intro j hj
    let i : Fin m := ⟨j,hj⟩
    change (encode _ _ _).get i = y.get i
    rw [encode,get_ofFn,decode,get_ofFn]
    exact beq_iff_eq.mp (all i)
  · intro eq i
    have atI := congrArg (fun x => Vector.get x i) eq
    simp only [encode,decode,get_ofFn] at atI
    exact beq_iff_eq.mpr atI

theorem decode_encode (positive : 0 < radius) (cover : q ≤ (2*radius)^depth)
    (x : Grid u h m b) : decode radius depth (encode radius depth x) = x := by
  apply Vector.ext
  intro j hj
  let i : Fin m := ⟨j,hj⟩
  change (decode _ _ _).get i = x.get i
  rw [decode,get_ofFn,encode,get_ofFn,Bind.decode_encode positive cover]

variable (A : RingMatrix q (h*u.d) r (depth*b)) (images : Grid u h m r)
  (base : Digests m) (height : ℕ) (t : Transcript u h m (depth*b))

def Opens (x : Grid u h m b) : Prop :=
  Recover.publicImages A (encode radius depth x) = images ∧
  Matches base t (encode radius depth x)

/-- The source is computed only from the records. Neither a source nor
a trusted answer oracle is an input. -/
def recover? : Option (Grid u h m b) :=
  if verify A images base height t then
    let y := blocks t
    if canonical radius depth y && decide (∀ i s, predicts base t y i s = (t i).value s) then
      some (decode radius depth y)
    else none
  else none

attribute [local irreducible] Bind.encode Bind.decode Bind.recoded Bind.validate
  Recover.image Recover.publicImages Recover.fold Recover.check

variable {radius depth A images base height t}

theorem recover_iff (positive : 0 < radius) (cover : q ≤ (2*radius)^depth)
    {x : Grid u h m b} :
    recover? radius depth A images base height t = some x ↔
      Checked A images base height t ∧ Opens radius depth A images base t x := by
  simp only [recover?,Option.ite_none_right_eq_some,verify_iff,Bool.and_eq_true,canonical_iff,
    decide_eq_true_eq,Option.some.injEq]
  refine and_congr_right fun ok => ?_
  constructor
  · rintro ⟨⟨canon,agrees⟩,rfl⟩
    rw [Opens,canon]
    exact ⟨ok.opens,agrees⟩
  · intro o
    have forced := ok.forced o.2
    rw [forced,decode_encode radius depth positive cover]
    exact ⟨⟨rfl,o.2⟩,rfl⟩

theorem unique (positive : 0 < radius) (cover : q ≤ (2*radius)^depth)
    (ok : Checked A images base height t)
    {x y : Grid u h m b} (left : Opens radius depth A images base t x)
    (right : Opens radius depth A images base t y) : x = y := by
  have eq := (ok.forced left.2).symm.trans (ok.forced right.2)
  simpa only [decode_encode radius depth positive cover] using congrArg (decode radius depth) eq

section Conflict

variable {A : RingMatrix q (h*u.d) r n} {t : Transcript u h m n}

def difference (base : Digests m) (t : Transcript u h m n) (i : Fin m) (s : Bool) :=
  Bind.difference ((t i).value s) (predicts base t (blocks t) i s)

/-- The measured and predicted heights need not coincide. -/
theorem Checked.mismatch (ok : Checked A images base height t)
    (room : 2*radius < q) (small : ∀ i, Bind.Digits radius ((blocks t).get i))
    {i : Fin m} {s : Bool} (neq : predicts base t (blocks t) i s ≠ (t i).value s) :
    Bind.validate A (height + Bind.foldHeight u m radius) (difference base t i s) = true := by
  have obs := ok.reply i s
  have pred := Bind.honest_bounded ok.positive room small A ((t i).window base i s)
  rw [ok.opens] at pred
  rw [Bind.boundedCheck,Bool.and_eq_true,Bind.fits_iff,Recover.check,beq_iff_eq] at obs pred
  exact (Bind.validate_iff ..).mpr (Bind.of_images (Ne.symm neq)
    (obs.2.trans pred.2.symm) (Bind.short_height obs.1 pred.1))

end Conflict

/-- Every failure on a verified transcript has a deterministic
certificate of incompatibility with a single balanced source. -/
theorem failure (ok : Checked A images base height t)
    (positive : 0 < radius) (room : 2*radius < q) (cover : q ≤ (2*radius)^depth)
    (no : recover? radius depth A images base height t = none) :
    (¬ ∃ x, Opens radius depth A images base t x) ∧
    ((∃ i, Bind.recoded radius depth ((blocks t).get i) = false) ∨
      (canonical radius depth (blocks t) = true ∧ ¬ (∃ x, Matches base t x) ∧
        ∃ i s, Bind.validate A (height + Bind.foldHeight u m radius)
          (difference base t i s) = true)) := by
  have impossible : ¬∃ x, Opens radius depth A images base t x := by
    rintro ⟨x,openX⟩
    have yes := (recover_iff positive cover).mpr ⟨ok,openX⟩
    cases no.symm.trans yes
  refine ⟨impossible,?_⟩
  by_cases all : canonical radius depth (blocks t) = true
  · have mismatch : ¬ Matches base t (blocks t) := by
      intro h
      apply impossible
      exact ⟨decode radius depth (blocks t),by rw [Opens,(canonical_iff ..).mp all];exact ⟨ok.opens,h⟩⟩
    refine Or.inr ⟨all,fun h => mismatch (ok.compatible_iff.mp h),?_⟩
    unfold Matches at mismatch
    push Not at mismatch
    obtain ⟨i,s,ne⟩ := mismatch
    exact ⟨i,s,ok.mismatch room
      (fun j => Bind.recoded_digits positive (of_decide_eq_true all j)) ne⟩
  · rw [canonical,decide_eq_true_eq] at all
    push Not at all
    obtain ⟨i,bad⟩ := all
    exact Or.inl ⟨i,Bool.eq_false_iff.mpr bad⟩

end Cryptix.CertiAkita.Shallow.ShellJoint
