import CryptixProofs.CertiAkita.ShellBindRecovered

/-!
# Joint opening from recorded signed-shell replies

At a single parent, record two challenge digests and bounded replies
per live coordinate. Only that coordinate changes in each pair of
windows. All pairs refer to exactly the same public row matrix, image
vector and original digest window. The deterministic output is the
vector of checked quotients. The verifier need not know a preimage.

An output that opens the images need not reproduce the transcript.
Every table reproducing the transcript is forced to be the quotient
vector, so a discrepancy rules out every simultaneous explanation.
-/

namespace Cryptix.CertiAkita.Shallow.ShellJoint

open Fp128 Fp128.UnitShell
open Fp128.UnitShell.Recover (Columns Digests)
open Cryptix.CertiBlake2b (Digest64)

structure Pair (u : Profile) (h n : ℕ) where
  d : Digest64
  e : Digest64
  a : Columns u h n
  b : Columns u h n

abbrev Transcript (u : Profile) (h m n : ℕ) := Fin m → Pair u h n
abbrev Grid (u : Profile) (h m n : ℕ) := Vector (Columns u h n) m

variable {u : Profile} {h m n r : ℕ}

def change (base : Digests m) (i : Fin m) (d : Digest64) : Digests m :=
  Vector.ofFn (Function.update base.get i d)

def Pair.window (a : Pair u h n) (base : Digests m) (i : Fin m) (side : Bool) :=
  change base i (if side then a.e else a.d)

def Pair.value (a : Pair u h n) (side : Bool) := if side then a.b else a.a

def blocks (t : Transcript u h m n) : Grid u h m n :=
  Vector.ofFn fun i => Recover.quotient u h (t i).d (t i).e (t i).a (t i).b

variable (A : RingMatrix q (h*u.d) r n) (images : Grid u h m r)
  (base : Digests m) (height : ℕ) (t : Transcript u h m n)

def verify : Bool :=
  decide (0 < h) &&
    decide (∀ i, slot u (t i).d ≠ slot u (t i).e) &&
    decide (∀ i s, Bind.boundedCheck u h height A images
      ((t i).window base i s) ((t i).value s) = true)

structure Checked : Prop where
  positive : 0 < h
  changed : ∀ i, slot u (t i).d ≠ slot u (t i).e
  reply : ∀ i s, Bind.boundedCheck u h height A images
    ((t i).window base i s) ((t i).value s) = true

def predicts (x : Grid u h m n) (i : Fin m) (s : Bool) :=
  Recover.fold u h ((t i).window base i s) x

def Matches (x : Grid u h m n) : Prop :=
  ∀ i s, predicts base t x i s = (t i).value s

attribute [local irreducible] Recover.check Recover.image Recover.quotient
  Bind.boundedCheck Recover.extract? Recover.fold slot

theorem verify_iff : verify A images base height t = true ↔ Checked A images base height t := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.positive,h.changed⟩,h.reply⟩⟩

theorem changed_get (i : Fin m) (d : Digest64) : (change base i d).get i = d := by
  rw [change,get_ofFn,Function.update_self]

theorem outside {i j : Fin m} (ne : j ≠ i) (d : Digest64) :
    (change base i d).get j = base.get j := by
  rw [change,get_ofFn,Function.update_of_ne ne]

theorem adjacent (i : Fin m) (distinct : slot u (t i).d ≠ slot u (t i).e) :
    Recover.neighbors u i ((t i).window base i false) ((t i).window base i true) = true := by
  rw [Recover.neighbors_iff]
  intro j
  dsimp only [Pair.window,ite_true,Bool.false_eq_true,ite_false]
  by_cases eq : j = i
  · rw [eq,changed_get,changed_get]
    exact iff_of_true distinct rfl
  · rw [outside base eq,outside base eq]
    exact iff_of_false (not_not.mpr rfl) eq

variable {A images base height t}
  (ok : Checked A images base height t)

include ok

theorem Checked.verified (i : Fin m) :
    Recover.extract? u h A images i ((t i).window base i false)
      ((t i).window base i true) (t i).a (t i).b = some ((blocks t).get i) := by
  have left := ok.reply i false
  have right := ok.reply i true
  rw [Bind.boundedCheck,Bool.and_eq_true] at left right
  refine (Recover.extract_iff ..).mpr ⟨left.2,right.2,(Recover.block_iff ..).mpr
    ⟨ok.positive,adjacent base t i (ok.changed i),?_⟩⟩
  dsimp only [Pair.window,ite_true,Bool.false_eq_true,ite_false]
  rw [changed_get,changed_get,blocks,get_ofFn]
  rfl

theorem Checked.opens : Recover.publicImages A (blocks t) = images := by
  apply Vector.ext
  intro j hj
  let i : Fin m := ⟨j,hj⟩
  change (Recover.publicImages A (blocks t)).get i = images.get i
  rw [Recover.publicImages,get_ofFn]
  exact (Recover.verified (ok.verified i)).2.2.2.2.2

theorem Checked.forced {x : Grid u h m n} (matchAll : Matches base t x) : blocks t = x := by
  apply Vector.ext
  intro j hj
  let i : Fin m := ⟨j,hj⟩
  change (blocks t).get i = x.get i
  have eq := Recover.recover_fold ok.positive (adjacent base t i (ok.changed i)) x
  change Recover.quotient u h _ _ (predicts base t x i false) (predicts base t x i true) =
    x.get i at eq
  rw [matchAll,matchAll] at eq
  dsimp only [Pair.window,Pair.value,ite_true,Bool.false_eq_true,ite_false] at eq
  rw [changed_get,changed_get] at eq
  rw [blocks,get_ofFn]
  exact eq

theorem Checked.compatible_iff :
    (∃ x, Matches base t x) ↔ Matches base t (blocks t) :=
  ⟨fun ⟨_,h⟩ => (ok.forced h).symm ▸ h,fun yes => ⟨_,yes⟩⟩

end Cryptix.CertiAkita.Shallow.ShellJoint
