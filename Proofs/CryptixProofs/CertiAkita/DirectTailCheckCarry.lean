import CryptixProofs.CertiAkita.DirectTailCheckWeak

/-!
# Executable checks for the initial and carried commitments

The initial image must decode successfully before it is compared
with the direct commitment. Both carried layouts check their exact
stored length and centered coefficient bound before applying the
same zero-extended matrix functions as the registry. The caller
supplies the setup separately, as in the registry predicate.
-/

namespace Cryptix.CertiAkita.Direct.Tail.Check

open QuadField (F)
open DigitCheck (Edge shape)

def carryCommit (a : Profile) (e : Edge) (s u : Array F) : Image :=
  ExtractRegistry.commit (shape e a) s u

def carry (a : Profile) (e : Edge) (s u : Array F) (radius : ℕ) (cm : Image) : Bool :=
  if u.size = (shape e a).active then
    weak u radius && decide (carryCommit a e s u = cm)
  else false

theorem carry_iff (a : Profile) (e : Edge) (s u : Array F) (radius : ℕ) (cm : Image) :
    carry a e s u radius cm = true ↔ ExtractRegistry.Matches (shape e a) s radius cm u := by
  unfold carry ExtractRegistry.Matches
  split
  · next live =>
    rw [Bool.and_eq_true,weak_iff,decide_eq_true_eq,and_iff_right live,carryCommit]
  · next outside => simp only [Bool.false_eq_true,outside,false_and]

def initial (x : Input) (s cells : Array F) (cm : ByteArray) : Bool :=
  match readImage? cm with
  | none => false
  | some actual => decide (Direct.commit? x s cells = some actual)

theorem initial_iff (x : Input) (s cells : Array F) (cm : ByteArray) :
    initial x s cells cm = true ↔
      ∃ actual, readImage? cm = some actual ∧ Direct.commit? x s cells = some actual := by
  unfold initial
  cases readImage? cm <;> simp

theorem initial_image {cm : ByteArray} {actual : Image} (x : Input) (s cells : Array F)
    (read : readImage? cm = some actual) :
    initial x s cells cm = true ↔ Direct.commit? x s cells = some actual := by
  simp only [initial,read,decide_eq_true_eq]

end Cryptix.CertiAkita.Direct.Tail.Check
