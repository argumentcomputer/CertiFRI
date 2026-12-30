import Cryptix.CertiAkita.Fp128Correct
import Cryptix.CertiAkita.Fp128Opening

/-!
# The single D image and its two compression steps

The eight partials fill one dimension-64 D input in block order.
Thus the raw D input has the same digit layout as a single B slice.
The D image has only 64 coefficients and goes directly to H₁.
-/

namespace Cryptix.CertiAkita.Fp128

/-- One 64-coefficient carrier per source block (57). -/
def partials (f : Nat → F) (r : RootPoint) (i : Fin 8) : Vector F 64 :=
  Vector.ofFn fun k => partialAt r f i.val k.val

/-- The 344 input columns of D in equation (70). -/
def openingDigits (f : Nat → F) (r : RootPoint) : Fin 344 → Poly q 64 :=
  outerDigits (stackSlices (partials f r))

theorem openingDigits_at (f : Nat → F) (r : RootPoint) (i : Fin 8)
    (u : Fin 43) (k : Fin 64) :
    openingDigits f r ⟨i.val*43 + u.val, by omega⟩ k =
      Gadget.balanced 4 43 (partialAt r f i.val k.val) u.val := by
  rw [openingDigits, outerDigits_at, stackSlices_at, partials, get_ofFn]

theorem openingDigits_recompose (f : Nat → F) (r : RootPoint) (i : Fin 8) (k : Fin 64) :
    recompose 8 (fun u : Fin 43 => openingDigits f r ⟨i.val*43 + u.val, by omega⟩ k) =
    partialAt r f i.val k.val := by
  unfold openingDigits
  rw [outerDigits_recompose, stackSlices_at, partials, get_ofFn]

/-- Decode the public scalar row from D's private digit columns. -/
def decodedPartial (es : Fin 344 → Poly q 64) (i k : Nat) : F :=
  if hi : i < 8 then
    if hk : k < 64 then
      recompose 8 (fun u : Fin 43 => es ⟨i*43 + u.val, by omega⟩ ⟨k, hk⟩)
    else 0
  else 0

theorem scalar_recomposed (f : Nat → F) (r : RootPoint) :
    mle r.coords f = mle r.blocks.toList (fun i =>
      mle r.tail.toList (decodedPartial (openingDigits f r) i)) := by
  rw [scalar]
  apply mle_congr
  intro i hi
  apply mle_congr
  intro k hk
  have hi' : i < 8 := by simpa using hi
  have hk' : k < 64 := by simpa using hk
  simp only [decodedPartial, hi', hk', ↓reduceDIte]
  exact (openingDigits_recompose f r ⟨i,hi'⟩ ⟨k,hk'⟩).symm

/-- Direct action of D followed by H₁ and H₂ on negative binary planes. -/
def directOpening (a : Nat → F) (f : Nat → F) (r : RootPoint) : Vector F 16 :=
  let raw := directImage a (openingDigits f r)
  let first : Vector F 32 := directImage (n := 256) a (compressionDigits raw (by decide))
  directImage (n := 256) a (compressionDigits first (by decide))

private theorem openingDigits_index (f : Nat → F) (r : RootPoint) (j : Fin 344) (k : Fin 64) :
    openingDigits f r j k = Gadget.balanced 4 43 (partialAt r f (j.val/43) k.val) (j.val%43) := by
  have h := openingDigits_at f r ⟨j.val/43, by omega⟩ ⟨j.val%43, by omega⟩ k
  simpa only [Nat.div_add_mod'] using h

private theorem lookup (f : Vector F 16384) :
    (fun i => f.toArray[i]?.getD 0) = Poly.read f.get := by
  funext i
  by_cases hi : i < 16384 <;> simp [Poly.read, hi, Vector.get]

variable (s : Vector F 65536) (a : Nat → F) (ha : ∀ i : Fin 65536, a i.val = s.get i)

include ha in
theorem opening_image_correct (f : Nat → F) (r : RootPoint) :
    image (d := 64) (n := 344) s
      (fun j k => Gadget.balanced 4 43 (partialAt r f (j.val/43) k.val) (j.val%43))
      (by decide) = directImage a (openingDigits f r) := by
  have he := image_correct s (openingDigits f r) (by decide) a
    (fun i hi => ha ⟨i, Nat.lt_of_lt_of_le hi (by decide)⟩)
  rw [← he]
  exact congrArg (fun x => image s x (by decide)) (funext fun j =>
    funext fun k => (openingDigits_index f r j k).symm)

include ha in
/-- For any table and point the first prover message is the result of
three direct matrix actions on the packed partial evaluations. -/
theorem opening_correct (f : Vector F 16384) (r : RootPoint) :
    opening s f r = directOpening a (Poly.read f.get) r := by
  simp only [opening, directOpening, lookup, get_ofFn, compress_correct s a ha,
    opening_image_correct s a ha]

theorem opening_direct (f : Vector F 16384) (r : RootPoint) :
    opening s f r = directOpening (Poly.read s.get) (Poly.read f.get) r := by
  apply opening_correct
  intro i
  simp [Poly.read]

end Cryptix.CertiAkita.Fp128
