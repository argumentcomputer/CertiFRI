import Cryptix.CertiAkita.Algebra
import Cryptix.CertiAkita.Gadget

/-!
# Successor witness layout for a single Akita fold

The main values (Z, E, T and ordinary quotients) use balanced base four.
Each compression stage contributes two negative-binary values F and H,
then their two balanced quotients. Within a value, the two coefficients
of each digit are adjacent, starting with the least significant digit.
-/

namespace Cryptix.CertiAkita

structure Layout where
  main : Nat
  n : Nat
  m : Nat
  deriving DecidableEq, Repr

namespace Layout

variable (l : Layout) {q : Nat} [NeZero q]

/-- The logical ring values subject to the extra binary check. -/
def isBin (j : Nat) : Bool :=
  j == l.main || j == l.main+1 || j == l.main+4 || j == l.main+5

private def width (j : Nat) : Nat :=
  if l.isBin j then 2*l.m else 2*l.n

/-- First scalar address occupied by a logical ring value. -/
def offset : Nat → Nat
  | 0 => 0
  | j+1 => offset j + l.width j

/-- Number of scalar entries before the final zero padding. -/
def size : Nat := l.offset (l.main+8)

theorem offset_main (j : Nat) (h : j ≤ l.main) : l.offset j = j * (2*l.n) := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    have hb : l.isBin j = false := by simp [isBin]; omega
    rw [offset, ih (by omega), Nat.succ_mul j (2*l.n)]
    simp [width, hb]

theorem size_eq : l.size = (l.main + 4) * (2*l.n) + 4 * (2*l.m) := by
  simp [size, offset, width, isBin, l.offset_main l.main (Nat.le_refl _)]
  grind

/-- Read the two coefficients of a digit at public offsets. The caller
chooses the value index and digit depth from the schedule. -/
def get (w : Nat → Fin q) (j k : Nat) : R q :=
  ⟨w (l.offset j + 2*k), w (l.offset j + 2*k+1)⟩

/-- Locate a scalar in the next `count` values starting at `start`.
The second component is the scalar's offset within its value. -/
private def locate (start i : Nat) : (count : Nat) → Option (Nat × Nat)
  | 0 => none
  | count+1 =>
    if i < l.width start then some (start, i)
    else locate (start+1) (i - l.width start) count

/-- Indicator for the binary constraint on the scalar witness table.
Every padding entry is outside the binary spans. -/
def binary (i : Nat) : Bool :=
  match l.locate 0 i (l.main+8) with
  | none => false
  | some (j, _) => l.isBin j

private def digit (j k : Nat) (x : Fin q) : Fin q :=
  if l.isBin j then Gadget.binary l.m x k else Gadget.base4 l.n x k

/-- Encode one scalar of the successor table, including zero padding. -/
def encode (v : Nat → R q) (i : Nat) : Fin q :=
  match l.locate 0 i (l.main+8) with
  | none => 0
  | some (j, t) => l.digit j (t/2) (if t%2 = 0 then (v j).re else (v j).im)

private theorem offset_mono {i j : Nat} (h : i ≤ j) : l.offset i ≤ l.offset j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [offset]; omega

private theorem locate_inside (count start i j t : Nat)
    (lo : start ≤ j) (hi : j < start + count) (ht : t < l.width j)
    (h : l.offset start + i = l.offset j + t) :
    l.locate start i count = some (j, t) := by
  induction count generalizing start i with
  | zero => omega
  | succ count ih =>
    rw [locate]
    by_cases he : start = j
    · subst start
      have hit : i = t := by omega
      rw [hit, ite_eq_left ht]
    · have ho := l.offset_mono (i := start+1) (j := j) (by omega)
      rw [offset] at ho
      rw [ite_eq_right (by omega)]
      apply ih _ _ (by omega) (by omega)
      rw [offset]
      omega

private theorem locate_digit (j t : Nat) (hj : j < l.main + 8) (ht : t < l.width j) :
    l.locate 0 (l.offset j + t) (l.main+8) = some (j, t) := by
  apply l.locate_inside _ _ _ _ _ (Nat.zero_le _) (by omega) ht
  simp [offset]

private theorem locate_past (count start i : Nat)
    (h : l.offset (start + count) ≤ l.offset start + i) :
    l.locate start i count = none := by
  induction count generalizing start i with
  | zero => rfl
  | succ count ih =>
    have ho := l.offset_mono (i := start+1) (j := start+(count+1)) (by omega)
    rw [offset] at ho
    rw [locate, ite_eq_right (by omega)]
    apply ih
    rw [offset, show start+1+count = start+(count+1) by omega]
    omega

theorem encode_past (v : Nat → R q) (i : Nat) (hi : l.size ≤ i) :
    l.encode v i = 0 := by
  rw [encode, l.locate_past _ _ _ (by simpa [offset, size] using hi)]

theorem binary_past (i : Nat) (hi : l.size ≤ i) : l.binary i = false := by
  rw [binary, l.locate_past _ _ _ (by simpa [offset, size] using hi)]

/-- The extra constraint covers every coefficient of each binary digit,
and only those coefficients within the encoded spans. -/
theorem binary_at (j t : Nat) (hj : j < l.main+8)
    (ht : t < (if l.isBin j then 2*l.m else 2*l.n)) :
    l.binary (l.offset j + t) = l.isBin j := by
  rw [binary, l.locate_digit j t hj ht]

private theorem read_digit (v : Nat → R q) (j k : Nat) (hj : j < l.main+8)
    (hk : 2*k+1 < l.width j) :
    l.get (l.encode v) j k = ⟨l.digit j k (v j).re, l.digit j k (v j).im⟩ := by
  unfold get encode
  rw [Nat.add_assoc, l.locate_digit j (2*k+1) hj hk,
    l.locate_digit j (2*k) hj (by omega)]
  simp [show (2*k+1)/2 = k by omega, show (2*k+1)%2 = 1 by omega]

theorem get_base4 (v : Nat → R q) (j k : Nat) (hj : j < l.main+8)
    (hb : l.isBin j = false) (hk : k < l.n) :
    l.get (l.encode v) j k =
      ⟨Gadget.base4 l.n (v j).re k, Gadget.base4 l.n (v j).im k⟩ := by
  rw [l.read_digit _ _ _ hj (by simp [width, hb]; omega)]
  simp [digit, hb]

theorem get_binary (v : Nat → R q) (j k : Nat) (hj : j < l.main+8)
    (hb : l.isBin j = true) (hk : k < l.m) :
    l.get (l.encode v) j k =
      ⟨Gadget.binary l.m (v j).re k, Gadget.binary l.m (v j).im k⟩ := by
  rw [l.read_digit _ _ _ hj (by simp [width, hb]; omega)]
  simp [digit, hb]

theorem encode_range (v : Nat → R q) (i : Nat) :
    mapped (l.encode v i) * (mapped (l.encode v i) - 2) = 0 := by
  unfold encode
  split
  · unfold mapped
    grind
  · unfold digit
    split
    · rw [Gadget.binary_range]
      grind
    · exact Gadget.base4_range _ _ _

theorem encode_binary (v : Nat → R q) (i : Nat) (h : l.binary i = true) :
    mapped (l.encode v i) = 0 := by
  unfold binary at h
  unfold encode
  split at h <;> simp_all [digit, Gadget.binary_range]

end Layout
end Cryptix.CertiAkita
