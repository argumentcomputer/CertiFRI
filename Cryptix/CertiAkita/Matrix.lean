import Cryptix.CertiAkita.Algebra
import Cryptix.CertiAkita.Gadget

/-!
# Setup views, digit planes and single-row matrix products

All matrix roles read prefixes of one public coefficient stream (§4.3).
A product has two uses in the protocol. Its negacyclic value gives the
image, and its discarded high coefficient supplies the quotient of (111).
-/

namespace Cryptix.CertiAkita.R

variable {q : Nat} [NeZero q]

def four (n : Nat) (x : R q) (i : Nat) : R q :=
  ⟨Gadget.base4 n x.re i, Gadget.base4 n x.im i⟩

def bits (n : Nat) (x : R q) (i : Nat) : R q :=
  ⟨Gadget.binary n x.re i, Gadget.binary n x.im i⟩

def decode (b : Fin q) (n : Nat) (x : Nat → R q) : R q :=
  ⟨Gadget.decode b n (fun i => (x i).re), Gadget.decode b n (fun i => (x i).im)⟩

theorem decode_four (n : Nat) (x : R q) (h : q ≤ 4^n) : decode 4 n (four n x) = x := by
  ext <;> simp [decode, four, Gadget.decode_base4 _ _ h]

theorem decode_bits (n : Nat) (x : R q) (h : q ≤ 2^n) : decode 2 n (bits n x) = x := by
  ext <;> simp [decode, bits, Gadget.decode_binary _ _ h]

theorem decode_succ (b : Fin q) (n : Nat) (x : Nat → R q) :
    decode b (n+1) x = x 0 + scale b (decode b n (fun i => x (i+1))) := rfl

theorem decode_congr (b : Fin q) (n : Nat) {x y : Nat → R q} (h : ∀ i, i < n → x i = y i) :
    decode b n x = decode b n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [decode_succ, decode_succ, h 0 (by omega), ih (x := fun i => x (i+1))
      (y := fun i => y (i+1)) (fun i hi => h _ (by omega))]

/-- Matrix action on the first n columns. -/
def dot : Nat → (Nat → R q) → (Nat → R q) → R q
  | 0, _, _ => 0
  | n+1, a, x => dot n a x + a n * x n

theorem dot_congr (n : Nat) (a : Nat → R q) {x y : Nat → R q}
    (h : ∀ i, i < n → x i = y i) : dot n a x = dot n a y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot, dot, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem dot_linear (n : Nat) (a : Nat → R q) (c : R q) (x y : Nat → R q) :
    dot n a (fun i => c * x i + y i) = c * dot n a x + dot n a y := by
  induction n with
  | zero => simp [dot, R.ext_iff] <;> grind
  | succ n ih =>
    simp only [dot, ih, mul_add, ← mul_assoc, mul_comm (a n) c]
    ext <;> simp <;> grind

/-- Folding commutes with the inner commitment, giving (104). -/
theorem dot_exchange (n b : Nat) (a c : Nat → R q) (s : Nat → Nat → R q) :
    dot n a (fun j => dot b c (fun i => s i j)) =
    dot b c (fun i => dot n a (s i)) := by
  induction b with
  | zero =>
    simp only [dot]
    induction n with
    | zero => rfl
    | succ n ih => rw [dot, ih]; ext <;> simp <;> grind
  | succ b ih =>
    simp only [dot]
    conv => lhs; arg 3; ext j; rw [add_comm]
    rw [dot_linear, ih, add_comm]

/-- Coefficient of X² in the ordinary polynomial product. -/
def carry : Nat → (Nat → R q) → (Nat → R q) → Fin q
  | 0, _, _ => 0
  | n+1, a, x => carry n a x + (a n).im * (x n).im

/-- Ordinary evaluation of the products in a public row at α. -/
def scan (α : Fin q) : Nat → (Nat → R q) → (Nat → R q) → Fin q
  | 0, _, _ => 0
  | n+1, a, x => scan α n a x + eval α (a n) * eval α (x n)

/-- Ring switching (111–112) for a whole matrix row. -/
theorem scan_eq (α : Fin q) (n : Nat) (a x : Nat → R q) :
    scan α n a x = eval α (dot n a x) + (α * α + 1) * carry n a x := by
  induction n with
  | zero => simp [scan, eval, dot, carry]; grind
  | succ n ih =>
    rw [scan, ih, eval_mul, dot, carry]
    simp only [eval, add_re, add_im]
    grind only

end Cryptix.CertiAkita.R
