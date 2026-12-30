import Cryptix.CertiAkita.PolynomialMatrix

/-!
# Carry-free packed multiplication for the arbitrary-dimension ring

Kronecker substitution packs the canonical representatives into a natural
number. A base bigger than d·q² prevents any interference between product
coefficients. Reduction modulo X^d + 1 is performed after unpacking.
-/

namespace Cryptix.CertiAkita.Poly.Packed

def pack (b : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, x => x 0 + b * pack b n (fun i => x (i+1))

private def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem pack_add (b n : Nat) (f g : Nat → Nat) :
    pack b n (fun i => f i + g i) = pack b n f + pack b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack, ih, Nat.mul_add]; omega

private theorem pack_scale (b n a : Nat) (f : Nat → Nat) :
    pack b n (fun i => a * f i) = a * pack b n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => simp only [pack, ih]; rw [Nat.mul_left_comm, Nat.mul_add]

private theorem pack_total (b n m : Nat) (t : Nat → Nat → Nat) :
    pack b n (fun k => total m (fun i => t i k)) =
      total m (fun i => pack b n (t i)) := by
  induction m with
  | zero =>
    simp only [total]
    induction n <;> simp_all [pack]
  | succ m ih => simp only [total, pack_add, ih]

private theorem pack_as_sum (b n : Nat) (f : Nat → Nat) :
    pack b n f = total n (fun i => b^i * f i) := by
  have aux (l : Nat) (g : Nat → Nat) :
      pack b (l+1) g = pack b l g + b^l * g l := by
    induction l generalizing g with
    | zero => simp [pack]
    | succ l ih =>
      rw [pack, ih, Nat.pow_succ']
      conv => rhs; lhs; rw [pack]
      simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  induction n with
  | zero => rfl
  | succ n ih => rw [aux, ih, total]

private theorem total_scale (n a : Nat) (f : Nat → Nat) :
    total n (fun i => f i * a) = total n f * a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Nat.add_mul]

private theorem digit (b n k : Nat) (f : Nat → Nat) (hk : k < n)
    (h : ∀ i, i < n → f i < b) :
    pack b n f / b^k % b = f k := by
  induction n generalizing k f with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    have hb : 0 < b := by omega
    rw [pack]
    cases k with
    | zero => simp [Nat.mod_eq_of_lt h0]
    | succ k =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih k _ (by omega) (fun i hi => h _ (by omega))

variable {q d : Nat} [NeZero q]

def digits (x : Poly q d) (i : Nat) := (read x i).val

private theorem pad (b : Nat) (y : Poly q d) (l : Nat) :
    pack b (d+l) (digits y) = pack b d (digits y) := by
  rw [pack_as_sum, pack_as_sum]
  induction l with
  | zero => rfl
  | succ l ih =>
    change total (d+l+1) _ = _
    rw [total, ih]
    simp [digits, read, show ¬d+l < d by omega]

private theorem shift (b : Nat) (x y : Poly q d) (j m : Nat) :
    pack b (j+m) (fun k => if j ≤ k then digits x j * digits y (k-j) else 0) =
      b^j * digits x j * pack b m (digits y) := by
  suffices ∀ a : Nat, pack b (j+m) (fun k => if j ≤ k then a * digits y (k-j) else 0) =
      b^j * a * pack b m (digits y) from this _
  clear x
  induction j with
  | zero => intro a; simp [pack_scale]
  | succ j ih =>
    intro a
    rw [Nat.succ_add, pack]
    simp only [Nat.succ_le_succ_iff,
      Nat.add_sub_add_right]
    rw [ih, Nat.pow_succ']
    ac_rfl

private def coeff (x y : Poly q d) (k : Nat) :=
  total d fun i => if i ≤ k then digits x i * digits y (k-i) else 0

private theorem pack_coeff (b : Nat) (x y : Poly q d) :
    pack b (d+d) (coeff x y) = pack b d (digits x) * pack b d (digits y) := by
  unfold coeff
  rw [pack_total b (d+d) d (fun i k =>
    if i ≤ k then digits x i * digits y (k-i) else 0)]
  conv => rhs; lhs; rw [pack_as_sum]
  rw [← total_scale]
  suffices ∀ n, n ≤ d →
      total n (fun i => pack b (d+d) (fun k =>
        if i ≤ k then digits x i * digits y (k-i) else 0)) =
      total n (fun i => b^i * digits x i * pack b d (digits y)) from this _ (by omega)
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (by omega), show d+d = n+(d+(d-n)) by omega, shift, pad]

private theorem coeff_bound (x y : Poly q d) (k : Nat) : coeff x y k ≤ d*(q*q) := by
  suffices ∀ n, total n (fun i =>
      if i ≤ k then digits x i * digits y (k-i) else 0) ≤ n*(q*q) from this _
  intro n
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.succ_mul]
    apply Nat.add_le_add ih
    split
    · exact Nat.mul_le_mul (Nat.le_of_lt (read x n).isLt) (Nat.le_of_lt (read y (k-n)).isLt)
    · exact Nat.zero_le _

private theorem reduce_coeff (x y : Poly q d) (k : Nat) :
    Fin.ofNat q (coeff x y k) = conv x y k := by
  unfold coeff conv
  suffices ∀ n, Fin.ofNat q (total n (fun i =>
      if i ≤ k then digits x i * digits y (k-i) else 0)) =
      sum n (fun i => if i ≤ k then read x i * read y (k-i) else 0) from this _
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hadd (a b : Nat) : Fin.ofNat q (a+b) = Fin.ofNat q a + Fin.ofNat q b := by
      apply Fin.ext; simp [Fin.val_add]
    rw [total, sum, hadd, ih]
    split
    · rfl
    · rfl

def width (q d : Nat) := (d * (q*q)).log2 + 1

def encode (x : Poly q d) := pack (2^width q d) d (digits x)

def unpack (q d : Nat) [NeZero q] (product i : Nat) : Fin q :=
  Fin.ofNat q ((product >>> (width q d * i)) % 2^width q d)

theorem unpack_correct (x y : Poly q d) (k : Nat) (hk : k < d+d) :
    unpack q d (encode x * encode y) k = conv x y k := by
  unfold unpack encode
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul, ← pack_coeff,
    digit (2^width q d) _ _ _ hk (fun i _ => Nat.lt_of_le_of_lt (coeff_bound x y i) Nat.lt_log2_self),
    reduce_coeff]

def residue (q d : Nat) [NeZero q] (product : Nat) (i : Fin d) : Fin q :=
  unpack q d product i.val - unpack q d product (d+i.val)

theorem residue_correct (x y : Poly q d) :
    residue q d (encode x * encode y) = mul x y := by
  funext i
  rw [residue, unpack_correct _ _ _ (by omega), unpack_correct _ _ _ (by omega)]
  rfl

/-- Compute each packed product once, before iterating over coefficients. -/
def row {n : Nat} (a x : Fin n → Poly q d) : Vector (Fin q) d :=
  let products := Array.ofFn fun j => encode (a j) * encode (x j)
  Vector.ofFn fun k => sum n fun j => residue q d (products[j]?.getD 0) k

theorem row_correct {n r : Nat} (A : RingMatrix q d r n) (x : Fin n → Poly q d)
    (i : Fin r) (k : Fin d) : (row (A i) x)[k.val] = action A x i k := by
  simp only [row, Vector.getElem_ofFn, action, addRows]
  apply sum_congr
  intro j hj
  simp [hj, column, residue_correct]

end Cryptix.CertiAkita.Poly.Packed
