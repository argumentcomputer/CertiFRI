import Cryptix.CertiAkita.Witness
import Cryptix.CertiAkita.Linearity

/-!
# Correctness of the lifted fold relation (Fig. 5)

All eight ring rows and the scalar row hold on the encoded witness. No
substitution of a random field element into a ring congruence is assumed.
The ordinary-product scan is corrected by each row's committed quotient.
-/

namespace Cryptix.CertiAkita

variable {q : Nat} [NeZero q]

private theorem scan_congr (α : Fin q) (n : Nat) (a : Nat → R q)
    {x y : Nat → R q} (h : ∀ i, i < n → x i = y i) :
    R.scan α n a x = R.scan α n a y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [R.scan, R.scan, h n (by omega), ih (fun i hi => h i (by omega))]

namespace Params

variable (p : Params q) (f : Nat → Fin q) (r : Point q) (c : Nat → R q) (α : Fin q)

private theorem read_project (h : p.Covers) :
    Source.project p.n r.pos (p.readFour (p.witness f r c)) =
    Source.project p.n r.pos (p.response f c) := by
  have hz := p.read_z f r c h
  unfold width at hz
  unfold Source.project
  rw [R.decode_congr 4 p.n (fun i hi => hz i (by omega)),
    R.decode_congr 4 p.n (x := fun i => p.readFour (p.witness f r c) (i+p.n))
      (y := fun i => p.response f c (i+p.n)) (fun i hi => hz _ (by omega))]

private theorem read_scalar (h : p.Covers) (hr : r.blocks.length = p.vars) :
    p.lhs r c α (p.witness f r c) 8 = value f r := by
  rw [lhs, ← p.scalar h f r]
  apply mle_congr
  intro i hi
  rw [hr] at hi
  exact congrArg (R.trace r.pack) (p.read_e f r c h i hi)

private theorem lifted (h : p.Covers) (i : Nat) (hi : i < 8) :
    p.lhs r c α (p.witness f r c) i =
    target (p.commit f) (p.opening f r) (value f r) α i +
      (α * α + 1) * p.quotient f r c i := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> subst i <;>
    simp only [lhs, quotient, target]
  · rw [scan_congr α _ _ (p.read_e f r c h), R.scan_eq, p.read_project f r c h, p.carrier]
    grind only
  · rw [scan_congr α _ _ (p.read_z f r c h), scan_congr α _ _ (p.read_t f r c h),
      R.scan_eq, R.scan_eq, p.consistency]
    grind only
  · rw [scan_congr α _ _ (p.digits_t f r c), R.scan_eq, p.read_bits f r c h 4 (by decide)]
    simp [suffix, raw]
    grind only
  · rw [scan_congr α _ _ (p.digits_e f r c), R.scan_eq, p.read_bits f r c h 5 (by decide)]
    simp [suffix, raw]
    grind only
  · rw [scan_congr α _ _ (p.digits_bits f r c 4 (by decide)), R.scan_eq,
      p.read_bits f r c h 8 (by decide)]
    simp [suffix, compress, compressionCarry]
    grind only
  · rw [scan_congr α _ _ (p.digits_bits f r c 5 (by decide)), R.scan_eq,
      p.read_bits f r c h 9 (by decide)]
    simp [suffix, compress, compressionCarry]
    grind only
  · rw [scan_congr α _ _ (p.digits_bits f r c 8 (by decide)), R.scan_eq]
    rfl
  · rw [scan_congr α _ _ (p.digits_bits f r c 9 (by decide)), R.scan_eq]
    rfl

/-- The six relation families including all four compression rows. -/
theorem row_correct (h : p.Covers) (hr : r.blocks.length = p.vars) (i : Nat) :
    p.row r c α i (p.witness f r c) =
      target (p.commit f) (p.opening f r) (value f r) α i := by
  unfold row
  split
  · next hi =>
    rw [p.lifted f r c α h i hi, p.read_quotient f r c h i hi]
    simp [R.eval]
    grind only
  · by_cases hi : i = 8
    · subst i; exact p.read_scalar f r c α h hr
    · unfold lhs target
      split <;> try omega
      split <;> first | rfl | omega

theorem batch_correct (tau : List (Fin q)) (h : p.Covers) (hr : r.blocks.length = p.vars) :
    p.batch r c α tau (p.witness f r c) =
      mle tau (target (p.commit f) (p.opening f r) (value f r) α) :=
  congrArg (mle tau) (funext (p.row_correct f r c α h hr))

end Params
end Cryptix.CertiAkita
