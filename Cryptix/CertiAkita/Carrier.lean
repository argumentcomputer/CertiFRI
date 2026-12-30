import Cryptix.CertiAkita.Subring
import Cryptix.CertiAkita.Fusion
import Cryptix.CertiAkita.Packing

/-!
# Packing as a linear map over the challenge ring

The same low-bit-first order serves both multilinear evaluation and
the polynomial projection. This identifies the scalar and carrier
equations with a single family of honest partials.
-/

namespace Cryptix.CertiAkita.Poly

variable {q d : Nat} [NeZero q]

private theorem sum_pairs (n : Nat) (f : Nat → Fin q) :
    sum (2*n) f = sum n (fun i => f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, sum, sum, ih, sum]; grind only

theorem cubeSum_eq_sum (m : Nat) (f : Nat → Fin q) :
    cubeSum m f = sum (2^m) f := by
  induction m generalizing f with
  | zero => simp [sum, cubeSum]
  | succ m ih => rw [cubeSum, ih, Nat.pow_succ', sum_pairs]

theorem mle_as_sum (rs : List (Fin q)) (f : Nat → Fin q) :
    mle rs f = sum (2^rs.length) (fun i => weight rs i * f i) := by
  rw [mle_eq_sum, cubeSum_eq_sum]

/-- Position j of source block b, packed into dimension h·d. -/
def packedBlock (h d m : Nat) (f : Nat → Fin q) (b j : Nat) : Poly q (h*d) :=
  fun i => f (h*d*(m*b+j)+i.val)

/-- Product of the position and low-coefficient equality weights. -/
def openingWeights (pack pos : List (Fin q)) (j u : Nat) : Fin q :=
  weight pos j * weight pack u

/-- The polynomial contraction agrees coefficientwise with (57). -/
theorem project_packed (pack pos : List (Fin q)) (f : Nat → Fin q) (b : Nat) (k : Fin d) :
    project (2^pack.length) (2^pos.length) (openingWeights pack pos)
      (packedBlock (2^pack.length) d (2^pos.length) f b) k =
    Packing.partialAt pack pos d f b k.val := by
  unfold Packing.partialAt
  simp only [Packing.collapse_at, mle_as_sum]
  unfold project addRows
  apply sum_congr
  intro j _
  rw [← sum_scale]
  unfold contract
  apply sum_congr
  intro u hu
  simp only [read, index_lt k.isLt hu, ↓reduceDIte, openingWeights, packedBlock,
    Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Fin.mul_assoc]

/-- Scalar opening row (59) with the very same projection used by the fold. -/
theorem scalar_project (pack tail pos blocks : List (Fin q)) (f : Nat → Fin q) :
    mle (pack ++ tail ++ pos ++ blocks) f = mle blocks (fun b =>
      mle tail (read (project (d := 2^tail.length) (2^pack.length) (2^pos.length)
        (openingWeights pack pos)
        (packedBlock (2^pack.length) (2^tail.length) (2^pos.length) f b)))) := by
  rw [Packing.scalar]
  apply congrArg (mle blocks)
  funext b
  apply mle_congr
  intro k hk
  rw [read, dite_eq_left hk]
  exact (project_packed pack pos f b ⟨k,hk⟩).symm

end Cryptix.CertiAkita.Poly
