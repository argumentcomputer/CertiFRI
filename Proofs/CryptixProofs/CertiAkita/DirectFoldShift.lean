import CryptixProofs.CertiAkita.DirectFoldPick

/-!
# Unbatching a negacyclic row of the direct argument

The factors inside a rotated column are the coefficients of the
negacyclic convolution. A translated probe chooses the output
coordinates for the desired block.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

variable {w : ℕ → L} {o d : ℕ}

def twist (w : ℕ → L) (o : ℕ) {d : ℕ} (v : ℕ → E) (j : Fin d) : L :=
  transpose (fun k => w (o+k.val)) (fun i => model (v i.val)) j

theorem Pick.rot (room : o+d ≤ 1889) (v : ℕ → E) (j : Fin d) :
    Pick w o (fun a => (rotate (bank a) d v)[j.val]!) (twist w o v j) := by
  intro p
  have small : d < 1894 := by omega
  simp only [rotate_at _ small v j,Product.shift,twist,transpose,Finset.mul_sum]
  rw [Probe.total]
  refine Finset.sum_congr rfl fun i _ => ?_
  have val (k : Fin d) :
      p.read (fun a => model a ^ o * (geometric 1 (model a) k * model (v i.val))) =
        w (o+k.val) * model (v i.val) := by
    simp only [geometric,one_mul,← mul_assoc,← pow_add]
    rw [Probe.times,p.monomial _ (by omega)]
  unfold QuadTrace.shifted
  split
  · exact val _
  · next hi =>
    simp only [neg_mul,mul_neg]
    rw [show (fun a => -(model a ^ o * (geometric 1 (model a)
      (⟨i.val+j.val-d, by omega⟩ : Fin d) * model (v i.val)))) =
      -(fun a => model a ^ o * (geometric 1 (model a)
      (⟨i.val+j.val-d, by omega⟩ : Fin d) * model (v i.val))) from rfl,
      map_neg,val]

def dot (w : ℕ → L) (o d : ℕ) (s : Array F) (start : ℕ) (v : ℕ → E) :=
  ∑ j : Fin d, twist w o v j * model (QuadField.embed s[start+j.val]!)

theorem Pick.dot (room : o+d ≤ 1889) (s : Array F) (start : ℕ) (v : ℕ → E) :
    Pick w o (fun a => rowDot s start (rotate (bank a) d v)) (Fold.dot w o d s start v) := by
  have small : d < 1894 := by omega
  simp only [rowDot,rotate_size _ small]
  exact Pick.sum (fun j => Pick.scaled _ (Pick.rot room v j))

end Cryptix.CertiAkita.Direct.Product.Fold
