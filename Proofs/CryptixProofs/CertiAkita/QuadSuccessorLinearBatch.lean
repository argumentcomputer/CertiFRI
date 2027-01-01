import CryptixProofs.CertiAkita.QuadSuccessorLinearRows

/-!
# One weighted inner product for all remaining linear relations

The setup, sampled lanes, request and pending claims are fixed in
the public coefficients. They do not use a hidden digit. The affine
offset includes the signed-nibble projection and all public targets.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion

open QuadField (p K L F scalar model)
open QuadRoot (Profile Key Row)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (G T contract recover liftCarrier)
open QuadFold (Issue point)
open LinkPath (Hash)
open RangeSum (Claims Opened)

namespace Instance

attribute [local irreducible] decode decodeT decodeZ decodeE QuadFold.lanes
  convolution QuadTrace.convolutionTerm QuadPartial.weight QuadCube.basis

theorem direct_affine (t : Instance) (N : ℕ) : Ext N t.direct := by
  unfold direct recover
  apply Aff.sub
  · apply Aff.sum
    intro i
    apply Aff.sum
    intro j
    exact (decodedE t.profile N i j).scale _
  · exact Aff.const ..

theorem image_affine (t : Instance) (N : ℕ) (k : Fin 1024) :
    Base N (fun u => t.image u k) := by
  unfold image QuadPartial.A
  apply Aff.sub
  · apply Aff.sum
    intro j
    exact Aff.convolve_left _ _ (response t.profile N j) _
  · apply Aff.sum
    intro i
    exact Aff.convolve_right _ _ (decodedT t.profile N i) _

theorem recomposed (a : Profile) (N : ℕ) (j : Fin a.width) (k : Fin 1024) :
    Base N (fun u => G a (decodeZ (decode a u).response) j k) := by
  unfold G
  exact Aff.sum _ (fun _ => (response a N _ k).scale _)

theorem carrier_affine (t : Instance) (N : ℕ) (k : Fin 256) :
    Ext N (fun u => t.carrier u k) := by
  unfold carrier contract
  apply Aff.sub
  · apply Aff.sum
    intro j
    exact (Aff.embed (recomposed t.profile N j.1 _)).scale _
  · apply Aff.sum
    intro i
    exact Aff.convolve_right _ _ (decodedE t.profile N i) _

theorem affine (t : Instance) (N : ℕ) (j : Index) : Ext N (fun u => t.error u j) := by
  rcases j with j|j|_|j|j|j
  · exact row_affine _ _ (source t.profile N) j
  · exact row_affine _ _ (opening t.profile N) j
  · exact direct_affine t N
  · exact Aff.embed (image_affine t N j)
  · exact carrier_affine t N j
  · exact (Aff.const _ _ _).sub (terminal t.profile N _ j)

def batch (t : Instance) (α : L) (u : Array F) :=
  ∑ i : Fin 1894, α^i.val * t.error u (order.symm i)

theorem batch_affine (t : Instance) (N : ℕ) (α : L) : Ext N (t.batch α) := by
  unfold batch
  exact Aff.sum _ (fun i => (t.affine N (order.symm i)).scale _)

abbrev Width (t : Instance) := 2^(Radix16.variables t.profile)

def dot (t : Instance) (w : Fin t.Width → L) (u : Array F) :=
  ∑ i, w i * algebraMap K L (scalar (u.getD i.val 0))

theorem form (t : Instance) (α : L) :
    ∃ (bias : L) (weights : Fin t.Width → L),
      ∀ u : Array F, u.size ≤ t.Width → t.batch α u = bias + t.dot weights u :=
  t.batch_affine t.Width α

/-- The public target is independent of the hidden successor. -/
def target (t : Instance) (α : L) := -t.batch α #[]

def basisVector (t : Instance) (i : Fin t.Width) :=
  Array.ofFn (fun j : Fin t.Width => if i = j then (1:F) else 0)

def weights (t : Instance) (α : L) (i : Fin t.Width) :=
  t.batch α (t.basisVector i) - t.batch α #[]

theorem dot_empty (t : Instance) (w : Fin t.Width → L) : t.dot w #[] = 0 := by
  simp [dot]

theorem dot_basis (t : Instance) (w : Fin t.Width → L) (i : Fin t.Width) :
    t.dot w (t.basisVector i) = w i := by
  have atIndex (j : Fin t.Width) : (t.basisVector i).getD j.val 0 =
      if i = j then 1 else 0 := by
    simp only [basisVector,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
      dite_eq_left j.isLt,Option.getD_some,Fin.eta]
  unfold dot
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [atIndex,ite_true,QuadField.scalar_one,map_one,mul_one]
  · intro j _ ne
    rw [atIndex,ite_eq_right (Ne.symm ne),QuadField.scalar_zero,map_zero,mul_zero]

theorem evaluates (t : Instance) (α : L) (u : Array F) (fit : u.size ≤ t.Width) :
    t.batch α u = 0 ↔ t.dot (t.weights α) u = t.target α := by
  obtain ⟨c,w,form⟩ := t.form α
  have bias : t.batch α #[] = c := by rw [form _ (by simp),dot_empty,add_zero]
  have eq : t.weights α = w := by
    funext i
    rw [weights,bias,form _ (by simp [basisVector]),dot_basis,add_sub_cancel_left]
  rw [eq,target,bias,form u fit,add_comm,add_eq_zero_iff_eq_neg]

theorem complete (t : Instance) (α : L) (u : Array F) (fit : u.size ≤ t.Width) (ok : t.Holds u) :
    t.dot (t.weights α) u = t.target α := by
  apply (t.evaluates α u fit).mp
  simp only [batch,(t.holds_iff u).mp ok,mul_zero,Finset.sum_const_zero]

end Instance
end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
