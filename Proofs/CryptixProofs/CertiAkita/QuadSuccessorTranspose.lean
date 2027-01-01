import CryptixProofs.CertiAkita.QuadSuccessorFusionSecurity

/-!
# Evaluating transposed public rows in linear time

The prover walks the geometric output weights across a negacyclic
matrix column. Exactly one term changes sign at each shift. The
recurrence does not divide by the batching challenge.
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

open QuadTrace (shifted)

variable {d : ℕ}

def rotate (j : Fin d) : Equiv.Perm (Fin d) where
  toFun i := if h : i.val+j.val < d then ⟨i.val+j.val,h⟩ else ⟨i.val+j.val-d,by omega⟩
  invFun i := if h : j.val ≤ i.val then ⟨i.val-j.val,by omega⟩ else ⟨d+i.val-j.val,by omega⟩
  left_inv i := by
    by_cases lo : i.val+j.val < d
    · simp only [dite_eq_left lo,dite_eq_left (show j.val ≤ i.val+j.val by omega)]
      exact Fin.ext (Nat.add_sub_cancel_right ..)
    · simp only [dite_eq_right lo,dite_eq_right (show ¬j.val ≤ i.val+j.val-d by omega)]
      apply Fin.ext
      dsimp only
      omega
  right_inv i := by
    by_cases lo : j.val ≤ i.val
    · simp only [dite_eq_left lo,dite_eq_left (show i.val-j.val+j.val < d by omega)]
      exact Fin.ext (Nat.sub_add_cancel lo)
    · simp only [dite_eq_right lo,dite_eq_right (show ¬d+i.val-j.val+j.val < d by omega)]
      apply Fin.ext
      dsimp only
      omega

def transpose (w a : Fin d → L) (j : Fin d) := ∑ i, shifted w j i * a i

theorem transpose_term (w a x : Fin d → L) (j i : Fin d) :
    w (rotate j i) * convolutionTerm a x (rotate j i) j =
      shifted w j i * a i * x j := by
  by_cases h : i.val+j.val < d
  · have eq : rotate j i = ⟨i.val+j.val,h⟩ := by simp [rotate,h]
    rw [eq,convolutionTerm,dite_eq_left (by dsimp;omega),shifted,dite_eq_left h]
    simp only [Nat.add_sub_cancel_right,mul_assoc]
  · have eq : rotate j i = ⟨i.val+j.val-d,by omega⟩ := by simp [rotate,h]
    rw [eq,convolutionTerm,dite_eq_right (by dsimp;omega),shifted,dite_eq_right h]
    simp only [show d+(i.val+j.val-d)-j.val=i.val by omega,mul_neg,neg_mul,mul_assoc]

theorem transpose_dot (w a x : Fin d → L) :
    (∑ k, w k * convolution a x k) = ∑ j, transpose w a j * x j := by
  simp only [convolution,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (rotate j),transpose,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => transpose_term w a x j i

def geometric (start α : L) (i : Fin d) := start*α^i.val

theorem initial_dot (w a : Fin d → L) (pos : 0 < d) :
    transpose w a ⟨0,pos⟩ = ∑ i, w i * a i := by
  unfold transpose
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shifted,dite_eq_left (by simp)]
  rfl

theorem geometric_step (start α : L) (i j k : Fin d) (succ : k.val = j.val+1) :
    shifted (geometric start α) k i = shifted (geometric start α) j i * α -
      if i.val = d-k.val then start+start*α^d else 0 := by
  by_cases lo : i.val+k.val < d
  · have l : i.val+j.val < d := by omega
    rw [shifted,dite_eq_left lo,shifted,dite_eq_left l,ite_eq_right (by omega),
      sub_zero,geometric,geometric]
    simp only [show i.val+k.val = i.val+j.val+1 by omega,pow_succ,mul_assoc]
  by_cases mid : i.val+j.val < d
  · rw [shifted,dite_eq_right lo,shifted,dite_eq_left mid,ite_eq_left (by omega),
      geometric,geometric]
    simp only [show i.val+k.val-d=0 by omega,pow_zero,mul_one]
    have eq : α^(i.val+j.val)*α = α^d := by
      rw [← pow_succ,show i.val+j.val+1=d by omega]
    rw [mul_assoc,eq]
    ring
  · rw [shifted,dite_eq_right lo,shifted,dite_eq_right mid,ite_eq_right (by omega),
      sub_zero,geometric,geometric]
    simp only [show i.val+k.val-d = i.val+j.val-d+1 by omega,pow_succ,neg_mul,mul_assoc]

theorem transpose_step (start α : L) (a : Fin d → L) (j k : Fin d) (succ : k.val = j.val+1) :
    transpose (geometric start α) a k = transpose (geometric start α) a j * α -
      (start + start*α^d) * a ⟨d-k.val,by omega⟩ := by
  simp only [transpose,fun i => geometric_step start α i j k succ,sub_mul,Finset.sum_sub_distrib,
    Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    ac_rfl
  · rw [Finset.sum_eq_single_of_mem ⟨d-k.val,by omega⟩ (Finset.mem_univ _)]
    · simp
    · intro i _ ne
      have e : i.val ≠ d-k.val := fun hit => ne (Fin.ext hit)
      rw [ite_eq_right e,zero_mul]

end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
