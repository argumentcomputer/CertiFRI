import CryptixProofs.CertiAkita.DirectProductDegree
import CryptixProofs.CertiAkita.QuadSuccessorTranspose

/-!
# Refinement of the fast negacyclic shift

Although each step of the implementation multiplies by the
challenge, exactly one coefficient wraps with a sign change. This
keeps each result in the original interval of exponents.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open Reduction.Projection (rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open QuadSuccessor.Radix16.Fusion (initial_dot transpose_step)

abbrev bank (a : E) := powers a 1894

private def sweep (l : Array E) (d : ℕ) (v : ℕ → E) (n : ℕ) : E × Array E :=
  (List.range n).foldl (fun b i =>
    (b.1*l[1]! - (1+l[d]!)*v (d-1-i),b.2.push b.1))
    (sum d (fun i => l[i]!*v i),Array.mkEmpty d)

private theorem loop (l : Array E) (d : ℕ) (v : ℕ → E) :
    rotate l d v = (sweep l d v d).2 := by
  simp only [rotate,sweep,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    pure_bind,width,List.range_eq_range']
  rfl

def shift (a : E) {d : ℕ} (v : ℕ → E) (i : Fin d) :=
  transpose (geometric 1 (model a)) (fun j => model (v j.val)) i

private theorem sweep_spec (a : E) {d : ℕ} (small : d < 1894) (v : ℕ → E) (n : ℕ)
    (room : n ≤ d) :
    let z := sweep (bank a) d v n
    z.2.size = n ∧ (∀ i : Fin d, i.val = n → model z.1 = shift a v i) ∧
      (∀ i : Fin d, i.val < n → model z.2[i.val]! = shift a v i) := by
  induction n with
  | zero =>
    refine ⟨rfl,?_,fun i h => by omega⟩
    rintro ⟨i,valid⟩ rfl
    change model (sum d (fun j => (bank a)[j]!*v j)) = _
    rw [sum_model,shift,initial_dot _ _ valid]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QuadField.model_mul,power_at _ (i.isLt.trans small),geometric,one_mul]
  | succ n ih =>
    obtain ⟨sz,now,earlier⟩ := ih (by omega)
    let z := sweep (bank a) d v n
    have step : sweep (bank a) d v (n+1) =
        (z.1*(bank a)[1]! - (1+(bank a)[d]!)*v (d-1-n),z.2.push z.1) := by
      unfold sweep
      rw [List.range_succ,List.foldl_append]
      rfl
    let j : Fin d := ⟨n,by omega⟩
    have saved : model z.1 = shift a v j := now j rfl
    change z.2.size = n at sz
    rw [step]
    refine ⟨by rw [Array.size_push,sz],?_,?_⟩
    · intro i hi
      change model (z.1 * (powers a 1894)[1]! - (1+(powers a 1894)[d]!)*v (d-1-n)) = _
      rw [QuadField.model_sub,QuadField.model_mul,QuadField.model_mul,saved,
        QuadField.model_add,QuadField.model_one,power_at _ small,power_at _ (by decide : 1 < 1894),
        pow_one,shift,shift,transpose_step _ _ _ j i hi,one_mul]
      simp only [hi,Nat.sub_sub,Nat.add_comm 1]
    · intro i hi
      rw [pushed,sz]
      split
      · next eq => exact now i eq
      · exact earlier i (by omega)

theorem rotate_size (a : E) {d : ℕ} (small : d < 1894) (v : ℕ → E) :
    (rotate (bank a) d v).size = d := by
  rw [loop]
  exact (sweep_spec a small v d (le_refl _)).1

theorem rotate_at (a : E) {d : ℕ} (small : d < 1894) (v : ℕ → E) (j : Fin d) :
    model (rotate (bank a) d v)[j.val]! = shift a v j := by
  rw [loop]
  exact (sweep_spec a small v d (le_refl _)).2.2 j j.isLt

theorem rotated_degree {n m d : ℕ} {a : E → E} {v : E → ℕ → E}
    (ha : Degree n a) (small : d < 1894) (inputs : ∀ i, i < d → Degree m (fun t => v t i)) :
    Entries ((d-1)*n+m) (fun t => rotate (bank (a t)) d (v t)) := by
  intro j
  by_cases inRange : j < d
  · let k : Fin d := ⟨j,inRange⟩
    have eq (t : E) : model (rotate (bank (a t)) d (v t))[j]! = shift (a t) (v t) k :=
      rotate_at _ small _ k
    unfold Degree
    simp only [eq,shift,transpose]
    apply Poly.total
    intro i
    have entry (b : Fin d) :
        Poly ((d-1)*n+m) (fun t => geometric 1 (model (a t)) b * model (v t i.val)) := by
      obtain ⟨p,dp,ep⟩ := ha
      obtain ⟨q,dq,eq'⟩ := inputs i i.isLt
      refine ⟨p^b.val*q,Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ dq),?_⟩
      · rw [Polynomial.natDegree_pow]
        exact Nat.mul_le_mul (by omega) dp
      · intro t
        simp only [Polynomial.eval_mul,Polynomial.eval_pow,ep,eq',geometric,one_mul]
    unfold QuadTrace.shifted
    split
    · exact entry _
    · next high =>
      obtain ⟨p,deg,ev⟩ := entry ⟨i.val+k.val-d,by omega⟩
      exact ⟨-p,by simpa using deg,fun t => by simp only [Polynomial.eval_neg,ev,neg_mul]⟩
  · exact (fixed _ default).change fun t =>
      (getElem!_neg (rotate (bank (a t)) d (v t)) j (by rwa [rotate_size _ small])).symm

theorem row_degree {n d : ℕ} {v : E → Array E}
    (h : Entries n v) (len : ∀ t, (v t).size = d) (setup : Array F) (start : ℕ) :
    Degree n (fun t => rowDot setup start (v t)) := by
  simp only [rowDot,len]
  exact Degree.sum d fun i _ => Degree.scaled _ (h i)

end Cryptix.CertiAkita.Direct.Product
