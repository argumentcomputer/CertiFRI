import CryptixProofs.CertiAkita.QuadSuccessorSumTruth

/-! The degree-four mixing test and the omitted-coefficient wire polynomial. -/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum

open QuadField (F K L E scalar model)
open QuadRoot (Profile Row Packet)
open Nibble (Table value)
open QuadCube (basis cube)
open Polynomial (C X)
open scoped Classical

variable {n : ℕ}

def mixPoly (v : Fin 5 → L) : Polynomial L := ∑ i, C (v i) * X^i.val

theorem mix_eval (v : Fin 5 → L) (x : L) :
    (mixPoly v).eval x = combine x v := by
  simp only [mixPoly,combine,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,mul_comm]

theorem mix_degree (v : Fin 5 → L) : (mixPoly v).natDegree ≤ 4 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ i.val).trans (Nat.le_of_lt_succ i.isLt)

theorem mix_injective : Function.Injective mixPoly := by
  intro u v eq
  funext i
  have coeff (w : Fin 5 → L) : (mixPoly w).coeff i.val = w i := by
    simp [mixPoly,Fin.val_inj]
  rw [← coeff u,eq,coeff]

def Matching (v : Values) (t : Table n) (pt : List E) :=
  ∀ j, model (v j) = value t j (pt.map model)

def Correct (s : Stage) (t : Table n) (b : E) (c : Cursor) (k : ℕ) :=
  model c.claim = cube (body s t b) k (c.point.map model)

def beginAt (s : Stage) (b : E) : Cursor := ⟨[],mix b s.initial⟩

def supplied (s : Stage) := fun j => model (s.initial j)

def expected (s : Stage) (t : Table n) :=
  fun j => value (applyTable s.phase t) j (s.target.map model)

theorem start_correct (s : Stage) (t : Table n) (b : E) (size : s.target.length = n) :
    Correct s t b (beginAt s b) n ↔ (mixPoly (supplied s)).eval (model b) =
      (mixPoly (expected s t)).eval (model b) := by
  rw [Correct,beginAt]
  simp only [List.map_nil,model_mix,initial _ _ _ size,mix_eval]
  rfl

def tailPoly : List E → Polynomial L
  | [] => 0
  | x::xs => C (model x) + X*tailPoly xs

theorem tail_eval (xs : List E) (r : E) :
    (tailPoly xs).eval (model r) = model (horner r xs) := by
  induction xs with
  | nil => simp [tailPoly,horner]
  | cons x xs ih => simp [tailPoly,horner,ih]

theorem tail_degree (xs : List E) : (tailPoly xs).natDegree < xs.length ∨ xs = [] := by
  induction xs with
  | nil => exact .inr rfl
  | cons x xs ih =>
    left
    rcases ih with h|rfl
    · apply Nat.lt_succ_of_le
      rw [tailPoly]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X]
      omega
    · simp [tailPoly]

def sent (c : Cursor) (a : E) (hi : List E) : Polynomial L :=
  C (model a) + X*(C (model (c.claim-a-a-horner 1 hi)) + X*tailPoly hi)

theorem sent_eval (c : Cursor) (a : E) (hi : List E) (r : E) :
    (sent c a hi).eval (model r) = model (update c.claim a hi r) := by
  simp only [sent,update,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,
    Polynomial.eval_X,tail_eval,QuadField.model_add,QuadField.model_mul]

theorem sent_ends (c : Cursor) (a : E) (hi : List E) :
    (sent c a hi).eval 0 + (sent c a hi).eval 1 = model c.claim := by
  have one := tail_eval hi 1
  rw [QuadField.model_one] at one
  simp [sent,one]

theorem sent_degree (c : Cursor) (a : E) (hi : List E) :
    (sent c a hi).natDegree ≤ hi.length+1 := by
  unfold sent
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_X,Nat.add_comm]
  apply Nat.add_le_add_right
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  rcases tail_degree hi with h|rfl
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X]
    omega
  · simp [tailPoly]

end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
