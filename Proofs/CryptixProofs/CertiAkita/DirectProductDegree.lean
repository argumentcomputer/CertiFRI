import CryptixProofs.CertiAkita.DirectProductEquality

/-!
# Polynomial restrictions of executable p275² expressions

The degree counts dependencies on one indeterminate. A coordinate
list carries the total degree of its entries, so cutting the list
partitions the degree budget exactly.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

def Poly (n : ℕ) (f : E → L) :=
  ∃ p : Polynomial L, p.natDegree ≤ n ∧ ∀ t, p.eval (model t) = f t

def Degree (n : ℕ) (f : E → E) := Poly n (fun t => model (f t))

variable {n m d : ℕ} {f g : E → E}

theorem Poly.total {ι : Type} [Fintype ι] {u : E → ι → L}
    (h : ∀ i, Poly n (fun t => u t i)) : Poly n (fun t => ∑ i, u t i) := by
  unfold Poly at h
  choose p deg ev using h
  refine ⟨∑ i, p i, Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => deg i,?_⟩
  intro t
  simp only [Polynomial.eval_finsetSum,ev]

theorem Degree.mono (a : Degree n f) (h : n ≤ m) : Degree m f := by
  obtain ⟨p,deg,ev⟩ := a
  exact ⟨p,deg.trans h,ev⟩

theorem Degree.change (a : Degree n f) (h : ∀ t, f t = g t) : Degree n g :=
  funext h ▸ a

theorem fixed (n : ℕ) (a : E) : Degree n (fun _ => a) :=
  ⟨C (model a),by simp,fun t => Polynomial.eval_C⟩

theorem variable_degree : Degree 1 (fun x => x) :=
  ⟨X,Polynomial.natDegree_X_le,fun _ => Polynomial.eval_X⟩

theorem Degree.add (a : Degree n f) (b : Degree n g) :
    Degree n (fun t => f t + g t) := by
  obtain ⟨p,dp,ep⟩ := a
  obtain ⟨q,dq,eq⟩ := b
  exact ⟨p+q,(Polynomial.natDegree_add_le ..).trans (max_le dp dq),
    fun t => by simp only [Polynomial.eval_add,ep,eq,QuadField.model_add]⟩

theorem Degree.sub (a : Degree n f) (b : Degree n g) :
    Degree n (fun t => f t - g t) := by
  obtain ⟨p,dp,ep⟩ := a
  obtain ⟨q,dq,eq⟩ := b
  exact ⟨p-q,(Polynomial.natDegree_sub_le ..).trans (max_le dp dq),
    fun t => by simp only [Polynomial.eval_sub,ep,eq,QuadField.model_sub]⟩

theorem Degree.mul (a : Degree m f) (b : Degree n g) :
    Degree (m+n) (fun t => f t * g t) := by
  obtain ⟨p,dp,ep⟩ := a
  obtain ⟨q,dq,eq⟩ := b
  exact ⟨p*q,Polynomial.natDegree_mul_le.trans (Nat.add_le_add dp dq),
    fun t => by simp only [Polynomial.eval_mul,ep,eq,QuadField.model_mul]⟩

theorem Degree.times (a : Degree n f) (v : E) : Degree n (fun t => f t * v) :=
  a.mul (fixed 0 v)

theorem Degree.byConst (v : E) (a : Degree n f) : Degree n (fun t => v * f t) :=
  ((fixed 0 v).mul a).mono (by omega)

theorem Degree.scaled (v : F) (a : Degree n f) : Degree n (fun t => scale v (f t)) := by
  apply (a.times (QuadField.embed v)).change
  intro t
  apply QuadField.model_injective
  rw [QuadField.model_mul,scale_model]

theorem Degree.branch (P : Prop) [Decidable P] (a : Degree n f) (b : Degree n g) :
    Degree n (fun t => if P then f t else g t) := by
  by_cases h : P
  · simpa only [ite_eq_left h] using a
  · simpa only [ite_eq_right h] using b

theorem Degree.sum {u : E → ℕ → E} (k : ℕ)
    (bound : ∀ i, i < k → Degree n (fun t => u t i)) :
    Degree n (fun t => Reduction.Projection.sum k (u t)) := by
  unfold Degree
  simp only [sum_model]
  exact Poly.total fun i => bound i.val i.isLt

theorem Degree.power (a : Degree d f) (k : ℕ) (i : ℕ) :
    Degree (i*d) (fun t => (powers (f t) k)[i]!) := by
  by_cases h : i < k
  · obtain ⟨p,dp,ep⟩ := a
    refine ⟨p^i,?_,fun t => ?_⟩
    · rw [Polynomial.natDegree_pow]
      exact Nat.mul_le_mul_left i dp
    · simp only [Polynomial.eval_pow,ep,power_at _ h]
  · exact (fixed _ default).change fun t =>
      (getElem!_neg (powers (f t) k) i (by rwa [powers_size])).symm

/-- All array entries, including Lean's default for out-of-bounds reads. -/
def Entries (n : ℕ) (v : E → Array E) := ∀ i : ℕ, Degree n (fun t => (v t)[i]!)

inductive Path : ℕ → (E → List E) → Prop
  | nil : Path 0 (fun _ => [])
  | cons {n m : ℕ} {x : E → E} {xs : E → List E} (head : Degree n x) (tail : Path m xs) :
    Path (n+m) (fun t => x t :: xs t)

variable {xs : E → List E}

theorem Path.constant (l : List E) : Path 0 (fun _ => l) := by
  induction l with
  | nil => exact .nil
  | cons x xs ih => exact .cons (fixed 0 x) ih

theorem Path.line (l r : List E) : Path 1 (fun x => l++[x]++r) := by
  induction l with
  | nil => exact .cons variable_degree (.constant r)
  | cons x l ih => exact .cons (fixed 0 x) ih

theorem Path.length (a : Path n xs) (x y : E) : (xs x).length = (xs y).length := by
  induction a with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Path.cut (a : Path n xs) (k : ℕ) :
    ∃ i j, i+j=n ∧ Path i (fun x => (xs x).take k) ∧ Path j (fun x => (xs x).drop k) := by
  induction a generalizing k with
  | nil => exact ⟨0,0,rfl,by simp [Path.nil],by simp [Path.nil]⟩
  | @cons n m x xs head tail ih =>
    cases k with
    | zero => exact ⟨0,n+m,by omega,.nil,.cons head tail⟩
    | succ k =>
      obtain ⟨i,j,e,u,v⟩ := ih k
      exact ⟨n+i,j,by omega,.cons head u,v⟩

theorem Path.weight (a : Path n xs) (p : List E) :
    Degree n (fun t => Reduction.weight (xs t) p) := by
  induction a generalizing p with
  | nil => cases p <;> exact fixed 0 1
  | @cons n m x xs head tail ih =>
    cases p with
    | nil => exact fixed _ 1
    | cons y ys =>
      exact ((head.times y).add (((fixed n 1).sub head).times (1-y))).mul (ih ys)

theorem Path.basis (a : Path n xs) (i : ℕ) :
    Poly n (fun t => QuadCube.basis ((xs t).map model) i) := by
  induction a generalizing i with
  | nil => exact ⟨1,by simp,fun t => by simp [QuadCube.basis]⟩
  | @cons n m x xs head tail ih =>
    obtain ⟨p,dp,ep⟩ := Degree.branch (i.testBit 0 = true) head ((fixed n 1).sub head)
    obtain ⟨q,dq,eq⟩ := ih (i/2)
    refine ⟨p*q,Polynomial.natDegree_mul_le.trans (Nat.add_le_add dp dq),fun t => ?_⟩
    simp only [List.map_cons,QuadCube.basis_cons,Polynomial.eval_mul,ep,eq,apply_ite model,
      QuadField.model_sub,QuadField.model_one]

theorem Path.entries (a : Path n xs) : Entries n (fun t => eqTable (xs t)) := by
  intro i
  by_cases hi : i < 2^(xs 0).length
  · have h (t : E) : i < 2^(xs t).length := by rwa [a.length t 0]
    have rewrite (t : E) := table_at (xs t) (h t)
    unfold Degree
    simp only [rewrite]
    exact a.basis i
  · exact (fixed n default).change fun t =>
      (getElem!_neg (eqTable (xs t)) i (by rwa [table_size,a.length t 0])).symm

end Cryptix.CertiAkita.Direct.Product
