import CryptixProofs.CertiAkita.QuadCompressDigits
import CryptixProofs.CertiAkita.QuadMatrixCommitField

/-!
# The two shared-prefix negacyclic rows

Each plane contributes a sum of ordinary negacyclic products in
the base field. The complete first row uses 32,768 setup entries.
The second row reinterprets its first 4,096 entries at degree 16.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadCompress

open QuadField (F K scalar)
open QuadProduct (lift)

variable {m d n : ℕ} {setup other : Array F}

theorem matrix_eq (setup : Array F) (j : Fin n) (k : Fin d) :
    matrix setup d n 0 j k = setup.getD (j.val*d+k.val) 0 := by
  simp only [matrix,Poly.setupMatrix,Fin.val_zero,Nat.zero_mul,Nat.zero_add]

theorem matrix_read (room : n*d ≤ setup.size) (j : Fin n) (k : Fin d) :
    setup[j.val*d+k.val]? = some (matrix setup d n 0 j k) := by
  have lt := Poly.setup_index (0 : Fin 1) j k
  simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,Nat.one_mul] at lt
  rw [matrix_eq,Array.getElem?_eq_getElem (lt.trans_le room),Array.getElem_eq_getD 0]

theorem shared (setup : Array F) (j : Fin 1024) (k : Fin 32) (a : Fin 256) (b : Fin 16)
    (same : j.val*32+k.val = a.val*16+b.val) :
    matrix setup 32 1024 0 j k = matrix setup 16 256 0 a b := by
  rw [matrix_eq,matrix_eq,same]

theorem compress_prefix (x : Vector F 256)
    (same : ∀ i, i < 32768 → setup.getD i 0 = other.getD i 0) :
    compress setup x = compress other x := by
  have a : matrix setup 32 1024 = matrix other 32 1024 := by
    rw [matrix,matrix]
    apply Poly.setup_prefix
    exact same
  have b : matrix setup 16 256 = matrix other 16 256 := by
    rw [matrix,matrix]
    apply Poly.setup_prefix
    exact fun i hi => same i (hi.trans_le (by decide))
  simp only [compress,second,first,row,a,b]

theorem accepted (setup : Array F) (x : Vector F 256) (out : Vector F 16) :
    compress? setup x = some out ↔ 32768 ≤ setup.size ∧ compress setup x = out := by
  by_cases h : 32768 ≤ setup.size <;> simp [compress?,h]

variable [NeZero m]

theorem row_action (setup : Array F) (n : ℕ) (x : Vector F m) (k : Fin d) :
    (row setup d n x)[k.val] =
      Poly.action (matrix setup d n) (digits d n x) 0 k :=
  Poly.Packed.row_correct (matrix setup d n) (digits d n x) 0 k

def formula (setup : Array F) (n : ℕ) (x : Vector F m) (k : Fin d) : K :=
  ∑ j : Fin n, QuadTrace.convolution (lift (digits d n x j))
    (fun r => scalar (setup.getD (j.val*d+r.val) 0)) k

theorem row_formula (setup : Array F) (n : ℕ) (x : Vector F m) (k : Fin d) :
    scalar (row setup d n x)[k.val] = formula setup n x k := by
  rw [row_action,QuadMatrixCommit.action_field,formula]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : lift (matrix setup d n 0 j) =
      fun r => scalar (setup.getD (j.val*d+r.val) 0) := by
    funext r
    rw [QuadProduct.lift,matrix_eq]
  rw [h]

theorem first_formula (setup : Array F) (x : Vector F 256) (k : Fin 32) :
    scalar (first setup x)[k.val] = formula setup 1024 x k :=
  row_formula setup 1024 x k

theorem second_formula (setup : Array F) (x : Vector F 32) (k : Fin 16) :
    scalar (second setup x)[k.val] = formula setup 256 x k :=
  row_formula setup 256 x k

theorem compress_formula (setup : Array F) (x : Vector F 256) (k : Fin 16) :
    scalar (compress setup x)[k.val] = formula setup 256 (first setup x) k :=
  second_formula setup (first setup x) k

end Cryptix.CertiAkita.QuadCompress
