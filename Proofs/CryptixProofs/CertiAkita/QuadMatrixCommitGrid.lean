import CryptixProofs.CertiAkita.QuadMatrixCommitDigits
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Direct source layout, digit columns and the shared setup prefix

Every active coefficient occupies one grid address. Within a row,
the digit varies fastest in a column number. The same numbering
applies to both dimensions, with four native subcolumns per outer
block. The setup bounds guarantee actual reads at every coefficient.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadMatrixCommit

open QuadField (F K scalar)

variable {d w m n : ℕ}

def slot (j : Fin w) (i : Fin 8) : Fin (8*w) :=
  ⟨8*j.val+i.val,by omega⟩

def slots (w : ℕ) : Fin w × Fin 8 ≃ Fin (8*w) where
  toFun x := slot x.1 x.2
  invFun a := (⟨a.val/8,by omega⟩,⟨a.val%8,by omega⟩)
  left_inv x := Prod.ext (Fin.ext (by dsimp [slot]; omega)) (Fin.ext (by dsimp [slot]; omega))
  right_inv a := Fin.ext (by dsimp [slot]; omega)

theorem digits_eq (v : Array F) (start : ℕ) (j : Fin w) (i : Fin 8) (k : Fin d) :
    digits v d w start (slot j i) k =
      digit (v.getD ((start+j.val)*d+k.val) 0) i.val := by
  have col : (slot j i).val / 8 = j.val := by dsimp [slot]; omega
  have bit : (slot j i).val % 8 = i.val := by dsimp [slot]; omega
  rw [digits,col,bit]

theorem digits_bound (v : Array F) (start : ℕ) (j : Fin (8*w)) (k : Fin d) :
    -32768 ≤ (scalar (digits v d w start j k)).valMinAbs ∧
    (scalar (digits v d w start j k)).valMinAbs ≤ 32767 := by
  obtain ⟨⟨u,i⟩,rfl⟩ := (slots w).surjective j
  change -32768 ≤ (scalar (digits v d w start (slot u i) k)).valMinAbs ∧
    (scalar (digits v d w start (slot u i) k)).valMinAbs ≤ 32767
  rw [digits_eq]
  exact signed_bound _ i

theorem digits_recompose (v : Array F) (start : ℕ) (j : Fin w) (k : Fin d) :
    (∑ i : Fin 8, (65536 : K) ^ i.val * scalar (digits v d w start (slot j i) k)) =
      scalar (v.getD ((start+j.val)*d+k.val) 0) := by
  simp only [digits_eq]
  simpa only [signed_cast] using recompose (v.getD ((start+j.val)*d+k.val) 0)

theorem matrix_eq (setup : Array F) (d w : ℕ) :
    matrix setup d w = Poly.setupMatrix (fun i => setup.getD i 0) d 1 (8*w) := by
  funext r j k
  have zero : r.val = 0 := by omega
  simp only [matrix,Poly.setupMatrix,zero,Nat.zero_mul,Nat.zero_add]

theorem matrix_read (setup : Array F) (room : 8*w*d ≤ setup.size)
    (j : Fin (8*w)) (k : Fin d) :
    setup[j.val*d+k.val]? = some (matrix setup d w 0 j k) := by
  have lt := Poly.setup_index (0 : Fin 1) j k
  simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,Nat.one_mul] at lt
  rw [Array.getElem?_eq_getElem (lt.trans_le room),Array.getElem_eq_getD 0]
  rfl

def grid (m n : ℕ) : (Fin n × Fin m) × Fin 1024 ≃ Fin (n*m*1024) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

theorem grid_index (b : Fin n) (j : Fin m) (k : Fin 1024) :
    (grid m n ((b,j),k)).val = (b.val*m+j.val)*1024+k.val := by
  change k.val+1024*(j.val+m*b.val) = _
  rw [Nat.mul_comm m b.val,Nat.add_comm j.val,Nat.mul_comm 1024,Nat.add_comm]

theorem active_address (cells : Array F) (fit : cells.size ≤ n*m*1024) (i : Fin cells.size) :
    ∃! a : (Fin n × Fin m) × Fin 1024,
      (a.1.1.val*m+a.1.2.val)*1024+a.2.val = i.val := by
  let z : Fin (n*m*1024) := Fin.castLE fit i
  obtain ⟨⟨⟨b,j⟩,k⟩,eq⟩ := (grid m n).surjective z
  refine ⟨((b,j),k), (grid_index b j k).symm.trans (congrArg Fin.val eq),?_⟩
  rintro ⟨⟨b',j'⟩,k'⟩ same
  apply (grid m n).injective
  rw [eq]
  exact Fin.ext ((grid_index b' j' k').trans same)

theorem inner_active (cells : Array F) (block : ℕ) (j : Fin m) (k : Fin 1024)
    (live : (block*m+j.val)*1024+k.val < cells.size) (i : Fin 8) :
    digits cells 1024 m (block*m) (slot j i) k =
      digit cells[(block*m+j.val)*1024+k.val] i.val := by
  rw [digits_eq,← Array.getElem_eq_getD (h := live)]

theorem inner_padding (cells : Array F) (block : ℕ) (j : Fin m) (k : Fin 1024)
    (late : cells.size ≤ (block*m+j.val)*1024+k.val) (i : Fin 8) :
    digits cells 1024 m (block*m) (slot j i) k = 0 := by
  rw [digits_eq,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none late,
    Option.getD_none,digit_zero]

end Cryptix.CertiAkita.QuadMatrixCommit
