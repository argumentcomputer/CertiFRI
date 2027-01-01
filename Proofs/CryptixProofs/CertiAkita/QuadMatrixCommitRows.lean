import CryptixProofs.CertiAkita.QuadMatrixCommitGrid

/-!
# Projections of the two packed matrix products

The outer digit projection uses the actual inner image array in
block order. Each of the four subcolumns reads a disjoint interval
of 256 coefficients of that block.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadMatrixCommit

open QuadField (F)

variable {d w m n : ℕ}

def native (b : Fin n) (s : Fin 4) : Fin (4*n) := ⟨4*b.val+s.val,by omega⟩

def natives (n : ℕ) : Fin n × Fin 4 ≃ Fin (4*n) where
  toFun x := native x.1 x.2
  invFun a := (⟨a.val/4,by omega⟩,⟨a.val%4,by omega⟩)
  left_inv x := Prod.ext (Fin.ext (by dsimp [native]; omega)) (Fin.ext (by dsimp [native]; omega))
  right_inv a := Fin.ext (by dsimp [native]; omega)

def within (s : Fin 4) (k : Fin 256) : Fin 1024 := ⟨s.val*256+k.val,by omega⟩

theorem shared (setup : Array F) (j : Fin (8*m)) (l : Fin (8*(4*n)))
    (s : Fin 4) (k : Fin 256) (same : l.val = 4*j.val+s.val) :
    matrix setup 1024 m 0 j (within s k) = matrix setup 256 (4*n) 0 l k := by
  have eq : j.val*1024+(within s k).val = l.val*256+k.val := by dsimp [within]; omega
  rw [matrix,matrix,eq]

theorem row_eq (setup v : Array F) (start : ℕ) (k : Fin d) :
    (row setup v d w start)[k.val] =
      Poly.action (matrix setup d w) (digits v d w start) 0 k :=
  Poly.Packed.row_correct (matrix setup d w) (digits v d w start) 0 k

theorem row_at (setup v : Array F) (start : ℕ) (k : Fin d) :
    (row setup v d w start).toArray[k.val]? =
      some (Poly.action (matrix setup d w) (digits v d w start) 0 k) := by
  have live : k.val < (row setup v d w start).toArray.size := by
    rw [Vector.size_toArray]
    exact k.isLt
  rw [Array.getElem?_eq_getElem live,Vector.getElem_toArray,row_eq]

attribute [local irreducible] row inner

theorem images_size (setup cells : Array F) (m n : ℕ) :
    (images setup cells m n).size = n*1024 := by
  rw [images,Vector.size_toArray]

theorem images_at (setup cells : Array F) (m : ℕ) (b : Fin n) (k : Fin 1024) :
    (images setup cells m n)[b.val*1024+k.val]? =
      some (inner setup cells m b.val)[k.val] := by
  have live : b.val*1024+k.val < (images setup cells m n).size := by
    rw [images_size]
    omega
  rw [Array.getElem?_eq_getElem live]
  simp only [images,Vector.getElem_toArray,Vector.getElem_flatten,Vector.getElem_ofFn,
    show (b.val*1024+k.val)/1024 = b.val by omega,
    show (b.val*1024+k.val)%1024 = k.val by omega]

theorem outer_digit (setup cells : Array F) (m : ℕ) (b : Fin n)
    (s : Fin 4) (i : Fin 8) (k : Fin 256) :
    digits (images setup cells m n) 256 (4*n) 0 (slot (native b s) i) k =
      digit (inner setup cells m b.val)[(within s k).val] i.val := by
  have eq : (0+(native b s).val)*256+k.val = b.val*1024+(within s k).val := by
    dsimp [native,within]
    omega
  rw [digits_eq,eq,Array.getD_eq_getD_getElem?,images_at,Option.getD_some]

end Cryptix.CertiAkita.QuadMatrixCommit
