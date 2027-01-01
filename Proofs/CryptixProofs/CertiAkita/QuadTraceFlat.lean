import CryptixProofs.CertiAkita.QuadTraceBlocks
import CryptixProofs.CertiAkita.QuadTraceConvolution

/-!
# The normalized trace on all 4n physical coefficients

For every block shift, reindex the complete negacyclic product by
block and residue. Both the residue and the wrap sign are preserved.
At the three selected addresses the resulting two coordinates recover
the extension inner product.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadTrace

variable {F : Type*} {n : ℕ}

def blockIndex (a : Fin 4) (i : Fin n) : Fin (4*n) := finProdFinEquiv (a,i)

theorem blockIndex_val (a : Fin 4) (i : Fin n) :
    (blockIndex a i).val = a.val*n + i.val := by
  change i.val + n*a.val = _
  rw [Nat.mul_comm,Nat.add_comm]

def offset (hn : 0 < n) (k : Fin 4) : Fin (4*n) :=
  ⟨k.val*n,Nat.mul_lt_mul_of_pos_right k.isLt hn⟩

theorem offset_val (hn : 0 < n) (k : Fin 4) : (offset hn k).val = k.val*n := rfl

def blocks (P : Fin (4*n) → F) : Packed F n := fun a i => P (blockIndex a i)

def flatten (P : Packed F n) (j : Fin (4*n)) : F :=
  let p := (finProdFinEquiv (m := 4) (n := n)).symm j
  P p.1 p.2

theorem flatten_index (P : Packed F n) (a : Fin 4) (i : Fin n) :
    flatten P (blockIndex a i) = P a i := by
  simp only [flatten,blockIndex,Equiv.symm_apply_apply]

theorem blocks_flatten (P : Packed F n) : blocks (flatten P) = P := by
  funext a i
  exact flatten_index P a i

theorem flatten_blocks (P : Fin (4*n) → F) : flatten (blocks P) = P := by
  funext j
  obtain ⟨⟨a,i⟩,rfl⟩ := (finProdFinEquiv (m := 4) (n := n)).surjective j
  exact flatten_index (blocks P) a i

variable [Field F]

theorem shift_flat (hn : 0 < n) (P : Fin (4*n) → F) (k a : Fin 4) (i : Fin n) :
    shifted P (offset hn k) (blockIndex a i) = shiftBlock (blocks P) k a i := by
  have addr : (blockIndex a i).val + (offset hn k).val = (a.val+k.val)*n + i.val := by
    rw [blockIndex_val,offset_val,Nat.add_mul]
    ac_rfl
  by_cases small : a.val+k.val < 4
  · have bound := Nat.mul_le_mul_right n (show a.val+k.val+1 ≤ 4 from small)
    rw [Nat.succ_mul] at bound
    have live : (blockIndex a i).val + (offset hn k).val < 4*n := by omega
    rw [shifted,dite_eq_left live,shiftBlock,dite_eq_left small,blocks]
    apply congrArg P
    apply Fin.ext
    exact addr.trans (blockIndex_val ⟨a.val+k.val,small⟩ i).symm
  · have high := Nat.mul_le_mul_right n (Nat.le_of_not_lt small)
    have late : ¬ (blockIndex a i).val + (offset hn k).val < 4*n := by omega
    rw [shifted,dite_eq_right late,shiftBlock,dite_eq_right small,blocks]
    apply congrArg Neg.neg
    apply congrArg P
    apply Fin.ext
    refine Eq.trans ?_ (blockIndex_val ⟨a.val+k.val-4,by omega⟩ i).symm
    change (blockIndex a i).val + (offset hn k).val - 4*n = (a.val+k.val-4)*n + i.val
    rw [addr,Nat.sub_mul]
    omega

theorem coeff_flat (hn : 0 < n) (P Q : Fin (4*n) → F) (k : Fin 4) :
    coeff (blocks P) (blocks Q) k = convolution P (sigmaNeg Q) (offset hn k) := by
  rw [convolution_inverse,← Equiv.sum_comp (finProdFinEquiv (m := 4) (n := n)),
    Fintype.sum_prod_type_right,coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lane]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← shift_flat hn]
  rfl

def project (hn : 0 < n) (C : Fin (4*n) → F) : E F :=
  ⟨C (offset hn 0),(C (offset hn 1) - C (offset hn 3)) / 2⟩

theorem project_eq (hn : 0 < n) (P Q : Fin (4*n) → F) :
    project hn (convolution P (sigmaNeg Q)) = normalized (blocks P) (blocks Q) := by
  simp only [project,normalized,coeff_flat hn]

theorem normalized_flat (hn : 0 < n) (two : (2 : F) ≠ 0) (P Q : Fin (4*n) → F) :
    project hn (convolution P (sigmaNeg Q)) = recover (blocks P) (blocks Q) :=
  (project_eq hn P Q).trans (normalized_eq_recover two _ _)

theorem project_psi (hn : 0 < n) (two : (2 : F) ≠ 0) (L R : Slots F n) :
    project hn (convolution (flatten (psi L)) (sigmaNeg (flatten (psi R)))) = dot L R := by
  rw [normalized_flat hn two,blocks_flatten,blocks_flatten,recover_psi two]

theorem trace_coordinates (hn : 0 < n) (two : (2 : F) ≠ 0) (P Q : Fin (4*n) → F) :
    let C := convolution P (sigmaNeg Q)
    let z := recover (blocks P) (blocks Q)
    z.re = C ⟨0,by omega⟩ ∧ z.im = (C ⟨n,by omega⟩ - C ⟨3*n,by omega⟩) / 2 := by
  have zero : offset hn 0 = ⟨0,by omega⟩ := Fin.ext (Nat.zero_mul n)
  have one : offset hn 1 = ⟨n,by omega⟩ := Fin.ext (Nat.one_mul n)
  have three : offset hn 3 = ⟨3*n,by omega⟩ := rfl
  dsimp only
  rw [← normalized_flat hn two,project,zero,one,three]
  exact ⟨rfl,rfl⟩

end Cryptix.CertiAkita.QuadTrace
