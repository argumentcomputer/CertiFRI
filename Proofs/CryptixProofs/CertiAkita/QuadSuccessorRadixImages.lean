import CryptixProofs.CertiAkita.QuadSuccessorRadixLayout

/-!
# One signed entry per inner coordinate and 32 planes per outer input

Both matrices use the original p275 setup prefix. The inverse of
the outer digits recovers each full 1024-coefficient block image.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16

open QuadField (p F K L scalar model)
open QuadRoot (Profile Row Packet Key)

variable {a : Profile} {s u v : Array F} {n d : ℕ}

theorem valid_at (h : valid a u = true) (i : ℕ) : small (u.getD i 0) = true := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,Array.all_iff_forall,Array.all_iff_forall] at h
  by_cases live : i < u.size
  · rw [← Array.getElem_eq_getD (h:=live)]
    by_cases early : i < start a
    · exact h.1.2 i live ⟨Nat.zero_le _,early⟩
    · rcases (negativeBit_iff _).mp (h.2 i live ⟨by omega,live⟩) with e|e <;>
        rw [e] <;> decide +kernel
  · rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega),Option.getD_none]
    decide +kernel

theorem small_difference {c f : Columns d n} (hc : Each small c) (hf : Each small f)
    (j : Fin n) (k : Fin d) : (scalar (c j k) - scalar (f j k)).valMinAbs.natAbs ≤ 15 := by
  have l := small_bound (hc j k)
  have r := small_bound (hf j k)
  apply diff_le (by decide +kernel)
  omega

theorem block_injective (hu : valid a u = true) (hv : valid a v = true)
    (eq : ∀ b, block a u b = block a v b) : u = v := by
  have lu := ((valid_iff ..).mp hu).1
  have lv := ((valid_iff ..).mp hv).1
  apply Array.ext (lu.trans lv.symm)
  intro i h k
  have fit : i < blocks a * 1024 * 1024 := by
    rw [(shape a).2.2.2.1]
    exact (h.trans_eq lu).trans (shape a).2.2.1
  obtain ⟨⟨⟨b,j⟩,r⟩,addr⟩ := (QuadMatrixCommit.grid 1024 (blocks a)).surjective ⟨i,fit⟩
  have idx := congrArg Fin.val addr
  rw [QuadMatrixCommit.grid_index] at idx
  have entry := congrFun (congrFun (eq b) j) r
  rw [block,block,idx,← Array.getElem_eq_getD (h:=h),← Array.getElem_eq_getD (h:=k)] at entry
  exact entry

theorem images_at (s : Array F) (a : Profile) (v : Array F) (b : Fin (blocks a)) (k : Fin 1024) :
    (images s a v).getD (b.val*1024+k.val) 0 = Poly.action (matrix s) (block a v b) 0 k := by
  have len : (images s a v).size = blocks a * 1024 := Vector.size_toArray _
  have lt : b.val*1024+k.val < (images s a v).size := by omega
  rw [← Array.getElem_eq_getD (h:=lt)]
  simp only [images,Vector.getElem_toArray,Vector.getElem_flatten,Vector.getElem_ofFn,
    show (b.val*1024+k.val)/1024 = b.val by omega,
    show (b.val*1024+k.val)%1024 = k.val by omega]
  exact Poly.Packed.row_correct _ _ 0 k

theorem planes_small (v : Array F) (n : ℕ) : Each small (planes v n) := by
  intro j k
  unfold planes
  obtain ⟨z,lt,eq⟩ := Gadget.balanced_mem 8 32
    (v.getD ((j.val/32)*256+k.val) 0) (j.val%32) (by decide)
  rw [eq,small_iff]
  exact ⟨⟨z,lt⟩,rfl⟩

def slot (j : Fin (4*n)) (i : Fin 32) : Fin (8*(16*n)) :=
  ⟨32*j.val+i.val,by omega⟩

theorem plane_at (v : Array F) (j : Fin (4*n)) (k : Fin 256) (i : Fin 32) :
    planes v n (slot j i) k = Gadget.balanced 8 32 (v.getD (j.val*256+k.val) 0) i.val := by
  simp only [planes,slot,show (32*j.val+i.val)/32 = j.val by omega,
    show (32*j.val+i.val)%32 = i.val by omega]

theorem recover_at (same : planes u n = planes v n) (j : Fin (4*n)) (k : Fin 256) :
    u.getD (j.val*256+k.val) 0 = v.getD (j.val*256+k.val) 0 := by
  have eq : Gadget.balanced 8 32 (u.getD (j.val*256+k.val) 0) =
      Gadget.balanced 8 32 (v.getD (j.val*256+k.val) 0) := by
    funext i
    by_cases hi : i < 32
    · exact (plane_at u j k ⟨i,hi⟩).symm.trans
        ((congrFun (congrFun same (slot j ⟨i,hi⟩)) k).trans (plane_at v j k ⟨i,hi⟩))
    · rw [Gadget.balanced_past 8 32 _ i (Nat.le_of_not_gt hi),Gadget.balanced_past 8 32 _ i (Nat.le_of_not_gt hi)]
  have cover : p ≤ (2*8)^32 := by decide +kernel
  have f := congrArg (Gadget.decode (Fin.ofNat p (2*8)) 32) eq
  rwa [Gadget.decode_balanced _ _ _ (by decide) cover,
    Gadget.decode_balanced _ _ _ (by decide) cover] at f

theorem inner_eq (same : planes (images s a u) (blocks a) = planes (images s a v) (blocks a))
    (b : Fin (blocks a)) :
    Poly.action (matrix s) (block a u b) 0 = Poly.action (matrix s) (block a v b) 0 := by
  funext k
  rw [← images_at,← images_at]
  let j : Fin (4*blocks a) := ⟨(b.val*1024+k.val)/256,by omega⟩
  let r : Fin 256 := ⟨k.val%256,by omega⟩
  have addr : j.val*256+r.val = b.val*1024+k.val := by dsimp [j,r];omega
  have value := recover_at same j r
  rwa [addr] at value

end Cryptix.CertiAkita.QuadSuccessor.Radix16
