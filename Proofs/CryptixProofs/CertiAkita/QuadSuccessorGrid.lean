import Cryptix.CertiAkita.QuadSuccessorCommit
import CryptixProofs.CertiAkita.QuadSuccessorBinding

/-!
# Addressing the one-digit commitment

The seven segments are one active prefix of signed digits. The reader
enforces the smaller alphabet on the compression suffix. The remaining
addresses in the 256-block grid have the unique value zero.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)

namespace Next

variable {a : Profile} {x y : Witness a} {s u v : Array F} {cm : Row}

theorem commit_iff :
    commit? s a v = some cm ↔
      s.size = a.capacity ∧ (∃ x, read? a v = some x) ∧ commit s a v = cm := by
  by_cases h : s.size = a.capacity <;> cases r : read? a v <;> simp [commit?,h,r]

theorem balanced_at (ok : read? a v = some x) (i : ℕ) : balanced (v.getD i 0) = true := by
  by_cases live : i < v.size
  · rw [← Array.getElem_eq_getD (h:=live)]
    unfold read? at ok
    split at ok
    · next yes =>
      rw [Bool.and_eq_true,Bool.and_eq_true,Array.all_iff_forall,Array.all_iff_forall] at yes
      by_cases early : i < binaryStart a
      · exact yes.1.2 i live ⟨by omega,early⟩
      · rcases (negativeBit_iff _).mp (yes.2 i live ⟨by omega,live⟩) with e|e <;>
          rw [e] <;> decide +kernel
    · contradiction
  · rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega),Option.getD_none]
    decide +kernel

theorem block_ranged (ok : read? a v = some x) (b : Fin 256) :
    Each balanced (block a v b) :=
  fun _ _ => balanced_at ok _

theorem block_at (ok : read? a v = some x) (b : Fin 256) (j : Fin (positions a)) (k : Fin 1024) :
    block a v b j k = pad a v (Fin.cast (shape a).1
      (QuadMatrixCommit.grid (positions a) 256 ((b,j),k))) := by
  rw [read_padded ok,Fin.val_cast,QuadMatrixCommit.grid_index,block,((read_iff ..).mp ok).1]

theorem block_injective (hu : read? a u = some x) (hv : read? a v = some y)
    (same : ∀ b, block a u b = block a v b) : u = v := by
  have lu : u.size = active a := ((read_iff ..).mp hu).1 ▸ pack_size x
  have lv : v.size = active a := ((read_iff ..).mp hv).1 ▸ pack_size y
  apply Array.ext (lu.trans lv.symm)
  intro i h k
  have fit : i < 256*positions a*1024 := by
    rw [(shape a).1]
    exact (h.trans_eq lu).trans (geometry a).2.2.1
  obtain ⟨⟨⟨b,j⟩,r⟩,eq⟩ := (QuadMatrixCommit.grid (positions a) 256).surjective ⟨i,fit⟩
  have addr := congrArg Fin.val eq
  rw [QuadMatrixCommit.grid_index] at addr
  have entry := congrFun (congrFun (same b) j) r
  rw [block,block,addr,← Array.getElem_eq_getD (h:=h),← Array.getElem_eq_getD (h:=k)] at entry
  exact entry

theorem images_size (s : Array F) (a : Profile) (v : Array F) :
    (images s a v).size = 256*1024 := Vector.size_toArray _

theorem images_at (s : Array F) (a : Profile) (v : Array F) (b : Fin 256) (k : Fin 1024) :
    (images s a v).getD (b.val*1024+k.val) 0 = Poly.action (matrix s a) (block a v b) 0 k := by
  have lt : b.val*1024+k.val < (images s a v).size := by rw [images_size];omega
  rw [← Array.getElem_eq_getD (h:=lt)]
  simp only [images,Vector.getElem_toArray,Vector.getElem_flatten,Vector.getElem_ofFn,
    show (b.val*1024+k.val)/1024 = b.val by omega,
    show (b.val*1024+k.val)%1024 = k.val by omega]
  exact Poly.Packed.row_correct _ _ 0 k

end Next
end Cryptix.CertiAkita.QuadSuccessor
