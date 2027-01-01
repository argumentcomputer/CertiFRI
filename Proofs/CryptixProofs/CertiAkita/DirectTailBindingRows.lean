import CryptixProofs.CertiAkita.DirectTailReadout

/-!
# Coefficient bounds for the packed-tail commitment

Every live input has the weak signed bound supplied by the readout.
An omitted cell is zero. Decomposing an image in radix 65536 gives
the asymmetric interval from -32768 to 32767. The two final maps
use negative binary digits. These bounds concern differences between
two supplied openings with the same public setup.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (F scalar)
open QuadSuccessor (Columns RowConflict balanced_iff negativeBit_iff main_difference bit_difference)

def expanded (a : Profile) (s u : Array F) : Columns 256 (8*commitRows a) :=
  QuadMatrixCommit.digits (commitImages a s u) 256 (commitRows a) 0

def firstBits (a : Profile) (s u : Array F) : Columns 32 1024 :=
  QuadCompress.digits 32 1024 (commitRow a s u)

def secondBits (a : Profile) (s u : Array F) : Columns 16 256 :=
  QuadCompress.digits 16 256 (QuadCompress.first s (commitRow a s u))

variable {a : Profile} {s u v : Array F} {cm : Image}

theorem weak_at (weak : Sum.Weak u) (i : ℕ) : Sum.magnitude u i ≤ 2^53-1 := by
  by_cases live : i < u.size
  · exact weak i live
  · rw [Sum.magnitude,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega),
      Option.getD_none,QuadField.scalar_zero,ZMod.valMinAbs_zero,Int.natAbs_zero]
    exact Nat.zero_le _

theorem commit_difference (hu : Sum.Weak u) (hv : Sum.Weak v)
    (b : ℕ) (i k : Fin 256) :
    (scalar (commitBlock u b i k) - scalar (commitBlock v b i k)).valMinAbs.natAbs ≤
      2*(2^53-1) := by
  apply QuadSuccessor.diff_le (by decide +kernel)
  let j := (b*256+i.val)*256+k.val
  have x := weak_at hu j
  have y := weak_at hv j
  change ((scalar (u.getD j 0)).valMinAbs - (scalar (v.getD j 0)).valMinAbs).natAbs ≤ _
  unfold Sum.magnitude at x y
  omega

theorem different_block (lu : u.size = active a) (lv : v.size = active a) (ne : u ≠ v) :
    ∃ b : Fin (commitRows a), commitBlock u b.val ≠ commitBlock v b.val := by
  by_cases diff : ∃ (b : Fin (commitRows a)) (i k : Fin 256),
      commitBlock u b.val i k ≠ commitBlock v b.val i k
  · obtain ⟨b,i,k,h⟩ := diff
    exact ⟨b,fun same => h (congrFun (congrFun same i) k)⟩
  apply False.elim
  apply ne
  apply Array.ext (lu.trans lv.symm)
  intro t ht ht'
  have room := (commit_shape a).2.2.1
  rw [← (commit_shape a).2.1] at room
  let b : Fin (commitRows a) := ⟨t/65536,by omega⟩
  let i : Fin 256 := ⟨t/256%256,by omega⟩
  let k : Fin 256 := ⟨t%256,by omega⟩
  have eq : commitBlock u b.val i k = commitBlock v b.val i k :=
    Decidable.byContradiction fun bad => diff ⟨b,i,k,bad⟩
  have idx : (b.val*256+i.val)*256+k.val = t := by dsimp only [b,i,k];omega
  rw [commitBlock,commitBlock,idx,← Array.getElem_eq_getD (h:=ht),
    ← Array.getElem_eq_getD (h:=ht')] at eq
  exact eq

theorem expanded_same (eq : expanded a s u = expanded a s v)
    (b : Fin (commitRows a)) (k : Fin 256) :
    Poly.action (QuadCompress.matrix s 256 256) (commitBlock u b.val) 0 k =
    Poly.action (QuadCompress.matrix s 256 256) (commitBlock v b.val) 0 k := by
  have hit := QuadMatrixCommit.digits_value eq b k
  rwa [Nat.zero_add,commitImages_at,commitImages_at] at hit

theorem expanded_conflict (diff : expanded a s u ≠ expanded a s v)
    (same : commitRow a s u = commitRow a s v) :
    RowConflict (QuadCompress.matrix s 256 (8*commitRows a))
      (expanded a s u) (expanded a s v) 65535 := by
  unfold QuadCompress.matrix
  rw [← QuadMatrixCommit.matrix_eq]
  refine ⟨diff,?_,main_difference ?_ ?_⟩
  · funext k
    exact (commitRow_at a s u k).symm.trans
      ((congrArg (fun row : Vector F 256 => row.get k) same).trans (commitRow_at a s v k))
  · exact fun j k => (balanced_iff _).mpr (QuadMatrixCommit.digits_bound _ 0 j k)
  · exact fun j k => (balanced_iff _).mpr (QuadMatrixCommit.digits_bound _ 0 j k)

theorem binary_conflict {m d n : ℕ} [NeZero m] {x y : Vector F m}
    (shape : n*d = 128*m) (diff : x ≠ y)
    (same : QuadCompress.row s d n x = QuadCompress.row s d n y) :
    RowConflict (QuadCompress.matrix s d n)
      (QuadCompress.digits d n x) (QuadCompress.digits d n y) 1 := by
  refine ⟨fun eq => diff (QuadCompress.digits_injective shape eq),?_,bit_difference ?_ ?_⟩
  · funext k
    exact (QuadCompress.row_action s n x k).symm.trans
      ((congrArg (fun row : Vector F d => row.get k) same).trans (QuadCompress.row_action s n y k))
  · exact fun j k => (negativeBit_iff _).mpr (QuadCompress.digits_mem x j k)
  · exact fun j k => (negativeBit_iff _).mpr (QuadCompress.digits_mem y j k)

end Cryptix.CertiAkita.Direct.Tail.Replay
