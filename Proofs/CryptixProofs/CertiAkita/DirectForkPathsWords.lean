import Cryptix.CertiAkita.DirectForkPaths
import CryptixProofs.CertiAkita.DirectForkDecode
import CryptixProofs.CertiAkita.DirectTailDecode
import CryptixProofs.CertiAkita.DirectTailScalarCommit

/-!
# The exact physical cells checked for canonicality

The main array has one 1024-coefficient image per live block. The
32 radix planes within each quarter precede the next quarter. The
binary positions use the full incoming row width as their bit stride.
-/

namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (F K L p scalar)
open QuadSuccessor (Columns load decodeBits)
open QuadSuccessor.Radix16 (planes)
open Direct.Tail (blocks blockProduct liveImages liveImages_size liveImages_at)
open Direct.Tail.Rows (pathF decodedT offset)
open Product (cell power_at)
open Product.Fold (imageSlice imageWithin assembleT_apply)

theorem sameColumns_iff {d n : ℕ} (x y : Columns d n) : sameColumns x y = true ↔ x = y := by
  simp [sameColumns,List.all_eq_true]
  exact ⟨fun eq => funext fun i => funext (eq i),fun eq => eq ▸ fun _ _ => rfl⟩

def normal (a : Profile) (u : Array F) : Bool :=
  normalPath (blocks a) (pathF a u) (imageWords a u)
    (bitWords u (offset a+0) 256) (bitWords u (offset a+65536) 32)

structure Normal (a : Profile) (u : Array F) : Prop where
  main : (pathF a u).main = planes (imageWords a u) (blocks a)
  first : (pathF a u).first = QuadCompress.digits 32 1024 (bitWords u (offset a+0) 256)
  second : (pathF a u).second =
    QuadCompress.digits 16 256 (bitWords u (offset a+65536) 32)

theorem normal_iff (a : Profile) (u : Array F) : normal a u = true ↔ Normal a u := by
  simp only [normal,normalPath,Bool.and_eq_true,sameColumns_iff]
  exact ⟨fun h => ⟨h.2,h.1.1,h.1.2⟩,fun h => ⟨⟨h.first,h.second⟩,h.main⟩⟩

theorem bitWords_eq {n d m : ℕ} (shape : n*d = 128*m) (u : Array F) (start : ℕ)
    (j : Fin m) :
    scalar ((bitWords u start m).get j) = decodeBits shape (load u start) j := by
  rw [bitWords,QuadProduct.get_vector,scalar_decode,QuadField.scalar_nat,Nat.cast_ofNat,
    decodeBits]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [load,Nat.add_assoc,Nat.add_assoc,QuadCompress.position_val]

theorem imageValue_eq (a : Profile) (u : Array F) (b : Fin (blocks a)) (j : Fin 1024) :
    algebraMap K L (scalar (imageValue a u (b.val*1024+j.val))) = decodedT a u b.val j := by
  rw [imageValue,scalar_decode,QuadField.scalar_nat,Nat.cast_ofNat,map_sum,
    decodedT,assembleT_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  have pos : (imageStart a+32*((b.val*1024+j.val)/256)+k.val)*256+
      (b.val*1024+j.val)%256 =
      (1024+16*blocks a+4*32*b.val+32*(imageSlice j).val+k.val)*256+
        (imageWithin j).val := by
    dsimp only [imageStart,imageSlice,imageWithin]
    omega
  rw [pos,cell,power_at _ k.isLt,Reduction.Projection.scalar,QuadField.model_embed,
    QuadField.scalar_nat,Nat.cast_ofNat,map_mul,map_pow,map_ofNat]

theorem imageWords_size (a : Profile) (u : Array F) :
    (imageWords a u).size = blocks a*1024 := Array.size_ofFn

theorem imageWords_eq (a : Profile) (s u v : Array F)
    (same : ∀ b : Fin (blocks a), ∀ j : Fin 1024,
      decodedT a u b.val j = algebraMap K L (scalar (blockProduct s v b.val j))) :
    imageWords a u = liveImages a s v := by
  apply Array.ext ((imageWords_size a u).trans (liveImages_size a s v).symm)
  intro i hi hv
  have room := hi.trans_eq (imageWords_size a u)
  let b : Fin (blocks a) := ⟨i/1024,by omega⟩
  let j : Fin 1024 := ⟨i%1024,by omega⟩
  have idx : b.val*1024+j.val = i := by dsimp only [b,j];omega
  have eq := QuadField.scalar_injective ((algebraMap K L).injective
    ((imageValue_eq a u b j).trans (same b j)))
  rw [← liveImages_at a s v b j,idx,← Array.getElem_eq_getD (h:=hv)] at eq
  unfold imageWords at hi ⊢
  rw [Array.getElem_ofFn]
  exact eq

end Cryptix.CertiAkita.Direct.Fork
