import CryptixProofs.CertiAkita.V7RecoverLayoutRead
import CryptixProofs.CertiAkita.V7MainDrawSize
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinned133

/-!
# Uniform cap for the pinned PCS value message

Each active circuit opens three main, two stage-two and one
quotient point. The optional preprocessed batch adds at most three
points per circuit. These bounds apply across all heights together.
The cap accounts for the 72-byte physical absorption header.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RecoverLayout

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open DrawPins (Header Shard)
open PcsStep (Frame frame)

def countCap (s : System5) := 9 * s.circuits.size * maxWidthBound s 5
def cap (s : System5) := 72 + 40 * countCap s
def valueBytes (f : Frame) := Physical.bytes (f.values.toList.map .ext)

theorem bytes_size (f : Frame) : (valueBytes f).size = 40 * f.values.size := by
  rw [valueBytes,MainDraw.ext_list,Array.length_toList]

theorem payload_size (f : Frame) (r : UInt64) (d : Digest64) :
    (Physical.payload (.absorb r d (valueBytes f))).size = 72 + 40 * f.values.size := by
  rw [Physical.absorb_size,bytes_size]

private theorem sum_max {α : Type} (l : List α) (w : α → ℕ) (n : ℕ)
    (le : ∀ x ∈ l, w x ≤ n) : (l.map w).sum ≤ l.length * n := by
  have h := List.sum_le_length_nsmul (l.map w) n (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact le x hx)
  simpa only [List.length_map,smul_eq_mul] using h

private theorem width_le {xs : List ℕ} {n : ℕ} (h : n ∈ xs) : n ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | rest
    · exact le_max_left _ _
    · exact (ih rest).trans (le_max_right _ _)

theorem claims_size (lb : ℕ) (s : ClaimShape) :
    (claimRefs lb s).length ≤ (pointRefs lb s).length * maxWidth s := by
  rw [claimRefs,List.length_map,List.length_zipIdx,List.length_flatMap]
  refine (sum_max _ _ (maxWidth s) ?_).trans (by rw [List.length_zipIdx])
  rintro ⟨p,i⟩ hi
  have mem : p ∈ pointRefs lb s := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi)
  obtain ⟨ms,m,hms,hm,_,hw⟩ := mem_pointRefs mem
  have valid : m ∈ s.flatten := List.mem_flatten.mpr
    ⟨ms,List.mem_of_getElem? hms,List.mem_of_getElem? hm⟩
  simp only [List.length_map,List.length_range,hw]
  exact width_le (List.mem_map_of_mem (f := (·.width)) valid)

theorem point_bound (s : System5) (h : Header) (len : h.active.size ≤ s.circuits.size) :
    (pointRefs s.fri.logBlowup (shape s h)).length ≤ 9 * s.circuits.size := by
  let active := activeIndices h.active
  have le : active.length ≤ s.circuits.size :=
    (List.length_filter_le ..).trans (by rw [List.length_range]; exact len)
  have traces (w : ℕ → ℕ) (k : ℕ) :
      ((traceShapes active h.logDegrees w k).map (·.numPoints)).sum ≤ s.circuits.size * k := by
    refine (sum_max _ _ k ?_).trans (Nat.mul_le_mul_right k ?_)
    · intro m hm
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hm
      exact le_rfl
    · simpa only [traceShapes,List.length_map,List.length_zipIdx] using le
  have fixed : ((fixedShapesPinned s active h.logDegrees).map (·.numPoints)).sum ≤
      s.circuits.size * 3 := by
    refine (sum_max _ _ 3 ?_).trans (Nat.mul_le_mul_right 3 ?_)
    · intro m hm
      obtain ⟨i,_,eq⟩ := List.mem_filterMap.mp hm
      split at eq
      · cases eq
      · split at eq <;> cases eq <;> dsimp only <;> omega
    · exact (List.length_filterMap_le ..).trans List.length_range.le
  have main := traces (fun i => (s.circuits.getD i default).mainWidth) 3
  have lookup := traces (fun i => (s.circuits.getD i default).stage2Width) 2
  have quot := traces (fun i => (s.circuits.getD i default).quotientDegree * 5) 1
  unfold active at fixed main lookup quot
  rw [length_pointRefs_eq,shape,starkShapePinned]
  cases s.preprocessedCommit <;> simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.map_append,List.sum_append] <;> omega

theorem count_le (s : System5) (h : Header) (len : h.active.size ≤ s.circuits.size) :
    count s h ≤ countCap s :=
  (claims_size _ _).trans (Nat.mul_le_mul (point_bound s h len)
    (GoldilocksExt3.maxWidth_starkShapePinned_le s 5 len h.logDegrees))

theorem capped (s : System5) : cap (Profile.capped s) = cap s := rfl

theorem chunk (s : System5) (b : BatchBounds) :
    countCap s ≤ Cryptix.CertiFRI.Qrom.pinnedSpongeChunkMax s b.toBounds 5 32 := by
  unfold countCap Cryptix.CertiFRI.Qrom.pinnedSpongeChunkMax
  omega

end Cryptix.CertiAkita.V7.RecoverLayout
