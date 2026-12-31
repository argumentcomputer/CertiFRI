import CryptixProofs.CertiAkita.V7RecoverLayout

/-!
# The ordered opening values do not depend on the point labels

Even on malformed input the executable matrix constructor zips
two lists. Only the shorter length and the rows survive projection.
Thus changing the pin or evaluation point leaves the absorbed array
unchanged, for a fixed proof and fixed pin arrays.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RecoverLayout

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open DrawPins (Header Shard)
open PcsStep (Frame frame)

theorem matrix_values (k : ℕ) (xs : List GoldilocksExt5) (rows : Array (Array GoldilocksExt5)) :
    (matrixOpening k xs rows).points.toList.flatMap (·.values.toList) =
      (rows.toList.take xs.length).flatMap Array.toList := by
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  refine List.ext_getElem (by simp [matrixOpening]) ?_
  intro i h₁ h₂
  simp [matrixOpening]

theorem values_congr (s : System5) (π : Shard) (z ζ z' ζ' : GoldilocksExt5)
    (pins : Array (Array GoldilocksExt5)) :
    claimValues (openingClaimsPinned s π ζ z pins) =
      claimValues (openingClaimsPinned s π ζ' z' pins) := by
  unfold claimValues openingClaimsPinned
  apply congrArg List.toArray
  simp only [Array.toList_append,List.flatMap_append]
  apply congrArg₂ List.append
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_map,
      matrix_values,List.length_cons,List.length_nil]
  · cases s.preprocessedCommit with
    | none => rfl
    | some d =>
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [List.flatMap_def,List.flatMap_def,List.map_filterMap,List.map_filterMap]
      apply congrArg List.flatten
      apply congrArg (fun f => List.filterMap f (List.range s.circuits.size))
      funext ci
      split
      · rfl
      · cases (activeIndices π.active).idxOf? ci <;>
          simp only [Option.map_some,matrix_values,List.length_cons,List.length_nil]

theorem value_eq (s : System5) (π : Shard) (z ζ : GoldilocksExt5)
    (pins : Array (Array GoldilocksExt5)) :
    claimValues (openingClaimsPinned s π ζ z pins) =
      claimValues (openingClaimsPinned s π 0 0 pins) :=
  values_congr s π z ζ 0 0 pins

theorem frame_values (s : System5) (vk : Digest64) (a : V7.Sponge.Attempt)
    (H : WireHash.Table) (i : ℕ) (π : Shard) :
    (frame s vk a H i π).values =
      claimValues (openingClaimsPinned s π 0 0 (a.pinned.getD i #[])) :=
  value_eq s π (DrawPins.first s vk a H) (DrawPins.main s vk a H i π).zeta _

theorem frame_bytes (s : System5) (vk : Digest64) (a : V7.Sponge.Attempt)
    (H : WireHash.Table) (i : ℕ) (π : Shard) :
    valueBytes (frame s vk a H i π) =
      Physical.bytes ((claimValues (openingClaimsPinned s π 0 0
        (a.pinned.getD i #[]))).toList.map .ext) := by
  rw [valueBytes,frame_values]

end Cryptix.CertiAkita.V7.RecoverLayout
