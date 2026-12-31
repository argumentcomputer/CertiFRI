import CryptixProofs.CertiAkita.V7MainDraw

/-!
# Exact sizes of the physical shard challenge messages

Every active circuit contributes one quintic accumulator to the
constraint challenge. The quotient commitment has fixed length.
The public Merkle row allowance and the minimum cap already suffice
for both encodings, with no extra allowance for these two messages.
-/

namespace Cryptix.CertiAkita.V7.MainDraw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Stark
open Physical (Hash Sys State Key bytes Aborted)
open LookupDraw (shared streamAt Phase gammaKey)
open V7Duplex (Attempt Shard)
open Cryptix.CertiFRI.Exec.Stark (maxWidthBound)

theorem ext_list (xs : List GoldilocksExt5) :
    (bytes (xs.map .ext)).size = 40 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,bytes,ByteArray.size_append,Physical.observed,goldilocksExt5_pushBytes_size,
      ByteArray.size_empty,ih,List.length_cons]
    omega

theorem alpha_length (γ : GoldilocksExt5) (i : ℕ) (π : Shard) :
    (alphaBytes γ i π).size = 112 + 40 * π.intermediateAccumulators.size := by
  rw [alpha_layout,ByteArray.size_append,ByteArray.size_append,ByteArray.size_append,
    observeNat,Physical.base_observation,Physical.digest_observation,ext_list,Array.length_toList,
    Physical.observed,goldilocksExt5_pushBytes_size,ByteArray.size_empty]
  omega

theorem zeta_length (π : Shard) : (zetaBytes π).size = 64 := by
  rw [zetaBytes,bytes,bytes,ByteArray.append_empty,Physical.digest_observation]

theorem alpha_size (T : Hash) (sys : Sys) (vk : Digest64) (a : Attempt) (i : ℕ) (π : Shard) :
    (Physical.payload (alphaKey T sys vk a i π)).size =
      184 + 40 * π.intermediateAccumulators.size := by
  rw [alphaKey,Physical.absorb_size,alpha_length,←Nat.add_assoc]

theorem zeta_size (T : Hash) (sys : Sys) (vk : Digest64) (a : Attempt) (i : ℕ) (π : Shard) :
    (Physical.payload (zetaKey T sys vk a i π)).size = 136 := by
  rw [zetaKey,Physical.absorb_size,zeta_length]

theorem active_count {sys : Sys} {π : Shard} (ok : shapeOk sys π = true) :
    π.intermediateAccumulators.size = (activeIndices π.active).length ∧
      π.intermediateAccumulators.size ≤ sys.circuits.size := by
  simp only [shapeOk,Bool.and_eq_true,beq_iff_eq] at ok
  have exactCount : π.intermediateAccumulators.size = (activeIndices π.active).length :=
    ok.1.1.2
  have width : π.active.size = sys.circuits.size := ok.1.1.1.1.1.1.1.1.1.1.2
  refine ⟨exactCount,?_⟩
  rw [exactCount,activeIndices]
  exact (List.length_filter_le ..).trans (by rw [List.length_range,width])

private theorem quotient_width (sys : Sys) (h : 0 < sys.circuits.size) : 5 ≤ maxWidthBound sys 5 := by
  unfold maxWidthBound
  cases e : sys.circuits.toList with
  | nil =>
    have size := congrArg List.length e
    rw [Array.length_toList,List.length_nil] at size
    omega
  | cons c cs =>
    have one : 1 ≤ c.quotientDegree :=
      le_trans (by omega : 1 ≤ max c.maxConstraintDegree 2 - 1) (Nat.le_nextPowerOfTwo _)
    have dim : 5 ≤ c.quotientDegree * 5 := by omega
    rw [List.map_cons,List.foldr_cons]
    exact dim.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))

theorem row_lower (sys : Sys) : sys.circuits.size * 5 ≤ Sponge.rows sys := by
  by_cases pos : 0 < sys.circuits.size
  · exact (Nat.mul_le_mul_left _ (quotient_width sys pos)).trans (le_max_left _ _)
  · have zero : sys.circuits.size = 0 := by omega
    rw [zero,Nat.zero_mul]
    exact Nat.zero_le _

theorem room (sys : Sys) (extra : ℕ) :
    184 + 40 * sys.circuits.size ≤ WireHash.limit sys extra := by
  have min := WireHash.enough sys extra
  have tree : 40 * Sponge.rows sys + 1 ≤ WireHash.limit sys extra :=
    (le_max_left _ _).trans (le_max_right _ _)
  have width := row_lower sys
  omega

theorem fits (T : Hash) (sys : Sys) (vk : Digest64) (a : Attempt) (i : ℕ) (π : Shard)
    (extra : ℕ) (ok : shapeOk sys π = true) :
    (Physical.initialized (alphaKey T sys vk a i π)).2.size ≤ WireHash.limit sys extra ∧
    (Physical.initialized (zetaKey T sys vk a i π)).2.size ≤ WireHash.limit sys extra := by
  simp only [Physical.initialized,alpha_size,zeta_size]
  exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left 40 (active_count ok).2) 184).trans
      (room sys extra), (le_trans (by decide) (WireHash.enough sys extra))⟩

end Cryptix.CertiAkita.V7.MainDraw
