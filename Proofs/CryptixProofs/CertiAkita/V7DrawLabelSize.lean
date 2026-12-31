import CryptixProofs.CertiAkita.V7DrawLabelPolicy

/-!
# Exact first-draw sizes for an eighteen-word v7 claim

All circuits contribute an activation word and seven shape words.
Only active circuits contribute degree words. A fixed commitment, if
present, costs one additional 64-byte digest. The physical batch body
following this first message remains separate.
-/

namespace Cryptix.CertiAkita.V7.DrawLabel

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Physical (Sys Obs observed bytes)

private theorem shape_size (sys : Sys) :
    (bytes (shapeMessage sys)).size = 8 + 56 * sys.circuits.size := by
  rw [shapeMessage,bytes,ByteArray.size_append,observeNat,Physical.base_observation,
    ← Array.length_toList (xs := sys.circuits)]
  induction sys.circuits.toList with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,bytes_append,ByteArray.size_append,List.length_cons]
    simp only [observeNat] at ih
    simp only [observeNat,bytes,ByteArray.size_append,
      Physical.base_observation,ByteArray.size_empty]
    omega

def fixedSize (sys : Sys) := if sys.preprocessedCommit.isSome then 64 else 0

theorem front_size (sys : Sys) (vk : Digest64) :
    (front sys vk).size = 104 + 56*sys.circuits.size + fixedSize sys := by
  rw [front,ByteArray.size_append,Physical.header_size,bytes_append,ByteArray.size_append,
    bytes_append,ByteArray.size_append,shape_size]
  cases present : sys.preprocessedCommit <;>
    simp only [fixedSize,fixedMessage,present,Option.isSome_none,Option.isSome_some,
      Bool.false_eq_true,ite_false,ite_true,bytes,ByteArray.size_append,Physical.digest_observation,
      observeNat,Physical.base_observation,ByteArray.size_empty] <;> omega

private theorem length_many {T : Type} (g : T → List UInt8) (len : ∀ x, (g x).length = 8)
    (xs : Array T) : (encMany g xs).length = 8 * xs.size := by
  rw [encMany,← Array.length_toList (xs := xs)]
  induction xs.toList with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,len,ih,List.length_cons]
    omega

theorem suffix_size {h : Header} {row : Array Goldilocks} (cs : h.claims = #[row])
    (len : row.size = 18) :
    (suffix h #[]).length = 240 + 8*h.active.size + 8*h.logDegrees.size := by
  have claim : (encClaims #[row]).length = 160 := by
    change (encU64 1 ++ (encVec encFelt row ++ [])).length = 160
    rw [List.append_nil,encVec,List.length_append,List.length_append,
      length_many encFelt (fun _ => rfl),len]
    rfl
  rw [suffix,cs,List.length_append,List.length_append,List.length_append,
    List.length_append,claim,encVec,List.length_append,
    length_many activeWord (fun _ => rfl),length_many encU64 (fun _ => rfl)]
  rw [show (Prefix.words h.stage1Commit).length = 64 from rfl,
    show (encU64 h.logDegrees.size).length = 8 from rfl,
    show (encMessages #[]).length = 8 from rfl]
  omega

theorem exact_size {sys : Sys} {h : Header} (vk previous : Digest64)
    (ok : Fits sys h #[]) {row : Array Goldilocks}
    (cs : h.claims = #[row]) (len : row.size = 18) :
    (Physical.payload (.absorb 1 previous (pending sys vk ⟨#[h],#[]⟩))).size =
      416 + 64*sys.circuits.size + 8*h.logDegrees.size + fixedSize sys := by
  rw [Physical.absorb_size,layout vk ok,ByteArray.size_append,
    front_size,show (ByteArray.mk (suffix h #[]).toArray).size = (suffix h #[]).length
      by rw [ByteArray.size,List.size_toArray],suffix_size cs len,ok.active]
  omega

theorem dynamic_size {sys : Sys} {h : Header} (vk previous : Digest64)
    (ok : Fits sys h #[]) {row : Array Goldilocks}
    (cs : h.claims = #[row]) (len : row.size = 18)
    (count : sys.circuits.size = 62) (fixed : sys.preprocessedCommit.isSome = true) :
    (Physical.payload (.absorb 1 previous (pending sys vk ⟨#[h],#[]⟩))).size =
      4448 + 8*h.logDegrees.size := by
  rw [exact_size vk previous ok cs len,count,fixedSize,ite_eq_left fixed]
  omega

end Cryptix.CertiAkita.V7.DrawLabel
