import CryptixProofs.CertiAkita.V7PhysicalSize

/-!
# Message-cap certificate for the accepted v7 preamble

These upper bounds apply to every physical oracle, including BLAKE2b.
The numerical specialization uses the declared limits of the source
key check and the circuit count. It does not assert that a particular
batch was produced or accepted.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.Merkle.Blake2b8Way
open V7Duplex (Attempt)
open OracleReplay (trace)

def firstCap (sys : Sys) (b : BatchBounds) :=
  max 161 (160 + 8*pinnedFirstMsgMax sys b.toBounds + 56*(b.toBounds.shards+1))

variable {sys : Sys} {b : BatchBounds} {vk : Digest64} {cap : ℕ}
    {claims : Array (Array Goldilocks)} {a : Attempt} (H : Hash)

theorem receipt_fits (receipt : Profile.Receipt sys b vk claims a)
    (large : max 161 (160 + 64*pinnedFirstMsgMax sys b.toBounds) ≤ cap) :
    ∀ k y, (k,y) ∈ trace H (firstProgram sys vk a) → (initialized k).2.size ≤ cap := by
  obtain ⟨seed,msg⟩ := max_le_iff.mp large
  apply (first_fits H sys vk a seed).mpr
  have length := first_length receipt
  exact (Nat.add_le_add_left ((bytes_bound _).trans (Nat.mul_le_mul_left _ length)) 160).trans msg

theorem receipt_tight (receipt : Profile.Receipt sys b vk claims a) (large : firstCap sys b ≤ cap) :
    ∀ k y, (k,y) ∈ trace H (firstProgram sys vk a) → (initialized k).2.size ≤ cap := by
  obtain ⟨seed,msg⟩ := max_le_iff.mp large
  apply (first_fits H sys vk a seed).mpr
  rw [Nat.add_assoc] at msg
  exact (Nat.add_le_add_left (first_bytes receipt) 160).trans msg

theorem capped_program (sys : Sys) (vk : Digest64) (a : Attempt) :
    firstProgram (Profile.capped sys) vk a = firstProgram sys vk a := by
  have first : batchFirstMessage (EF := GoldilocksExt5) (Profile.capped sys) a.batch.preamble =
      batchFirstMessage sys a.batch.preamble := rfl
  have fri : (Profile.capped sys).fri = sys.fri := rfl
  simp only [firstProgram,staged,V7Duplex.zInput,first,fri]

theorem capped_fits (receipt : Profile.Receipt sys b vk claims a) (large : firstCap sys b ≤ cap) :
    ∀ k y, (k,y) ∈ trace H (firstProgram (Profile.capped sys) vk a) →
      (initialized k).2.size ≤ cap := by
  rw [capped_program]
  exact receipt_tight H receipt large

def dynamicBounds : BatchBounds := ⟨1,1,0,18,2^30,2^29⟩

theorem dynamic_size (count : sys.circuits.size = 62) :
    pinnedFirstMsgMax sys dynamicBounds.toBounds = 584 ∧
      max 161 (160 + 64*pinnedFirstMsgMax sys dynamicBounds.toBounds) = 37536 ∧
      firstCap sys dynamicBounds = 4944 := by
  rw [firstCap,pinnedFirstMsgMax,count]
  decide

theorem dynamic_fits (count : sys.circuits.size = 62)
    (receipt : Profile.Receipt sys dynamicBounds vk claims a) (large : 4944 ≤ cap) :
    ∀ k y, (k,y) ∈ trace H (firstProgram (Profile.capped sys) vk a) →
      (initialized k).2.size ≤ cap :=
  capped_fits H receipt ((dynamic_size count).2.2.trans_le large)

end Cryptix.CertiAkita.V7.Physical
