import CryptixProofs.CertiAkita.V7DrawLabel

/-!
# Physical length bounds independent of acceptance

These bounds need only a preamble satisfying the public size limits.
The round and previous state cost 72 bytes in addition to the pending
observations. The digest count accounts for the actual 64-byte values.
-/

namespace Cryptix.CertiAkita.V7.DrawLabel

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Physical (Sys Obs observed bytes)

open Cryptix.CertiFRI.Qrom (pinnedFirstMsgMax length_batchFirstMessage_le)
open V7Duplex (Attempt)

variable {sys : Sys} {b : BatchBounds} {p : Pre} {n : ℕ}

theorem obs_bound (valid : PreOk sys b.toBounds p) :
    (batchFirstMessage (EF := GoldilocksExt5) sys p).length ≤
      pinnedFirstMsgMax sys b.toBounds := by
  apply length_batchFirstMessage_le sys b.toBounds _ valid.shards
    (fun h mem => ⟨(valid.header h mem).claims,(valid.header h mem).claim_len⟩)
    valid.messages valid.message_len
  intro h mem
  have ok := valid.header h mem
  have le : (activeIndices h.active).length ≤ h.active.size :=
    (List.length_filter_le ..).trans (by rw [List.length_range])
  exact ⟨ok.active,ok.logDegrees.trans_le (le.trans ok.active.le)⟩

theorem pending_bound (vk : Digest64) (valid : PreOk sys b.toBounds p) :
    72 + (pending sys vk p).size ≤ Physical.firstCap sys b := by
  have length := obs_bound valid
  have digs := digestsIn_batchFirstMessage_le (EF := GoldilocksExt5) sys b.toBounds valid.shards
  rw [pending,ByteArray.size_append,Physical.header_size,
    Physical.bytes_exact _ (Physical.no_ext sys p),Physical.firstCap]
  apply le_max_of_le_right
  omega

theorem first_pending_fits (vk : Digest64) (a : Attempt)
    (valid : PreOk sys b.toBounds a.batch.preamble) (capacity : Physical.firstCap sys b ≤ n) :
    (Physical.firstPending sys vk a).size ≤ n-72 := by
  have full := (pending_bound vk valid).trans capacity
  change (pending sys vk a.batch.preamble).size ≤ n-72
  omega

end Cryptix.CertiAkita.V7.DrawLabel
