import CryptixProofs.CertiAkita.V7LookupDraw

/-!
# Exact lookup absorption size and nonempty-byte adapter

The pinned bytes are consumed as one message, with the precise
length delivered by the pin codec. The later message contains exactly
one quintic, the actual β absorbed by the batch challenger.
-/

namespace Cryptix.CertiAkita.V7.LookupDraw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark
open Cryptix.CertiBlake2b.P3Bridge
open Physical (Hash Sys State Key Reachable bytes Aborted challenger)
open V7Duplex (Attempt)

theorem ext_size (x : GoldilocksExt5) : (bytes [.ext x]).size = 40 := by
  rw [bytes,bytes,ByteArray.append_empty,Physical.observed,goldilocksExt5_pushBytes_size,
    ByteArray.size_empty]

variable (H : Hash) (sys : Sys) (vk : Digest64) (a : Attempt)

theorem gamma_size : (Physical.payload (gammaKey H sys vk a)).size = 112 := by
  rw [gammaKey,Physical.absorb_size,ext_size]

theorem beta_size : (Physical.payload (betaKey H sys vk a)).size =
    72 + (bytes (pinnedMessage a.pinned)).size := Physical.absorb_size ..

theorem lookup_size (safe : ¬ Aborted H) (ne : (bytes (pinnedMessage a.pinned)).size ≠ 0) :
    OpeningDraw.read (streamAt H 2 (H (betaKey H sys vk a))) =
      some (shared H sys vk a).1.toModel ∧
    OpeningDraw.read (streamAt H 3 (H (gammaKey H sys vk a))) =
      some (shared H sys vk a).2.1.toModel := by
  apply lookup H sys vk a safe
  intro empty
  exact ne (by rw [empty,bytes,ByteArray.size_empty])

end Cryptix.CertiAkita.V7.LookupDraw
