import CryptixProofs.CertiAkita.V7MainDrawSize

/-!
# Ordered-draw receipts for the sampled v7 verifier

The accepted header/proof pairing supplies the shape check. Positive
main widths and the active shard imply a nonempty pinned observation.
For a singleton batch the receipt necessarily belongs to shard zero.
-/

namespace Cryptix.CertiAkita.V7.MainDraw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Stark
open Physical (Hash Sys State Key bytes Aborted)
open LookupDraw (shared streamAt Phase gammaKey)
open V7Duplex (Attempt Shard)

variable {sys : Sys} {vk : Digest64} {a : Attempt} {H : WireHash.Table} {b : BatchBounds}

structure Receipt (sys : Sys) (vk : Digest64) (a : Attempt) (H : WireHash.Table)
    (i : ℕ) (π : Shard) : Prop where
  alpha :
    let T := WireHash.transcriptPart H
    OpeningDraw.read41 (OpeningDraw.short (streamAt T 4 (T (alphaKey T sys vk a i π)))) =
      some (DrawPins.main sys vk a H i π).alpha.toModel
  zeta :
    let T := WireHash.transcriptPart H
    OpeningDraw.read41 (OpeningDraw.short (streamAt T 5 (T (zetaKey T sys vk a i π)))) =
      some (DrawPins.main sys vk a H i π).zeta.toModel
  final :
    let T := WireHash.transcriptPart H
    Phase T (DrawPins.main sys vk a H i π).state 5 (T (zetaKey T sys vk a i π)) ByteArray.empty
  sizes (extra : ℕ) :
    let T := WireHash.transcriptPart H
    (Physical.initialized (alphaKey T sys vk a i π)).2.size ≤ WireHash.limit sys extra ∧
    (Physical.initialized (zetaKey T sys vk a i π)).2.size ≤ WireHash.limit sys extra

variable (key : FixedKey.check sys b = true) (accepted : WireHash.execute sys vk a H = true)
    (safe : ¬ Aborted (WireHash.transcriptPart H))
include key accepted safe

theorem receipt (i : ℕ) {π : Shard} (shape : shapeOk sys π = true) :
    Receipt sys vk a H i π := by
  have ne := DrawPins.sampled_nonempty key accepted
  obtain ⟨α,ζ⟩ := draws41 sys vk a H i π safe ne
  exact ⟨α,ζ,wire_phase sys vk a H i π safe ne,
    fun extra => fits (WireHash.transcriptPart H) sys vk a i π extra shape⟩

theorem sampled {i : ℕ} {hdr : DrawPins.Header} {π : Shard}
    (head : a.batch.preamble.headers[i]? = some hdr)
    (proof : a.batch.proofs[i]? = some π) :
    Receipt sys vk a H i π :=
  receipt key accepted safe i ((DrawPins.sampled_checks accepted).2.2.1 i hdr π head proof).1

theorem paired {P : ℕ → DrawPins.Header → Shard → Prop}
    (event : DrawPins.AtShard sys vk a H P) :
    DrawPins.AtShard sys vk a H (fun i hdr π => P i hdr π ∧ Receipt sys vk a H i π) := by
  obtain ⟨i,hdr,π,hh,hp,shape,active,commit,degrees,claims,hit⟩ := event
  exact ⟨i,hdr,π,hh,hp,shape,active,commit,degrees,claims,hit,receipt key accepted safe i shape⟩

theorem singleton (one : a.batch.preamble.headers.size = 1) :
    ∃ (hdr : DrawPins.Header) (π : Shard),
      a.batch.preamble.headers = #[hdr] ∧ a.batch.proofs = #[π] ∧
      Receipt sys vk a H 0 π := by
  have equal := (DrawPins.sampled_checks accepted).1
  obtain ⟨hdr,h⟩ := Array.size_eq_one_iff.mp one
  obtain ⟨π,p⟩ := Array.size_eq_one_iff.mp (equal.symm.trans one)
  exact ⟨hdr,π,h,p,sampled key accepted safe (hdr := hdr) (by rw [h];rfl) (by rw [p];rfl)⟩

end Cryptix.CertiAkita.V7.MainDraw
