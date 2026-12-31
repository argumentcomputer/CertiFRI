import CryptixProofs.CertiAkita.V7RecoverTensorLimit
import CryptixProofs.CertiAkita.V7MainDrawReceipt
import CryptixProofs.CertiAkita.V7RecoverLayoutValues

/-!
# Round-six recovery at the first accepted shard

The verifier's shape checks supply the message and sample bounds.
The phase immediately following ζ comes from the physical transcript.
The sampler abort event is explicit, and the oracle need not be random.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RecoverTensor

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Physical (Hash State Aborted Reachable)
open LookupDraw (Phase)
open PcsStep (Frame frame)
open DrawPins (Header Shard)

/-- Digest reached by the fifth absorption, before observing the
opening evaluations. -/
def prior (sys : System5) (vk : Digest64) (a : Sponge.Attempt)
    (H : WireHash.Table) (π : Shard) :=
  let t := WireHash.transcriptPart H
  t (MainDraw.zetaKey t sys vk a 0 π)

theorem key_at (sys : System5) (vk : Digest64) (a : Sponge.Attempt)
    (H : WireHash.Table) (π : Shard) (d : Digest64) :
    key (frame sys vk a H 0 π) d = .absorb 6 d
      (valuesBytes (claimValues (openingClaimsPinned sys π 0 0 (a.pinned.getD 0 #[])))) := by
  rw [key,RecoverLayout.frame_values]

structure Receipt (f : Frame) (sys : System5) (d : Digest64) : Prop where
  layout : RecoverLayout.Bounds f sys
  prior_phase : Phase (T f) f.state 5 d ByteArray.empty
  absorbed : Physical.absorbKey (before f).inner = key f d
  fits : (Physical.initialized (key f d)).2.size ≤ RecoverLayout.cap sys
  finish : Phase (T f) (sched f).2 6 (T f (key f d)) ByteArray.empty
  schedule : project? f.params f.shape (extend (first1280 (stream f d))) = some f.draws.schedule
  tensor : f.tensor = model f.params f.shape (extend (first1280 (stream f d)))

theorem of_layout {f : Frame} {sys : System5} {d : Digest64}
    (layout : RecoverLayout.Bounds f sys) (phase : Phase (T f) f.state 5 d ByteArray.empty)
    (safe : ¬ Aborted (T f)) : Receipt f sys d :=
  ⟨layout,phase,absorb_key phase safe,layout.address 6 d,
    after_tensor phase safe layout.positive layout.tensor,
    finite_schedule phase safe layout.positive layout.tensorCap,
    finite_model phase safe layout.positive layout.tensorCap⟩

variable {sys : System5} {b : BatchBounds} {vk : Digest64} {a : Sponge.Attempt}
    {H : WireHash.Table} {hdr : Header} {π : Shard}

theorem sampled (fixed : FixedKey.check sys b = true)
    (yes : WireHash.execute sys vk a H = true)
    (hh : a.batch.preamble.headers[0]? = some hdr) (hp : a.batch.proofs[0]? = some π)
    (safe : ¬ Aborted (WireHash.transcriptPart H)) :
    Receipt (frame sys vk a H 0 π) sys (prior sys vk a H π) :=
  of_layout (RecoverLayout.sizes (FixedKey.facts _ _ fixed).fixed yes hh hp)
    (MainDraw.sampled fixed yes safe hh hp).final safe

theorem capped (fixed : FixedKey.check (Profile.capped sys) b = true)
    (yes : WireHash.execute (Profile.capped sys) vk a H = true)
    (hh : a.batch.preamble.headers[0]? = some hdr) (hp : a.batch.proofs[0]? = some π)
    (safe : ¬ Aborted (WireHash.transcriptPart H)) :
    let s := Profile.capped sys
    Receipt (frame s vk a H 0 π) s (prior s vk a H π) :=
  sampled fixed yes hh hp safe

end Cryptix.CertiAkita.V7.RecoverTensor
