import Cryptix.CertiAkita.V7System
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedBatch
import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model

/-!
# Fixed-key premises for the pinned v7 batch soundness theorem

The layout decodes the original first message and the shard index at
the field bound determined by the key and batch bounds. Both decoders
use injectivity below the Goldilocks characteristic. No restriction
on the attempted proof is added to the original preamble conditions.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.FixedKey

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt5

variable (sys : System Goldilocks Digest64) (B : BatchBounds)

def variant : Variant Goldilocks GoldilocksExt5 Digest64 :=
  batchVariant sys B.toBounds (Admissible.boundsMax sys B)

theorem bounds : BoundsLE sys B.toBounds (Admissible.boundsMax sys B) := by
  obtain ⟨size,degree,shards,claims,messages,len⟩ := Admissible.le_boundsMax sys B
  exact ⟨size,degree,shards,claims,messages,len⟩

structure Facts : Prop where
  dec0 : ∀ {p : BatchPreamble Goldilocks Digest64}, PreOk sys B.toBounds p →
    (variant sys B).dec0 (batchFirstMessage sys p) = some p
  shard : ∀ (γ : GoldilocksExt5) {i : ℕ}, i < B.shards →
    ∀ rest : RawMsg Goldilocks GoldilocksExt5 Digest64,
      (variant sys B).shard (.ext γ :: observeNat i :: rest) = i
  plain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain
  main : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth
  fixed : sys.FixedOk
  height : sys.HeightOk

theorem facts (passed : check sys B = true) : Facts sys B := by
  obtain ⟨adm,main,lt⟩ := (check_iff sys B).mp passed
  obtain ⟨fixed,height,plain⟩ := System.admissible_sound adm
  have cap := bounds sys B
  have cast := Fp5Model.natCast_inj_le lt
  refine ⟨?_,?_,fun c hc => plain c (Array.mem_toList_iff.mp hc),
    Admissible.mainWidthOk_sound main,fixed,height⟩
  · exact fun h => batchVariant_dec0 (EF := GoldilocksExt5) starkModel.base cap cast h
  · exact fun γ _ hi => batchVariant_shard starkModel.base sys B.toBounds cast γ
      (hi.le.trans cap.shards)

variable {sys B}

/-- The decoder premise of the pinned standard QRO theorem for every attempt. -/
theorem Facts.hdecV (f : Facts sys B) :
    ∀ a : PAttemptPruned Goldilocks GoldilocksExt5 Digest64,
      BatchCoveredPinned sys B.toBounds a → (fun _ => True) a →
      PreOk sys B.toBounds a.batch.preamble →
      (variant sys B).dec0 (batchFirstMessage sys a.batch.preamble) = some a.batch.preamble :=
  fun _ _ _ h => f.dec0 h

/-- The shard decoder reads the index in the actual second-message layout. -/
theorem Facts.hshardV (f : Facts sys B) :
    ∀ (γ : GoldilocksExt5) (i : ℕ)
      (proof : Proof Goldilocks GoldilocksExt5 Digest64 (PrunedPaths Digest64)
        (PrunedPaths Digest64)), i < B.toBounds.shards →
      (variant sys B).shard (.ext γ :: ([observeNat i] ++ secondMessage proof)) = i :=
  fun γ _ proof hi => f.shard γ hi (secondMessage proof)

end Cryptix.CertiAkita.V7.FixedKey
