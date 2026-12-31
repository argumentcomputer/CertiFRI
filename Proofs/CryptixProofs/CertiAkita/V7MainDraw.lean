import CryptixProofs.CertiAkita.V7LookupDrawSize
import CryptixProofs.CertiAkita.V7DrawPinsBalanceRounds

/-!
# Physical α and ζ for a pinned v7 shard

The previous lookup step left γ pending. One absorption now includes
γ, the numeric shard index, the stage-two digest and the complete
ordered list of intermediate accumulators. A second absorption uses
the quotient commitment alone. Both challenges use the real counter
stream of the same physical table, starting at counter zero.
-/

namespace Cryptix.CertiAkita.V7.MainDraw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Stark
open Physical (Hash Sys State Key bytes Aborted)
open LookupDraw (shared streamAt Phase gammaKey)
open V7Duplex (Attempt Shard)

/-- The full observation buffer before the constraint challenge. -/
def alphaBytes (γ : GoldilocksExt5) (i : ℕ) (π : Shard) : ByteArray :=
  bytes (.ext γ :: observeNat i :: secondMessage π)

/-- The constraint challenge was sampled, but was never reabsorbed. -/
def zetaBytes (π : Shard) : ByteArray := bytes [.digest π.quotientCommit]

theorem alpha_layout (γ : GoldilocksExt5) (i : ℕ) (π : Shard) :
    alphaBytes γ i π =
      Physical.observed (.ext γ) ++ (Physical.observed (observeNat i) ++
        (Physical.observed (.digest π.stage2Commit) ++
          bytes (π.intermediateAccumulators.toList.map .ext))) := rfl

theorem alpha_nonempty (γ : GoldilocksExt5) (i : ℕ) (π : Shard) :
    (alphaBytes γ i π).size ≠ 0 :=
  LookupDraw.bytes_nonempty (List.cons_ne_nil _ _)

theorem zeta_nonempty (π : Shard) : (zetaBytes π).size ≠ 0 :=
  LookupDraw.bytes_nonempty (List.cons_ne_nil _ _)

section PhysicalDraws

variable (T : Hash) (sys : Sys) (vk : Digest64) (a : Attempt) (i : ℕ) (π : Shard)

def alphaKey : Key :=
  .absorb 4 (T (gammaKey T sys vk a)) (alphaBytes (shared T sys vk a).2.1 i π)

def zetaKey : Key :=
  .absorb 5 (T (alphaKey T sys vk a i π)) (zetaBytes π)

abbrev shardInput :=
  (Physical.challenger T).observe (shared T sys vk a).2.2 (observeNat i)

abbrev alphaInput :=
  (Physical.challenger T).observeAll (shardInput T sys vk a i) (secondMessage π)

abbrev zetaInput :=
  (Physical.challenger T).observe
    ((Physical.challenger T).sampleExt (alphaInput T sys vk a i π)).2 (.digest π.quotientCommit)

abbrev result :=
  mainChallenges (Physical.challenger T) (shardInput T sys vk a i) π

variable (safe : ¬ Aborted T) (ne : (bytes (pinnedMessage a.pinned)).size ≠ 0)
include safe ne

attribute [local irreducible] Physical.challenger

theorem alpha_phase :
    Phase T (alphaInput T sys vk a i π) 3 (T (gammaKey T sys vk a))
      (alphaBytes (shared T sys vk a).2.1 i π) := by
  have h : pinnedMessage (F := Goldilocks) (D := Digest64) a.pinned ≠ [] := by
    intro empty
    exact ne (by rw [empty,bytes,ByteArray.size_empty])
  have prior := LookupDraw.shared_phase T sys vk a safe h
  have joined := prior.observeAll safe (observeNat i :: secondMessage π)
  have exactBytes (γ : GoldilocksExt5) :
      bytes [.ext γ] ++ bytes (observeNat i :: secondMessage π) = alphaBytes γ i π := by
    rw [bytes,bytes,ByteArray.append_empty]
    rfl
  rw [exactBytes] at joined
  exact joined

theorem alpha_key : Physical.absorbKey (alphaInput T sys vk a i π).inner =
    alphaKey T sys vk a i π :=
  (alpha_phase T sys vk a i π safe ne).absorb

theorem alpha :
    OpeningDraw.read (streamAt T 4 (T (alphaKey T sys vk a i π))) =
      some (result T sys vk a i π).alpha.toModel :=
  (alpha_phase T sys vk a i π safe ne).read (alpha_nonempty _ _ _) safe

theorem after_alpha :
    Phase T ((Physical.challenger T).sampleExt (alphaInput T sys vk a i π)).2
      4 (T (alphaKey T sys vk a i π)) ByteArray.empty :=
  (alpha_phase T sys vk a i π safe ne).sample (alpha_nonempty _ _ _) safe

theorem zeta_phase :
    Phase T (zetaInput T sys vk a i π) 4 (T (alphaKey T sys vk a i π)) (zetaBytes π) :=
  (after_alpha T sys vk a i π safe ne).observe safe [.digest π.quotientCommit]

theorem zeta_key : Physical.absorbKey (zetaInput T sys vk a i π).inner = zetaKey T sys vk a i π :=
  (zeta_phase T sys vk a i π safe ne).absorb

theorem zeta :
    OpeningDraw.read (streamAt T 5 (T (zetaKey T sys vk a i π))) =
      some (result T sys vk a i π).zeta.toModel :=
  (zeta_phase T sys vk a i π safe ne).read (zeta_nonempty π) safe

theorem after_zeta :
    Phase T (result T sys vk a i π).state 5 (T (zetaKey T sys vk a i π)) ByteArray.empty :=
  (zeta_phase T sys vk a i π safe ne).sample (zeta_nonempty π) safe

end PhysicalDraws

section Wire

variable (sys : Sys) (vk : Digest64) (a : Attempt) (H : WireHash.Table)
  (i : ℕ) (π : Shard)
  (safe : ¬ Aborted (WireHash.transcriptPart H))
  (ne : (bytes (pinnedMessage a.pinned)).size ≠ 0)
include safe ne

theorem draws :
    let T := WireHash.transcriptPart H
    let m := DrawPins.main sys vk a H i π
    OpeningDraw.read (streamAt T 4 (T (alphaKey T sys vk a i π))) = some m.alpha.toModel ∧
    OpeningDraw.read (streamAt T 5 (T (zetaKey T sys vk a i π))) = some m.zeta.toModel :=
  ⟨alpha _ sys vk a i π safe ne,zeta _ sys vk a i π safe ne⟩

theorem draws41 :
    let T := WireHash.transcriptPart H
    let m := DrawPins.main sys vk a H i π
    OpeningDraw.read41 (OpeningDraw.short (streamAt T 4 (T (alphaKey T sys vk a i π)))) =
      some m.alpha.toModel ∧
    OpeningDraw.read41 (OpeningDraw.short (streamAt T 5 (T (zetaKey T sys vk a i π)))) =
      some m.zeta.toModel :=
  draws sys vk a H i π safe ne

theorem wire_phase :
    let T := WireHash.transcriptPart H
    Phase T (DrawPins.main sys vk a H i π).state 5 (T (zetaKey T sys vk a i π)) ByteArray.empty :=
  after_zeta _ sys vk a i π safe ne

end Wire

end Cryptix.CertiAkita.V7.MainDraw
