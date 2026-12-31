import CryptixProofs.CertiAkita.V7PhysicalThreshold
import CryptixProofs.CertiAkita.V7DrawPinsBalanceWitness

/-!
# Remaining events of an accepted physical pinned batch

The same interpretation of committed rows is used for the pin, both
lookup challenges, both shard challenges and the opening claims.
The events require real paired array indices and the stage-one root
and shape checks of the sampled verifier. This reduction is pointwise.
It does not assume independence or supply prices for those events.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.DrawPins

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open Polynomial

open Cryptix.CertiFRI.Qrom (BatchHasWitness)
open P3.Pruned

section Events

variable (sys : System5) (vk : Digest64) (a : V7.Sponge.Attempt)
    (H : WireHash.Table) (com : Rows) (θ : ℝ)

/-- Actual constraint and evaluation challenges. The shard number
is observed after the shared β and γ have both been absorbed. -/
def main (i : ℕ) (π : Shard) :=
  let T := WireHash.transcriptPart H
  let ch := Physical.challenger T
  let shared := V7Duplex.shared ch (Physical.start T sys vk) sys a
  mainChallenges ch (ch.observe shared.2.2 (observeNat i)) π

def AtShard (P : ℕ → Header → Shard → Prop) :=
  ∃ i hdr π, a.batch.preamble.headers[i]? = some hdr ∧ a.batch.proofs[i]? = some π ∧
    Stark.shapeOk sys π = true ∧ hdr.active = π.active ∧ hdr.stage1Commit = π.stage1Commit ∧
    hdr.logDegrees = π.logDegrees ∧
    (claimsAccumulator (second sys vk a H) (third sys vk a H) hdr.claims).1 = true ∧
    P i hdr π

def Alpha (i : ℕ) (hdr : Header) (π : Shard) (α : Fp5Model) :=
  let z := first sys vk a H
  let β := second sys vk a H
  let γ := third sys vk a H
  AlphaFailJW starkModel sys (PinOk sys z.toModel (pinVals starkModel (a.pinned.getD i #[])))
    θ com π.active π.logDegrees π.stage1Commit π.stage2Commit π.quotientCommit
    β.toModel γ.toModel (claimsAccumulator β γ hdr.claims).2.toModel
    (π.intermediateAccumulators.map GoldilocksExt5.toModel) α

def Zeta (i : ℕ) (hdr : Header) (π : Shard) (α ζ : Fp5Model) :=
  let z := first sys vk a H
  let β := second sys vk a H
  let γ := third sys vk a H
  ZetaFailJW starkModel sys (PinOk sys z.toModel (pinVals starkModel (a.pinned.getD i #[])))
    θ com π.active π.logDegrees π.stage1Commit π.stage2Commit π.quotientCommit
    β.toModel γ.toModel (claimsAccumulator β γ hdr.claims).2.toModel
    (π.intermediateAccumulators.map GoldilocksExt5.toModel) α ζ ∧
    OffCosets starkModel sys π.active π.logDegrees ζ

def AlphaBad := AtShard sys vk a H fun i hdr π =>
  Failure sys com θ a i hdr π (first sys vk a H) (second sys vk a H) (third sys vk a H) ∧
    ¬Alpha sys vk a H com θ i hdr π (main sys vk a H i π).alpha.toModel

def ZetaBad := AtShard sys vk a H fun i hdr π =>
  let ch := main sys vk a H i π
  Alpha sys vk a H com θ i hdr π ch.alpha.toModel ∧
    ¬Zeta sys vk a H com θ i hdr π ch.alpha.toModel ch.zeta.toModel

def PcsBad := AtShard sys vk a H fun i _ π =>
  PinnedClaimsFail starkModel sys θ com π
    (main sys vk a H i π).zeta (first sys vk a H) (a.pinned.getD i #[])

end Events

variable {sys : System5} {b : BatchBounds} {vk : Digest64} {a : V7.Sponge.Attempt}
    {H : WireHash.Table} {com : Rows} {θ : ℝ}

attribute [local irreducible] Physical.challenger Physical.start WireHash.trees
  mainChallenges claimsAccumulator

private theorem hit (yes : WireHash.execute sys vk a H = true)
    {i : ℕ} {hdr : Header} {π : Shard}
    (readH : a.batch.preamble.headers[i]? = some hdr) (readP : a.batch.proofs[i]? = some π)
    {P : ℕ → Header → Shard → Prop} (bad : P i hdr π) : AtShard sys vk a H P := by
  obtain ⟨shape,active,commit,degree,claim⟩ := (sampled_checks yes).2.2.1 i hdr π readH readP
  exact ⟨i,hdr,π,readH,readP,shape,active,commit,degree,claim,bad⟩

theorem witness_of_rounds
    (key : FixedKey.check sys b = true)
    (yes : WireHash.execute sys vk a H = true)
    (safe : ActualSafe sys vk a H com θ)
    (gap : (1/2 : ℝ)^sys.fri.logBlowup < θ) (upper : θ ≤ 1)
    (noA : ¬AlphaBad sys vk a H com θ)
    (noZ : ¬ZetaBad sys vk a H com θ)
    (noP : ¬PcsBad sys vk a H com θ) :
    BatchHasWitness starkModel sys a := by
  have rules := FixedKey.facts _ _ key
  let T := WireHash.transcriptPart H
  let ch := Physical.challenger T
  let initial := Physical.start T sys vk
  let z := V7Duplex.zDraw ch initial sys a
  let shared := V7Duplex.shared ch initial sys a
  let hashes := WireHash.trees H
  have found := exists_balanced_of_verifyBatchPinned (M := starkModel) (θ := θ)
    (com := com) (z0 := z.1) (s₁ := z.2) (β := shared.1)
    (γ := shared.2.1) (s := shared.2.2)
    Fp5Model.two_ne_zero rules.plain rules.fixed gap upper true
    (prunedMmcs (inputHasher starkModel.toFieldModel hashes))
    (prunedMmcs (friHasher starkModel.toFieldModel hashes)) ch initial a yes rfl rfl safe
    (fun i hdr π readH readP => by
      refine ⟨?_,?_,?_⟩
      · intro fail
        by_contra continued
        apply noA
        apply hit yes readH readP
        exact ⟨fail,continued⟩
      · intro fail
        by_contra continued
        apply noZ
        apply hit yes readH readP
        exact ⟨fail,continued⟩
      · intro fail
        apply noP
        apply hit yes readH readP
        exact fail)
  obtain ⟨w,tuples,pin,balanced⟩ := found
  exact ⟨w,z.1.toModel,shared.1.toModel,shared.2.1.toModel,
    fun q hq => ⟨(tuples q hq).1.1,(tuples q hq).2⟩,pin,balanced⟩

theorem rounds (key : FixedKey.check sys b = true)
    (yes : WireHash.execute sys vk a H = true)
    (safe : ActualSafe sys vk a H com θ)
    (gap : (1/2 : ℝ)^sys.fri.logBlowup < θ) (upper : θ ≤ 1)
    (missing : ¬BatchHasWitness starkModel sys a) :
    AlphaBad sys vk a H com θ ∨ ZetaBad sys vk a H com θ ∨ PcsBad sys vk a H com θ := by
  by_contra failed
  obtain ⟨noA,rest⟩ := not_or.mp failed
  obtain ⟨noZ,noP⟩ := not_or.mp rest
  exact missing (witness_of_rounds key yes safe gap upper noA noZ noP)

theorem sampled_rounds (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true)
    (yes : WireHash.execute (Profile.capped sys) vk a H = true)
    (safe : ActualSafe (Profile.capped sys) vk a H com (Profile.schedule sys).physicalTheta)
    (missing : ¬BatchHasWitness starkModel (Profile.capped sys) a) :
    let s := Profile.capped sys
    let t := (Profile.schedule sys).physicalTheta
    AlphaBad s vk a H com t ∨ ZetaBad s vk a H com t ∨ PcsBad s vk a H com t := by
  have ad := ((Profile.prepared_iff ..).mp prepared).1
  obtain ⟨pos,upper⟩ := (Profile.schedule sys).physical_range
  have gap : (1/2 : ℝ)^(Profile.capped sys).fri.logBlowup < (Profile.schedule sys).physicalTheta := by
    change (1/2 : ℝ)^sys.fri.logBlowup < _
    rw [ad.1]
    exact (Profile.schedule sys).physical_gap.trans_le (by nlinarith only [pos,upper])
  exact rounds key yes safe gap upper missing

end Cryptix.CertiAkita.V7.DrawPins
