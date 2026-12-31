import CryptixProofs.CertiAkita.V7PhysicalWindowReach

/-!
# Batch execution and physical sampler failure

The generic transition invariant applies to the shared challenge
history, each independent per-shard continuation, the tensor schedule,
the complete commitment loop and all bit requests after grinding. A
sampler failure is distinguished from a failed proof-of-work check.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air
open V7Duplex (Attempt Shard)

def Aborted (H : Hash) : Prop := ∃ s, Reachable H s ∧ s.ok = false

def FailedDraw (H : Hash) : Prop :=
  ∃ s, Reachable H s ∧ s.ok = true ∧ ((extensionCall s.inner).run H).2 = none

variable {H : Hash} {s : State}

private theorem draw_dead (live : s.ok = true) :
    ((challenger H).sampleExt s).2.ok = false ↔
      ((extensionCall s.inner).run H).2 = none := by
  simp only [challenger,live,Bool.not_true,Bool.false_eq_true,ite_false]
  generalize (extensionCall s.inner).run H = p
  rcases p with ⟨c,_|x⟩ <;> simp [draw]

theorem Reachable.failed_draw (run : Reachable H s) (dead : s.ok = false) : FailedDraw H := by
  induction run with
  | seed => contradiction
  | observe old o ih =>
    rw [observe_eq,V7Duplex.observe_ok] at dead
    exact ih dead
  | @field s old ih =>
    cases live : s.ok with
    | false => exact ih live
    | true => exact ⟨s,old,live,(draw_dead live).mp dead⟩
  | @bits s old b ih =>
    cases live : s.ok with
    | false => exact ih live
    | true => simp [challenger,live,low] at dead

theorem aborted_iff (H : Hash) : Aborted H ↔ FailedDraw H := by
  constructor
  · rintro ⟨s,reached,dead⟩
    exact reached.failed_draw dead
  · rintro ⟨s,reached,live,fail⟩
    exact ⟨_,reached.field,(draw_dead live).mpr fail⟩

theorem Aborted.exhausted (h : Aborted H) : Exhausted H := by
  obtain ⟨s,run,dead⟩ := h
  exact run.failure dead

attribute [local irreducible] challenger

variable (H : Hash) (sys : Sys) (vk : Digest64) (a : Attempt)

theorem reachable_z :
    Reachable H (V7Duplex.zDraw (challenger H) (start H sys vk) sys a).2 :=
  ((reachable_start H sys vk).observeAll (batchFirstMessage sys a.batch.preamble)).field

theorem reachable_shared :
    Reachable H (V7Duplex.shared (challenger H) (start H sys vk) sys a).2.2 :=
  ((reachable_z H sys vk a).observeAll (pinnedMessage a.pinned)).lookup

/-- The actual shard continuation through the end of query grinding.
It starts from the common lookup state and uses the pinned opening
claims for that shard index. -/
def beforeIndices (shard : ℕ) (π : Shard) : State :=
  let ch := challenger H
  let init := start H sys vk
  let z := (V7Duplex.zDraw ch init sys a).1
  let common := (V7Duplex.shared ch init sys a).2.2
  let main := mainChallenges ch (ch.observe common (observeNat shard)) π
  let claims := openingClaimsPinned sys π main.zeta z (a.pinned.getD shard #[])
  let shape := claimShape claims
  let p := sys.fri
  let arities := scheduleOfShape p shape
  let t := ch.observeAll main.state ((claimValues claims).toList.map .ext)
  let sched := TensorSchedule.sample ch t (maxWidth shape)
    (maxOpeningsPerHeight p.logBlowup shape)
  let proof := π.openingProof
  let last := commitPhase ch p.commitPowBits proof.commitPhaseCommits
    proof.commitPowWitnesses arities.length sched.2
  let fin := ch.observeAll last.2.2 (finalMessageMulti arities proof.finalPoly)
  (ch.checkWitness fin p.queryPowBits proof.queryPowWitness).2

theorem reachable_query (shard : ℕ) (π : Shard) :
    Reachable H (beforeIndices H sys vk a shard π) := by
  unfold beforeIndices
  refine Reachable.witness (Reachable.observeAll (Reachable.commits
    (Reachable.tensor (Reachable.observeAll ?_ _) _ _) _ _ _ _) _) _ _
  exact ((reachable_shared H sys vk a).observe (observeNat shard)).main π

theorem Reachable.read_bits {H : Hash} (run : Reachable H s) (bits n : ℕ) :
    Reachable H ((fun u => ((challenger H).sampleBits u bits).2)^[n] s) := by
  induction n with
  | zero => exact run
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.bits bits

theorem live_query (safe : ¬ Exhausted H) (shard : ℕ) (π : Shard) (bits n : ℕ) :
    ((fun u => ((challenger H).sampleBits u bits).2)^[n]
      (beforeIndices H sys vk a shard π)).ok = true :=
  ((reachable_query H sys vk a shard π).read_bits bits n).ok safe

end Cryptix.CertiAkita.V7.Physical
