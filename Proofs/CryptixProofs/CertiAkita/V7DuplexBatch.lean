import CryptixProofs.CertiAkita.V7DuplexTensor
import CryptixProofs.CertiAkita.V7MerkleBatch

/-!
# Deterministic transfer of the pinned multi-arity v7 batch

The mismatch event enumerates the stage-1, lookup, per-shard and FRI
draws. The typed branch starts at an explicit sponge seed and uses the
unchanged one-digest chunking of spongeToFS. The real branch starts with
v7BatchInit and hashes its full accumulated byte messages. Their outputs
are compared at the used slots. The proof does not identify the hash
addresses of those two protocols or assume any independence.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7Duplex

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiWHIR.Hop3Air
open V7Sample
open Cryptix.CertiFRI.Exec.Stark
variable {slots : ℕ} (init : Digest64) (f : Sponge slots)
open Cryptix.Merkle.Blake2b8Way

abbrev Sys := System Goldilocks Digest64
abbrev Header := ShardHeader Goldilocks Digest64
abbrev Shard := Proof Goldilocks GoldilocksExt5 Digest64
  v7InputMmcs.MultiProof v7FriMmcs.MultiProof
abbrev Pins := Array (Array GoldilocksExt5)
abbrev Attempt := PAttemptPruned Goldilocks GoldilocksExt5 Digest64

def LookupBad (s : Typed) (c : State) :=
  let a := v7BatchChallenger.sampleExt c
  let b := (ideal init f).sampleExt s
  Draw init f s c ∨ Draw init f
    ((ideal init f).observe b.2 (.ext b.1)) (v7BatchChallenger.observe a.2 (.ext a.1))

attribute [local irreducible] ideal v7BatchChallenger

theorem lookup (s : Typed) (c : State) (clean : ¬ LookupBad init f s c) :
    (lookupChallenges v7BatchChallenger c).1 = (lookupChallenges (ideal init f) s).1 ∧
    (lookupChallenges v7BatchChallenger c).2.1 = (lookupChallenges (ideal init f) s).2.1 := by
  obtain ⟨b,g⟩ := not_or.mp clean
  exact ⟨(draw init f s c b).1,(draw init f _ _ g).1⟩

def MainBad (s : Typed) (c : State) (π : Shard) :=
  let a := v7BatchChallenger.observeAll c (secondMessage π)
  let b := (ideal init f).observeAll s (secondMessage π)
  Draw init f b a ∨ Draw init f
    ((ideal init f).observe ((ideal init f).sampleExt b).2 (.digest π.quotientCommit))
    (v7BatchChallenger.observe (v7BatchChallenger.sampleExt a).2 (.digest π.quotientCommit))

theorem main (s : Typed) (c : State) (π : Shard) (clean : ¬ MainBad init f s c π) :
    (mainChallenges v7BatchChallenger c π).alpha =
      (mainChallenges (ideal init f) s π).alpha ∧
    (mainChallenges v7BatchChallenger c π).zeta =
      (mainChallenges (ideal init f) s π).zeta := by
  obtain ⟨a,z⟩ := not_or.mp clean
  exact ⟨(draw init f _ _ a).1,(draw init f _ _ z).1⟩

def ShardBad (s : Typed) (c : State) (sys : Sys) (π : Shard)
    (z₀ : GoldilocksExt5) (pins : Pins) :=
  let a := mainChallenges v7BatchChallenger c π
  let b := mainChallenges (ideal init f) s π
  MainBad init f s c π ∨
    OpeningBad init f b.state a.state sys.fri (openingClaimsPinned sys π a.zeta z₀ pins)
      π.openingProof

theorem after_lookup (s : Typed) (c : State) (sys : Sys) (π : Shard)
    (β γ acc z₀ : GoldilocksExt5) (pins : Pins)
    (clean : ¬ ShardBad init f s c sys π z₀ pins) :
    checkAfterChallengesPinned true v7InputMmcs v7FriMmcs v7BatchChallenger sys π c
        β γ acc z₀ pins =
      checkAfterChallengesPinned true v7InputMmcs v7FriMmcs (ideal init f) sys π s
        β γ acc z₀ pins := by
  obtain ⟨first,rest⟩ := not_or.mp clean
  have eq := main init f s c π first
  have pcs := opening init f _ _ _ _ _ rest
  simp only [checkAfterChallengesPinned,ite_true,←eq.1,←eq.2,pcs]

theorem shard (s : Typed) (c : State) (sys : Sys) (π : Shard)
    (β γ z₀ : GoldilocksExt5) (i : ℕ) (header : Header) (pins : Pins)
    (clean : ¬ ShardBad init f ((ideal init f).observe s (observeNat i))
      (v7BatchChallenger.observe c (observeNat i)) sys π z₀ pins) :
    shardOkPinned true v7InputMmcs v7FriMmcs v7BatchChallenger sys c β γ z₀ i header pins π =
    shardOkPinned true v7InputMmcs v7FriMmcs (ideal init f) sys s β γ z₀ i header pins π := by
  unfold shardOkPinned
  dsimp only
  rw [after_lookup init f _ _ _ _ _ _ _ _ _ clean]

variable {σ : Type}

def zInput (chal : Challenger σ Goldilocks GoldilocksExt5 Digest64)
    (start : σ) (sys : Sys) (a : Attempt) :=
  chal.observeAll start (batchFirstMessage sys a.batch.preamble)

def zDraw (chal : Challenger σ Goldilocks GoldilocksExt5 Digest64)
    (start : σ) (sys : Sys) (a : Attempt) :=
  chal.sampleExt (zInput chal start sys a)

def lookupInput (chal : Challenger σ Goldilocks GoldilocksExt5 Digest64)
    (start : σ) (sys : Sys) (a : Attempt) :=
  chal.observeAll (zDraw chal start sys a).2 (pinnedMessage a.pinned)

def shared (chal : Challenger σ Goldilocks GoldilocksExt5 Digest64)
    (start : σ) (sys : Sys) (a : Attempt) :=
  lookupChallenges chal (lookupInput chal start sys a)

def entries (a : Attempt) := (a.batch.preamble.headers.toList.zip a.batch.proofs.toList).zipIdx

def BatchBad (c : State) (sys : Sys) (a : Attempt) :=
  let t := ideal init f
  let s := UStateTensor.init
  let z₀ := (zDraw v7BatchChallenger c sys a).1
  let dev := shared v7BatchChallenger c sys a
  let host := shared t s sys a
  Draw init f (zInput t s sys a) (zInput v7BatchChallenger c sys a) ∨
  LookupBad init f (lookupInput t s sys a) (lookupInput v7BatchChallenger c sys a) ∨
  ∃ z ∈ entries a, ShardBad init f (t.observe host.2.2 (observeNat z.2))
    (v7BatchChallenger.observe dev.2.2 (observeNat z.2)) sys z.1.2 z₀ (a.pinned.getD z.2 #[])

attribute [local irreducible] shardOkPinned lookupChallenges messagesAccumulator
  pinsOk batchFirstMessage pinnedMessage Stark.shapeOk

theorem batch (c : State) (sys : Sys) (a : Attempt)
    (clean : ¬ BatchBad init f c sys a) :
    verifyBatchPinned true v7InputMmcs v7FriMmcs v7BatchChallenger c sys a =
      verifyBatchPinned true v7InputMmcs v7FriMmcs (ideal init f) UStateTensor.init sys a := by
  obtain ⟨first,later⟩ := not_or.mp clean
  obtain ⟨second,last⟩ := not_or.mp later
  have z := (draw init f _ _ first).1
  have vals := lookup init f _ _ second
  let b := shared v7BatchChallenger c sys a
  let e := shared (ideal init f) UStateTensor.init sys a
  let x := (zDraw v7BatchChallenger c sys a).1
  have same :
      (entries a).all (fun j => shardOkPinned true v7InputMmcs v7FriMmcs
        v7BatchChallenger sys b.2.2 b.1 b.2.1 x j.2 j.1.1 (a.pinned.getD j.2 #[]) j.1.2) =
      (entries a).all (fun j => shardOkPinned true v7InputMmcs v7FriMmcs
        (ideal init f) sys e.2.2 b.1 b.2.1 x j.2 j.1.1 (a.pinned.getD j.2 #[]) j.1.2) := by
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [shard init f e.2.2 b.2.2 sys j.1.2 b.1 b.2.1 x j.2 j.1.1
      (a.pinned.getD j.2 #[]) (fun bad => last ⟨j,hj,bad⟩)]
  dsimp only [b,e,x,shared,zDraw,lookupInput,zInput,entries] at same
  dsimp only [zInput,lookupInput,zDraw] at vals z
  dsimp only [verifyBatchPinned]
  rw [←vals.1,←vals.2,←z]
  congr 3

/-- A typed sponge step supplies both the next state and the vector of
responses. The next state need not be the physical BLAKE2b digest. -/
abbrev Challenge (slots : ℕ) :=
  ℕ → Digest64 → SpongeStarkMsg Goldilocks GoldilocksExt5 Digest64 → Digest64 × Answer slots

def oracle (challenge : Challenge slots) : Sponge slots :=
  V7.Merkle.withMerkle (fslots := 32) (slots := slots) (width := 32) challenge

def start (sys : Sys) (vk : Digest64) :=
  v7BatchInit (v7BatchSeedBytes 0 sys.fri) vk

def Mismatch (challenge : Challenge slots) (sys : Sys) (vk : Digest64) (a : Attempt) :=
  BatchBad init (oracle challenge) (start sys vk) sys a

theorem batch_withMerkle (challenge : Challenge slots) (sys : Sys) (vk : Digest64) (a : Attempt)
    (clean : ¬ Mismatch init challenge sys vk a) :
    verifyBatchPinned true v7InputMmcs v7FriMmcs v7BatchChallenger (start sys vk) sys a =
    batchPinnedPrunedSpongeAccepts init GoldilocksExt5.starkModel sys true
      (oracle challenge) a := by
  rw [batch init (oracle challenge) (start sys vk) sys a clean,ideal,oracle]
  exact (V7.Merkle.batch_withMerkle (fslots := 32) (slots := slots) (width := 32)
      init sys true a challenge).symm

private theorem multi {params : FriParams} (floor : meetsCdhz25FloorHop3 0 params = true) :
    decide (1 < params.maxLogArity) = true := by
  simp only [meetsCdhz25FloorHop3,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at floor
  rw [decide_eq_true_eq]
  omega

attribute [local irreducible] verifyBatchPinned v7BatchInit v7BatchSeedBytes

/-- An accepting concrete core either incurs at least one explicitly
enumerated alignment error or transfers to the modeled verifier.
This is a pointwise implication for a fixed challenge function.
No probability bound on the first disjunct is supplied here. -/
theorem core_or_bad (challenge : Challenge slots) (sys : Sys) (vk claim : Digest64) (a : Attempt)
    (accepted : verifyBatchV7Core sys vk claim a = true) :
    Mismatch init challenge sys vk a ∨
    batchPinnedPrunedSpongeAccepts init GoldilocksExt5.starkModel sys true
      (oracle challenge) a = true := by
  by_cases bad : Mismatch init challenge sys vk a
  · exact .inl bad
  · right
    rw [← batch_withMerkle init challenge sys vk a bad]
    simp only [verifyBatchV7Core,Bool.and_eq_true] at accepted
    obtain ⟨⟨⟨⟨⟨floor,_⟩,_⟩,_⟩,_⟩,yes⟩ := accepted
    rw [multi floor] at yes
    exact yes

end Cryptix.CertiAkita.V7Duplex
