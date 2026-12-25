import CryptixProofs.CertiFRI.P3.PinnedWalkFamily
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtract

/-!
# The shared challenges of the walk

The walk (`PinnedWalk.pinned_walk`) shows on its way to the verdict that the log-strict byte
challenger and the ideal challenger sample the same `z₀`, `β`, `γ` (`PinnedWalkStark.prefix_joint`
along the chain of shard `0`). This file states that equality.

## Main results

* `pinned_walk_chals`: under the hypotheses of `pinned_walk`, `z₀`, `β`, `γ` of the log-strict
  challenger from the initial state of the key are those of the ideal challenger from
  `UStateTensor.init`.
* `pinnedGrammarFam_walk_chals`: the same for the family grammar (`P3/PinnedWalkFamily.lean`) and
  every member `sys.withFixedCommit d`.
* `byteChals_eq_pinnedChalsOf`: for a key generated from fixed traces, in every state the
  transcript simulator reaches without a bad entry, the challenges read off the byte-level log
  (`VerifyBytesPinnedExtract.byteChals`) are those of the field-level run against every oracle
  that agrees with the coordinate log (`pinnedChalsOf`).
-/

namespace Cryptix.CertiFRI.P3.PinnedWalkChals

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteTranscript
open PinnedWalk PinnedWalkFamily

/-- `pinned_walk_chals`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinned_walk_chalsWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest}
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (pinnedGrammar P key sys) s₀ f)
    (pb : Wire.PinnedBatch) (hpre : P.pinnedPreambleChecks sys pb.batch = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchPinnedWith qlog false (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key)) sys pb = true) :
    (z0Of (strictLog .v6Batch l) (some (v6BatchInit key)) sys pb.batch.preamble).1 =
        (z0Of (idealChal s₀ f) UStateTensor.init sys pb.batch.preamble).1 ∧
      (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pb.batch.preamble pb.pinned).1 =
        (lcOf (idealChal s₀ f) UStateTensor.init sys pb.batch.preamble pb.pinned).1 ∧
      (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pb.batch.preamble pb.pinned).2.1 =
        (lcOf (idealChal s₀ f) UStateTensor.init sys pb.batch.preamble pb.pinned).2.1 := by
  have hNA := noneAbsorbing_strictLog .v6Batch l
  obtain ⟨-, -, -, -, -, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  have hfixed := (System.admissible_sound hadm).1
  simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true] at hpre
  obtain ⟨hshards, hhdr, hmsgs, hmlen⟩ := Admissible.batchCoveredOk_spec hpre.1.1
  set pre := pb.batch.preamble with hpre_def
  set m0 : RawMsg := batchFirstMessage sys pre
  set pm : RawMsg := pinnedMessage pb.pinned
  -- `z₀`, `β`, `γ` on the log-strict side
  rcases hz : (strictLog .v6Batch l).sampleExt
      ((strictLog .v6Batch l).observeAll (some (v6BatchInit key)) m0) with ⟨z0, _ | sz⟩
  · exfalso
    have := hNA.verifyBatchPinned_of_z0_noneWith (qlog := qlog) false (prunedMmcs H₁) (prunedMmcs H₂)
      (some (v6BatchInit key)) sys pb
      (by rw [hz])
    rw [this] at hstrict
    exact Bool.false_ne_true hstrict
  rcases hlc : lookupChallenges (strictLog .v6Batch l)
      ((strictLog .v6Batch l).observeAll (some sz) pm) with ⟨β, γ, _ | sγ⟩
  · exfalso
    have := hNA.verifyBatchPinned_of_lookup_noneWith (qlog := qlog) false (prunedMmcs H₁) (prunedMmcs H₂)
      (some (v6BatchInit key)) sys pb
      (by rw [hz]; exact congrArg (·.2.2) hlc)
    rw [this] at hstrict
    exact Bool.false_ne_true hstrict
  have hz0 : z0Of (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre = (z0, some sz) := hz
  have hlc0 : lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned =
      (β, γ, some sγ) := by
    unfold lcOf
    rw [hz0]
    exact hlc
  -- the strict verdict, shard by shard
  have hs := hstrict
  have e : verifyBatchPinnedWith qlog false (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l)
      (some (v6BatchInit key)) sys pb =
        (pre.headers.size != 0 && pre.headers.size == pb.batch.proofs.size
          && pinsOk sys pre pb.pinned
          && ((messagesAccumulator β γ
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pre.headers.toList.zip pb.batch.proofs.toList).zipIdx.all
              (fun x => shardOkPinnedWith qlog false (prunedMmcs H₁) (prunedMmcs H₂)
                (strictLog .v6Batch l) sys (some sγ) β γ z0 x.2 x.1.1 (pb.pinned.getD x.2 #[])
                x.1.2)
            && pb.batch.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator β γ
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0)) := by
    show (pre.headers.size != 0 && pre.headers.size == pb.batch.proofs.size
          && pinsOk sys pre pb.pinned
          && ((messagesAccumulator (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre
                pb.pinned).1
                (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned).2.1
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pre.headers.toList.zip pb.batch.proofs.toList).zipIdx.all
              (fun x => shardOkPinnedWith qlog false (prunedMmcs H₁) (prunedMmcs H₂)
                (strictLog .v6Batch l) sys
                (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned).2.2
                (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned).1
                (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned).2.1
                (z0Of (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre).1
                x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2)
            && pb.batch.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator
                (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned).1
                (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pre pb.pinned).2.1
                (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0)) = _
    rw [hlc0, hz0]
  rw [e] at hs
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hs
  obtain ⟨⟨⟨hH, hHP⟩, hpins⟩, ⟨-, hall⟩, -⟩ := hs
  have hshard : ∀ k (hk : k < pre.headers.size), shardOkPinnedWith qlog false (prunedMmcs H₁)
      (prunedMmcs H₂) (strictLog .v6Batch l) sys (some sγ) β γ z0 k pre.headers[k]
      (pb.pinned.getD k #[]) (pb.batch.proofs[k]'(by omega)) = true := fun k hk =>
    List.all_eq_true.mp hall ((pre.headers[k], pb.batch.proofs[k]'(by omega)), k)
      (mem_zip_zipIdx_of (Array.getElem?_eq_getElem hk)
      (Array.getElem?_eq_getElem (by omega)))
  have hshardFacts : ∀ k (hk : k < pre.headers.size),
      shapeOkWith qlog sys (pb.batch.proofs[k]'(by omega)) = true ∧
        pre.headers[k].active = (pb.batch.proofs[k]'(by omega)).active ∧
        pre.headers[k].logDegrees = (pb.batch.proofs[k]'(by omega)).logDegrees := by
    intro k hk
    have h := hshard k hk
    unfold shardOkPinnedWith at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hsh, ha⟩, -⟩, hl⟩, -⟩ := h
    exact ⟨hsh, beq_iff_eq.mp ha, beq_iff_eq.mp hl⟩
  -- the preamble is within the size bounds
  have hPre : PreOk sys P.bounds.toBounds pre := by
    refine ⟨hshards, fun h hm => ?_, hmsgs, hmlen⟩
    obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hm
    obtain ⟨hsh, ha, hl⟩ := hshardFacts k hk
    exact headerOk_ofWith (qlog := qlog) hsh ha hl (hhdr _ hm).1 (hhdr _ hm).2
  -- the claimed values of every shard
  simp only [pinsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hpins
  obtain ⟨hpsize, hpall⟩ := hpins
  have hpinsk : ∀ k (hk : k < pre.headers.size),
      shardPinsOk sys pre.headers[k].active (pb.pinned.getD k #[]) = true := by
    intro k hk
    have hk' : k < pb.pinned.size := by omega
    have := hpall (pre.headers[k], pb.pinned[k])
      (mem_zip_of (Array.getElem?_eq_getElem hk) (Array.getElem?_eq_getElem hk'))
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk', Option.getD_some]
    exact this
  have hpm : ∀ o ∈ pm, obs3Kind o = 1 := pinnedMessage_kinds pb.pinned
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hH
  have hpmne : pm ≠ [] := by
    obtain ⟨hsh, ha, -⟩ := hshardFacts 0 h0
    have hp := hpinsk 0 h0
    simp only [shardPinsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
    obtain ⟨hpsz, hprow⟩ := hp
    have hact_ne : (activeIndices pre.headers[0].active) ≠ [] := by
      rw [ha]
      have h := hsh
      simp only [Stark.shapeOkWith, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro h0'
      have := h.1.1.1.1.1.1.1.1.1.2
      rw [h0'] at this
      exact absurd this (by decide)
    obtain ⟨ci, rest, hci⟩ := List.exists_cons_of_ne_nil hact_ne
    have hrow := hprow (ci, 0) (by rw [hci, List.zipIdx_cons]; exact List.mem_cons_self)
    have hcilt : ci < sys.circuits.size := by
      have hmem : ci ∈ activeIndices pre.headers[0].active := by rw [hci]; exact List.mem_cons_self
      simp only [activeIndices, List.mem_filter, List.mem_range] at hmem
      have := hsh
      simp only [Stark.shapeOkWith, Bool.and_eq_true, beq_iff_eq] at this
      rw [ha] at hmem
      omega
    have hw : 0 < pinnedWidth sys ci := by
      unfold pinnedWidth
      have := Admissible.mainWidthOk_spec hmainOk (sys.circuits[ci]'hcilt)
        (Array.getElem_mem hcilt)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hcilt, Option.getD_some]
      omega
    have hk' : 0 < pb.pinned.size := by omega
    have hpos : 0 < (pb.pinned.getD 0 #[]).size := by rw [hpsz, hci]; simp
    have hrowpos : 0 < ((pb.pinned.getD 0 #[]).getD 0 #[]).size := by
      simp only at hrow
      rw [hrow]; exact hw
    refine pinnedMessage_ne_nil (shard := pb.pinned.getD 0 #[]) ?_
      (row := (pb.pinned.getD 0 #[]).getD 0 #[]) ?_ (v := ((pb.pinned.getD 0 #[]).getD 0 #[])[0])
      (Array.getElem_mem hrowpos)
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk', Option.getD_some]
      exact Array.getElem_mem hk'
    · have hsh0 : pb.pinned.getD 0 #[] = pb.pinned[0] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk', Option.getD_some]
      generalize pb.pinned.getD 0 #[] = sh at hsh0 hpos ⊢
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos, Option.getD_some]
      exact Array.getElem_mem hpos
  -- the shared rounds, read along the chain of shard `0`
  obtain ⟨hsh0, ha0, hl0⟩ := hshardFacts 0 h0
  have hpins0 : shardPinsOk sys (pb.batch.proofs[0]'(by omega)).active
      (pb.pinned.getD 0 #[]) = true := by rw [← ha0]; exact hpinsk 0 h0
  set proof0 := pb.batch.proofs[0]'(by omega)
  set claims0 := openingClaimsPinned sys proof0 0 z0 (pb.pinned.getD 0 #[])
  have hshape0 : claimShape claims0 = starkShapePinned sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) pre.headers[0].active
      pre.headers[0].logDegrees := by
    rw [(claimShape_openingClaimsPinnedWith (qlog := qlog)) sys proof0 hsh0 hfixed 0 z0 _ hpins0, ha0, hl0]
  have hok0 := roundOK_chain hN hNp key hPre hpm hpmne (β := β) (γ := γ) (Nat.zero_le _) proof0
    (Array.getElem?_eq_getElem h0) hshape0
    (claimValues_openingClaimsPinned_ne_nilWith (qlog := qlog) sys proof0 hsh0 (by decide) 0 z0 _)
    (finalPoly_ne_of_shardOkPinnedWith (qlog := qlog) (hshard 0 h0))
  have hsch0 := sched_chain hN hNp key hPre
    (ms := shardChain m0 pm β γ 0 proof0 claims0 sys.fri) rfl (Nat.zero_le _) rfl
    (Array.getElem?_eq_getElem h0) hshape0
  have hinit := v6BatchInit_eq_absorbing key
  rw [hinit] at hz
  obtain ⟨hzI, hβI, hγI, -⟩ := prefix_joint (G := pinnedGrammar P key sys)
    (ms := shardChain m0 pm β γ 0 proof0 claims0 sys.fri) s₀ f hc (by omega)
    (hok0 0 (by omega)) (hok0 1 (by omega)) (hok0 2 (by omega)) (hsch0 0) (hsch0 1) (hsch0 2)
    hpmne hz hlc rfl
  have hzI' : (z0Of (idealChal s₀ f) UStateTensor.init sys pre).1 = z0 := hzI
  have hβI' : (lcOf (idealChal s₀ f) UStateTensor.init sys pre pb.pinned).1 = β := hβI
  have hγI' : (lcOf (idealChal s₀ f) UStateTensor.init sys pre pb.pinned).2.1 = γ := hγI
  rw [hz0, hlc0, hzI', hβI', hγI']
  exact ⟨rfl, rfl, rfl⟩

/-- **The log-strict challenger and the ideal challenger agree on `z₀`, `β`, `γ`** when the
binary pinned verifier accepts with the log-strict challenger of a log whose rounds carry the
challenges of `f`. -/
theorem pinned_walk_chals {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest}
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (pinnedGrammar P key sys) s₀ f)
    (pb : Wire.PinnedBatch) (hpre : P.pinnedPreambleChecks sys pb.batch = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchPinned false (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key)) sys pb = true) :
    (z0Of (strictLog .v6Batch l) (some (v6BatchInit key)) sys pb.batch.preamble).1 =
        (z0Of (idealChal s₀ f) UStateTensor.init sys pb.batch.preamble).1 ∧
      (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pb.batch.preamble pb.pinned).1 =
        (lcOf (idealChal s₀ f) UStateTensor.init sys pb.batch.preamble pb.pinned).1 ∧
      (lcOf (strictLog .v6Batch l) (some (v6BatchInit key)) sys pb.batch.preamble pb.pinned).2.1 =
        (lcOf (idealChal s₀ f) UStateTensor.init sys pb.batch.preamble pb.pinned).2.1 :=
  pinned_walk_chalsWith (qlog := Stark.quotientLog) (hadm := hadm) (hpinOk := hpinOk)
    (hmainOk := hmainOk) (hfslots := hfslots) (s₀ := s₀) (hc := hc) (pb := pb) (hpre := hpre)
    (H₁ := H₁) (H₂ := H₂) (hstrict := hstrict) ..

/-- `pinnedGrammarFam_walk_chals`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinnedGrammarFam_walk_chalsWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key key' : Wire.Key}
    {sys : System Goldilocks Digest}
    (hkey : (v6BatchInit key').input = (v6BatchInit key).input)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (s₀ d : Digest) {l : Log ByteAns}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (pinnedGrammarFam P key sys) s₀ f)
    (pb : Wire.PinnedBatch) (hpre : P.pinnedPreambleChecks (sys.withFixedCommit d) pb.batch = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchPinnedWith qlog false (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d) pb = true) :
    (z0Of (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d)
        pb.batch.preamble).1 =
        (z0Of (idealChal s₀ f) UStateTensor.init (sys.withFixedCommit d) pb.batch.preamble).1 ∧
      (lcOf (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d)
          pb.batch.preamble pb.pinned).1 =
        (lcOf (idealChal s₀ f) UStateTensor.init (sys.withFixedCommit d) pb.batch.preamble
          pb.pinned).1 ∧
      (lcOf (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d)
          pb.batch.preamble pb.pinned).2.1 =
        (lcOf (idealChal s₀ f) UStateTensor.init (sys.withFixedCommit d) pb.batch.preamble
          pb.pinned).2.1 := by
  obtain ⟨-, -, -, -, -, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  exact pinned_walk_chalsWith (qlog := qlog) (sys := sys.withFixedCommit d) hadm hpinOk hmainOk hfslots s₀
    (couplingFacts_of_agrees .v6Batch l (pinnedGrammarFam_agrees key hN hNp hkey d) hc)
    pb hpre H₁ H₂ hstrict

/-- **`z₀`, `β`, `γ` agree for the family grammar and every member of the family.** -/
theorem pinnedGrammarFam_walk_chals {P : Profile} {key key' : Wire.Key}
    {sys : System Goldilocks Digest}
    (hkey : (v6BatchInit key').input = (v6BatchInit key).input)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (s₀ d : Digest) {l : Log ByteAns}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (pinnedGrammarFam P key sys) s₀ f)
    (pb : Wire.PinnedBatch) (hpre : P.pinnedPreambleChecks (sys.withFixedCommit d) pb.batch = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchPinned false (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d) pb = true) :
    (z0Of (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d)
        pb.batch.preamble).1 =
        (z0Of (idealChal s₀ f) UStateTensor.init (sys.withFixedCommit d) pb.batch.preamble).1 ∧
      (lcOf (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d)
          pb.batch.preamble pb.pinned).1 =
        (lcOf (idealChal s₀ f) UStateTensor.init (sys.withFixedCommit d) pb.batch.preamble
          pb.pinned).1 ∧
      (lcOf (strictLog .v6Batch l) (some (v6BatchInit key')) (sys.withFixedCommit d)
          pb.batch.preamble pb.pinned).2.1 =
        (lcOf (idealChal s₀ f) UStateTensor.init (sys.withFixedCommit d) pb.batch.preamble
          pb.pinned).2.1 :=
  pinnedGrammarFam_walk_chalsWith (qlog := Stark.quotientLog) (hkey := hkey) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (hfslots := hfslots) (s₀ := s₀) (d := d) (hc := hc)
    (pb := pb) (hpre := hpre) (H₁ := H₁) (H₂ := H₂) (hstrict := hstrict) ..

section Fixed

open Cryptix.CertiFRI.Oracle.OracleComp ByteLinkHybrid ByteLinkPinnedFixed VerifyBytesPinnedExtract

variable {P : Profile} {k₀ : Wire.Key} {sys : System Goldilocks Digest}
  {T : FixedTrace Goldilocks} {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- `byteChals_eq_pinnedChalsOf`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem byteChals_eq_pinnedChalsOfWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (hma : P.multiArity = false) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hfslots : 32 ≤ fslots) (s₀ : Digest)
    {l st l' L} {a : Digest × Wire.PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch (pinnedGrammarFam P k₀ sys) s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ HybridBad (prefixDigest (pinnedGrammarFam P k₀ sys).initBytes) l)
    (hb' : ¬ SpongeBad s₀ L)
    (hacc : FixedAcceptsWith qlog P k₀ sys T l a)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) :
    VerifyBytesPinnedExtract.byteChals k₀ sys l a.1 a.2 =
      pinnedChalsOf s₀ GoldilocksExt3.starkModel (sys.withFixedCommit a.1) f a.2 := by
  obtain ⟨-, hs⟩ := hacc
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  have hs' := hs (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs'
  obtain ⟨p₁, p₂, p₃⟩ := pinnedGrammarFam_props P k₀ sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) p₁ p₂ p₃
    l st l' L f hr hco hb hb' hf
  obtain ⟨e₁, e₂, e₃⟩ := pinnedGrammarFam_walk_chalsWith (qlog := qlog) (key' := keyWith k₀ a.1) rfl hadm hpinOk
    hmainOk hfslots s₀ a.1 hc a.2 hs'.1 _ _ hs'.2
  unfold byteChals
  rw [e₁, e₂, e₃]
  rfl

/-- **The challenges read off the byte-level log are those of the field-level run**: for a key
generated from fixed traces, in a state the transcript simulator reaches without a bad entry in
either log, from a byte-level log on which the check accepts, `byteChals` is `pinnedChalsOf` of
the member `sys.withFixedCommit d` against every oracle that agrees with the coordinate log. -/
theorem byteChals_eq_pinnedChalsOf (hma : P.multiArity = false) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hfslots : 32 ≤ fslots) (s₀ : Digest)
    {l st l' L} {a : Digest × Wire.PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch (pinnedGrammarFam P k₀ sys) s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ HybridBad (prefixDigest (pinnedGrammarFam P k₀ sys).initBytes) l)
    (hb' : ¬ SpongeBad s₀ L)
    (hacc : FixedAccepts P k₀ sys T l a)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) :
    VerifyBytesPinnedExtract.byteChals k₀ sys l a.1 a.2 =
      pinnedChalsOf s₀ GoldilocksExt3.starkModel (sys.withFixedCommit a.1) f a.2 :=
  byteChals_eq_pinnedChalsOfWith (qlog := Stark.quotientLog) (hma := hma) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (hfslots := hfslots) (s₀ := s₀) (hr := hr) (hco := hco)
    (hb := hb) (hb' := hb') (hacc := hacc) (f := f) (hf := hf) ..

end Fixed

end Cryptix.CertiFRI.P3.PinnedWalkChals
