import CryptixProofs.CertiFRI.P3.PinnedWalkChain
import CryptixProofs.CertiFRI.P3.PinnedSim

/-!
# The binary pinned verifier under the log-strict and the ideal challenger

`pinned_walk`: if the rounds of the byte-level log `l` carry the challenges of the field-level
oracle `f` for the grammar `pinnedGrammar P key sys` (`ChainCoupling.CouplingFacts`), then the
binary pinned batch verifier (`Stark.verifyBatchPinned false`) that accepts with the log-strict
challenger `strictLog .v6Batch l` from the initial state of the key accepts with the ideal
challenger `uChallengerTensor (spongeToFS s₀ f)`, for any Merkle hashers.

## The walk

The two runs execute the same verifier code. They are related round by round
(`P3/PinnedWalkStep.lean`) along the chain of each shard (`shardChain`), which the grammar parses
(`P3/PinnedWalkChain.lean`). Every challenge is the same on both sides as long as the log-strict
state is `some`; the acceptance with the log-strict challenger gives that it is, because a `none`
makes the verifier reject (`ByteFaithful.NoneAbsorbing`). The rounds `0` to `2` (`z₀`, `β`, `γ`,
`prefix_joint`) are shared by all shards; every shard then continues from the state after `γ`
(`shard_joint`: `α`, `ζ`, and the opening proof, `verifyClaimsFromTensor_joint`). The verdict
reads the challengers only through these values (`verifyBatchPinned_of_joint`).

## What the acceptance gives

The shape checks of the accepted shards and the profile's checks on the preamble make the
preamble one within the size bounds (`PreOk`), so the grammar decodes it from round `0`, and the
claimed values at `z₀` non-empty extension elements (every circuit has a main column,
`Admissible.mainWidthOk`), so round `1` is not empty. The tensor-batching cap
(`tensorCapOk`) bounds the extension elements of the batching round by `32 ≤ fslots` and the
first domain by `2 ^ 32`.
-/

namespace Cryptix.CertiFRI.P3.PinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteTranscript

/-! ## Facts of an accepted batch -/

section Facts

theorem headerOk_ofWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {sys : System Goldilocks Digest} {B : Bounds}
    {hdr : ShardHeader Goldilocks Digest} {IP CP : Type}
    {proof : Proof Goldilocks GoldilocksExt3 Digest IP CP} (hsh : shapeOkWith qlog sys proof = true)
    (ha : hdr.active = proof.active) (hl : hdr.logDegrees = proof.logDegrees)
    (hc : hdr.claims.size ≤ B.claims) (hcl : ∀ c ∈ hdr.claims, c.size ≤ B.len) :
    HeaderOk sys B hdr := by
  simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hsh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hsize⟩, -⟩, hlen⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hall⟩ := hsh
  refine ⟨by rw [ha, hsize], by rw [hl, ha, hlen], fun pos => ?_, hc, hcl⟩
  rw [hl]
  by_cases hp : pos < (activeIndices proof.active).length
  · have hmem : ((activeIndices proof.active)[pos], pos) ∈ (activeIndices proof.active).zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hp)
    have h := hall _ hmem
    exact h.1.1.1.1.1.1
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.zero_le _

theorem headerOk_of {sys : System Goldilocks Digest} {B : Bounds}
    {hdr : ShardHeader Goldilocks Digest} {IP CP : Type}
    {proof : Proof Goldilocks GoldilocksExt3 Digest IP CP} (hsh : shapeOk sys proof = true)
    (ha : hdr.active = proof.active) (hl : hdr.logDegrees = proof.logDegrees)
    (hc : hdr.claims.size ≤ B.claims) (hcl : ∀ c ∈ hdr.claims, c.size ≤ B.len) :
    HeaderOk sys B hdr :=
  headerOk_ofWith (qlog := Stark.quotientLog) (hsh := hsh) (ha := ha) (hl := hl) (hc := hc)
    (hcl := hcl) ..

theorem pinnedMessage_kinds (pinned : Array (Array (Array GoldilocksExt3))) :
    ∀ o ∈ (pinnedMessage pinned : RawMsg), obs3Kind o = 1 := by
  intro o ho
  simp only [pinnedMessage, List.mem_flatMap, List.mem_map] at ho
  obtain ⟨_, _, _, _, v, _, rfl⟩ := ho
  rfl

theorem pinnedMessage_ne_nil {pinned : Array (Array (Array GoldilocksExt3))}
    {shard : Array (Array GoldilocksExt3)} (hs : shard ∈ pinned) {row : Array GoldilocksExt3}
    (hr : row ∈ shard) {v : GoldilocksExt3} (hv : v ∈ row) :
    (pinnedMessage pinned : RawMsg) ≠ [] := by
  intro h
  have : (Observation.ext v : Observation Goldilocks GoldilocksExt3 Digest) ∈
      (pinnedMessage pinned : RawMsg) := by
    simp only [pinnedMessage, List.mem_flatMap, List.mem_map]
    exact ⟨shard, Array.mem_toList_iff.mpr hs, row, Array.mem_toList_iff.mpr hr, v,
      Array.mem_toList_iff.mpr hv, rfl⟩
  rw [h] at this
  cases this

theorem mem_zip_zipIdx {α β : Type} {a : Array α} {b : Array β} {x : (α × β) × ℕ}
    (hx : x ∈ (a.toList.zip b.toList).zipIdx) : a[x.2]? = some x.1.1 ∧ b[x.2]? = some x.1.2 := by
  have h := List.getElem?_zip_eq_some.mp (List.mem_zipIdx_iff_getElem?.mp hx)
  rw [Array.getElem?_toList, Array.getElem?_toList] at h
  exact h

theorem mem_zip_zipIdx_of {α β : Type} {a : Array α} {b : Array β} {k : ℕ} {u : α} {v : β}
    (ha : a[k]? = some u) (hb : b[k]? = some v) : ((u, v), k) ∈ (a.toList.zip b.toList).zipIdx :=
  List.mem_zipIdx_iff_getElem?.mpr
    (List.getElem?_zip_eq_some.mpr ⟨by rw [Array.getElem?_toList]; exact ha,
      by rw [Array.getElem?_toList]; exact hb⟩)

theorem mem_zip_of {α β : Type} {a : Array α} {b : Array β} {k : ℕ} {u : α} {v : β}
    (ha : a[k]? = some u) (hb : b[k]? = some v) : (u, v) ∈ a.toList.zip b.toList := by
  have h := List.mem_zipIdx_iff_getElem?.mp (mem_zip_zipIdx_of ha hb)
  exact List.mem_of_getElem? h

end Facts

/-! ## A shard -/

section Shard

variable {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest} {l : Log ByteAns}
  {fslots slots : ℕ} {s₀ : Digest} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}

/-- `shard_joint`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem shard_jointWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (hc : CouplingFacts .v6Batch l (pinnedGrammar P key sys) s₀ f)
    (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfixed : sys.FixedOk)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    {pre : BatchPreamble Goldilocks Digest} (hpre : PreOk sys P.bounds.toBounds pre)
    {pm : RawMsg} (hpm : ∀ o ∈ pm, obs3Kind o = 1) (hpmne : pm ≠ []) {β γ z0 : GoldilocksExt3}
    {k : ℕ}
    (hk : k ≤ Admissible.boundsMax sys P.bounds) {hdr : ShardHeader Goldilocks Digest}
    (hh : pre.headers[k]? = some hdr) {pins : Array (Array GoldilocksExt3)}
    (hpins : shardPinsOk sys hdr.active pins = true) (H₁ : MerkleHasher Goldilocks Digest)
    (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest (prunedMmcs H₁).MultiProof
      (prunedMmcs H₂).MultiProof)
    {ms0 : ℕ → RawMsg} (h0 : ms0 0 = batchFirstMessage sys pre) (h1 : ms0 1 = pm)
    (h2 : ms0 2 = [.ext β]) {s : ChallengerState}
    {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (hA : RA .v6Batch l (pinnedGrammar P key sys) ms0 3 [.ext γ] s t)
    (h : shardOkPinnedWith qlog false (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l) sys (some s)
      β γ z0 k hdr pins proof = true) :
    shardOkPinnedWith qlog false (prunedMmcs H₁) (prunedMmcs H₂)
    (idealChal s₀ f) sys t β γ z0 k hdr pins
      proof = true := by
  have hNA := noneAbsorbing_strictLog .v6Batch l
  have hf0 : 0 < fslots := by omega
  have hs0 : 0 < slots := by omega
  unfold shardOkPinnedWith at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨hshape, hact⟩, hs1⟩, hlog⟩, hacc, hcheck⟩ := h
  refine ⟨⟨⟨⟨hshape, hact⟩, hs1⟩, hlog⟩, hacc, ?_⟩
  have hact' : hdr.active = proof.active := beq_iff_eq.mp hact
  have hlog' : hdr.logDegrees = proof.logDegrees := beq_iff_eq.mp hlog
  set acc := (claimsAccumulator β γ hdr.claims).2
  have hobs : (strictLog .v6Batch l).observe (some s) (observeNat k) =
      some (s.observe3 (observeNat k)) := rfl
  rw [hobs] at hcheck
  set s3 := s.observe3 (observeNat k)
  set t3 := (idealChal s₀ f).observe t (observeNat k)
  -- the out-of-domain point
  cases hst : (mainChallenges (strictLog .v6Batch l) (some s3) proof).state with
  | none =>
    rw [hNA.checkAfterChallengesPinned_of_none false _ _ sys proof _ β γ acc z0 pins hst] at hcheck
    exact absurd hcheck Bool.false_ne_true
  | some sζ =>
  set ζ := (mainChallenges (strictLog .v6Batch l) (some s3) proof).zeta with hζ
  set claims := openingClaimsPinned sys proof ζ z0 pins with hclaims
  set ms := shardChain (batchFirstMessage sys pre) pm β γ k proof claims sys.fri with hms
  have hpins' : shardPinsOk sys proof.active pins = true := by rw [← hact']; exact hpins
  have hshapeC : claimShape claims = starkShapePinned sys
      (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3)) hdr.active hdr.logDegrees := by
    rw [hclaims, (claimShape_openingClaimsPinnedWith (qlog := qlog)) sys proof hshape hfixed ζ z0 pins hpins', hact',
      hlog']
  have hfne : proof.openingProof.finalPoly.size ≠ 0 := by
    have h := hcheck
    unfold checkAfterChallengesPinned at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, verifyClaimsFromTensor,
      verifyFromTensor] at h
    have hsh' := h.1.2.2.1
    simp only [Fri.shapeOk, Bool.and_eq_true, beq_iff_eq] at hsh'
    rw [hsh'.1.1.2]
    exact (Nat.two_pow_pos _).ne'
  have hok := roundOK_chain hN hNp key hpre hpm hpmne (β := β) (γ := γ) hk proof hh hshapeC
    (claimValues_openingClaimsPinned_ne_nilWith (qlog := qlog) sys proof hshape (by decide) ζ z0 pins) hfne
  have hsch := sched_chain hN hNp key hpre (ms := ms) rfl hk rfl hh hshapeC
  -- the state after `γ` for the chain of this shard
  have hA' : RA .v6Batch l (pinnedGrammar P key sys) ms 3 [.ext γ] s t := by
    refine hA.congr fun j hj => ?_
    rcases j with _ | _ | _ | j
    · exact h0
    · exact h1
    · exact h2
    · omega
  have hA3 := hA'.observe s₀ f (observeNat k)
  obtain ⟨hα, hζ', hS4⟩ := mainChallenges_joint s₀ f hc hf0 proof hA3 rfl rfl
    (hok 3 (by omega)) (hok 4 (by omega)) (hsch 3) (hsch 4) hst
  unfold checkAfterChallengesPinned at hcheck ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck ⊢
  rw [hst] at hcheck
  rw [← hα, ← hζ']
  obtain ⟨⟨⟨⟨hz, hpp⟩, htc⟩, hvc⟩, hco⟩ := hcheck
  refine ⟨⟨⟨⟨hz, hpp⟩, htc⟩, ?_⟩, hco⟩
  -- the opening proof
  have htc' := htc
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true, decide_eq_true_eq] at htc'
  have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
    have h := hshape
    simp only [Stark.shapeOkWith, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  have hR : ∀ r, 4 + 1 + r + 1 = r + 6 := fun r => by omega
  refine verifyClaimsFromTensor_joint s₀ f hc hf0 hs0 _ _ sys.fri claims proof.openingProof
    (j := 4) (by rw [hsch 4]; exact hS4) (by rw [hsch 4]; exact List.cons_ne_nil _ _) rfl
    (claimValues_openingClaimsPinned_ne_nilWith (qlog := qlog) sys proof hshape (by decide) ζ z0 pins)
    (hsch 5) (hok 5 (by omega)) ((ByteQueries.tensor_le_of_tensorCapOk htc).trans hfslots)
    (by
      rw [hshapeC, hact', hlog']
      exact pos_tensorChallenges_starkShapePinned sys _ hact_ne proof.logDegrees)
    (fun r hr => ⟨?_, ?_, ?_⟩) ?_ ?_ ?_ (by omega) (lt_of_le_of_lt htc'.1 (by norm_num)) hvc
  · rw [hR r]
    simp only [hms, shardChain, hr, ↓reduceIte]
  · rw [hR r, hsch (r + 6)]
    simp only [schedAt, hr, ↓reduceIte]
  · rw [hR r]
    exact hok (r + 6) (by omega)
  · rw [hR]
    simp only [hms, shardChain, lt_irrefl, ↓reduceIte]
  · rw [hR, hsch]
    simp only [schedAt, lt_irrefl, ↓reduceIte]
  · rw [hR]
    exact hok _ le_rfl

/-- **A shard**: from the states related after `γ`, the check of the shard that accepts with the
log-strict challenger accepts with the ideal challenger. -/
theorem shard_joint (hc : CouplingFacts .v6Batch l (pinnedGrammar P key sys) s₀ f)
    (hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds))
    (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order) (hfixed : sys.FixedOk)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    {pre : BatchPreamble Goldilocks Digest} (hpre : PreOk sys P.bounds.toBounds pre)
    {pm : RawMsg} (hpm : ∀ o ∈ pm, obs3Kind o = 1) (hpmne : pm ≠ []) {β γ z0 : GoldilocksExt3}
    {k : ℕ}
    (hk : k ≤ Admissible.boundsMax sys P.bounds) {hdr : ShardHeader Goldilocks Digest}
    (hh : pre.headers[k]? = some hdr) {pins : Array (Array GoldilocksExt3)}
    (hpins : shardPinsOk sys hdr.active pins = true) (H₁ : MerkleHasher Goldilocks Digest)
    (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest (prunedMmcs H₁).MultiProof
      (prunedMmcs H₂).MultiProof)
    {ms0 : ℕ → RawMsg} (h0 : ms0 0 = batchFirstMessage sys pre) (h1 : ms0 1 = pm)
    (h2 : ms0 2 = [.ext β]) {s : ChallengerState}
    {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (hA : RA .v6Batch l (pinnedGrammar P key sys) ms0 3 [.ext γ] s t)
    (h : shardOkPinned false (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l) sys (some s)
      β γ z0 k hdr pins proof = true) :
    shardOkPinned false (prunedMmcs H₁) (prunedMmcs H₂) (idealChal s₀ f) sys t β γ z0 k hdr pins
      proof = true :=
  shard_jointWith (qlog := Stark.quotientLog) (hc := hc) (hN := hN) (hNp := hNp) (hfixed := hfixed)
    (hfslots := hfslots) (hslots := hslots) (hpre := hpre) (hpm := hpm) (hpmne := hpmne) (hk := hk)
    (hh := hh) (hpins := hpins) (H₁ := H₁) (H₂ := H₂) (proof := proof) (h0 := h0) (h1 := h1)
    (h2 := h2) (hA := hA) (h := h) ..

end Shard

/-! ## The verdict -/

section Verdict

variable {σ σ' : Type}

/-- `z₀` and the state after it. -/
def z0Of (C : Challenger σ Goldilocks GoldilocksExt3 Digest) (init : σ)
    (sys : System Goldilocks Digest) (pre : BatchPreamble Goldilocks Digest) :
    GoldilocksExt3 × σ :=
  C.sampleExt (C.observeAll init (batchFirstMessage sys pre))

/-- `β`, `γ` and the state after them. -/
def lcOf (C : Challenger σ Goldilocks GoldilocksExt3 Digest) (init : σ)
    (sys : System Goldilocks Digest) (pre : BatchPreamble Goldilocks Digest)
    (pinned : Array (Array (Array GoldilocksExt3))) : GoldilocksExt3 × GoldilocksExt3 × σ :=
  lookupChallenges C (C.observeAll (z0Of C init sys pre).2 (pinnedMessage pinned))

/-- `verifyBatchPinned_of_joint`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBatchPinned_of_jointWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (C' : Challenger σ' Goldilocks GoldilocksExt3 Digest) (init : σ) (init' : σ')
    (sys : System Goldilocks Digest)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hz : (z0Of C' init' sys pb.batch.preamble).1 = (z0Of C init sys pb.batch.preamble).1)
    (hb : (lcOf C' init' sys pb.batch.preamble pb.pinned).1 =
      (lcOf C init sys pb.batch.preamble pb.pinned).1)
    (hg : (lcOf C' init' sys pb.batch.preamble pb.pinned).2.1 =
      (lcOf C init sys pb.batch.preamble pb.pinned).2.1)
    (hsh : ∀ x ∈ (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx,
      shardOkPinnedWith qlog false iM fM C sys (lcOf C init sys pb.batch.preamble pb.pinned).2.2
          (lcOf C init sys pb.batch.preamble pb.pinned).1
          (lcOf C init sys pb.batch.preamble pb.pinned).2.1 (z0Of C init sys pb.batch.preamble).1
          x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2 = true →
        shardOkPinnedWith qlog false iM fM C' sys
        (lcOf C' init' sys pb.batch.preamble pb.pinned).2.2
          (lcOf C init sys pb.batch.preamble pb.pinned).1
          (lcOf C init sys pb.batch.preamble pb.pinned).2.1 (z0Of C init sys pb.batch.preamble).1
          x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2 = true)
    (h : verifyBatchPinnedWith qlog false iM fM C init sys pb = true) :
    verifyBatchPinnedWith qlog false iM fM C' init' sys pb = true := by
  have e : ∀ {τ : Type} (D : Challenger τ Goldilocks GoldilocksExt3 Digest) (i : τ),
      verifyBatchPinnedWith qlog false iM fM D i sys pb =
        (pb.batch.preamble.headers.size != 0
          && pb.batch.preamble.headers.size == pb.batch.proofs.size
          && pinsOk sys pb.batch.preamble pb.pinned
          && ((messagesAccumulator (lcOf D i sys pb.batch.preamble pb.pinned).1
                (lcOf D i sys pb.batch.preamble pb.pinned).2.1
                (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
            && (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all
              (fun x => shardOkPinnedWith qlog false iM fM D sys
                (lcOf D i sys pb.batch.preamble pb.pinned).2.2
                (lcOf D i sys pb.batch.preamble pb.pinned).1
                (lcOf D i sys pb.batch.preamble pb.pinned).2.1
                (z0Of D i sys pb.batch.preamble).1 x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2)
            && pb.batch.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator (lcOf D i sys pb.batch.preamble pb.pinned).1
                (lcOf D i sys pb.batch.preamble pb.pinned).2.1
                (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
              == 0)) := fun _ _ => rfl
  rw [e] at h ⊢
  rw [hz, hb, hg]
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨hpre, ⟨hm, hall⟩, hsum⟩ := h
  exact ⟨hpre, ⟨hm, List.all_eq_true.mpr fun x hx => hsh x hx (List.all_eq_true.mp hall x hx)⟩,
    hsum⟩

/-- **The verdict reads the challenger through `z₀`, `β`, `γ` and the shards.** -/
theorem verifyBatchPinned_of_joint (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
    (C : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (C' : Challenger σ' Goldilocks GoldilocksExt3 Digest) (init : σ) (init' : σ')
    (sys : System Goldilocks Digest)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hz : (z0Of C' init' sys pb.batch.preamble).1 = (z0Of C init sys pb.batch.preamble).1)
    (hb : (lcOf C' init' sys pb.batch.preamble pb.pinned).1 =
      (lcOf C init sys pb.batch.preamble pb.pinned).1)
    (hg : (lcOf C' init' sys pb.batch.preamble pb.pinned).2.1 =
      (lcOf C init sys pb.batch.preamble pb.pinned).2.1)
    (hsh : ∀ x ∈ (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx,
      shardOkPinned false iM fM C sys (lcOf C init sys pb.batch.preamble pb.pinned).2.2
          (lcOf C init sys pb.batch.preamble pb.pinned).1
          (lcOf C init sys pb.batch.preamble pb.pinned).2.1 (z0Of C init sys pb.batch.preamble).1
          x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2 = true →
        shardOkPinned false iM fM C' sys (lcOf C' init' sys pb.batch.preamble pb.pinned).2.2
          (lcOf C init sys pb.batch.preamble pb.pinned).1
          (lcOf C init sys pb.batch.preamble pb.pinned).2.1 (z0Of C init sys pb.batch.preamble).1
          x.2 x.1.1 (pb.pinned.getD x.2 #[]) x.1.2 = true)
    (h : verifyBatchPinned false iM fM C init sys pb = true) :
    verifyBatchPinned false iM fM C' init' sys pb = true :=
  verifyBatchPinned_of_jointWith (qlog := Stark.quotientLog) (iM := iM) (fM := fM) (C := C)
    (C' := C') (init := init) (init' := init') (sys := sys) (pb := pb) (hz := hz) (hb := hb)
    (hg := hg) (hsh := hsh) (h := h) ..

end Verdict
/-! ## The walk -/

section Walk

theorem finalPoly_ne_of_shardOkPinnedWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {σ : Type} {iM : Mmcs Goldilocks Digest}
    {fM : Mmcs GoldilocksExt3 Digest} {C : Challenger σ Goldilocks GoldilocksExt3 Digest}
    {sys : System Goldilocks Digest} {s : σ} {β γ z0 : GoldilocksExt3} {k : ℕ}
    {hdr : ShardHeader Goldilocks Digest} {pins : Array (Array GoldilocksExt3)}
    {proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof}
    (h : shardOkPinnedWith qlog false iM fM C sys s β γ z0 k hdr pins proof = true) :
    proof.openingProof.finalPoly.size ≠ 0 := by
  unfold shardOkPinnedWith checkAfterChallengesPinned at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, verifyClaimsFromTensor,
    verifyFromTensor] at h
  have hsh := h.2.2.1.2.2.1
  simp only [Fri.shapeOk, Bool.and_eq_true, beq_iff_eq] at hsh
  rw [hsh.1.1.2]
  exact (Nat.two_pow_pos _).ne'

theorem finalPoly_ne_of_shardOkPinned {σ : Type} {iM : Mmcs Goldilocks Digest}
    {fM : Mmcs GoldilocksExt3 Digest} {C : Challenger σ Goldilocks GoldilocksExt3 Digest}
    {sys : System Goldilocks Digest} {s : σ} {β γ z0 : GoldilocksExt3} {k : ℕ}
    {hdr : ShardHeader Goldilocks Digest} {pins : Array (Array GoldilocksExt3)}
    {proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof}
    (h : shardOkPinned false iM fM C sys s β γ z0 k hdr pins proof = true) :
    proof.openingProof.finalPoly.size ≠ 0 :=
  finalPoly_ne_of_shardOkPinnedWith (qlog := Stark.quotientLog) (h := h)

theorem v6BatchInit_eq_absorbing (key : Wire.Key) :
    v6BatchInit key = absorbing (v6BatchInit key).input := by
  have hx := v6BatchInit_exhausted key
  have ho : (v6BatchInit key).output = [] := by
    show ([observeNat 3, observeNat 2, .digest key.vkDigest].foldl ChallengerState.observe3
      (ChallengerState.new (v6Seed key.params))).output = []
    simp only [List.foldl_cons, List.foldl_nil, observe3_eq, ChallengerState.observeBytes]
  generalize v6BatchInit key = x at hx ho ⊢
  obtain ⟨i, o, ex⟩ := x
  simp only at hx ho
  subst hx ho
  rfl

/-- `pinned_walk`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinned_walkWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest}
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (pinnedGrammar P key sys) s₀ f)
    (pb : Wire.PinnedBatch) (hpre : P.pinnedPreambleChecks sys pb.batch = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchPinnedWith qlog false (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key)) sys pb = true) :
    verifyBatchPinnedWith qlog false (prunedMmcs H₁) (prunedMmcs H₂)
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init sys pb = true := by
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
  obtain ⟨hzI, hβI, hγI, hA⟩ := prefix_joint (G := pinnedGrammar P key sys)
    (ms := shardChain m0 pm β γ 0 proof0 claims0 sys.fri) s₀ f hc (by omega)
    (hok0 0 (by omega)) (hok0 1 (by omega)) (hok0 2 (by omega)) (hsch0 0) (hsch0 1) (hsch0 2)
    hpmne hz hlc rfl
  -- the verdict
  rw [← hinit] at hz
  have hzI' : (z0Of (idealChal s₀ f) UStateTensor.init sys pre).1 = z0 := hzI
  have hβI' : (lcOf (idealChal s₀ f) UStateTensor.init sys pre pb.pinned).1 = β := hβI
  have hγI' : (lcOf (idealChal s₀ f) UStateTensor.init sys pre pb.pinned).2.1 = γ := hγI
  have hA' : RA .v6Batch l (pinnedGrammar P key sys) (shardChain m0 pm β γ 0 proof0 claims0 sys.fri)
      3 [.ext γ] sγ (lcOf (idealChal s₀ f) UStateTensor.init sys pre pb.pinned).2.2 := hA
  refine verifyBatchPinned_of_jointWith (qlog := qlog) (prunedMmcs H₁) (prunedMmcs H₂) (strictLog .v6Batch l)
    (idealChal s₀ f) (some (v6BatchInit key)) UStateTensor.init sys pb
    (by rw [hz0, hzI']) (by rw [hlc0, hβI']) (by rw [hlc0, hγI']) ?_ hstrict
  intro x hx hsx
  rw [hlc0, hz0] at hsx ⊢
  obtain ⟨hxh, hxp⟩ := mem_zip_zipIdx hx
  have hk : x.2 < pre.headers.size := (Array.getElem?_eq_some_iff.mp hxh).1
  have hx1 : pre.headers[x.2] = x.1.1 := (Array.getElem?_eq_some_iff.mp hxh).2
  have hpinsx := hpinsk x.2 hk
  rw [hx1] at hpinsx
  exact shard_jointWith (qlog := qlog) hc hN hNp hfixed hfslots hslots hPre hpm hpmne
    ((Nat.le_of_lt hk).trans (hshards.trans hN.shards)) hxh hpinsx H₁ H₂ x.1.2 rfl rfl rfl hA' hsx

/-- **The walk.** The binary pinned verifier that accepts with the log-strict challenger of a
log whose rounds carry the challenges of `f` accepts with the ideal challenger of `f`. -/
theorem pinned_walk {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest}
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) {l : Log ByteAns} {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hc : CouplingFacts .v6Batch l (pinnedGrammar P key sys) s₀ f)
    (pb : Wire.PinnedBatch) (hpre : P.pinnedPreambleChecks sys pb.batch = true)
    (H₁ : MerkleHasher Goldilocks Digest) (H₂ : MerkleHasher GoldilocksExt3 Digest)
    (hstrict : verifyBatchPinned false (prunedMmcs H₁) (prunedMmcs H₂)
      (strictLog .v6Batch l) (some (v6BatchInit key)) sys pb = true) :
    verifyBatchPinned false (prunedMmcs H₁) (prunedMmcs H₂)
      (uChallengerTensor (spongeToFS s₀ f) GoldilocksExt3.starkModel.toFieldModel)
      UStateTensor.init sys pb = true :=
  pinned_walkWith (qlog := Stark.quotientLog) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) (hc := hc) (pb := pb) (hpre := hpre)
    (H₁ := H₁) (H₂ := H₂) (hstrict := hstrict) ..

/-- `pinnedWalk_walk`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinnedWalk_walkWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest}
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) : PinnedSim.WalkWith qlog P key sys (pinnedGrammar P key sys) s₀ fslots slots :=
  fun _ _ hc pb hpre H₁ H₂ hstrict =>
    pinned_walkWith (qlog := qlog) hadm hpinOk hmainOk hfslots hslots s₀ hc pb hpre H₁ H₂ hstrict

/-- `pinned_walk` as the walk statement of `P3/PinnedSim.lean`. -/
theorem pinnedWalk_walk {P : Profile} {key : Wire.Key} {sys : System Goldilocks Digest}
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ : Digest) : PinnedSim.Walk P key sys (pinnedGrammar P key sys) s₀ fslots slots :=
  pinnedWalk_walkWith (qlog := Stark.quotientLog) (hadm := hadm) (hpinOk := hpinOk)
    (hmainOk := hmainOk) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀)

/-- The properties of the grammar the coupling of the transcript simulator reads: the input
buffer before the first hash has a digest's worth of bytes, a message is parsed from one byte
string only, and no round after the first is empty. -/
theorem pinnedGrammar_props (P : Profile) (key : Wire.Key) (sys : System Goldilocks Digest) :
    32 ≤ (pinnedGrammar P key sys).initBytes.size ∧
      (∀ hist b b' m, (pinnedGrammar P key sys).parse hist b = some m →
        (pinnedGrammar P key sys).parse hist b' = some m → b = b') ∧
      ∀ hist, hist ≠ [] → (pinnedGrammar P key sys).parse hist ByteArray.empty = none :=
  ⟨pinnedGrammar_initBytes_size P key sys, pinnedGrammar_parse_inj key,
    pinnedGrammar_parse_empty key⟩

end Walk

end Cryptix.CertiFRI.P3.PinnedWalk
