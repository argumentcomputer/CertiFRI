import CertiFriProofs.P3.OracleSplit
import CertiFriProofs.P3.VerifyBytesPinnedComplete
import CertiFriProofs.P3.VerifyBytesComplete

/-!
# The honest run's challenges as an oracle computation

Fix the oracle `GM` of the Merkle hashes. The commitments of the honest prover are then fixed
functions of the witness and of the challenges sampled before them, and every challenge is
sampled by the byte challenger from the transcript oracle. This file writes the part of the
honest run that produces the challenges `z₀`, `β`, `γ` and the points `ζ_h` as an oracle
computation over the transcript oracle `GT`, and shows that run against `GT` it gives the
challenges of the honest run under `mix GM GT`.

* `sampleBaseWithC`, `sampleExt3OptC`, `sampleExt3C`: the challenger's rejection sampling as
  oracle computations, equal to `sampleBaseWith`, `sampleExt3?`, `sampleExt3` when run.
* `msg2Of`, `quotOf`: the second message and the quotient commitment of shard `h` of the honest
  prover, as functions of `β`, `γ` and `α`; `zetaC` samples `α` and `ζ` from a shard's state.
* `honestRunC` (pinned) and `honestRunUC` (unpinned): the challenge part of the honest run,
  returning whether the challenges are good. `run_honestRunC`: run against `GT` it returns
  `true` exactly when `ChallengesGood` holds for `honestChallengeTuple P (mix GM GT) …`, and
  likewise `run_honestRunUC` for `ChallengesGoodU`.
-/

namespace CertiFri.P3.HonestRunC

open CertiFri CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Exec CertiFri.Exec.Stark
  CertiFri.P3.Wire CertiFri.P3.ByteOracle CertiFri.P3.Complete CertiFri.Oracle
  CertiFri.Oracle.OracleComp Encoding HonestRunOracle OracleSplit

/-- The observations the byte challenger of the cubic extension absorbs. -/
abbrev Obs : Type := Observation Goldilocks GoldilocksExt3 Digest

/-! ## Sampling as oracle computations -/

/-- `ChallengerState.sampleBaseWith` with the transcript hash answered by the oracle. -/
def sampleBaseWithC : ℕ → ChallengerState →
    OracleComp ByteAns (Option (Goldilocks × ChallengerState))
  | 0, _ => .pure none
  | n + 1, s =>
    if s.exhausted then .pure none
    else (sampleWordC s).bind fun r =>
      match Goldilocks.ofCanonical? r.1 with
      | some a => .pure (some (a, r.2))
      | none => sampleBaseWithC n r.2

theorem run_sampleBaseWithC (G : DomainSep.KeyedInput → Digest) :
    ∀ (n : ℕ) (s : ChallengerState),
      (sampleBaseWithC n s).run G = ChallengerState.sampleBaseWith (transcriptOf .v6Batch G) n s
  | 0, _ => rfl
  | n + 1, s => by
    cases hs : s.exhausted
    · have hl : sampleBaseWithC (n + 1) s = (sampleWordC s).bind fun r =>
          match Goldilocks.ofCanonical? r.1 with
          | some a => .pure (some (a, r.2))
          | none => sampleBaseWithC n r.2 := by
        rw [sampleBaseWithC, hs]; rfl
      have hr : ChallengerState.sampleBaseWith (transcriptOf .v6Batch G) (n + 1) s =
          match Goldilocks.ofCanonical?
              (ChallengerState.sampleWord (transcriptOf .v6Batch G) s).1 with
          | some a => some (a, (ChallengerState.sampleWord (transcriptOf .v6Batch G) s).2)
          | none => ChallengerState.sampleBaseWith (transcriptOf .v6Batch G) n
              (ChallengerState.sampleWord (transcriptOf .v6Batch G) s).2 := by
        rw [ChallengerState.sampleBaseWith, hs]; rfl
      rw [hl, hr, run_bind, run_sampleWordC]
      beta_reduce
      cases Goldilocks.ofCanonical? (ChallengerState.sampleWord (transcriptOf .v6Batch G) s).1 with
      | some a => rfl
      | none => exact run_sampleBaseWithC G n _
    · have hl : sampleBaseWithC (n + 1) s = .pure none := by
        rw [sampleBaseWithC, hs]; rfl
      have hr : ChallengerState.sampleBaseWith (transcriptOf .v6Batch G) (n + 1) s = none := by
        rw [ChallengerState.sampleBaseWith, hs]; rfl
      rw [hl, hr]
      rfl

/-- `ChallengerState.sampleExt3?` with the transcript hash answered by the oracle. -/
def sampleExt3OptC (s : ChallengerState) :
    OracleComp ByteAns (Option (GoldilocksExt3 × ChallengerState)) :=
  (sampleBaseWithC ChallengerState.rejectionFuel s).bind fun
    | none => .pure none
    | some (c0, s1) => (sampleBaseWithC ChallengerState.rejectionFuel s1).bind fun
      | none => .pure none
      | some (c1, s2) => (sampleBaseWithC ChallengerState.rejectionFuel s2).bind fun
        | none => .pure none
        | some (c2, s3) => .pure (some (⟨c0, c1, c2⟩, s3))

theorem run_sampleExt3OptC (G : DomainSep.KeyedInput → Digest) (s : ChallengerState) :
    (sampleExt3OptC s).run G = ChallengerState.sampleExt3? (transcriptOf .v6Batch G) s := by
  unfold sampleExt3OptC ChallengerState.sampleExt3? ChallengerState.sampleBase
  rw [run_bind, run_sampleBaseWithC]
  cases ChallengerState.sampleBaseWith (transcriptOf .v6Batch G) ChallengerState.rejectionFuel s
    with
  | none => rfl
  | some p =>
    obtain ⟨c0, s1⟩ := p
    show ((sampleBaseWithC ChallengerState.rejectionFuel s1).bind _).run G = _
    rw [run_bind, run_sampleBaseWithC]
    cases ChallengerState.sampleBaseWith (transcriptOf .v6Batch G) ChallengerState.rejectionFuel
        s1 with
    | none => rfl
    | some q =>
      obtain ⟨c1, s2⟩ := q
      show ((sampleBaseWithC ChallengerState.rejectionFuel s2).bind _).run G = _
      rw [run_bind, run_sampleBaseWithC]
      cases ChallengerState.sampleBaseWith (transcriptOf .v6Batch G)
          ChallengerState.rejectionFuel s2 with
      | none => rfl
      | some r => obtain ⟨c2, s3⟩ := r; rfl

/-- `ChallengerState.sampleExt3` with the transcript hash answered by the oracle. -/
def sampleExt3C (s : ChallengerState) : OracleComp ByteAns (GoldilocksExt3 × ChallengerState) :=
  (sampleExt3OptC s).bind fun
    | some res => .pure res
    | none => .pure (0, { s with output := [], exhausted := true })

theorem run_sampleExt3C (G : DomainSep.KeyedInput → Digest) (s : ChallengerState) :
    (sampleExt3C s).run G = ChallengerState.sampleExt3 (transcriptOf .v6Batch G) s := by
  unfold sampleExt3C ChallengerState.sampleExt3
  rw [run_bind, run_sampleExt3OptC]
  cases ChallengerState.sampleExt3? (transcriptOf .v6Batch G) s with
  | none => rfl
  | some res => rfl

/-- The challenger of the `v6` batch domain samples an extension element with `sampleExt3`. -/
theorem challengerOf_sampleExt (G : DomainSep.KeyedInput → Digest) (s : ChallengerState) :
    (challengerOf .v6Batch G).sampleExt s = ChallengerState.sampleExt3 (transcriptOf .v6Batch G) s :=
  rfl

/-- The challenger of the `v6` batch domain absorbs a list with `observeAll3`. -/
theorem challengerOf_observeAll (G : DomainSep.KeyedInput → Digest) (s : ChallengerState)
    (obs : List Obs) : (challengerOf .v6Batch G).observeAll s obs = observeAll3 s obs :=
  rfl

/-! ## Lists of computations -/

/-- Run `f h` for each `h` of the list in turn and collect the results. -/
def listC {β : Type} (f : ℕ → OracleComp ByteAns β) : List ℕ → OracleComp ByteAns (List β)
  | [] => .pure []
  | h :: hs => (f h).bind fun b => (listC f hs).bind fun bs => .pure (b :: bs)

theorem run_listC {β : Type} (G : DomainSep.KeyedInput → Digest) (f : ℕ → OracleComp ByteAns β) :
    ∀ hs : List ℕ, (listC f hs).run G = hs.map fun h => (f h).run G
  | [] => rfl
  | h :: hs => by
    simp only [listC, run_bind, run_pure, run_listC G f hs, List.map_cons]

theorem getD_map_range {β : Type} (f : ℕ → β) (d : β) {S h : ℕ} (hh : h < S) :
    ((List.range S).map f).getD h d = f h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hh]
  rfl

/-! ## The shards' challenges -/

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)

/-- The second message of the honest proof of a shard with witness `w` and polynomials `P`
under the commitment `cm`, for the lookup challenges `β`, `γ`. -/
noncomputable def msg2Of (cm : List (Merkle.Matrix Goldilocks) → Digest) (w : ShardWitness Goldilocks)
    (P : ShardPolys Fp3Model) (β γ : GoldilocksExt3) : List Obs :=
  .digest (cm (stage2Mats starkModel sys w P (starkModel.ext.toModel β) (starkModel.ext.toModel γ)
      (starkModel.ext.toModel (claimsAccumulator β γ w.claims).2))) ::
    (((activeIndices w.active).zipIdx.map fun p =>
      rep starkModel (P.accOut (starkModel.ext.toModel β) (starkModel.ext.toModel γ)
        (starkModel.ext.toModel (claimsAccumulator β γ w.claims).2) p.2)).toArray).toList.map .ext

/-- The quotient commitment of the honest proof of a shard, for the lookup challenges `β`, `γ`
and the constraint challenge `α`. -/
noncomputable def quotOf (cm : List (Merkle.Matrix Goldilocks) → Digest) (w : ShardWitness Goldilocks)
    (P : ShardPolys Fp3Model) (β γ α : GoldilocksExt3) : Digest :=
  cm (quotientMats starkModel sys w P (starkModel.ext.toModel β) (starkModel.ext.toModel γ)
    (starkModel.ext.toModel (claimsAccumulator β γ w.claims).2) (starkModel.ext.toModel α))

/-- The out-of-domain point of a shard from its state `s`: absorb the second message, sample `α`,
absorb the quotient commitment, sample `ζ`. -/
noncomputable def zetaH (hash : ByteArray → ByteArray) (msg2 : List Obs)
    (quot : GoldilocksExt3 → Digest) (s : ChallengerState) : GoldilocksExt3 :=
  (ChallengerState.sampleExt3 hash
    (ChallengerState.observe3 (ChallengerState.sampleExt3 hash (observeAll3 s msg2)).2
      (.digest (quot (ChallengerState.sampleExt3 hash (observeAll3 s msg2)).1)))).1

/-- `zetaH` as an oracle computation. -/
noncomputable def zetaC (msg2 : List Obs) (quot : GoldilocksExt3 → Digest) (s : ChallengerState) :
    OracleComp ByteAns GoldilocksExt3 :=
  (sampleExt3C (observeAll3 s msg2)).bind fun a =>
    (sampleExt3C (ChallengerState.observe3 a.2 (.digest (quot a.1)))).bind fun z => .pure z.1

theorem run_zetaC (G : DomainSep.KeyedInput → Digest) (msg2 : List Obs)
    (quot : GoldilocksExt3 → Digest) (s : ChallengerState) :
    (zetaC msg2 quot s).run G = zetaH (transcriptOf .v6Batch G) msg2 quot s := by
  unfold zetaC zetaH
  simp only [run_bind, run_sampleExt3C, run_pure]

/-- **The out-of-domain point of the honest proof of a pinned shard** is `zetaH` of its second
message and quotient commitment. -/
theorem honestShardProof_zeta {IP CP : Type} (G : DomainSep.KeyedInput → Digest)
    (cm : List (Merkle.Matrix Goldilocks) → Digest)
    (prove : ChallengerState → FriParams → Committed Goldilocks Fp3Model →
      Array (CommitmentOpening GoldilocksExt3 Digest) → FriProof Goldilocks GoldilocksExt3 Digest IP CP)
    (w : ShardWitness Goldilocks) (P : ShardPolys Fp3Model) (s : ChallengerState)
    (β γ z0 : GoldilocksExt3) (pins : Array (Array GoldilocksExt3)) :
    (mainChallenges (challengerOf .v6Batch G) s
      (honestShardProof starkModel sys T cm (challengerOf .v6Batch G) prove w P s β γ z0 pins)).zeta =
      zetaH (transcriptOf .v6Batch G) (msg2Of sys cm w P β γ) (quotOf sys cm w P β γ) s :=
  rfl

/-- **The out-of-domain point of the honest proof of an unpinned shard** is `zetaH` of its second
message and quotient commitment. -/
theorem honestShardProofUnpinned_zeta {IP CP : Type} (G : DomainSep.KeyedInput → Digest)
    (cm : List (Merkle.Matrix Goldilocks) → Digest)
    (prove : ChallengerState → FriParams → Committed Goldilocks Fp3Model →
      Array (CommitmentOpening GoldilocksExt3 Digest) → FriProof Goldilocks GoldilocksExt3 Digest IP CP)
    (w : ShardWitness Goldilocks) (P : ShardPolys Fp3Model) (s : ChallengerState)
    (β γ : GoldilocksExt3) :
    (mainChallenges (challengerOf .v6Batch G) s
      (honestShardProofUnpinned starkModel sys T cm (challengerOf .v6Batch G) prove w P s β γ)).zeta =
      zetaH (transcriptOf .v6Batch G) (msg2Of sys cm w P β γ) (quotOf sys cm w P β γ) s :=
  rfl

/-! ## The honest run -/

variable (key : Key) (bw : BatchWitness Goldilocks)

/-- The commitment of the input scheme under the Merkle oracle `GM`. -/
noncomputable def cmOf (GM : DomainSep.KeyedInput → Digest) : List (Merkle.Matrix Goldilocks) → Digest :=
  Merkle.root (baseHasherOf .v6Batch GM)

/-- The polynomials of shard `h` of the honest prover. -/
noncomputable def polysOf (h : ℕ) : ShardPolys Fp3Model :=
  honestShardPolys starkModel sys T (bw.shardAt h)

/-- The state of the honest run after the preamble. -/
noncomputable def preambleState (GM : DomainSep.KeyedInput → Digest) : ChallengerState :=
  observeAll3 (v6BatchInit key)
    (batchFirstMessage sys (honestPreamble starkModel sys (cmOf GM) bw (polysOf sys T bw)))

/-- The pinned values of the honest run at the pinning point `z0`. -/
noncomputable def pinsAt (z0 : GoldilocksExt3) : Array (Array (Array GoldilocksExt3)) :=
  Array.ofFn (n := bw.shards.size) fun h =>
    honestPins starkModel sys T (bw.shardAt h.val) (polysOf sys T bw h.val)
      (starkModel.ext.toModel z0)

/-- The challenges as the completeness statement takes them. -/
noncomputable def tupleOf (z0 β γ : GoldilocksExt3) (zs : List GoldilocksExt3) :
    CompletenessChallenges Fp3Model bw.shards.size where
  z0 := starkModel.ext.toModel z0
  beta := starkModel.ext.toModel β
  gamma := starkModel.ext.toModel γ
  zeta h := starkModel.ext.toModel (zs.getD h.val 0)

/-- The challenges of a run without pinning, whose pinning point is zero. -/
noncomputable def tupleOfU (β γ : GoldilocksExt3) (zs : List GoldilocksExt3) :
    CompletenessChallenges Fp3Model bw.shards.size where
  z0 := 0
  beta := starkModel.ext.toModel β
  gamma := starkModel.ext.toModel γ
  zeta h := starkModel.ext.toModel (zs.getD h.val 0)

/-- The out-of-domain point of shard `h` as an oracle computation, from the state `sβγ` after the
lookup challenges. -/
noncomputable def shardZetaC (GM : DomainSep.KeyedInput → Digest) (sβγ : ChallengerState)
    (β γ : GoldilocksExt3) (h : ℕ) : OracleComp ByteAns GoldilocksExt3 :=
  zetaC (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
    (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ)
    (ChallengerState.observe3 sβγ (observeNat h))

/-- The lookup challenges and the shards' points, as an oracle computation from the state `s`
from which `β` is sampled. -/
noncomputable def lookupRestC (GM : DomainSep.KeyedInput → Digest) (s : ChallengerState) :
    OracleComp ByteAns (GoldilocksExt3 × GoldilocksExt3 × List GoldilocksExt3) :=
  (sampleExt3C s).bind fun b =>
    (sampleExt3C (ChallengerState.observe3 b.2 (.ext b.1))).bind fun g =>
      (listC (shardZetaC sys T bw GM (ChallengerState.observe3 g.2 (.ext g.1)) b.1 g.1)
        (List.range bw.shards.size)).bind fun zs => .pure (b.1, g.1, zs)

open Classical in
/-- **The challenge part of the pinned honest run** over the transcript oracle, for the Merkle
oracle `GM`: sample `z₀`, absorb the pinned values, then the lookup challenges and the points of
the shards; return whether the challenges are good. -/
noncomputable def honestRunC (GM : DomainSep.KeyedInput → Digest) : OracleComp ByteAns Bool :=
  (sampleExt3C (preambleState sys T key bw GM)).bind fun z =>
    (lookupRestC sys T bw GM (observeAll3 z.2 (pinnedMessage (pinsAt sys T bw z.1)))).bind
      fun r => .pure (decide (ChallengesGood starkModel sys T bw (tupleOf bw z.1 r.1 r.2.1 r.2.2)))

open Classical in
/-- **The challenge part of the unpinned honest run** over the transcript oracle: the lookup
challenges right after the preamble, then the points of the shards. -/
noncomputable def honestRunUC (GM : DomainSep.KeyedInput → Digest) : OracleComp ByteAns Bool :=
  (lookupRestC sys T bw GM (preambleState sys T key bw GM)).bind fun r =>
    .pure (decide (ChallengesGoodU starkModel sys T bw (tupleOfU bw r.1 r.2.1 r.2.2)))

/-! ## The runs -/

/-- Two tuples of challenges with equal components are equal. -/
theorem tuple_ext {S : ℕ} {a a' b b' c c' : Fp3Model} {z z' : Fin S → Fp3Model} (ha : a = a')
    (hb : b = b') (hc : c = c') (hz : z = z') :
    (⟨a, b, c, z⟩ : CompletenessChallenges Fp3Model S) = ⟨a', b', c', z'⟩ := by
  subst ha hb hc hz
  rfl

/-- `lookupRestC` run against `GT`, in closed form. -/
noncomputable def lookupRestH (GM GT : DomainSep.KeyedInput → Digest) (s : ChallengerState) :
    GoldilocksExt3 × GoldilocksExt3 × List GoldilocksExt3 :=
  let hash := transcriptOf .v6Batch GT
  let b := ChallengerState.sampleExt3 hash s
  let g := ChallengerState.sampleExt3 hash (ChallengerState.observe3 b.2 (.ext b.1))
  (b.1, g.1, (List.range bw.shards.size).map fun h =>
    zetaH hash (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) b.1 g.1)
      (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) b.1 g.1)
      (ChallengerState.observe3 (ChallengerState.observe3 g.2 (.ext g.1)) (observeNat h)))

theorem run_lookupRestC (GM GT : DomainSep.KeyedInput → Digest) (s : ChallengerState) :
    (lookupRestC sys T bw GM s).run GT = lookupRestH sys T bw GM GT s := by
  unfold lookupRestC lookupRestH shardZetaC
  simp only [run_bind, run_sampleExt3C, run_pure, run_listC, run_zetaC]

/-- The pinned honest tuple, with the Merkle hashes answered by `GM` and the transcript by
`GT`. -/
theorem honestChallengeTuple_mix (P : Profile) (GM GT : DomainSep.KeyedInput → Digest)
    (grind : ChallengerState → ℕ → Goldilocks) :
    honestChallengeTuple P (mix GM GT) key sys T bw grind =
      tupleOf bw
        (ChallengerState.sampleExt3 (transcriptOf .v6Batch GT) (preambleState sys T key bw GM)).1
        (lookupRestH sys T bw GM GT (observeAll3
          (ChallengerState.sampleExt3 (transcriptOf .v6Batch GT) (preambleState sys T key bw GM)).2
          (pinnedMessage (pinsAt sys T bw
            (ChallengerState.sampleExt3 (transcriptOf .v6Batch GT)
              (preambleState sys T key bw GM)).1)))).1
        (lookupRestH sys T bw GM GT (observeAll3
          (ChallengerState.sampleExt3 (transcriptOf .v6Batch GT) (preambleState sys T key bw GM)).2
          (pinnedMessage (pinsAt sys T bw
            (ChallengerState.sampleExt3 (transcriptOf .v6Batch GT)
              (preambleState sys T key bw GM)).1)))).2.1
        (lookupRestH sys T bw GM GT (observeAll3
          (ChallengerState.sampleExt3 (transcriptOf .v6Batch GT) (preambleState sys T key bw GM)).2
          (pinnedMessage (pinsAt sys T bw
            (ChallengerState.sampleExt3 (transcriptOf .v6Batch GT)
              (preambleState sys T key bw GM)).1)))).2.2 := by
  unfold honestChallengeTuple
  rw [challengerOf_mix, baseHasherOf_mix, ext3HasherOf_mix]
  unfold tupleOf
  refine tuple_ext rfl rfl rfl (funext fun h => ?_)
  unfold lookupRestH
  dsimp only
  rw [getD_map_range _ _ h.isLt]
  rfl

theorem run_honestRunC (GM GT : DomainSep.KeyedInput → Digest) (P : Profile)
    (grind : ChallengerState → ℕ → Goldilocks) :
    (honestRunC sys T key bw GM).run GT = true ↔
      ChallengesGood starkModel sys T bw (honestChallengeTuple P (mix GM GT) key sys T bw grind) := by
  rw [honestChallengeTuple_mix]
  unfold honestRunC
  simp only [run_bind, run_sampleExt3C, run_pure, run_lookupRestC]
  exact decide_eq_true_iff

/-- The unpinned honest tuple, with the Merkle hashes answered by `GM` and the transcript by
`GT`. -/
theorem honestChallengeTupleU_mix (P : Profile) (GM GT : DomainSep.KeyedInput → Digest)
    (grind : ChallengerState → ℕ → Goldilocks) :
    honestChallengeTupleU P (mix GM GT) key sys T bw grind =
      tupleOfU bw
        (lookupRestH sys T bw GM GT (preambleState sys T key bw GM)).1
        (lookupRestH sys T bw GM GT (preambleState sys T key bw GM)).2.1
        (lookupRestH sys T bw GM GT (preambleState sys T key bw GM)).2.2 := by
  unfold honestChallengeTupleU
  rw [challengerOf_mix, baseHasherOf_mix, ext3HasherOf_mix]
  unfold tupleOfU
  refine tuple_ext rfl rfl rfl (funext fun h => ?_)
  unfold lookupRestH
  dsimp only
  rw [getD_map_range _ _ h.isLt]
  rfl

theorem run_honestRunUC (GM GT : DomainSep.KeyedInput → Digest) (P : Profile)
    (grind : ChallengerState → ℕ → Goldilocks) :
    (honestRunUC sys T key bw GM).run GT = true ↔
      ChallengesGoodU starkModel sys T bw
        (honestChallengeTupleU P (mix GM GT) key sys T bw grind) := by
  rw [honestChallengeTupleU_mix]
  unfold honestRunUC
  simp only [run_bind, run_pure, run_lookupRestC]
  exact decide_eq_true_iff

end CertiFri.P3.HonestRunC
