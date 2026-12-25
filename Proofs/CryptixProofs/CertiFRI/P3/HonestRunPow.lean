import CryptixProofs.CertiFRI.P3.PowProgramFri
import CryptixProofs.CertiFRI.P3.CompleteEnd

/-!
# The honest run with its proof of work, as an oracle computation

`HonestRunC.honestRunC` stops at the points `ζ_h` of the shards. Here every shard continues, from
the state after `ζ_h`, with the transcript of its opening prover (`pcsProg`), the witness searches
replaced by the queries of a list of candidates (`Pw.execP`):

* `shardProg`, `shardProgU`: the routine of the opening prover of shard `h`, pinned and unpinned,
  for the challenges sampled before it.
* `honestRunPowC`, `honestRunPowUC`: the challenge part of the honest run followed by the
  routines; `true` when the challenges are good and every routine succeeds.
* `run_honestRunPowC`, `run_honestRunPowUC`: run against `GT`, `true` gives the good challenges of
  the honest run under `mix GM GT` (`ChallengesGood`, `ChallengesGoodU`) and the proof of work of
  that run (`HonestPowOk`, `HonestPowOkU`) for the search `grindList` over the candidates.
-/

namespace Cryptix.CertiFRI.P3.HonestRunPow

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.OracleComp Encoding HonestRunOracle OracleSplit HonestRunC HonestRunBound
  GoldilocksExt3 PowSearch PowProgram Pw

/-! ## The opening call of a shard -/

section Call

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
  (chal : Challenger ChallengerState Goldilocks GoldilocksExt3 Digest)
  (cm : List (Merkle.Matrix Goldilocks) → Digest)

/-- The constraint challenge of a shard from its state `s`, with the state after it. -/
noncomputable def alphaOf (w : ShardWitness Goldilocks) (Pp : ShardPolys Fp3Model)
    (s : ChallengerState) (β γ : GoldilocksExt3) : GoldilocksExt3 × ChallengerState :=
  chal.sampleExt (chal.observeAll s (msg2Of sys cm w Pp β γ))

/-- The out-of-domain point of a shard from its state `s`, with the state after it. -/
noncomputable def zetaOf (w : ShardWitness Goldilocks) (Pp : ShardPolys Fp3Model)
    (s : ChallengerState) (β γ : GoldilocksExt3) : GoldilocksExt3 × ChallengerState :=
  chal.sampleExt (chal.observe (alphaOf sys chal cm w Pp s β γ).2
    (.digest (quotOf sys cm w Pp β γ (alphaOf sys chal cm w Pp s β γ).1)))

/-- The committed data of the opening call of a shard. -/
noncomputable def cwOf (w : ShardWitness Goldilocks) (Pp : ShardPolys Fp3Model)
    (β γ α : GoldilocksExt3) : Committed Goldilocks Fp3Model :=
  shardCommitted starkModel sys T w Pp (starkModel.ext.toModel β) (starkModel.ext.toModel γ)
    (starkModel.ext.toModel (claimsAccumulator β γ w.claims).2) (starkModel.ext.toModel α)

/-- The skeleton of the honest proof of a shard, without its opening proof. -/
noncomputable def skelOf (w : ShardWitness Goldilocks) (Pp : ShardPolys Fp3Model)
    (β γ α ζ : GoldilocksExt3) : Proof Goldilocks GoldilocksExt3 Digest Unit Unit :=
  shardSkeleton starkModel sys T cm w Pp (starkModel.ext.toModel β) (starkModel.ext.toModel γ)
    (starkModel.ext.toModel (claimsAccumulator β γ w.claims).2) (starkModel.ext.toModel α)
    (starkModel.ext.toModel ζ)
    (cm (stage2Mats starkModel sys w Pp (starkModel.ext.toModel β) (starkModel.ext.toModel γ)
      (starkModel.ext.toModel (claimsAccumulator β γ w.claims).2)))
    (quotOf sys cm w Pp β γ α) emptyFriProof

/-- The pinned opening claims of a shard. -/
noncomputable def claimsOf (w : ShardWitness Goldilocks) (Pp : ShardPolys Fp3Model)
    (β γ z0 α ζ : GoldilocksExt3) : Array (CommitmentOpening GoldilocksExt3 Digest) :=
  openingClaimsPinned sys (skelOf sys T cm w Pp β γ α ζ) ζ z0
    (honestPins starkModel sys T w Pp (starkModel.ext.toModel z0))

/-- The opening claims of a shard without pinning. -/
noncomputable def claimsOfU (w : ShardWitness Goldilocks) (Pp : ShardPolys Fp3Model)
    (β γ α ζ : GoldilocksExt3) : Array (CommitmentOpening GoldilocksExt3 Digest) :=
  openingClaims sys (skelOf sys T cm w Pp β γ α ζ) ζ

/-- **The condition at the opening call of a pinned shard**, in closed form. -/
theorem shardPre_eq {IP CP : Type}
    {check : ChallengerState → FriParams → Array (CommitmentOpening GoldilocksExt3 Digest) →
      FriProof Goldilocks GoldilocksExt3 Digest IP CP → Bool}
    (prover : PcsProver starkModel cm check) (w : ShardWitness Goldilocks)
    (Pp : ShardPolys Fp3Model) (s : ChallengerState) (β γ z0 : GoldilocksExt3) (h : ℕ) :
    ShardPre starkModel sys T cm chal prover w Pp s β γ z0 h =
      prover.pre (zetaOf sys chal cm w Pp (chal.observe s (observeNat h)) β γ).2 sys.fri
        (cwOf sys T w Pp β γ (alphaOf sys chal cm w Pp (chal.observe s (observeNat h)) β γ).1)
        (claimsOf sys T cm w Pp β γ z0
          (alphaOf sys chal cm w Pp (chal.observe s (observeNat h)) β γ).1
          (zetaOf sys chal cm w Pp (chal.observe s (observeNat h)) β γ).1) :=
  rfl

/-- **The condition at the opening call of an unpinned shard**, in closed form. -/
theorem shardPreU_eq {IP CP : Type}
    {check : ChallengerState → FriParams → Array (CommitmentOpening GoldilocksExt3 Digest) →
      FriProof Goldilocks GoldilocksExt3 Digest IP CP → Bool}
    (prover : PcsProver starkModel cm check) (w : ShardWitness Goldilocks)
    (Pp : ShardPolys Fp3Model) (s : ChallengerState) (β γ : GoldilocksExt3) (h : ℕ) :
    ShardPreU starkModel sys T cm chal prover w Pp s β γ h =
      prover.pre (zetaOf sys chal cm w Pp (chal.observe s (observeNat h)) β γ).2 sys.fri
        (cwOf sys T w Pp β γ (alphaOf sys chal cm w Pp (chal.observe s (observeNat h)) β γ).1)
        (claimsOfU sys T cm w Pp β γ
          (alphaOf sys chal cm w Pp (chal.observe s (observeNat h)) β γ).1
          (zetaOf sys chal cm w Pp (chal.observe s (observeNat h)) β γ).1) :=
  rfl

end Call

/-! ## The run -/

section Run

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (key : Key)
  (bw : BatchWitness Goldilocks)

/-- The routine of the opening prover of pinned shard `h`, for the lookup challenges `β`, `γ`,
the pinning point `z0`, the constraint challenge `α` and the out-of-domain point `ζ`. -/
noncomputable def shardProg (P : Profile) (GM : DomainSep.KeyedInput → Digest)
    (β γ z0 : GoldilocksExt3) (h : ℕ) (α ζ : GoldilocksExt3) : Pw Unit :=
  pcsProg P.multiArity (HonestMmcs.pruned (ext3HasherOf .v6Batch GM)) sys.fri
    (cwOf sys T (bw.shardAt h) (polysOf sys T bw h) β γ α)
    (claimsOf sys T (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ z0 α ζ)

/-- The routine of the opening prover of unpinned shard `h`. -/
noncomputable def shardProgU (P : Profile) (GM : DomainSep.KeyedInput → Digest)
    (β γ : GoldilocksExt3) (h : ℕ) (α ζ : GoldilocksExt3) : Pw Unit :=
  pcsProg P.multiArity (HonestMmcs.pruned (ext3HasherOf .v6Batch GM)) sys.fri
    (cwOf sys T (bw.shardAt h) (polysOf sys T bw h) β γ α)
    (claimsOfU sys T (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) β γ α ζ)

/-- **A shard with its opening transcript**: from the state `s` of the shard, absorb its second
message, sample `α`, absorb its quotient commitment, sample `ζ`, then run the routine `prog α ζ`
over the oracle. Returns `ζ` and whether the routine succeeded. -/
noncomputable def shardPowC (cands : List Goldilocks) (msg2 : List Obs)
    (quot : GoldilocksExt3 → Digest) (prog : GoldilocksExt3 → GoldilocksExt3 → Pw Unit)
    (s : ChallengerState) : OracleComp ByteAns (GoldilocksExt3 × Bool) :=
  (sampleExt3C (observeAll3 s msg2)).bind fun a =>
    (sampleExt3C (ChallengerState.observe3 a.2 (.digest (quot a.1)))).bind fun z =>
      (Pw.execP cands (prog a.1 z.1) z.2).bind fun o => .pure (z.1, o.isSome)

/-- The lookup challenges and the shards with their opening transcripts, from the state `s` from
which `β` is sampled; `progOf β γ h` is the routine of shard `h`. -/
noncomputable def lookupRestPowC (cands : List Goldilocks) (GM : DomainSep.KeyedInput → Digest)
    (progOf : GoldilocksExt3 → GoldilocksExt3 → ℕ → GoldilocksExt3 → GoldilocksExt3 → Pw Unit)
    (s : ChallengerState) :
    OracleComp ByteAns (GoldilocksExt3 × GoldilocksExt3 × List (GoldilocksExt3 × Bool)) :=
  (sampleExt3C s).bind fun b =>
    (sampleExt3C (ChallengerState.observe3 b.2 (.ext b.1))).bind fun g =>
      (listC (fun h => shardPowC cands
          (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) b.1 g.1)
          (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h) b.1 g.1)
          (progOf b.1 g.1 h)
          (ChallengerState.observe3 (ChallengerState.observe3 g.2 (.ext g.1)) (observeNat h)))
        (List.range bw.shards.size)).bind fun zs => .pure (b.1, g.1, zs)

open Classical in
/-- **The pinned honest run with its proof of work** over the transcript oracle, for the Merkle
oracle `GM` and the candidates `cands` of every witness search: `true` when the challenges are
good and every opening transcript succeeds. -/
noncomputable def honestRunPowC (P : Profile) (cands : List Goldilocks)
    (GM : DomainSep.KeyedInput → Digest) : OracleComp ByteAns Bool :=
  (sampleExt3C (preambleState sys T key bw GM)).bind fun z =>
    (lookupRestPowC sys T bw cands GM (fun β γ => shardProg sys T bw P GM β γ z.1)
        (observeAll3 z.2 (pinnedMessage (pinsAt sys T bw z.1)))).bind fun r =>
      .pure (decide (ChallengesGood starkModel sys T bw
        (tupleOf bw z.1 r.1 r.2.1 (r.2.2.map Prod.fst))) && r.2.2.all Prod.snd)

open Classical in
/-- **The unpinned honest run with its proof of work** over the transcript oracle. -/
noncomputable def honestRunPowUC (P : Profile) (cands : List Goldilocks)
    (GM : DomainSep.KeyedInput → Digest) : OracleComp ByteAns Bool :=
  (lookupRestPowC sys T bw cands GM (fun β γ => shardProgU sys T bw P GM β γ)
      (preambleState sys T key bw GM)).bind fun r =>
    .pure (decide (ChallengesGoodU starkModel sys T bw
      (tupleOfU bw r.1 r.2.1 (r.2.2.map Prod.fst))) && r.2.2.all Prod.snd)

/-! ### Runs against a total oracle -/

theorem run_shardPowC (G : DomainSep.KeyedInput → Digest) (cands : List Goldilocks)
    (msg2 : List Obs) (quot : GoldilocksExt3 → Digest)
    (prog : GoldilocksExt3 → GoldilocksExt3 → Pw Unit) (s : ChallengerState) :
    (shardPowC cands msg2 quot prog s).run G =
      (zetaH (transcriptOf .v6Batch G) msg2 quot s,
        ((Pw.execP cands
          (prog (ChallengerState.sampleExt3 (transcriptOf .v6Batch G) (observeAll3 s msg2)).1
            (zetaH (transcriptOf .v6Batch G) msg2 quot s))
          (ChallengerState.sampleExt3 (transcriptOf .v6Batch G)
            (ChallengerState.observe3
              (ChallengerState.sampleExt3 (transcriptOf .v6Batch G) (observeAll3 s msg2)).2
              (.digest (quot (ChallengerState.sampleExt3 (transcriptOf .v6Batch G)
                (observeAll3 s msg2)).1)))).2).run G).isSome) := by
  unfold shardPowC
  simp only [run_bind, run_sampleExt3C, run_pure]
  rfl

theorem run_lookupRestPowC (GM G : DomainSep.KeyedInput → Digest) (cands : List Goldilocks)
    (progOf : GoldilocksExt3 → GoldilocksExt3 → ℕ → GoldilocksExt3 → GoldilocksExt3 → Pw Unit)
    (s : ChallengerState) :
    (lookupRestPowC sys T bw cands GM progOf s).run G =
      ((lookupRestH sys T bw GM G s).1, (lookupRestH sys T bw GM G s).2.1,
        (List.range bw.shards.size).map fun h =>
          (shardPowC cands
            (msg2Of sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h)
              (lookupRestH sys T bw GM G s).1 (lookupRestH sys T bw GM G s).2.1)
            (quotOf sys (cmOf GM) (bw.shardAt h) (polysOf sys T bw h)
              (lookupRestH sys T bw GM G s).1 (lookupRestH sys T bw GM G s).2.1)
            (progOf (lookupRestH sys T bw GM G s).1 (lookupRestH sys T bw GM G s).2.1 h)
            (ChallengerState.observe3 (ChallengerState.observe3
              (ChallengerState.sampleExt3 (transcriptOf .v6Batch G) (ChallengerState.observe3
                (ChallengerState.sampleExt3 (transcriptOf .v6Batch G) s).2
                (.ext (ChallengerState.sampleExt3 (transcriptOf .v6Batch G) s).1))).2
              (.ext (lookupRestH sys T bw GM G s).2.1)) (observeNat h))).run G) := by
  unfold lookupRestPowC
  simp only [run_bind, run_sampleExt3C, run_pure, run_listC]
  rfl

/-- The points of the shards of `lookupRestPowC` are those of `lookupRestC`. -/
theorem map_fst_run_lookupRestPowC (GM G : DomainSep.KeyedInput → Digest)
    (cands : List Goldilocks)
    (progOf : GoldilocksExt3 → GoldilocksExt3 → ℕ → GoldilocksExt3 → GoldilocksExt3 → Pw Unit)
    (s : ChallengerState) :
    ((lookupRestPowC sys T bw cands GM progOf s).run G).2.2.map Prod.fst =
      (lookupRestH sys T bw GM G s).2.2 := by
  rw [run_lookupRestPowC, List.map_map]
  unfold lookupRestH
  refine List.map_congr_left fun h _ => ?_
  simp only [Function.comp_apply, run_shardPowC]

/-! ### The events of the honest run -/

/-- **A run of the pinned computation that returns `true`** gives the good challenges and the
proof of work of the honest run under `mix GM GT`, for the search `grindList` over `cands`. -/
theorem run_honestRunPowC (P : Profile) (cands : List Goldilocks)
    (GM GT : DomainSep.KeyedInput → Digest)
    (hrun : (honestRunPowC sys T key bw P cands GM).run GT = true) :
    ChallengesGood starkModel sys T bw (honestChallengeTuple P (mix GM GT) key sys T bw
        (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) cands 0 s b)) ∧
      HonestPowOk P (mix GM GT) key sys T bw
        (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) cands 0 s b) := by
  unfold honestRunPowC at hrun
  simp only [run_bind, run_sampleExt3C, run_pure, Bool.and_eq_true, decide_eq_true_eq] at hrun
  obtain ⟨hgood, hall⟩ := hrun
  refine ⟨?_, ?_⟩
  · rw [← run_honestRunC sys T key bw GM GT P]
    unfold honestRunC
    simp only [run_bind, run_sampleExt3C, run_pure, run_lookupRestC, decide_eq_true_eq]
    rw [map_fst_run_lookupRestPowC, run_lookupRestPowC] at hgood
    exact hgood
  · intro h hh
    rw [List.all_eq_true, run_lookupRestPowC] at hall
    have hx := hall _ (List.mem_map.mpr ⟨h, List.mem_range.mpr hh, rfl⟩)
    rw [run_shardPowC] at hx
    obtain ⟨⟨a, s'⟩, hsome⟩ := Option.isSome_iff_exists.mp hx
    have hR := Pw.runH_of_execP GT cands _ _ _ _ hsome
    have hpow := tensorPowOk_of_runH _ _ _ _ _ _ _ _ (congrArg (fun t => t.2.2) hR)
    rw [shardPre_eq]
    show tensorPowOk starkModel P.multiArity (HonestMmcs.pruned (ext3HasherOf .v6Batch (mix GM GT)))
      (challengerOf .v6Batch (mix GM GT))
      (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) cands 0 s b) _ _ _ _
    rw [ext3HasherOf_mix, challengerOf_mix, baseHasherOf_mix]
    exact hpow

/-- **A run of the unpinned computation that returns `true`** gives the good challenges and the
proof of work of the honest run without pinning under `mix GM GT`. -/
theorem run_honestRunPowUC (P : Profile) (cands : List Goldilocks)
    (GM GT : DomainSep.KeyedInput → Digest)
    (hrun : (honestRunPowUC sys T key bw P cands GM).run GT = true) :
    ChallengesGoodU starkModel sys T bw (honestChallengeTupleU P (mix GM GT) key sys T bw
        (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) cands 0 s b)) ∧
      HonestPowOkU P (mix GM GT) key sys T bw
        (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) cands 0 s b) := by
  unfold honestRunPowUC at hrun
  simp only [run_bind, run_pure, Bool.and_eq_true, decide_eq_true_eq] at hrun
  obtain ⟨hgood, hall⟩ := hrun
  refine ⟨?_, ?_⟩
  · rw [← run_honestRunUC sys T key bw GM GT P]
    unfold honestRunUC
    simp only [run_bind, run_pure, run_lookupRestC, decide_eq_true_eq]
    rw [map_fst_run_lookupRestPowC, run_lookupRestPowC] at hgood
    exact hgood
  · intro h hh
    rw [List.all_eq_true, run_lookupRestPowC] at hall
    have hx := hall _ (List.mem_map.mpr ⟨h, List.mem_range.mpr hh, rfl⟩)
    rw [run_shardPowC] at hx
    obtain ⟨⟨a, s'⟩, hsome⟩ := Option.isSome_iff_exists.mp hx
    have hR := Pw.runH_of_execP GT cands _ _ _ _ hsome
    have hpow := tensorPowOk_of_runH _ _ _ _ _ _ _ _ (congrArg (fun t => t.2.2) hR)
    rw [shardPreU_eq]
    show tensorPowOk starkModel P.multiArity (HonestMmcs.pruned (ext3HasherOf .v6Batch (mix GM GT)))
      (challengerOf .v6Batch (mix GM GT))
      (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) cands 0 s b) _ _ _ _
    rw [ext3HasherOf_mix, challengerOf_mix, baseHasherOf_mix]
    exact hpow

end Run

end Cryptix.CertiFRI.P3.HonestRunPow
