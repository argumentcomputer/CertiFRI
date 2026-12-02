import CertiFriProofs.Audit128.TightBound

/-!
# Signature locks for the tight-bound theorems

For every constant whose axioms `Audit128/TightBound.lean` pins, `#check` locks its full
statement; for a predicate or an inductive type, `#print` locks its body. A change that weakens
a statement, adds a hypothesis or changes a predicate breaks this file. The locks are generated
by `scripts/gen-locks.sh`, and `scripts/check-locks.sh` checks that every constant pinned under
`Audit128/` is locked.
-/

namespace CertiFri.Audit128

/--
info: @Oracle.OracleComp.queryBound_simulate_of_cost : ∀ {X X' : Type} {Y : X → Type} {Y' : X' → Type} {σ α : Type}
  {sim : σ → (x : X) → Oracle.OracleComp Y' (Y x × σ)} {κ : X → ℕ},
  (∀ (s : σ) (x : X), (sim s x).QueryBound (κ x)) →
    ∀ (c : Oracle.OracleComp Y α) (n : ℕ) (s : σ),
      Oracle.OracleComp.QueryCost κ c n → (Oracle.OracleComp.simulate sim c s).QueryBound n
-/
#guard_msgs in
#check @CertiFri.Oracle.OracleComp.queryBound_simulate_of_cost

/--
info: @P3.TranscriptSim.queryBound_simStep_load : ∀ {fslots slots : ℕ} [inst : NeZero fslots] [inst_1 : NeZero slots]
  (W : P3.Digest ≃ (Fin 4 → UInt64)) (sep : P3.DomainSep) (G : P3.TranscriptSim.Grammar),
  P3.TranscriptSim.ParsesBytes G →
    ∀ (s₀ : P3.Digest) (st : P3.TranscriptSim.St fslots slots) (x : P3.DomainSep.KeyedInput),
      (P3.TranscriptSim.simStep W sep G s₀ st x).QueryBound (P3.TranscriptSim.transcriptLoad sep G.maxDigests x + 9)
-/
#guard_msgs in
#check @CertiFri.P3.TranscriptSim.queryBound_simStep_load

/--
info: @P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_cost : ∀ {X' : Type} [inst : DecidableEq X'] {Y' : X' → Type}
  [inst_1 : (x : X') → Fintype (Y' x)] [∀ (x : X'), Nonempty (Y' x)] {n : X' → ℕ} {B : (x : X') → Fin (n x) → Type}
  [inst_3 : (x : X') → (i : Fin (n x)) → Fintype (B x i)] [∀ (x : X') (i : Fin (n x)), Nonempty (B x i)]
  {e : (x : X') → Y' x ≃ ((i : Fin (n x)) → B x i)} {Att : Type} {accepts : ((x : X') → Y' x) → Att → Bool}
  {Accepts : Oracle.Log P3.ByteOracle.ByteAns → Att → Prop} {ByteBad : Oracle.Log P3.ByteOracle.ByteAns → Prop}
  {IdealBad : Oracle.Log Y' → Prop} {c : ℕ}
  (S : P3.ByteLinkHybrid.TranscriptSimulator e accepts Accepts ByteBad IdealBad c) {κ : P3.DomainSep.KeyedInput → ℕ},
  (∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput), (S.step s l x).QueryBound (κ x)) →
    ∀ {δ β : ℕ → ℝ},
      (∀ {γ : Type} (comp : Oracle.OracleComp Y' γ) (m : ℕ),
          comp.QueryBound m → Oracle.OracleComp.prob (fun x l => IdealBad l) comp [] ≤ δ m) →
        (∀ {γ : Type} (comp : Oracle.OracleComp P3.ByteOracle.ByteAns γ) (m : ℕ),
            comp.QueryBound m → Oracle.OracleComp.prob (fun x l => ByteBad l) comp [] ≤ β m) →
          ∀ {V : (P3.DomainSep.KeyedInput → P3.Digest) → Att → Bool}
            {verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool} {N : ℕ},
            P3.ByteLink.ComputesByteVerifier V N verifyM →
              (∀ (a : Att) (l : Oracle.Log P3.ByteOracle.ByteAns), (verifyM a).Outcome l true l → Accepts l a) →
                ∀ {A : Type} (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) {Q : ℕ},
                  adv.QueryBound Q →
                    ∀ (attempt : A → Att) {M : ℕ},
                      Oracle.OracleComp.QueryCost κ (P3.ByteLink.byteExperiment verifyM adv attempt) M →
                        ∀ (E E' : Att → Prop),
                          (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (a : Att), V G a = true → E a → E' a) →
                            ∀ (cont : A → Oracle.OracleComp Y' (A × Bool)),
                              (∀ (a : A) (l : Oracle.Log Y') (out : A × Bool) (l'' : Oracle.Log Y'),
                                  (cont a).Outcome l out l'' → out.1 = a) →
                                Oracle.OracleComp.prob (fun out x => out.2 = true ∧ E (attempt out.1))
                                    (P3.ByteLink.byteExperiment verifyM adv attempt) [] ≤
                                  Oracle.OracleComp.prob
                                      (fun out L =>
                                        (∃ f,
                                            (∀ (x : X') (y : Y' x), List.dlookup x L = some y → f x = y) ∧
                                              accepts f (attempt out.1) = true) ∧
                                          E' (attempt out.1))
                                      ((S.adversary verifyM adv attempt).bind cont) [] +
                                    (β (Q + N) + δ M)
-/
#guard_msgs in
#check @CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_cost

/--
info: @P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost : ∀ {fslots slots width : ℕ} {Att : Type} {s₀ z₀ : P3.Digest}
  {accepts :
    ((x :
          Oracle.SpongeQuery (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest) P3.Digest
            (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
        P3.ByteLinkHybrid.IdealAns fslots slots width x) →
      Att → Bool}
  {Accepts : Oracle.Log P3.ByteOracle.ByteAns → Att → Prop} {c : ℕ}
  (S : P3.ByteLinkHybrid.IdealSimulator fslots slots width s₀ z₀ accepts Accepts c) {κ : P3.DomainSep.KeyedInput → ℕ},
  (∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput), (S.step s l x).QueryBound (κ x)) →
    ∀ {V : (P3.DomainSep.KeyedInput → P3.Digest) → Att → Bool}
      {verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool} {N : ℕ},
      P3.ByteLink.ComputesByteVerifier V N verifyM →
        (∀ (a : Att) (l : Oracle.Log P3.ByteOracle.ByteAns), (verifyM a).Outcome l true l → Accepts l a) →
          ∀ {A : Type} (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) {Q : ℕ},
            adv.QueryBound Q →
              ∀ (attempt : A → Att) {M : ℕ},
                Oracle.OracleComp.QueryCost κ (P3.ByteLink.byteExperiment verifyM adv attempt) M →
                  ∀ (E E' : Att → Prop),
                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (a : Att), V G a = true → E a → E' a) →
                      ∀ (cont : A → Oracle.OracleComp (P3.ByteLinkHybrid.IdealAns fslots slots width) (A × Bool)),
                        (∀ (a : A) (l : Oracle.Log (P3.ByteLinkHybrid.IdealAns fslots slots width)) (out : A × Bool)
                            (l'' : Oracle.Log (P3.ByteLinkHybrid.IdealAns fslots slots width)),
                            (cont a).Outcome l out l'' → out.1 = a) →
                          Oracle.OracleComp.prob (fun out x => out.2 = true ∧ E (attempt out.1))
                              (P3.ByteLink.byteExperiment verifyM adv attempt) [] ≤
                            Oracle.OracleComp.prob
                                (fun out l =>
                                  (∃ f,
                                      (∀
                                          (x :
                                            Oracle.SpongeQuery
                                              (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                              P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest))
                                          (y : P3.ByteLinkHybrid.IdealAns fslots slots width x),
                                          List.dlookup x l = some y → f x = y) ∧
                                        accepts f (attempt out.1) = true) ∧
                                    E' (attempt out.1))
                                ((P3.ByteLinkHybrid.TranscriptSimulator.adversary S verifyM adv attempt).bind cont) [] +
                              P3.ByteLinkHybrid.hybridLossCost M (Q + N)
-/
#guard_msgs in
#check @CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost

/--
info: @P3.ByteLinkPinned.prob_byteExperiment_pinned_le_cost : ∀ {P : Stark.Profile} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P.multiArity = false →
    sys.fri.logBlowup = 2 →
      128 ≤ sys.fri.numQueries →
        sys.fri.queryPowBits = 20 →
          sys.admissible = true →
            Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
              Stark.Admissible.mainWidthOk sys = true →
                ∀ {s₀ z₀ : P3.Digest} {fslots slots width N c csq : ℕ},
                  32 ≤ fslots →
                    sys.fri.numQueries + 1 ≤ slots →
                      sys.fri.commitPowBits ≤ width →
                        sys.fri.queryPowBits ≤ width →
                          32 ≤ width →
                            ∀ {verifyM : P3.Wire.PinnedBatch → Oracle.OracleComp P3.ByteOracle.ByteAns Bool}
                              {Accepts : Oracle.Log P3.ByteOracle.ByteAns → P3.Wire.PinnedBatch → Prop},
                              P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N
                                  verifyM →
                                (∀ (a : P3.Wire.PinnedBatch) (l : Oracle.Log P3.ByteOracle.ByteAns),
                                    (verifyM a).Outcome l true l → Accepts l a) →
                                  ∀
                                    (S :
                                      P3.ByteLinkHybrid.IdealSimulator fslots slots width s₀ z₀
                                        (fun f pb =>
                                          Exec.Stark.batchPinnedPrunedSpongeAccepts s₀ P3.GoldilocksExt3.starkModel sys
                                            P.multiArity f pb)
                                        Accepts c),
                                    (∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput),
                                        Oracle.OracleComp.QueryBoundOn (fun p => Exec.Stark.IsSqueezeQ p.fst)
                                          (S.step s l x) csq) →
                                      ∀ {κ : P3.DomainSep.KeyedInput → ℕ},
                                        (∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns)
                                            (x : P3.DomainSep.KeyedInput), (S.step s l x).QueryBound (κ x)) →
                                          ∀ {A : Type} (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) {Q : ℕ},
                                            adv.QueryBound Q →
                                              ∀ (attempt : A → P3.Wire.PinnedBatch) {M : ℕ},
                                                Oracle.OracleComp.QueryCost κ
                                                    (P3.ByteLink.byteExperiment verifyM adv attempt) M →
                                                  Oracle.OracleComp.prob
                                                      (fun out x =>
                                                        out.2 = true ∧
                                                          ∀
                                                            (l :
                                                              Oracle.Log
                                                                (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3
                                                                  P3.Digest P3.Fp3Model fslots slots width))
                                                            (f :
                                                              (x :
                                                                  Oracle.SpongeQuery
                                                                    (Exec.Stark.SpongeStarkMsg P3.Goldilocks
                                                                      P3.GoldilocksExt3 P3.Digest)
                                                                    P3.Digest
                                                                    (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                                Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3
                                                                  P3.Digest P3.Fp3Model fslots slots width x),
                                                            Exec.Stark.BatchViolatesPinnedJ s₀
                                                              P3.GoldilocksExt3.starkModel sys (569 / 1024) l f
                                                              (attempt out.1))
                                                      (P3.ByteLink.byteExperiment verifyM adv attempt) [] ≤
                                                    ↑(csq * (Q + N) +
                                                              P.bounds.shards *
                                                                Exec.Stark.shardQueriesPinnedSponge sys
                                                                  P.bounds.toBounds 32) *
                                                          (3 / 4 / 2 ^ 128) +
                                                        3 *
                                                            ↑(M +
                                                                  P.bounds.shards *
                                                                    Exec.Stark.shardQueriesPinnedSponge sys
                                                                      P.bounds.toBounds 32) ^
                                                              2 /
                                                          2 ^ 257 +
                                                      P3.ByteLinkHybrid.hybridLossCost M (Q + N)
-/
#guard_msgs in
#check @CertiFri.P3.ByteLinkPinned.prob_byteExperiment_pinned_le_cost

/--
info: @P3.VerifyBytesPinnedSound.pinnedTranscriptSimulationCost : ∀ {P : Stark.Profile} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P.multiArity = false →
    sys.admissible = true →
      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
        Stark.Admissible.mainWidthOk sys = true →
          ∀ {fslots slots : ℕ} [NeZero fslots] [NeZero slots],
            32 ≤ fslots →
              sys.fri.numQueries + 1 ≤ slots →
                ∀ (s₀ : P3.Digest),
                  P3.ByteLinkPinned.PinnedTranscriptSimulationCost P key sys s₀ fslots slots 64
                    (P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
                    (fun x => P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1) x + 9) 5
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedSound.pinnedTranscriptSimulationCost

/--
info: P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCost : ∀ (P : Stark.Profile) (k₀ : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks) {fslots slots : ℕ}
  [NeZero fslots] [NeZero slots],
  P.multiArity = false →
    sys.admissible = true →
      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
        Stark.Admissible.mainWidthOk sys = true →
          32 ≤ fslots →
            sys.fri.numQueries + 1 ≤ slots →
              ∀ (s₀ : P3.Digest),
                ∃ verifyM Accepts z₀,
                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                      (Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T +
                        P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
                      verifyM ∧
                    (∀ (a : P3.Digest × P3.Wire.PinnedBatch) (l : Oracle.Log P3.ByteOracle.ByteAns),
                        (verifyM a).Outcome l true l → Accepts l a) ∧
                      ∃ S,
                        (∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput),
                            Oracle.OracleComp.QueryBoundOn (fun p => Exec.Stark.IsSqueezeQ p.fst) (S.step s l x) 5) ∧
                          ∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput),
                            (S.step s l x).QueryBound
                              (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1) x + 9)
-/
#guard_msgs in
#check @CertiFri.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCost

/--
info: P3.TightBound.tightBound_le_c : ∀ (S NT N SQ Q : ℕ),
  P3.TightBound.tightBound S NT N SQ Q (Q * (S + 1)) ≤
    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑((S + 11) * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
      1 / 2 ^ 256 * ↑((S + 11) * (NT + Q + (NT + N))) * (↑((S + 11) * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.tightBound_le_c

/--
info: P3.TightBound.tightBound_le_of_le_pow : ∀ (S NT N SQ Q W k : ℕ),
  P3.TightBound.tightQueries S NT N Q W + SQ + NT ≤ 2 ^ k →
    P3.TightBound.tightBound S NT N SQ Q W ≤
      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
        7 * 2 ^ k * ↑(P3.TightBound.tightQueries S NT N Q W + SQ + NT) / 2 ^ 257
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.tightBound_le_of_le_pow

/--
info: P3.TightBound.tightBound_le_of_le_pow121 : ∀ (S NT N SQ Q W : ℕ),
  P3.TightBound.tightQueries S NT N Q W + SQ + NT ≤ 2 ^ 121 →
    P3.TightBound.tightBound S NT N SQ Q W ≤
      (↑(5 * (NT + Q + (NT + N)) + SQ) + ↑(P3.TightBound.tightQueries S NT N Q W + SQ + NT) / 32) / 2 ^ 128
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.tightBound_le_of_le_pow121

/--
info: @P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_tight : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      P.multiArity = false →
        P.fri.logBlowup = 2 →
          128 ≤ P.fri.numQueries →
            P.fri.queryPowBits = 20 →
              P.fri.commitPowBits ≤ 64 →
                sys.admissible = true →
                  Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                    Stark.Admissible.mainWidthOk sys = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have slots := max P.fri.numQueries sys.fri.numQueries + 1;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
                            ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              adv.QueryBound Q →
                                Oracle.OracleComp.QueryCost
                                    (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1)) adv W →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G vkBytes (output out.1).1 (output out.1).2.1
                                                    (output out.1).2.2 =
                                                  true) ∧
                                            ∀
                                              (l' :
                                                Oracle.Log
                                                  (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest
                                                    P3.Fp3Model 32 slots 64))
                                              (f :
                                                (x :
                                                    Oracle.SpongeQuery
                                                      (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                        P3.Digest)
                                                      P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                  Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest
                                                    P3.Fp3Model 32 slots 64 x),
                                              Exec.Stark.BatchViolatesPinnedJ s₀ P3.GoldilocksExt3.starkModel sys
                                                (569 / 1024) l' f (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                        (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                          P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                        [] ≤
                                      P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_tight

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        Oracle.OracleComp.QueryCost
                                          (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel
                                                    sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                              P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                    verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          Oracle.OracleComp.QueryCost
                                            (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                            (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                          (output out.1).2.1 (output out.1).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                      P3.GoldilocksExt3.starkModel sys
                                                      (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                      P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1).2.2).batch.preamble)
                                              (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                              [] ≤
                                            P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                      verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Oracle.OracleComp.QueryCost
                                              (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                            (output out.1).2.1 (output out.1).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.BatchStatementHoldsBase P3.GoldilocksExt3.starkModel sys
                                                        (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                  P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                                [] ≤
                                              P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base_tight

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                        verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          (∀ (vk : ByteArray),
                                              Oracle.OracleComp.QueryCost
                                                (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                  (P.bounds.shards + 1))
                                                (adv vk) W) →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                              (output out.1).2.1 (output out.1).2.2 =
                                                            true) ∧
                                                      ¬Exec.Stark.BatchStatementHoldsPlainBase
                                                          P3.GoldilocksExt3.starkModel sys
                                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys)
                                                          P3.Goldilocks.toZMod P.bounds
                                                          (P3.ByteLinkPinned.pinnedBatchOf
                                                                (output out.1).2.2).batch.preamble)
                                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k))
                                                    fun a => P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                                  [] ≤
                                                P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_tight

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.WireOk →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                                  verifyM ∧
                                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        Oracle.OracleComp.QueryCost
                                          (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G
                                                        (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel
                                                    sys T P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf
                                                          (output out.1.2).2.2).batch.preamble)
                                            (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                            [] ≤
                                          P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base_tight

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                                  verifyM ∧
                                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        Oracle.OracleComp.QueryCost
                                          (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G
                                                        (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel
                                                    sys T P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf
                                                          (output out.1.2).2.2).batch.preamble)
                                            (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                            [] ≤
                                          P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base_tight

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          Oracle.OracleComp.QueryCost
                                            (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                            (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (P3.Wire.encodeKey
                                                            (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                      P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1.2).2.2).batch.preamble)
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                              [] ≤
                                            P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.WireOk →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Oracle.OracleComp.QueryCost
                                              (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G
                                                            (P3.Wire.encodeKey
                                                              (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.BatchStatementHoldsBase P3.GoldilocksExt3.starkModel sys
                                                        T P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1.2).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base_tight

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Oracle.OracleComp.QueryCost
                                              (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G
                                                            (P3.Wire.encodeKey
                                                              (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.BatchStatementHoldsBase P3.GoldilocksExt3.starkModel sys
                                                        T P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1.2).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base_tight

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                        (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          (∀ (vk : ByteArray),
                                              Oracle.OracleComp.QueryCost
                                                (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                  (P.bounds.shards + 1))
                                                (adv vk) W) →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesPinnedOf G
                                                              (P3.Wire.encodeKey
                                                                (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                              (output out.1.2).1 (output out.1.2).2.1
                                                              (output out.1.2).2.2 =
                                                            true) ∧
                                                      ¬Exec.Stark.BatchStatementHoldsPlainBase
                                                          P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                          P.bounds
                                                          (P3.ByteLinkPinned.pinnedBatchOf
                                                                (output out.1.2).2.2).batch.preamble)
                                                  (P3.ByteLink.byteExperiment verifyM
                                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                  [] ≤
                                                P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base_tight

/--
info: @P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base_tight : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toPinnedSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.multiArity = false →
                P.fri.logBlowup = 2 →
                  128 ≤ P.fri.numQueries →
                    P.fri.queryPowBits = 20 →
                      P.fri.commitPowBits ≤ 64 →
                        sys.admissible = true →
                          Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                            Stark.Admissible.mainWidthOk sys = true →
                              Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                P.statementChecks = true →
                                  Stark.Admissible.constraintsPlainOk sys = true →
                                    ∀ (s₀ : P3.Digest),
                                      P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                        Oracle.OracleComp.run P3.Encoding.keyedDigest
                                              (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                            P3.Wire.encodeKey k ∧
                                          (∀ {A Att : Type}
                                              (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                              (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                              (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                              (l : Oracle.Log P3.ByteOracle.ByteAns),
                                              (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                                                      attempt).Outcome
                                                  [] out l →
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                                    List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                                  P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                (claimsBytes messagesBytes proofBytes : ByteArray),
                                                P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                                                  P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes
                                                    messagesBytes proofBytes) ∧
                                              have N :=
                                                P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                P.bounds.shards *
                                                  Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                              ∃ verifyM,
                                                P3.ByteLink.ComputesByteVerifier
                                                    (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T) (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                    (Q W : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      (∀ (vk : ByteArray),
                                                          Oracle.OracleComp.QueryCost
                                                            (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                              (P.bounds.shards + 1))
                                                            (adv vk) W) →
                                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                          Oracle.OracleComp.prob
                                                              (fun out l =>
                                                                (∃ G,
                                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                        List.dlookup x l = some y → G x = y) ∧
                                                                      P.verifyBytesPinnedOf G
                                                                          (P3.Wire.encodeKey
                                                                            (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                          (output out.1.2).1 (output out.1.2).2.1
                                                                          (output out.1.2).2.2 =
                                                                        true) ∧
                                                                  ¬Exec.Stark.BatchStatementHoldsPlainBase
                                                                      P3.GoldilocksExt3.starkModel sys T
                                                                      P3.Goldilocks.toZMod P.bounds
                                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                                            (output out.1.2).2.2).batch.preamble)
                                                              (P3.ByteLink.byteExperiment verifyM
                                                                (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                                                                fun p =>
                                                                (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                              [] ≤
                                                            P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base_tight

/--
info: @P3.ByteLinkHybrid.TranscriptSimulator.queryBound_adversaryLog_of_cost : ∀ {X' : Type} [inst : DecidableEq X']
  {Y' : X' → Type} {n : X' → ℕ} {B : (x : X') → Fin (n x) → Type}
  [inst_1 : (x : X') → (i : Fin (n x)) → Fintype (B x i)] {e : (x : X') → Y' x ≃ ((i : Fin (n x)) → B x i)} {Att : Type}
  {accepts : ((x : X') → Y' x) → Att → Bool} {Accepts : Oracle.Log P3.ByteOracle.ByteAns → Att → Prop}
  {ByteBad : Oracle.Log P3.ByteOracle.ByteAns → Prop} {IdealBad : Oracle.Log Y' → Prop} {c : ℕ}
  (S : P3.ByteLinkHybrid.TranscriptSimulator e accepts Accepts ByteBad IdealBad c) {κ : P3.DomainSep.KeyedInput → ℕ},
  (∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput), (S.step s l x).QueryBound (κ x)) →
    ∀ {A : Type} {verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool}
      {adv : Oracle.OracleComp P3.ByteOracle.ByteAns A} (attempt : A → Att) {M : ℕ},
      Oracle.OracleComp.QueryCost κ (P3.ByteLink.byteExperiment verifyM adv attempt) M →
        (S.adversaryLog verifyM adv attempt).QueryBound M
-/
#guard_msgs in
#check @CertiFri.P3.ByteLinkHybrid.TranscriptSimulator.queryBound_adversaryLog_of_cost

/--
info: @P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_log_cost : ∀ {X' : Type} [inst : DecidableEq X'] {Y' : X' → Type}
  [inst_1 : (x : X') → Fintype (Y' x)] [∀ (x : X'), Nonempty (Y' x)] {n : X' → ℕ} {B : (x : X') → Fin (n x) → Type}
  [inst_3 : (x : X') → (i : Fin (n x)) → Fintype (B x i)] [∀ (x : X') (i : Fin (n x)), Nonempty (B x i)]
  {e : (x : X') → Y' x ≃ ((i : Fin (n x)) → B x i)} {Att : Type} {accepts : ((x : X') → Y' x) → Att → Bool}
  {Accepts : Oracle.Log P3.ByteOracle.ByteAns → Att → Prop} {ByteBad : Oracle.Log P3.ByteOracle.ByteAns → Prop}
  {IdealBad : Oracle.Log Y' → Prop} {c : ℕ}
  (S : P3.ByteLinkHybrid.TranscriptSimulator e accepts Accepts ByteBad IdealBad c) {κ : P3.DomainSep.KeyedInput → ℕ},
  (∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput), (S.step s l x).QueryBound (κ x)) →
    ∀ {δ β : ℕ → ℝ},
      (∀ {γ : Type} (comp : Oracle.OracleComp Y' γ) (m : ℕ),
          comp.QueryBound m → Oracle.OracleComp.prob (fun x l => IdealBad l) comp [] ≤ δ m) →
        (∀ {γ : Type} (comp : Oracle.OracleComp P3.ByteOracle.ByteAns γ) (m : ℕ),
            comp.QueryBound m → Oracle.OracleComp.prob (fun x l => ByteBad l) comp [] ≤ β m) →
          ∀ {V : (P3.DomainSep.KeyedInput → P3.Digest) → Att → Bool}
            {verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool} {N : ℕ},
            P3.ByteLink.ComputesByteVerifier V N verifyM →
              (∀ (a : Att) (l : Oracle.Log P3.ByteOracle.ByteAns), (verifyM a).Outcome l true l → Accepts l a) →
                ∀ {A : Type} (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) {Q : ℕ},
                  adv.QueryBound Q →
                    ∀ (attempt : A → Att) {M : ℕ},
                      Oracle.OracleComp.QueryCost κ (P3.ByteLink.byteExperiment verifyM adv attempt) M →
                        ∀ (E : Oracle.Log P3.ByteOracle.ByteAns → Att → Prop)
                          (cont :
                            A × Oracle.Log P3.ByteOracle.ByteAns →
                              Oracle.OracleComp Y' ((A × Oracle.Log P3.ByteOracle.ByteAns) × Bool)),
                          (∀ (a : A × Oracle.Log P3.ByteOracle.ByteAns) (l : Oracle.Log Y')
                              (out : (A × Oracle.Log P3.ByteOracle.ByteAns) × Bool) (l'' : Oracle.Log Y'),
                              (cont a).Outcome l out l'' → out.1 = a) →
                            Oracle.OracleComp.prob (fun out l => out.2 = true ∧ E l (attempt out.1))
                                (P3.ByteLink.byteExperiment verifyM adv attempt) [] ≤
                              Oracle.OracleComp.prob
                                  (fun out L'' =>
                                    (∃ f,
                                        (∀ (x : X') (y : Y' x), List.dlookup x L'' = some y → f x = y) ∧
                                          accepts f (attempt out.1.1) = true) ∧
                                      ∃ s l2 L,
                                        S.Inv out.1.2 s l2 ∧
                                          Oracle.OracleComp.CoordsOf e L l2 ∧
                                            Oracle.OracleComp.KeysIn L l2 ∧
                                              ¬ByteBad out.1.2 ∧ ¬IdealBad L ∧ L <+: L'' ∧ ⋯)
                                  ((S.adversaryLog verifyM adv attempt).bind cont) [] +
                                (β (Q + N) + δ M)
-/
#guard_msgs in
#check @CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_log_cost

/--
info: @P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost_log : ∀ {fslots slots width : ℕ} {Att : Type}
  {s₀ z₀ : P3.Digest}
  {accepts :
    ((x :
          Oracle.SpongeQuery (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest) P3.Digest
            (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
        P3.ByteLinkHybrid.IdealAns fslots slots width x) →
      Att → Bool}
  {Accepts : Oracle.Log P3.ByteOracle.ByteAns → Att → Prop} {c : ℕ}
  (S : P3.ByteLinkHybrid.IdealSimulator fslots slots width s₀ z₀ accepts Accepts c) {κ : P3.DomainSep.KeyedInput → ℕ},
  (∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput), (S.step s l x).QueryBound (κ x)) →
    ∀ {V : (P3.DomainSep.KeyedInput → P3.Digest) → Att → Bool}
      {verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool} {N : ℕ},
      P3.ByteLink.ComputesByteVerifier V N verifyM →
        (∀ (a : Att) (l : Oracle.Log P3.ByteOracle.ByteAns), (verifyM a).Outcome l true l → Accepts l a) →
          ∀ {A : Type} (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) {Q : ℕ},
            adv.QueryBound Q →
              ∀ (attempt : A → Att) {M : ℕ},
                Oracle.OracleComp.QueryCost κ (P3.ByteLink.byteExperiment verifyM adv attempt) M →
                  ∀ (E : Oracle.Log P3.ByteOracle.ByteAns → Att → Prop)
                    (cont :
                      A × Oracle.Log P3.ByteOracle.ByteAns →
                        Oracle.OracleComp (P3.ByteLinkHybrid.IdealAns fslots slots width)
                          ((A × Oracle.Log P3.ByteOracle.ByteAns) × Bool)),
                    (∀ (a : A × Oracle.Log P3.ByteOracle.ByteAns)
                        (l : Oracle.Log (P3.ByteLinkHybrid.IdealAns fslots slots width))
                        (out : (A × Oracle.Log P3.ByteOracle.ByteAns) × Bool)
                        (l'' : Oracle.Log (P3.ByteLinkHybrid.IdealAns fslots slots width)),
                        (cont a).Outcome l out l'' → out.1 = a) →
                      Oracle.OracleComp.prob (fun out l => out.2 = true ∧ E l (attempt out.1))
                          (P3.ByteLink.byteExperiment verifyM adv attempt) [] ≤
                        Oracle.OracleComp.prob
                            (fun out L'' =>
                              (∃ f,
                                  (∀
                                      (x :
                                        Oracle.SpongeQuery
                                          (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                          P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest))
                                      (y : P3.ByteLinkHybrid.IdealAns fslots slots width x),
                                      List.dlookup x L'' = some y → f x = y) ∧
                                    accepts f (attempt out.1.1) = true) ∧
                                ∃ s l2 L,
                                  S.Inv out.1.2 s l2 ∧
                                    Oracle.OracleComp.CoordsOf (P3.IdealCoords.idealCoords fslots slots width) L l2 ∧
                                      Oracle.OracleComp.KeysIn L l2 ∧
                                        ¬P3.ByteLinkHybrid.HybridBad z₀ out.1.2 ∧
                                          ¬P3.ByteLinkHybrid.SpongeBad s₀ L ∧
                                            L <+: L'' ∧
                                              Accepts out.1.2 (attempt out.1.1) ∧
                                                P3.ByteLinkHybrid.VerifierAccepts V out.1.2 (attempt out.1.1) ∧
                                                  E out.1.2 (attempt out.1.1))
                            ((P3.ByteLinkHybrid.TranscriptSimulator.adversaryLog S verifyM adv attempt).bind cont) [] +
                          P3.ByteLinkHybrid.hybridLossCost M (Q + N)
-/
#guard_msgs in
#check @CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost_log

/--
info: P3.TranscriptSim.unpinnedGrammarWith_parsesBytes : ∀ (T : P3.UnpinnedWalk.FriTail) (P : Stark.Profile)
  (key : P3.Wire.Key) (sys : Stark.System P3.Goldilocks P3.Digest),
  P3.TranscriptSim.ParsesBytes (P3.UnpinnedWalk.unpinnedGrammarWith T P key sys)
-/
#guard_msgs in
#check @CertiFri.P3.TranscriptSim.unpinnedGrammarWith_parsesBytes

/--
info: P3.TranscriptSim.unpinnedGrammar_parsesBytes : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest), P3.TranscriptSim.ParsesBytes (P3.UnpinnedWalk.unpinnedGrammar P key sys)
-/
#guard_msgs in
#check @CertiFri.P3.TranscriptSim.unpinnedGrammar_parsesBytes

/--
info: P3.TranscriptSim.unpinnedGrammarM_parsesBytes : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest),
  P3.TranscriptSim.ParsesBytes (P3.UnpinnedWalk.unpinnedGrammarM P key sys)
-/
#guard_msgs in
#check @CertiFri.P3.TranscriptSim.unpinnedGrammarM_parsesBytes

/--
info: P3.TranscriptSim.unpinnedGrammarFam_parsesBytes : ∀ (T : P3.UnpinnedWalk.FriTail) (P : Stark.Profile)
  (key : P3.Wire.Key) (sys : Stark.System P3.Goldilocks P3.Digest),
  P3.TranscriptSim.ParsesBytes (P3.UnpinnedWalk.unpinnedGrammarFam T P key sys)
-/
#guard_msgs in
#check @CertiFri.P3.TranscriptSim.unpinnedGrammarFam_parsesBytes

/--
info: P3.TranscriptSim.unpinnedGrammar_maxDigests : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest),
  (P3.UnpinnedWalk.unpinnedGrammar P key sys).maxDigests = P.bounds.shards + 1
-/
#guard_msgs in
#check @CertiFri.P3.TranscriptSim.unpinnedGrammar_maxDigests

/--
info: P3.TranscriptSim.unpinnedGrammarM_maxDigests : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest),
  (P3.UnpinnedWalk.unpinnedGrammarM P key sys).maxDigests = P.bounds.shards + 1
-/
#guard_msgs in
#check @CertiFri.P3.TranscriptSim.unpinnedGrammarM_maxDigests

/--
info: @P3.TranscriptSim.queryBound_simulator_load : ∀ {fslots slots : ℕ} [inst : NeZero fslots] [inst_1 : NeZero slots]
  (W : P3.Digest ≃ (Fin 4 → UInt64)) (sep : P3.DomainSep) (G : P3.TranscriptSim.Grammar),
  P3.TranscriptSim.ParsesBytes G →
    ∀ (s₀ z₀ : P3.Digest) {Att : Type}
      (accepts :
        ((x :
              Oracle.SpongeQuery (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest) P3.Digest
                (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
            P3.ByteLinkHybrid.IdealAns fslots slots 64 x) →
          Att → Bool)
      (Accepts : Oracle.Log P3.ByteOracle.ByteAns → Att → Prop)
      (hsound :
        ∀ (l : Oracle.Log P3.ByteOracle.ByteAns) (st : P3.TranscriptSim.St fslots slots)
          (l' : P3.TranscriptSim.CLog fslots slots) (L : Oracle.Log (P3.IdealCoords.IdealAns fslots slots 64))
          (a : Att),
          P3.TranscriptSim.Reach W sep G s₀ l st l' →
            Oracle.OracleComp.CoordsOf (P3.IdealCoords.idealCoords fslots slots 64) L l' →
              ¬P3.ByteLinkHybrid.HybridBad z₀ l →
                ¬P3.ByteLinkHybrid.SpongeBad s₀ L →
                  Accepts l a →
                    ∀
                      (f :
                        (x :
                            Oracle.SpongeQuery (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                              P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                          P3.ByteLinkHybrid.IdealAns fslots slots 64 x),
                      (∀ (x : P3.IdealCoords.IdealQ) (y : P3.IdealCoords.IdealAns fslots slots 64 x),
                          List.dlookup x L = some y → f x = y) →
                        accepts f a = true)
      (s : (P3.TranscriptSim.simulator W sep G s₀ z₀ accepts Accepts hsound).σ) (l : Oracle.Log P3.ByteOracle.ByteAns)
      (x : P3.DomainSep.KeyedInput),
      ((P3.TranscriptSim.simulator W sep G s₀ z₀ accepts Accepts hsound).step s l x).QueryBound
        (P3.TranscriptSim.transcriptLoad sep G.maxDigests x + 9)
-/
#guard_msgs in
#check @CertiFri.P3.TranscriptSim.queryBound_simulator_load

/--
info: @P3.UnpinnedWalk.batchTranscriptSimulationCost : ∀ {P : Stark.Profile} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P.multiArity = false →
    Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
      ∀ {fslots slots : ℕ} [NeZero fslots] [NeZero slots],
        32 ≤ fslots →
          sys.fri.numQueries + 1 ≤ slots →
            ∀ (s₀ : P3.Digest),
              P3.UnpinnedWalk.BatchTranscriptSimulationCost P key sys s₀ fslots slots 64
                (P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) (P.bounds.shards + 11) 5 fun x =>
                P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1) x + 9
-/
#guard_msgs in
#check @CertiFri.P3.UnpinnedWalk.batchTranscriptSimulationCost

/--
info: @P3.UnpinnedWalk.batchTranscriptSimulationCostM : ∀ {P : Stark.Profile} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P.multiArity = true →
    Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
      ∀ {fslots slots : ℕ} [NeZero fslots] [NeZero slots],
        32 ≤ fslots →
          sys.fri.numQueries + 1 ≤ slots →
            ∀ (s₀ : P3.Digest),
              P3.UnpinnedWalk.BatchTranscriptSimulationCost P key sys s₀ fslots slots 64
                (P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) (P.bounds.shards + 11) 5 fun x =>
                P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1) x + 9
-/
#guard_msgs in
#check @CertiFri.P3.UnpinnedWalk.batchTranscriptSimulationCostM

/--
info: @P3.UnpinnedWalk.BatchTranscriptSimulationCost.toSq : ∀ {P : Stark.Profile} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {s₀ : P3.Digest} {fslots slots width N c csq : ℕ}
  {κ : P3.DomainSep.KeyedInput → ℕ},
  P3.UnpinnedWalk.BatchTranscriptSimulationCost P key sys s₀ fslots slots width N c csq κ →
    P3.UnpinnedWalk.BatchTranscriptSimulationSq P key sys s₀ fslots slots width N c csq
-/
#guard_msgs in
#check @CertiFri.P3.UnpinnedWalk.BatchTranscriptSimulationCost.toSq

/--
info: P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationCost : ∀ (P : Stark.Profile) (k₀ : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks) {fslots slots : ℕ}
  [NeZero fslots] [NeZero slots],
  P.multiArity = false →
    Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
      32 ≤ fslots →
        sys.fri.numQueries + 1 ≤ slots →
          ∀ (s₀ : P3.Digest),
            ∃ verifyM Accepts z₀,
              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                  (Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T +
                    P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
                  verifyM ∧
                (∀ (a : P3.Digest × P3.Wire.Batch) (l : Oracle.Log P3.ByteOracle.ByteAns),
                    (verifyM a).Outcome l true l → Accepts l a) ∧
                  ∃ S,
                    (∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput),
                        Oracle.OracleComp.QueryBoundOn (fun p => Exec.Stark.IsSqueezeQ p.fst) (S.step s l x) 5) ∧
                      ∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput),
                        (S.step s l x).QueryBound
                          (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1) x + 9)
-/
#guard_msgs in
#check @CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationCost

/--
info: P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationCostM : ∀ (P : Stark.Profile) (k₀ : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks) {fslots slots : ℕ}
  [NeZero fslots] [NeZero slots],
  P.multiArity = true →
    Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
      32 ≤ fslots →
        sys.fri.numQueries + 1 ≤ slots →
          ∀ (s₀ : P3.Digest),
            ∃ verifyM Accepts z₀,
              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                  (Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T +
                    P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)
                  verifyM ∧
                (∀ (a : P3.Digest × P3.Wire.Batch) (l : Oracle.Log P3.ByteOracle.ByteAns),
                    (verifyM a).Outcome l true l → Accepts l a) ∧
                  ∃ S,
                    (∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput),
                        Oracle.OracleComp.QueryBoundOn (fun p => Exec.Stark.IsSqueezeQ p.fst) (S.step s l x) 5) ∧
                      ∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput),
                        (S.step s l x).QueryBound
                          (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1) x + 9)
-/
#guard_msgs in
#check @CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationCostM

/--
info: P3.TranscriptSim.pinnedGrammarM_parsesBytes : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest),
  P3.TranscriptSim.ParsesBytes (P3.PinnedWalkMulti.pinnedGrammarM P key sys)
-/
#guard_msgs in
#check @CertiFri.P3.TranscriptSim.pinnedGrammarM_parsesBytes

/--
info: P3.TranscriptSim.pinnedGrammarFamM_parsesBytes : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest),
  P3.TranscriptSim.ParsesBytes (P3.PinnedWalkMulti.pinnedGrammarFamM P key sys)
-/
#guard_msgs in
#check @CertiFri.P3.TranscriptSim.pinnedGrammarFamM_parsesBytes

/--
info: @P3.PinnedWalkMulti.pinnedTranscriptSimulationCost_ofM : ∀ {fslots slots : ℕ} [inst : NeZero fslots]
  [inst_1 : NeZero slots] {P : Stark.Profile} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P.multiArity = true →
    ∀ {G : P3.TranscriptSim.Grammar} {s₀ : P3.Digest},
      P3.TranscriptSim.ParsesBytes G →
        P3.PinnedSim.Coupling G s₀ fslots slots →
          P3.PinnedWalkMulti.WalkM P key sys G s₀ fslots slots →
            P3.ByteLinkPinned.PinnedTranscriptSimulationCost P key sys s₀ fslots slots 64
              (P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
              (fun x => P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch G.maxDigests x + 9) 5
-/
#guard_msgs in
#check @CertiFri.P3.PinnedWalkMulti.pinnedTranscriptSimulationCost_ofM

/--
info: @P3.PinnedWalkMulti.pinnedTranscriptSimulationCostM : ∀ {fslots slots : ℕ} [NeZero fslots] [NeZero slots]
  {P : Stark.Profile} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {L : ℕ},
  P.multiArity = true →
    sys.admissible = true →
      Stark.Admissible.pinningOk P3.Goldilocks.order 3 L P.bounds sys = true →
        Stark.Admissible.mainWidthOk sys = true →
          32 ≤ fslots →
            sys.fri.numQueries + 1 ≤ slots →
              ∀ (s₀ : P3.Digest),
                P3.ByteLinkPinned.PinnedTranscriptSimulationCost P key sys s₀ fslots slots 64
                  (P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
                  (fun x => P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1) x + 9) 5
-/
#guard_msgs in
#check @CertiFri.P3.PinnedWalkMulti.pinnedTranscriptSimulationCostM

/--
info: P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCostM : ∀ (P : Stark.Profile) (k₀ : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks) {fslots slots : ℕ}
  [NeZero fslots] [NeZero slots],
  P.multiArity = true →
    ∀ {L : ℕ},
      sys.admissible = true →
        Stark.Admissible.pinningOk P3.Goldilocks.order 3 L P.bounds sys = true →
          Stark.Admissible.mainWidthOk sys = true →
            32 ≤ fslots →
              sys.fri.numQueries + 1 ≤ slots →
                ∀ (s₀ : P3.Digest),
                  ∃ verifyM Accepts z₀,
                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                        (Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T +
                          P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
                        verifyM ∧
                      (∀ (a : P3.Digest × P3.Wire.PinnedBatch) (l : Oracle.Log P3.ByteOracle.ByteAns),
                          (verifyM a).Outcome l true l → Accepts l a) ∧
                        ∃ S,
                          (∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput),
                              Oracle.OracleComp.QueryBoundOn (fun p => Exec.Stark.IsSqueezeQ p.fst) (S.step s l x) 5) ∧
                            ∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput),
                              (S.step s l x).QueryBound
                                (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1) x + 9)
-/
#guard_msgs in
#check @CertiFri.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCostM

/--
info: P3.TightBound.tightBound_noFixed_le_c : ∀ (S N SQ Q : ℕ),
  P3.TightBound.tightBound S 0 N SQ Q (Q * (S + 1)) ≤
    ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑((S + 11) * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
        (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
      1 / 2 ^ 256 * ↑((S + 11) * (Q + N)) * (↑((S + 11) * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.tightBound_noFixed_le_c

/--
info: @P3.TightBound.tightBoundE_nonneg : ∀ {ε : ℝ},
  0 ≤ ε → ∀ (S NT N SQ Q W : ℕ), 0 ≤ P3.TightBound.tightBoundE ε S NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.tightBoundE_nonneg

/--
info: P3.TightBound.tightBoundE_le_c : ∀ (ε : ℝ) (S NT N SQ Q : ℕ),
  P3.TightBound.tightBoundE ε S NT N SQ Q (Q * (S + 1)) ≤
    ↑(5 * (NT + Q + (NT + N)) + SQ) * ε + 3 * ↑((S + 11) * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
      1 / 2 ^ 256 * ↑((S + 11) * (NT + Q + (NT + N))) * (↑((S + 11) * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.tightBoundE_le_c

/--
info: P3.TightBound.tightBound_one_le : ∀ (NT N SQ Q : ℕ),
  P3.TightBound.tightBound 1 NT N SQ Q (Q * 2) ≤
    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
      1 / 2 ^ 256 * ↑(12 * (NT + Q + (NT + N))) * (↑(12 * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.tightBound_one_le

/--
info: P3.TightBound.tightBound_noFixed_le : ∀ (N SQ Q : ℕ),
  P3.TightBound.tightBound 1 0 N SQ Q (Q * 2) ≤
    ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
        (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
      1 / 2 ^ 256 * ↑(12 * (Q + N)) * (↑(12 * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.tightBound_noFixed_le

/--
info: P3.TightBound.tightBoundE_one_le : ∀ (ε : ℝ) (NT N SQ Q : ℕ),
  P3.TightBound.tightBoundE ε 1 NT N SQ Q (Q * 2) ≤
    ↑(5 * (NT + Q + (NT + N)) + SQ) * ε + 3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
      1 / 2 ^ 256 * ↑(12 * (NT + Q + (NT + N))) * (↑(12 * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.tightBoundE_one_le

/--
info: P3.TightBound.tightBoundE_noFixed_le : ∀ (ε : ℝ) (N SQ Q : ℕ),
  P3.TightBound.tightBoundE ε 1 0 N SQ Q (Q * 2) ≤
    ↑(5 * (Q + N) + SQ) * ε + 3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
        (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
      1 / 2 ^ 256 * ↑(12 * (Q + N)) * (↑(12 * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.tightBoundE_noFixed_le

/--
info: @P3.TightBound.le_tightBound_of_le : ∀ {S NT N SQ Q W : ℕ} {p : ℝ},
  p ≤
      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
          3 * ↑(P3.TightBound.tightQueries S NT N Q W + SQ + NT) ^ 2 / 2 ^ 257 +
        P3.ByteLinkHybrid.hybridLossCost (P3.TightBound.tightQueries S NT N Q W) (NT + Q + (NT + N)) →
    p ≤ P3.TightBound.tightBound S NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.le_tightBound_of_le

/--
info: @P3.TightBound.le_tightBound_zero_of_le : ∀ {S N SQ Q W : ℕ} {p : ℝ},
  p ≤
      ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) + 3 * ↑(P3.TightBound.tightQueries S 0 N Q W + SQ) ^ 2 / 2 ^ 257 +
        P3.ByteLinkHybrid.hybridLossCost (P3.TightBound.tightQueries S 0 N Q W) (Q + N) →
    p ≤ P3.TightBound.tightBound S 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.le_tightBound_zero_of_le

/--
info: @P3.TightBound.le_tightBoundE_zero_of_le : ∀ {ε : ℝ} {S N SQ Q W : ℕ} {p : ℝ},
  p ≤
      ↑(5 * (Q + N) + SQ) * ε + 3 * ↑(P3.TightBound.tightQueries S 0 N Q W + SQ) ^ 2 / 2 ^ 257 +
        P3.ByteLinkHybrid.hybridLossCost (P3.TightBound.tightQueries S 0 N Q W) (Q + N) →
    p ≤ P3.TightBound.tightBoundE ε S 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.le_tightBoundE_zero_of_le

/--
info: P3.TightBound.queryCost_keyedAdversaryU : ∀ (k₀ : P3.Wire.Key) (sys : Stark.System P3.Goldilocks P3.Digest)
  (T : Exec.Stark.FixedTrace P3.Goldilocks) {A : Type} {adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A}
  {Q W : ℕ},
  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
    (∀ (vk : ByteArray),
        Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2) (adv vk) W) →
      Oracle.OracleComp.QueryCost (fun x => P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2 x + 9)
        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
        (Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T * (1 + 10) + (W + Q * 9))
-/
#guard_msgs in
#check @CertiFri.P3.TightBound.queryCost_keyedAdversaryU

/--
info: @P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Exec.Stark.BatchStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_tight

/--
info: @P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Exec.Stark.BatchStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_tight

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_tight : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds (77 / 256)
                                              l out.1.1 (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_tight

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Exec.Stark.StatementWitness P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                              (P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l out.1.1
                                                (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_tight

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_tight : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds (37 / 128)
                                              l out.1.1 (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_tight

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Exec.Stark.StatementWitness P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                              (P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l out.1.1
                                                (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_tight

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_tight : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T P.bounds
                                          (77 / 256) l out.1.1 (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_tight

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_tight : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys T P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                          (P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l out.1.1
                                            (output out.1.2).2.2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_tight

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_tight : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T P.bounds
                                          (37 / 128) l out.1.1 (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_tight

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_tight : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys T P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                          (P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l out.1.1
                                            (output out.1.2).2.2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_tight

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_of_tight : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                      (output out.1).2.1 (output out.1).2.2 =
                                                    true) ∧
                                              ¬P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys
                                                  P.bounds (569 / 1024) l
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                          (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                            P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                          [] ≤
                                        ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_of_tight

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_of_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                      (output out.1).2.1 (output out.1).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys
                                                  (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                                  (P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys (569 / 1024)
                                                    l (output out.1).2.2))
                                          (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                            P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                          [] ≤
                                        ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_of_tight

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_of_tight : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            Stark.Admissible.constraintsPlainOk sys = true →
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                    verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬Exec.Stark.FieldWitnessPlain P3.GoldilocksExt3.starkModel sys
                                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                                    fun h p =>
                                                    Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                      (P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys
                                                        (569 / 1024) l (output out.1).2.2 h p))
                                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                              P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_of_tight

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_of_tight : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2.1 (output out.1).2.2 =
                                            true) ∧
                                      ¬P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys P.bounds
                                          (77 / 256) l (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_of_tight

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_of_tight : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2.1 (output out.1).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                          (P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys (77 / 256) l
                                            (output out.1).2.2))
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_of_tight

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_of_tight : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    Stark.Admissible.constraintsPlainOk sys = true →
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.FieldWitnessPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                            fun h p =>
                                            Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                              (P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys (77 / 256) l
                                                (output out.1).2.2 h p))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_of_tight

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_of_tight : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2.1 (output out.1).2.2 =
                                            true) ∧
                                      ¬P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys P.bounds
                                          (37 / 128) l (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_of_tight

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_of_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2.1 (output out.1).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                          (P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys (37 / 128) l
                                            (output out.1).2.2))
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_of_tight

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_of_tight : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    Stark.Admissible.constraintsPlainOk sys = true →
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.FieldWitnessPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                            fun h p =>
                                            Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                              (P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys (37 / 128) l
                                                (output out.1).2.2 h p))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_of_tight

/--
info: @P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (P3.Wire.encodeKey
                                                            (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds
                                                      (569 / 1024) l out.1.1
                                                      (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                              [] ≤
                                            ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                  3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                    ↑(NT + Q + (NT + N))) /
                                                  2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                  (↑(c * (NT + Q + (NT + N))) + 1) /
                                                2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_tight

/--
info: @P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (P3.Wire.encodeKey
                                                            (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.StatementWitness P3.GoldilocksExt3.starkModel sys T
                                                      P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1.2).2.2).batch.preamble
                                                      (P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (569 / 1024) l
                                                        out.1.1 (output out.1.2).2.2))
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                              [] ≤
                                            ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                  3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                    ↑(NT + Q + (NT + N))) /
                                                  2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                  (↑(c * (NT + Q + (NT + N))) + 1) /
                                                2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_tight

/--
info: @P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_tight : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                                  verifyM ∧
                                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G
                                                      (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                                  P.bounds (569 / 1024) l out.1.1
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_tight

/--
info: @P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                                  verifyM ∧
                                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G
                                                      (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys T P.bounds
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                                  (P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (569 / 1024) l
                                                    out.1.1 (output out.1.2).2.2))
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_tight

end CertiFri.Audit128
