import CryptixProofs.CertiFRI.P3.SetupKeyedSim

/-!
# Axiom pins and signature locks: simultaneous knowledge soundness

* `P3/ByteLinkHybridLogAll.lean`: the transcript hybrid for an event of the final byte-level log
  of any computation, with no verifier run (`TranscriptSimulator.forget`,
  `prob_le_of_simulator_log_all`, its weighted form, and the 32-byte forms).
* `P3/VerifyBytesPinnedExtractSim.lean`: `LogInvalidAccepted` (the final log contains an accepted
  verification, every query of which it answers, of an attempt whose extracted witness is not
  valid) and the simultaneous bounds of the binary pinned byte-level verifier for every
  computation with `Q` queries, with `ExtractedValidBytesField` and
  `ExtractedFieldPlainBaseValidBytes`, at the keyed bound with `M₀ = Q` and at the tight bound.
* `P3/SetupKeyedSim.lean`: after any setup, after the key generation (`M₀ = N_T + Q`), for the
  second of two generated keys (`M₀ = (N_T' + N_T) + Q`), tight forms; the keyed per-output
  theorem as an instance (`…_of_sim`).

Each lock is followed by a pin of the constant's axioms.
-/

namespace Cryptix.CertiFRI.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000

/--
info: @P3.ByteLinkHybrid.TranscriptSimulator.forget : {X' : Type} →
  [inst : DecidableEq X'] →
    {Y' : X' → Type} →
      {n : X' → ℕ} →
        {B : (x : X') → Fin (n x) → Type} →
          [inst_1 : (x : X') → (i : Fin (n x)) → Fintype (B x i)] →
            {e : (x : X') → Y' x ≃ ((i : Fin (n x)) → B x i)} →
              {Att : Type} →
                {accepts : ((x : X') → Y' x) → Att → Bool} →
                  {Accepts : Oracle.Log P3.ByteOracle.ByteAns → Att → Prop} →
                    {ByteBad : Oracle.Log P3.ByteOracle.ByteAns → Prop} →
                      {IdealBad : Oracle.Log Y' → Prop} →
                        {c : ℕ} →
                          P3.ByteLinkHybrid.TranscriptSimulator e accepts Accepts ByteBad IdealBad c →
                            (Att' : Type) →
                              P3.ByteLinkHybrid.TranscriptSimulator e (fun x x_1 => true) (fun x x_1 => True) ByteBad
                                IdealBad c
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ByteLinkHybrid.TranscriptSimulator.forget

/--
info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.TranscriptSimulator.forget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.TranscriptSimulator.forget

/--
info: @P3.ByteLinkHybrid.prob_le_of_simulator_log_all : ∀ {X' : Type} [inst : DecidableEq X'] {Y' : X' → Type}
  [inst_1 : (x : X') → Fintype (Y' x)] [∀ (x : X'), Nonempty (Y' x)] {n : X' → ℕ} {B : (x : X') → Fin (n x) → Type}
  [inst_3 : (x : X') → (i : Fin (n x)) → Fintype (B x i)] [∀ (x : X') (i : Fin (n x)), Nonempty (B x i)]
  {e : (x : X') → Y' x ≃ ((i : Fin (n x)) → B x i)} {Att : Type} {accepts : ((x : X') → Y' x) → Att → Bool}
  {Accepts : Oracle.Log P3.ByteOracle.ByteAns → Att → Prop} {ByteBad : Oracle.Log P3.ByteOracle.ByteAns → Prop}
  {IdealBad : Oracle.Log Y' → Prop} {c : ℕ}
  (S : P3.ByteLinkHybrid.TranscriptSimulator e accepts Accepts ByteBad IdealBad c) {δ β : ℕ → ℝ},
  (∀ {γ : Type} (comp : Oracle.OracleComp Y' γ) (m : ℕ),
      comp.QueryBound m → Oracle.OracleComp.prob (fun x l => IdealBad l) comp [] ≤ δ m) →
    (∀ {γ : Type} (comp : Oracle.OracleComp P3.ByteOracle.ByteAns γ) (m : ℕ),
        comp.QueryBound m → Oracle.OracleComp.prob (fun x l => ByteBad l) comp [] ≤ β m) →
      ∀ {A : Type} (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) {Q : ℕ},
        adv.QueryBound Q →
          ∀ (Ev : A → Oracle.Log P3.ByteOracle.ByteAns → Prop)
            (cont :
              A × Oracle.Log P3.ByteOracle.ByteAns →
                Oracle.OracleComp Y' ((A × Oracle.Log P3.ByteOracle.ByteAns) × Bool)),
            (∀ (a : A × Oracle.Log P3.ByteOracle.ByteAns) (l : Oracle.Log Y')
                (out : (A × Oracle.Log P3.ByteOracle.ByteAns) × Bool) (l'' : Oracle.Log Y'),
                (cont a).Outcome l out l'' → out.1 = a) →
              Oracle.OracleComp.prob (fun a l => Ev a l) adv [] ≤
                Oracle.OracleComp.prob
                    (fun out L'' =>
                      ∃ s l2 L,
                        S.Inv out.1.2 s l2 ∧
                          Oracle.OracleComp.CoordsOf e L l2 ∧
                            Oracle.OracleComp.KeysIn L l2 ∧
                              ¬ByteBad out.1.2 ∧ ¬IdealBad L ∧ L <+: L'' ∧ Ev out.1.1 out.1.2)
                    (((S.forget A).adversaryLog (fun x => Oracle.OracleComp.pure true) adv id).bind cont) [] +
                  (β Q + δ (c * Q))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_le_of_simulator_log_all

/--
info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_le_of_simulator_log_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_le_of_simulator_log_all

/--
info: @P3.ByteLinkHybrid.prob_le_of_simulator_log_all_cost : ∀ {X' : Type} [inst : DecidableEq X'] {Y' : X' → Type}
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
          ∀ {A : Type} (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) {Q : ℕ},
            adv.QueryBound Q →
              ∀ {M : ℕ},
                Oracle.OracleComp.QueryCost κ adv M →
                  ∀ (Ev : A → Oracle.Log P3.ByteOracle.ByteAns → Prop)
                    (cont :
                      A × Oracle.Log P3.ByteOracle.ByteAns →
                        Oracle.OracleComp Y' ((A × Oracle.Log P3.ByteOracle.ByteAns) × Bool)),
                    (∀ (a : A × Oracle.Log P3.ByteOracle.ByteAns) (l : Oracle.Log Y')
                        (out : (A × Oracle.Log P3.ByteOracle.ByteAns) × Bool) (l'' : Oracle.Log Y'),
                        (cont a).Outcome l out l'' → out.1 = a) →
                      Oracle.OracleComp.prob (fun a l => Ev a l) adv [] ≤
                        Oracle.OracleComp.prob
                            (fun out L'' =>
                              ∃ s l2 L,
                                S.Inv out.1.2 s l2 ∧
                                  Oracle.OracleComp.CoordsOf e L l2 ∧
                                    Oracle.OracleComp.KeysIn L l2 ∧
                                      ¬ByteBad out.1.2 ∧ ¬IdealBad L ∧ L <+: L'' ∧ Ev out.1.1 out.1.2)
                            (((S.forget A).adversaryLog (fun x => Oracle.OracleComp.pure true) adv id).bind cont) [] +
                          (β Q + δ M)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_le_of_simulator_log_all_cost

/--
info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_le_of_simulator_log_all_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_le_of_simulator_log_all_cost

/--
info: @P3.ByteLinkHybrid.prob_le_hybridLoss_log_all : ∀ {fslots slots width : ℕ} {Att : Type} {s₀ z₀ : P3.Digest}
  {accepts :
    ((x :
          Oracle.SpongeQuery (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest) P3.Digest
            (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
        P3.ByteLinkHybrid.IdealAns fslots slots width x) →
      Att → Bool}
  {Accepts : Oracle.Log P3.ByteOracle.ByteAns → Att → Prop} {c : ℕ}
  (S : P3.ByteLinkHybrid.IdealSimulator fslots slots width s₀ z₀ accepts Accepts c) {A : Type}
  (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) {Q : ℕ},
  adv.QueryBound Q →
    ∀ (Ev : A → Oracle.Log P3.ByteOracle.ByteAns → Prop)
      (cont :
        A × Oracle.Log P3.ByteOracle.ByteAns →
          Oracle.OracleComp (P3.ByteLinkHybrid.IdealAns fslots slots width)
            ((A × Oracle.Log P3.ByteOracle.ByteAns) × Bool)),
      (∀ (a : A × Oracle.Log P3.ByteOracle.ByteAns) (l : Oracle.Log (P3.ByteLinkHybrid.IdealAns fslots slots width))
          (out : (A × Oracle.Log P3.ByteOracle.ByteAns) × Bool)
          (l'' : Oracle.Log (P3.ByteLinkHybrid.IdealAns fslots slots width)), (cont a).Outcome l out l'' → out.1 = a) →
        Oracle.OracleComp.prob (fun a l => Ev a l) adv [] ≤
          Oracle.OracleComp.prob
              (fun out L'' =>
                ∃ s l2 L,
                  S.Inv out.1.2 s l2 ∧
                    Oracle.OracleComp.CoordsOf (P3.IdealCoords.idealCoords fslots slots width) L l2 ∧
                      Oracle.OracleComp.KeysIn L l2 ∧
                        ¬P3.ByteLinkHybrid.HybridBad z₀ out.1.2 ∧
                          ¬P3.ByteLinkHybrid.SpongeBad s₀ L ∧ L <+: L'' ∧ Ev out.1.1 out.1.2)
              (((P3.ByteLinkHybrid.TranscriptSimulator.forget S A).adversaryLog (fun x => Oracle.OracleComp.pure true)
                    adv id).bind
                cont)
              [] +
            P3.ByteLinkHybrid.hybridLoss c 0 Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_le_hybridLoss_log_all

/--
info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_le_hybridLoss_log_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_le_hybridLoss_log_all

/--
info: @P3.ByteLinkHybrid.prob_le_hybridLossCost_log_all : ∀ {fslots slots width : ℕ} {Att : Type} {s₀ z₀ : P3.Digest}
  {accepts :
    ((x :
          Oracle.SpongeQuery (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest) P3.Digest
            (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
        P3.ByteLinkHybrid.IdealAns fslots slots width x) →
      Att → Bool}
  {Accepts : Oracle.Log P3.ByteOracle.ByteAns → Att → Prop} {c : ℕ}
  (S : P3.ByteLinkHybrid.IdealSimulator fslots slots width s₀ z₀ accepts Accepts c) {κ : P3.DomainSep.KeyedInput → ℕ},
  (∀ (s : S.σ) (l : Oracle.Log P3.ByteOracle.ByteAns) (x : P3.DomainSep.KeyedInput), (S.step s l x).QueryBound (κ x)) →
    ∀ {A : Type} (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) {Q : ℕ},
      adv.QueryBound Q →
        ∀ {M : ℕ},
          Oracle.OracleComp.QueryCost κ adv M →
            ∀ (Ev : A → Oracle.Log P3.ByteOracle.ByteAns → Prop)
              (cont :
                A × Oracle.Log P3.ByteOracle.ByteAns →
                  Oracle.OracleComp (P3.ByteLinkHybrid.IdealAns fslots slots width)
                    ((A × Oracle.Log P3.ByteOracle.ByteAns) × Bool)),
              (∀ (a : A × Oracle.Log P3.ByteOracle.ByteAns)
                  (l : Oracle.Log (P3.ByteLinkHybrid.IdealAns fslots slots width))
                  (out : (A × Oracle.Log P3.ByteOracle.ByteAns) × Bool)
                  (l'' : Oracle.Log (P3.ByteLinkHybrid.IdealAns fslots slots width)),
                  (cont a).Outcome l out l'' → out.1 = a) →
                Oracle.OracleComp.prob (fun a l => Ev a l) adv [] ≤
                  Oracle.OracleComp.prob
                      (fun out L'' =>
                        ∃ s l2 L,
                          S.Inv out.1.2 s l2 ∧
                            Oracle.OracleComp.CoordsOf (P3.IdealCoords.idealCoords fslots slots width) L l2 ∧
                              Oracle.OracleComp.KeysIn L l2 ∧
                                ¬P3.ByteLinkHybrid.HybridBad z₀ out.1.2 ∧
                                  ¬P3.ByteLinkHybrid.SpongeBad s₀ L ∧ L <+: L'' ∧ Ev out.1.1 out.1.2)
                      (((P3.ByteLinkHybrid.TranscriptSimulator.forget S A).adversaryLog
                            (fun x => Oracle.OracleComp.pure true) adv id).bind
                        cont)
                      [] +
                    P3.ByteLinkHybrid.hybridLossCost M Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_le_hybridLossCost_log_all

/--
info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_le_hybridLossCost_log_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_le_hybridLossCost_log_all

/--
info: def Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted : Stark.Profile →
  P3.Wire.Key →
    (P3.Digest × P3.Wire.PinnedBatch → Oracle.OracleComp P3.ByteOracle.ByteAns Bool) →
      (Oracle.Log P3.ByteOracle.ByteAns → P3.Digest → P3.Wire.PinnedBatch → Prop) →
        Oracle.Log P3.ByteOracle.ByteAns → Prop :=
fun P k₀ verifyM Valid l =>
  ∃ d st,
    (verifyM (d, P3.ByteLinkPinned.pinnedBatchOf st.2.2)).Outcome l true l ∧
      (∃ G,
          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1 st.2.1 st.2.2 =
              true) ∧
        ¬Valid l d (P3.ByteLinkPinned.pinnedBatchOf st.2.2)
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted

/--
info: P3.VerifyBytesPinnedExtractSim.pickAttempt : Stark.Profile →
  P3.Wire.Key →
    (P3.Digest × P3.Wire.PinnedBatch → Oracle.OracleComp P3.ByteOracle.ByteAns Bool) →
      (Oracle.Log P3.ByteOracle.ByteAns → P3.Digest → P3.Wire.PinnedBatch → Prop) →
        Oracle.Log P3.ByteOracle.ByteAns → P3.Digest × P3.Wire.PinnedBatch
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.pickAttempt

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.pickAttempt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.pickAttempt

/--
info: @P3.VerifyBytesPinnedExtractSim.prob_logInvalidAccepted_field_le : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                          ∀ (s₀ : P3.Digest)
                            {verifyM : P3.Digest × P3.Wire.PinnedBatch → Oracle.OracleComp P3.ByteOracle.ByteAns Bool}
                            {Nv : ℕ},
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) Nv
                                verifyM →
                              (∀ (a : P3.Digest × P3.Wire.PinnedBatch) (l : Oracle.Log P3.ByteOracle.ByteAns),
                                  (verifyM a).Outcome l true l → P3.ByteLinkPinnedFixed.FixedAccepts P k₀ sys T l a) →
                                ∀ {κ : P3.DomainSep.KeyedInput → ℕ},
                                  (∀ (x : P3.DomainSep.KeyedInput),
                                      P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1) x + 9 ≤
                                        κ x) →
                                    ∀ {A : Type} (E : Oracle.OracleComp P3.ByteOracle.ByteAns A) {Q M : ℕ},
                                      E.QueryBound Q →
                                        Oracle.OracleComp.QueryCost κ E M →
                                          Oracle.OracleComp.prob
                                              (fun x l =>
                                                P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                                                  (fun l d pb =>
                                                    P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                                      P.bounds (569 / 1024) l d pb)
                                                  l)
                                              E [] ≤
                                            ↑(5 * Q +
                                                      P.bounds.shards *
                                                        Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) /
                                                  2 ^ 128 +
                                                3 *
                                                    ↑(M +
                                                            P.bounds.shards *
                                                              Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                                32 +
                                                          Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys
                                                            T) ^
                                                      2 /
                                                  2 ^ 257 +
                                              P3.ByteLinkHybrid.hybridLossCost M Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.prob_logInvalidAccepted_field_le

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.prob_logInvalidAccepted_field_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.prob_logInvalidAccepted_field_le

/--
info: @P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique : ∀ {P : Stark.Profile}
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
                                ∀ (A : Type) (E : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                  E.QueryBound Q →
                                    Oracle.OracleComp.prob
                                        (fun x l =>
                                          P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                                            (fun l d pb =>
                                              P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                                P.bounds (569 / 1024) l d pb)
                                            l)
                                        E [] ≤
                                      ↑(5 * Q + SQ) / 2 ^ 128 + 3 * ↑(c * Q + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑Q * (↑Q - 1) + ↑Q) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * Q) * (↑(c * Q) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique

/--
info: @P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_tight : ∀ {P : Stark.Profile}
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
                                ∀ (A : Type) (E : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                  E.QueryBound Q →
                                    Oracle.OracleComp.QueryCost
                                        (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1)) E
                                        W →
                                      Oracle.OracleComp.prob
                                          (fun x l =>
                                            P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                                              (fun l d pb =>
                                                P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                                  P.bounds (569 / 1024) l d pb)
                                              l)
                                          E [] ≤
                                        ↑(5 * Q + SQ) / 2 ^ 128 + 3 * ↑(W + Q * 9 + SQ + NT) ^ 2 / 2 ^ 257 +
                                          P3.ByteLinkHybrid.hybridLossCost (W + Q * 9) Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_tight

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_tight

/--
info: @P3.VerifyBytesPinnedExtractSim.logInvalidAccepted_field_of_plain_field_base : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri.logBlowup = 2 →
            sys.admissible = true →
              Stark.Admissible.constraintsPlainOk sys = true →
                ∀ {verifyM : P3.Digest × P3.Wire.PinnedBatch → Oracle.OracleComp P3.ByteOracle.ByteAns Bool}
                  {l : Oracle.Log P3.ByteOracle.ByteAns},
                  P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                      (fun l d pb =>
                        P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024)
                          l d pb)
                      l →
                    P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                      (fun l d pb =>
                        P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) l d pb)
                      l
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.logInvalidAccepted_field_of_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.logInvalidAccepted_field_of_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.logInvalidAccepted_field_of_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base : ∀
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
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (E : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    E.QueryBound Q →
                                      Oracle.OracleComp.prob
                                          (fun x l =>
                                            P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                                              (fun l d pb =>
                                                P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀ sys
                                                  T P.bounds (569 / 1024) l d pb)
                                              l)
                                          E [] ≤
                                        ↑(5 * Q + SQ) / 2 ^ 128 + 3 * ↑(c * Q + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑Q * (↑Q - 1) + ↑Q) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * Q) * (↑(c * Q) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight : ∀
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
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (E : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                    E.QueryBound Q →
                                      Oracle.OracleComp.QueryCost
                                          (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1)) E
                                          W →
                                        Oracle.OracleComp.prob
                                            (fun x l =>
                                              P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                                                (fun l d pb =>
                                                  P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀
                                                    sys T P.bounds (569 / 1024) l d pb)
                                                l)
                                            E [] ≤
                                          ↑(5 * Q + SQ) / 2 ^ 128 + 3 * ↑(W + Q * 9 + SQ + NT) ^ 2 / 2 ^ 257 +
                                            P3.ByteLinkHybrid.hybridLossCost (W + Q * 9) Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight

/--
info: @P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_afterSetup_checked_unique_plain_field_base : ∀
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
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (K : Type) (gen : Oracle.OracleComp P3.ByteOracle.ByteAns K) (NG : ℕ),
                                    gen.QueryBound NG →
                                      ∀ (A : Type) (adv : K → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                        (∀ (k : K), (adv k).QueryBound Q) →
                                          Oracle.OracleComp.prob
                                              (fun x l =>
                                                P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                                                  (fun l d pb =>
                                                    P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀
                                                      sys T P.bounds (569 / 1024) l d pb)
                                                  l)
                                              (P3.SetupKeyed.afterSetup gen adv) [] ≤
                                            ↑(5 * (NG + Q) + SQ) / 2 ^ 128 +
                                                  3 * ↑(c * (NG + Q) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                (↑(NG + Q) * (↑(NG + Q) - 1) + ↑(NG + Q)) / 2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (NG + Q)) * (↑(c * (NG + Q)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_afterSetup_checked_unique_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_afterSetup_checked_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_afterSetup_checked_unique_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_keyed_checked_unique_plain_field_base : ∀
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
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : P3.Digest → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (d : P3.Digest), (adv d).QueryBound Q) →
                                      Oracle.OracleComp.prob
                                          (fun x l =>
                                            P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                                              (fun l d pb =>
                                                P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀ sys
                                                  T P.bounds (569 / 1024) l d pb)
                                              l)
                                          (P3.SetupKeyed.afterSetup (P3.ByteLinkPinnedFixed.keygenRoot sys T) adv) [] ≤
                                        ↑(5 * (NT + Q) + SQ) / 2 ^ 128 + 3 * ↑(c * (NT + Q) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q) * (↑(NT + Q) - 1) + ↑(NT + Q)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q)) * (↑(c * (NT + Q)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_keyed_checked_unique_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_keyed_checked_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_keyed_checked_unique_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_keyed_checked_unique_plain_field_base_tight : ∀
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
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : P3.Digest → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                    (∀ (d : P3.Digest), (adv d).QueryBound Q) →
                                      (∀ (d : P3.Digest),
                                          Oracle.OracleComp.QueryCost
                                            (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                            (adv d) W) →
                                        Oracle.OracleComp.prob
                                            (fun x l =>
                                              P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                                                (fun l d pb =>
                                                  P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀
                                                    sys T P.bounds (569 / 1024) l d pb)
                                                l)
                                            (P3.SetupKeyed.afterSetup (P3.ByteLinkPinnedFixed.keygenRoot sys T) adv)
                                            [] ≤
                                          ↑(5 * (NT + Q) + SQ) / 2 ^ 128 +
                                              3 * ↑(NT * (P.bounds.shards + 1) + W + (NT + Q) * 9 + SQ + NT) ^ 2 /
                                                2 ^ 257 +
                                            P3.ByteLinkHybrid.hybridLossCost
                                              (NT * (P.bounds.shards + 1) + W + (NT + Q) * 9) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_keyed_checked_unique_plain_field_base_tight

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_keyed_checked_unique_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_keyed_checked_unique_plain_field_base_tight

/--
info: @P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base : ∀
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
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest) (sys' : Stark.System P3.Goldilocks P3.Digest)
                              (T' : Exec.Stark.FixedTrace P3.Goldilocks),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have NT' := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys' T';
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : P3.Digest × P3.Digest → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                    (Q : ℕ),
                                    (∀ (k : P3.Digest × P3.Digest), (adv k).QueryBound Q) →
                                      Oracle.OracleComp.prob
                                          (fun x l =>
                                            P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                                              (fun l d pb =>
                                                P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀ sys
                                                  T P.bounds (569 / 1024) l d pb)
                                              l)
                                          (P3.SetupKeyed.afterSetup
                                            (P3.SetupKeyed.pairSetup (P3.ByteLinkPinnedFixed.keygenRoot sys' T')
                                              (P3.ByteLinkPinnedFixed.keygenRoot sys T))
                                            adv)
                                          [] ≤
                                        ↑(5 * (NT' + NT + Q) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT' + NT + Q) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT' + NT + Q) * (↑(NT' + NT + Q) - 1) + ↑(NT' + NT + Q)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT' + NT + Q)) * (↑(c * (NT' + NT + Q)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base_tight : ∀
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
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest) (sys' : Stark.System P3.Goldilocks P3.Digest)
                              (T' : Exec.Stark.FixedTrace P3.Goldilocks),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have NT' := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys' T';
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : P3.Digest × P3.Digest → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                    (Q W : ℕ),
                                    (∀ (k : P3.Digest × P3.Digest), (adv k).QueryBound Q) →
                                      (∀ (k : P3.Digest × P3.Digest),
                                          Oracle.OracleComp.QueryCost
                                            (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                            (adv k) W) →
                                        Oracle.OracleComp.prob
                                            (fun x l =>
                                              P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                                                (fun l d pb =>
                                                  P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀
                                                    sys T P.bounds (569 / 1024) l d pb)
                                                l)
                                            (P3.SetupKeyed.afterSetup
                                              (P3.SetupKeyed.pairSetup (P3.ByteLinkPinnedFixed.keygenRoot sys' T')
                                                (P3.ByteLinkPinnedFixed.keygenRoot sys T))
                                              adv)
                                            [] ≤
                                          ↑(5 * (NT' + NT + Q) + SQ) / 2 ^ 128 +
                                              3 *
                                                  ↑((NT' + NT) * (P.bounds.shards + 1) + W + (NT' + NT + Q) * 9 + SQ +
                                                        NT) ^
                                                    2 /
                                                2 ^ 257 +
                                            P3.ByteLinkHybrid.hybridLossCost
                                              ((NT' + NT) * (P.bounds.shards + 1) + W + (NT' + NT + Q) * 9)
                                              (NT' + NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base_tight

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_twoKey_checked_unique_plain_field_base_tight

/--
info: @P3.VerifyBytesPinnedExtractSim.logInvalidAccepted_of_byteExperiment : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d)) →
      ∀ {verifyM : P3.Digest × P3.Wire.PinnedBatch → Oracle.OracleComp P3.ByteOracle.ByteAns Bool} {Nv : ℕ},
        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) Nv verifyM →
          ∀ {Valid : Oracle.Log P3.ByteOracle.ByteAns → P3.Digest → P3.Wire.PinnedBatch → Prop} {K A : Type}
            {key : K → P3.Digest} {B : Oracle.OracleComp P3.ByteOracle.ByteAns (K × A)},
            P3.SetupKeyed.RootsTo sys T key B →
              ∀ {stmt : A → ByteArray × ByteArray × ByteArray} {out : (K × A) × Bool}
                {l : Oracle.Log P3.ByteOracle.ByteAns},
                (P3.ByteLink.byteExperiment verifyM B fun p =>
                        (key p.1, P3.ByteLinkPinned.pinnedBatchOf (stmt p.2).2.2)).Outcome
                    [] out l →
                  (∃ G,
                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                          List.dlookup x l = some y → G x = y) ∧
                        P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ (key out.1.1)))
                            (stmt out.1.2).1 (stmt out.1.2).2.1 (stmt out.1.2).2.2 =
                          true) →
                    ¬Valid l (key out.1.1) (P3.ByteLinkPinned.pinnedBatchOf (stmt out.1.2).2.2) →
                      P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM Valid l
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.logInvalidAccepted_of_byteExperiment

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.logInvalidAccepted_of_byteExperiment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.logInvalidAccepted_of_byteExperiment

/--
info: @P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_sim : ∀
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
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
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
                                                        (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀
                                                    sys T P.bounds (569 / 1024) l out.1.1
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
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_sim

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_sim

end Cryptix.CertiFRI.Audit128
