import CertiFriProofs.P3.SetupKeyedExtractBase
import CertiFriProofs.P3.SetupKeyedTight
import CertiFriProofs.P3.SetupKeyedMulti
import CertiFriProofs.P3.SetupKeyedUnpinned

/-!
# Axiom pins and signature locks: keyed bounds after an arbitrary setup

* `P3/SetupKeyed.lean`: `RootsTo`, `GenRoots`, `afterSetup`, `pairSetup`, `setupKeyedAdversary`;
  `KeyedFamilyBound` and its transfers `.keyed` (key generation first, the keyed theorems),
  `.afterGen` (any key-producing computation determining the commitment), `.setup` (an
  arbitrary setup of `N_S` queries, charged as adversary queries: bound at `N_T + (N_S + Q)`) and
  `.twoKey` (the root of other fixed traces `T'` first: bound at `N_T + (N_T' + Q)`).
* `P3/SetupKeyedExtract.lean`, `P3/SetupKeyedExtractBase.lean`: binary pinned knowledge, its
  setup and two-key forms, with `ExtractedValidBytes`, `ExtractedValidBytesField` and
  `ExtractedFieldPlainBaseValidBytes`.
* `P3/SetupKeyedPinned.lean`, `P3/SetupKeyedTight.lean`: binary pinned soundness
  (`PinnedFamilySound`, `PinnedFamilySoundTight` with `.keyed`, `.setup`).
* `P3/SetupKeyedMulti.lean`, `P3/SetupKeyedUnpinned.lean`: 8-ary pinned and unpinned one-shard
  soundness and knowledge.

Each `…_of_keyedFamily` states the type of the corresponding keyed theorem and proves it from the
keyed-family form.
-/


/-- info: 'CertiFri.P3.SetupKeyed.genRoots_keygenRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.genRoots_keygenRoot

/-- info: @CertiFri.P3.SetupKeyed.genRoots_keygenRoot : ∀ {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  CertiFri.P3.SetupKeyed.GenRoots sys T (fun d => d) (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sys T) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.genRoots_keygenRoot

/-- info: 'CertiFri.P3.SetupKeyed.genRoots_pairSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.genRoots_pairSetup

/-- info: @CertiFri.P3.SetupKeyed.genRoots_pairSetup : ∀ {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {S : Type}
  (setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns S),
  CertiFri.P3.SetupKeyed.GenRoots sys T Prod.snd
    (CertiFri.P3.SetupKeyed.pairSetup setup (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sys T)) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.genRoots_pairSetup

/-- info: 'CertiFri.P3.SetupKeyed.keyedAdversary_eq_afterSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.keyedAdversary_eq_afterSetup

/-- info: @CertiFri.P3.SetupKeyed.keyedAdversary_eq_afterSetup : ∀
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {A : Type} (k₀ : CertiFri.P3.Wire.Key)
  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A),
  CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv =
    CertiFri.P3.SetupKeyed.afterSetup (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sys T) fun d =>
      adv (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d)) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.keyedAdversary_eq_afterSetup

/-- info: 'CertiFri.P3.SetupKeyed.KeyedFamilyBound.afterGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.KeyedFamilyBound.afterGen

/-- info: @CertiFri.P3.SetupKeyed.KeyedFamilyBound.afterGen : ∀
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {Att Stmt : Type}
  {verifyM : Att → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool}
  {att : CertiFri.P3.Digest → Stmt → Att}
  {Ev : CertiFri.P3.Digest → Stmt → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop} {κ : ℕ → ℝ},
  CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM att Ev κ →
    ∀ {K A : Type} {key : K → CertiFri.P3.Digest} {gen : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns K}
      {NG : ℕ},
      gen.QueryBound NG →
        CertiFri.P3.SetupKeyed.GenRoots sys T key gen →
          ∀ (adv : K → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) {Q : ℕ},
            (∀ (k : K), (adv k).QueryBound Q) →
              ∀ (output : A → Stmt),
                CertiFri.Oracle.OracleComp.prob (fun out l => Ev (key out.1.1) (output out.1.2) l)
                    (CertiFri.P3.ByteLink.byteExperiment verifyM (CertiFri.P3.SetupKeyed.afterSetup gen adv) fun p =>
                      att (key p.1) (output p.2))
                    [] ≤
                  κ (NG + Q) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.KeyedFamilyBound.afterGen

/-- info: 'CertiFri.P3.SetupKeyed.KeyedFamilyBound.keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.KeyedFamilyBound.keyed

/-- info: @CertiFri.P3.SetupKeyed.KeyedFamilyBound.keyed : ∀
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {Att Stmt : Type}
  {verifyM : Att → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool}
  {att : CertiFri.P3.Digest → Stmt → Att}
  {Ev : CertiFri.P3.Digest → Stmt → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop} {κ : ℕ → ℝ},
  CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM att Ev κ →
    ∀ (k₀ : CertiFri.P3.Wire.Key) {A : Type}
      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) {Q : ℕ},
      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
        ∀ (output : A → Stmt),
          CertiFri.Oracle.OracleComp.prob (fun out l => Ev out.1.1 (output out.1.2) l)
              (CertiFri.P3.ByteLink.byteExperiment verifyM (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
                fun p => att p.1 (output p.2))
              [] ≤
            κ (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T + Q) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.KeyedFamilyBound.keyed

/-- info: 'CertiFri.P3.SetupKeyed.KeyedFamilyBound.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.KeyedFamilyBound.mono

/-- info: @CertiFri.P3.SetupKeyed.KeyedFamilyBound.mono : ∀
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {Att Stmt : Type}
  {verifyM : Att → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool}
  {att : CertiFri.P3.Digest → Stmt → Att}
  {Ev : CertiFri.P3.Digest → Stmt → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop} {κ : ℕ → ℝ},
  CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM att Ev κ →
    ∀ {Ev' : CertiFri.P3.Digest → Stmt → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop} {κ' : ℕ → ℝ},
      (∀ (d : CertiFri.P3.Digest) (st : Stmt) (l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns),
          Ev' d st l → Ev d st l) →
        (∀ (M : ℕ), κ M ≤ κ' M) → CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM att Ev' κ' -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.KeyedFamilyBound.mono

/-- info: 'CertiFri.P3.SetupKeyed.KeyedFamilyBound.setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.KeyedFamilyBound.setup

/-- info: @CertiFri.P3.SetupKeyed.KeyedFamilyBound.setup : ∀
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {Att Stmt : Type}
  {verifyM : Att → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool}
  {att : CertiFri.P3.Digest → Stmt → Att}
  {Ev : CertiFri.P3.Digest → Stmt → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop} {κ : ℕ → ℝ},
  CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM att Ev κ →
    ∀ (k₀ : CertiFri.P3.Wire.Key) {S A : Type} {setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns S}
      {NS : ℕ},
      setup.QueryBound NS →
        ∀ (adv : S → ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) {Q : ℕ},
          (∀ (s : S) (vk : ByteArray), (adv s vk).QueryBound Q) →
            ∀ (output : A → Stmt),
              CertiFri.Oracle.OracleComp.prob (fun out l => Ev out.1.1.2 (output out.1.2) l)
                  (CertiFri.P3.ByteLink.byteExperiment verifyM
                    (CertiFri.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv) fun p => att p.1.2 (output p.2))
                  [] ≤
                κ (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T + (NS + Q)) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.KeyedFamilyBound.setup

/-- info: 'CertiFri.P3.SetupKeyed.KeyedFamilyBound.twoKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.KeyedFamilyBound.twoKey

/-- info: @CertiFri.P3.SetupKeyed.KeyedFamilyBound.twoKey : ∀
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {Att Stmt : Type}
  {verifyM : Att → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool}
  {att : CertiFri.P3.Digest → Stmt → Att}
  {Ev : CertiFri.P3.Digest → Stmt → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop} {κ : ℕ → ℝ},
  CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM att Ev κ →
    ∀ (k₀ : CertiFri.P3.Wire.Key) (sys' : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest)
      (T' : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks) {A : Type}
      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) {Q : ℕ},
      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
        ∀ (output : A → Stmt),
          CertiFri.Oracle.OracleComp.prob (fun r l => Ev r.1.1.2 (output r.1.2) l)
              (CertiFri.P3.ByteLink.byteExperiment verifyM
                (CertiFri.P3.SetupKeyed.afterSetup
                  (CertiFri.P3.SetupKeyed.pairSetup (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sys' T')
                    (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sys T))
                  fun k => adv (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ k.2)))
                fun p => att p.1.2 (output p.2))
              [] ≤
            κ
              (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T +
                (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys' T' + Q)) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.KeyedFamilyBound.twoKey

/-- info: 'CertiFri.P3.SetupKeyed.PinnedFamilySound.keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.PinnedFamilySound.keyed

/-- info: @CertiFri.P3.SetupKeyed.PinnedFamilySound.keyed : ∀ {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {Pred : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest → Prop},
  CertiFri.P3.SetupKeyed.PinnedFamilySound P k₀ sys T Pred →
    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
    have c := P.bounds.shards + 11;
    ∃ verifyM,
      CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
          verifyM ∧
        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) (Q : ℕ),
          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
            ∀ (output : A → ByteArray × ByteArray × ByteArray),
              CertiFri.Oracle.OracleComp.prob
                  (fun out l =>
                    (∃ G,
                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                            List.dlookup x l = some y → G x = y) ∧
                          P.verifyBytesPinnedOf G
                              (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                            true) ∧
                      ¬Pred (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                  (CertiFri.P3.ByteLink.byteExperiment verifyM
                    (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                    (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                  [] ≤
                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.PinnedFamilySound.keyed

/-- info: 'CertiFri.P3.SetupKeyed.PinnedFamilySound.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.PinnedFamilySound.mono

/-- info: @CertiFri.P3.SetupKeyed.PinnedFamilySound.mono : ∀ {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {Pred : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest → Prop},
  CertiFri.P3.SetupKeyed.PinnedFamilySound P k₀ sys T Pred →
    ∀ {Pred' : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest → Prop},
      (∀ (d : CertiFri.P3.Digest) (st : ByteArray × ByteArray × ByteArray)
          (G : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest),
          P.verifyBytesPinnedOf G (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                st.2.1 st.2.2 =
              true →
            Pred (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble →
              Pred' (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble) →
        CertiFri.P3.SetupKeyed.PinnedFamilySound P k₀ sys T Pred' -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.PinnedFamilySound.mono

/-- info: 'CertiFri.P3.SetupKeyed.PinnedFamilySound.setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.PinnedFamilySound.setup

/-- info: @CertiFri.P3.SetupKeyed.PinnedFamilySound.setup : ∀ {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {Pred : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest → Prop},
  CertiFri.P3.SetupKeyed.PinnedFamilySound P k₀ sys T Pred →
    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
    have c := P.bounds.shards + 11;
    ∃ verifyM,
      CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
          verifyM ∧
        ∀ (S A : Type) (setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns S) (NS : ℕ),
          setup.QueryBound NS →
            ∀ (adv : S → ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) (Q : ℕ),
              (∀ (s : S) (vk : ByteArray), (adv s vk).QueryBound Q) →
                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                  CertiFri.Oracle.OracleComp.prob
                      (fun out l =>
                        (∃ G,
                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                List.dlookup x l = some y → G x = y) ∧
                              P.verifyBytesPinnedOf G
                                  (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1.2))
                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                true) ∧
                          ¬Pred (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                        (CertiFri.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv) fun p =>
                        (p.1.2, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                      [] ≤
                    ↑(5 * (NT + (NS + Q) + (NT + N)) + SQ) / 2 ^ 128 +
                          3 * ↑(c * (NT + (NS + Q) + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                        (↑(NT + (NS + Q) + (NT + N)) * (↑(NT + (NS + Q) + (NT + N)) - 1) +
                            ↑(NT + (NS + Q) + (NT + N))) /
                          2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (NT + (NS + Q) + (NT + N))) * (↑(c * (NT + (NS + Q) + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.PinnedFamilySound.setup

/-- info: 'CertiFri.P3.SetupKeyed.PinnedFamilySoundTight.keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.PinnedFamilySoundTight.keyed

/-- info: @CertiFri.P3.SetupKeyed.PinnedFamilySoundTight.keyed : ∀ {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {Pred : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest → Prop},
  CertiFri.P3.SetupKeyed.PinnedFamilySoundTight P k₀ sys T Pred →
    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
    ∃ verifyM,
      CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
          verifyM ∧
        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) (Q W : ℕ),
          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
            (∀ (vk : ByteArray),
                CertiFri.Oracle.OracleComp.QueryCost
                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (P.bounds.shards + 1))
                  (adv vk) W) →
              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                CertiFri.Oracle.OracleComp.prob
                    (fun out l =>
                      (∃ G,
                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                              List.dlookup x l = some y → G x = y) ∧
                            P.verifyBytesPinnedOf G
                                (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                              true) ∧
                        ¬Pred (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                      (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                    [] ≤
                  CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.PinnedFamilySoundTight.keyed

/-- info: 'CertiFri.P3.SetupKeyed.PinnedFamilySoundTight.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.PinnedFamilySoundTight.mono

/-- info: @CertiFri.P3.SetupKeyed.PinnedFamilySoundTight.mono : ∀ {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {Pred : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest → Prop},
  CertiFri.P3.SetupKeyed.PinnedFamilySoundTight P k₀ sys T Pred →
    ∀ {Pred' : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest → Prop},
      (∀ (d : CertiFri.P3.Digest) (st : ByteArray × ByteArray × ByteArray)
          (G : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest),
          P.verifyBytesPinnedOf G (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                st.2.1 st.2.2 =
              true →
            Pred (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble →
              Pred' (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble) →
        CertiFri.P3.SetupKeyed.PinnedFamilySoundTight P k₀ sys T Pred' -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.PinnedFamilySoundTight.mono

/-- info: 'CertiFri.P3.SetupKeyed.PinnedFamilySoundTight.setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.PinnedFamilySoundTight.setup

/-- info: @CertiFri.P3.SetupKeyed.PinnedFamilySoundTight.setup : ∀ {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {Pred : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest → Prop},
  CertiFri.P3.SetupKeyed.PinnedFamilySoundTight P k₀ sys T Pred →
    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
    ∃ verifyM,
      CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
          verifyM ∧
        ∀ (σ A : Type) (setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns σ) (NS CS : ℕ),
          setup.QueryBound NS →
            CertiFri.Oracle.OracleComp.QueryCost
                (fun x =>
                  CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (P.bounds.shards + 1) x + 9)
                setup CS →
              ∀ (adv : σ → ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) (Q W : ℕ),
                (∀ (s : σ) (vk : ByteArray), (adv s vk).QueryBound Q) →
                  (∀ (s : σ) (vk : ByteArray),
                      CertiFri.Oracle.OracleComp.QueryCost
                        (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (P.bounds.shards + 1))
                        (adv s vk) W) →
                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                      CertiFri.Oracle.OracleComp.prob
                          (fun out l =>
                            (∃ G,
                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                    List.dlookup x l = some y → G x = y) ∧
                                  P.verifyBytesPinnedOf G
                                      (CertiFri.P3.Wire.encodeKey
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1.2))
                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                    true) ∧
                              ¬Pred (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                            (CertiFri.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv) fun p =>
                            (p.1.2, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                          [] ≤
                        CertiFri.P3.SetupKeyed.tightBoundOf P.bounds.shards NT N SQ (NT + (NS + Q))
                          (NT * (P.bounds.shards + 10) + (CS + (W + Q * 9))) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.PinnedFamilySoundTight.setup

/-- info: 'CertiFri.P3.SetupKeyed.queryBound_afterSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.queryBound_afterSetup

/-- info: @CertiFri.P3.SetupKeyed.queryBound_afterSetup : ∀ {K A : Type}
  {gen : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns K} {NG Q : ℕ},
  gen.QueryBound NG →
    ∀ {adv : K → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A},
      (∀ (k : K), (adv k).QueryBound Q) → (CertiFri.P3.SetupKeyed.afterSetup gen adv).QueryBound (NG + Q) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.queryBound_afterSetup

/-- info: 'CertiFri.P3.SetupKeyed.queryBound_pairSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.queryBound_pairSetup

/-- info: @CertiFri.P3.SetupKeyed.queryBound_pairSetup : ∀ {S K : Type}
  {setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns S}
  {gen : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns K} {NS NG : ℕ},
  setup.QueryBound NS → gen.QueryBound NG → (CertiFri.P3.SetupKeyed.pairSetup setup gen).QueryBound (NS + NG) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.queryBound_pairSetup

/-- info: 'CertiFri.P3.SetupKeyed.queryBound_setupKeyedAdversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.queryBound_setupKeyedAdversary

/-- info: @CertiFri.P3.SetupKeyed.queryBound_setupKeyedAdversary : ∀
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {S A : Type}
  {setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns S} {NS Q : ℕ},
  setup.QueryBound NS →
    ∀ (k₀ : CertiFri.P3.Wire.Key) {adv : S → ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A},
      (∀ (s : S) (vk : ByteArray), (adv s vk).QueryBound Q) →
        (CertiFri.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv).QueryBound
          (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T + (NS + Q)) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.queryBound_setupKeyedAdversary

/-- info: 'CertiFri.P3.SetupKeyed.queryCost_setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.queryCost_setup

/-- info: @CertiFri.P3.SetupKeyed.queryCost_setup : ∀ {α : Type}
  {setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns α} {NS : ℕ},
  setup.QueryBound NS →
    ∀ (S : ℕ),
      CertiFri.Oracle.OracleComp.QueryCost
        (fun x => CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (S + 1) x + 9) setup
        (NS * (S + 10)) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.queryCost_setup

/-- info: 'CertiFri.P3.SetupKeyed.queryCost_setupKeyedAdversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.queryCost_setupKeyedAdversary

/-- info: @CertiFri.P3.SetupKeyed.queryCost_setupKeyedAdversary : ∀
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} (S : ℕ) {σ A : Type}
  {setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns σ} {CS : ℕ},
  CertiFri.Oracle.OracleComp.QueryCost
      (fun x => CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (S + 1) x + 9) setup CS →
    ∀ (k₀ : CertiFri.P3.Wire.Key) {adv : σ → ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A}
      {Q W : ℕ},
      (∀ (s : σ) (vk : ByteArray), (adv s vk).QueryBound Q) →
        (∀ (s : σ) (vk : ByteArray),
            CertiFri.Oracle.OracleComp.QueryCost
              (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (S + 1)) (adv s vk) W) →
          CertiFri.Oracle.OracleComp.QueryCost
            (fun x => CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch (S + 1) x + 9)
            (CertiFri.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv)
            (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T * (S + 10) +
              (CS + (W + Q * 9))) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.queryCost_setupKeyedAdversary

/-- info: 'CertiFri.P3.SetupKeyed.rootIs_keygenRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.rootIs_keygenRoot

/-- info: @CertiFri.P3.SetupKeyed.rootIs_keygenRoot : ∀ {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {l₀ l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns} {d : CertiFri.P3.Digest},
  (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sys T).Outcome l₀ d l → CertiFri.P3.SetupKeyed.RootIs sys T l d -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.rootIs_keygenRoot

/-- info: 'CertiFri.P3.SetupKeyed.rootIs_of_byteExperiment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.rootIs_of_byteExperiment

/-- info: @CertiFri.P3.SetupKeyed.rootIs_of_byteExperiment : ∀
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {K A Att : Type} {key : K → CertiFri.P3.Digest}
  {B : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns (K × A)},
  CertiFri.P3.SetupKeyed.RootsTo sys T key B →
    ∀ {verifyM : Att → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool} {attempt : K × A → Att}
      {out : (K × A) × Bool} {l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns},
      (CertiFri.P3.ByteLink.byteExperiment verifyM B attempt).Outcome [] out l →
        CertiFri.P3.SetupKeyed.RootIs sys T l (key out.1.1) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.rootIs_of_byteExperiment

/-- info: 'CertiFri.P3.SetupKeyed.rootsTo_afterSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.rootsTo_afterSetup

/-- info: @CertiFri.P3.SetupKeyed.rootsTo_afterSetup : ∀ {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {K A : Type} {key : K → CertiFri.P3.Digest}
  {gen : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns K},
  CertiFri.P3.SetupKeyed.GenRoots sys T key gen →
    ∀ (adv : K → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A),
      CertiFri.P3.SetupKeyed.RootsTo sys T key (CertiFri.P3.SetupKeyed.afterSetup gen adv) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.rootsTo_afterSetup

/-- info: 'CertiFri.P3.SetupKeyed.rootsTo_keyedAdversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.rootsTo_keyedAdversary

/-- info: @CertiFri.P3.SetupKeyed.rootsTo_keyedAdversary : ∀
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {A : Type} (k₀ : CertiFri.P3.Wire.Key)
  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A),
  CertiFri.P3.SetupKeyed.RootsTo sys T (fun d => d) (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.rootsTo_keyedAdversary

/-- info: 'CertiFri.P3.SetupKeyed.rootsTo_setupKeyedAdversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.rootsTo_setupKeyedAdversary

/-- info: @CertiFri.P3.SetupKeyed.rootsTo_setupKeyedAdversary : ∀
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {S A : Type}
  (setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns S) (k₀ : CertiFri.P3.Wire.Key)
  (adv : S → ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A),
  CertiFri.P3.SetupKeyed.RootsTo sys T (fun k => k.2) (CertiFri.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv) -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.rootsTo_setupKeyedAdversary

/-- info: 'CertiFri.P3.SetupKeyed.tightBoundOf_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.tightBoundOf_keyed

/-- info: CertiFri.P3.SetupKeyed.tightBoundOf_keyed : ∀ (S NT N SQ Q W : ℕ),
  CertiFri.P3.SetupKeyed.tightBoundOf S NT N SQ (NT + Q) (NT * (S + 10) + (W + Q * 9)) =
    CertiFri.P3.TightBound.tightBound S NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.tightBoundOf_keyed

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                      (fun d st => (d, CertiFri.P3.ByteLinkSoundness.batchOf st.2.2))
                                      (fun d st l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                (y : CertiFri.P3.ByteOracle.ByteAns x),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                  st.1 st.2.1 st.2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.StatementWitness CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T (CertiFri.Exec.Stark.oneShardBounds sys P.bounds)
                                              (CertiFri.P3.ByteLinkSoundness.batchOf st.2.2).preamble
                                              (CertiFri.P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (569 / 1024)
                                                l d st.2.2))
                                      fun M =>
                                      ↑(5 * (M + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                            3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_field

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_field : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                  (fun d st => (d, CertiFri.P3.ByteLinkSoundness.batchOf st.2.2))
                                  (fun d st l =>
                                    (∃ G,
                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                            (y : CertiFri.P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G
                                              (CertiFri.P3.Wire.encodeKey
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                              st.1 st.2.1 st.2.2 =
                                            true) ∧
                                      ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T
                                          P.bounds (569 / 1024) l d (CertiFri.P3.ByteLinkSoundness.batchOf st.2.2))
                                  fun M =>
                                  ↑(5 * (M + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_field

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_unique

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_unique : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                      (fun d st => (d, CertiFri.P3.ByteLinkSoundness.batchOf st.2.2))
                                      (fun d st l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                (y : CertiFri.P3.ByteOracle.ByteAns x),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                  st.1 st.2.1 st.2.2 =
                                                true) ∧
                                          ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T P.bounds
                                              (569 / 1024) l d (CertiFri.P3.ByteLinkSoundness.batchOf st.2.2))
                                      fun M =>
                                      ↑(5 * (M + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                            3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_unique

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_field_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_field_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_field_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      CertiFri.Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesOf G
                                                      (CertiFri.P3.Wire.encodeKey
                                                        (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T
                                                  P.bounds (569 / 1024) l out.1.1
                                                  (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                            (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_field_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_of_keyedFamily : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G
                                                          (CertiFri.P3.Wire.encodeKey
                                                            (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬CertiFri.Exec.Stark.StatementWitness
                                                      CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                      (CertiFri.Exec.Stark.oneShardBounds sys P.bounds)
                                                      (CertiFri.P3.ByteLinkSoundness.batchOf
                                                          (output out.1.2).2.2).preamble
                                                      (CertiFri.P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys
                                                        (569 / 1024) l out.1.1 (output out.1.2).2.2))
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                              [] ≤
                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                                  3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                    ↑(NT + Q + (NT + N))) /
                                                  2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                  (↑(c * (NT + Q + (NT + N))) + 1) /
                                                2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G
                                                          (CertiFri.P3.Wire.encodeKey
                                                            (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T
                                                      P.bounds (569 / 1024) l out.1.1
                                                      (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                              [] ≤
                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                                  3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                    ↑(NT + Q + (NT + N))) /
                                                  2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                  (↑(c * (NT + Q + (NT + N))) + 1) /
                                                2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                      (fun d st => (d, CertiFri.P3.ByteLinkSoundness.batchOf st.2.2))
                                      (fun d st l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                (y : CertiFri.P3.ByteOracle.ByteAns x),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                  st.1 st.2.1 st.2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.OneShardStatementHolds
                                              CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (CertiFri.P3.ByteLinkSoundness.batchOf st.2.2).preamble)
                                      fun M =>
                                      ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_field

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_field : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                  (fun d st => (d, CertiFri.P3.ByteLinkSoundness.batchOf st.2.2))
                                  (fun d st l =>
                                    (∃ G,
                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                            (y : CertiFri.P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G
                                              (CertiFri.P3.Wire.encodeKey
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                              st.1 st.2.1 st.2.2 =
                                            true) ∧
                                      ¬CertiFri.Exec.Stark.OneShardStatementHoldsField
                                          CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                          (CertiFri.P3.ByteLinkSoundness.batchOf st.2.2).preamble)
                                  fun M =>
                                  ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_field

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : CertiFri.P3.Digest),
                                  have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT :=
                                    CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards *
                                      CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    CertiFri.P3.ByteLink.ComputesByteVerifier
                                        (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                        verifyM ∧
                                      CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                        (fun d st => (d, CertiFri.P3.ByteLinkSoundness.batchOf st.2.2))
                                        (fun d st l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                  (y : CertiFri.P3.ByteOracle.ByteAns x),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                    st.1 st.2.1 st.2.2 =
                                                  true) ∧
                                            ¬CertiFri.Exec.Stark.OneShardStatementHoldsPlain
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                (CertiFri.P3.ByteLinkSoundness.batchOf st.2.2).preamble)
                                        fun M =>
                                        ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain_field

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain_field : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : CertiFri.P3.Digest),
                              have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                    (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                    (fun d st => (d, CertiFri.P3.ByteLinkSoundness.batchOf st.2.2))
                                    (fun d st l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                              (y : CertiFri.P3.ByteOracle.ByteAns x),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                st.1 st.2.1 st.2.2 =
                                              true) ∧
                                        ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlain
                                            CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                            (CertiFri.P3.ByteLinkSoundness.batchOf st.2.2).preamble)
                                    fun M =>
                                    ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain_field

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      CertiFri.Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesOf G
                                                      (CertiFri.P3.Wire.encodeKey
                                                        (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬CertiFri.Exec.Stark.OneShardStatementHoldsField
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                  (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                            (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_of_keyedFamily : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G
                                                          (CertiFri.P3.Wire.encodeKey
                                                            (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬CertiFri.Exec.Stark.OneShardStatementHolds
                                                      CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                      (CertiFri.P3.ByteLinkSoundness.batchOf
                                                          (output out.1.2).2.2).preamble)
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                              [] ≤
                                            ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                  3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                    ↑(NT + Q + (NT + N))) /
                                                  2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                  (↑(c * (NT + Q + (NT + N))) + 1) /
                                                2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : CertiFri.P3.Digest),
                              have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                    (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                    (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        CertiFri.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G
                                                        (CertiFri.P3.Wire.encodeKey
                                                          (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlain
                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                    (CertiFri.P3.ByteLinkSoundness.batchOf
                                                        (output out.1.2).2.2).preamble)
                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                              (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                            [] ≤
                                          ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                              (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                  ↑(NT + Q + (NT + N))) /
                                                2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                (↑(c * (NT + Q + (NT + N))) + 1) /
                                              2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : CertiFri.P3.Digest),
                                  have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT :=
                                    CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards *
                                      CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    CertiFri.P3.ByteLink.ComputesByteVerifier
                                        (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                        verifyM ∧
                                      ∀ (A : Type)
                                        (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G
                                                            (CertiFri.P3.Wire.encodeKey
                                                              (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬CertiFri.Exec.Stark.OneShardStatementHoldsPlain
                                                        CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                        (CertiFri.P3.ByteLinkSoundness.batchOf
                                                            (output out.1.2).2.2).preamble)
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                      ↑(NT + Q + (NT + N))) /
                                                    2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                    (↑(c * (NT + Q + (NT + N))) + 1) /
                                                  2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.StatementWitness CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T P.bounds
                                              (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1.2).2.2).batch.preamble
                                              (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l
                                                out.1.1 (output out.1.2).2.2))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds
                                              (77 / 256) l out.1.1
                                              (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                              (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              (fun d st l =>
                                (∃ G,
                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → G x = y) ∧
                                      P.verifyBytesPinnedOf G
                                          (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                          st.1 st.2.1 st.2.2 =
                                        true) ∧
                                  ¬CertiFri.Exec.Stark.StatementWitness CertiFri.P3.GoldilocksExt3.starkModel sys T
                                      P.bounds (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble
                                      (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l d st.2.2))
                              fun M =>
                              ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked_unique

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked_unique : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                              (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              (fun d st l =>
                                (∃ G,
                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → G x = y) ∧
                                      P.verifyBytesPinnedOf G
                                          (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                          st.1 st.2.1 st.2.2 =
                                        true) ∧
                                  ¬CertiFri.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds (77 / 256)
                                      l d (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              fun M =>
                              ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked_unique

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.StatementWitness CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T P.bounds
                                              (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1.2).2.2).batch.preamble
                                              (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l
                                                out.1.1 (output out.1.2).2.2))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds
                                              (37 / 128) l out.1.1
                                              (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                              (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              (fun d st l =>
                                (∃ G,
                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → G x = y) ∧
                                      P.verifyBytesPinnedOf G
                                          (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                          st.1 st.2.1 st.2.2 =
                                        true) ∧
                                  ¬CertiFri.Exec.Stark.StatementWitness CertiFri.P3.GoldilocksExt3.starkModel sys T
                                      P.bounds (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble
                                      (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l d st.2.2))
                              fun M =>
                              ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked_unique

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked_unique : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                              (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              (fun d st l =>
                                (∃ G,
                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → G x = y) ∧
                                      P.verifyBytesPinnedOf G
                                          (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                          st.1 st.2.1 st.2.2 =
                                        true) ∧
                                  ¬CertiFri.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds (37 / 128)
                                      l d (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              fun M =>
                              ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked_unique

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              CertiFri.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (CertiFri.P3.Wire.encodeKey
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬CertiFri.Exec.Stark.FieldWitness CertiFri.P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                          (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l out.1.1
                                            (output out.1.2).2.2))
                                  (CertiFri.P3.ByteLink.byteExperiment verifyM
                                    (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              CertiFri.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (CertiFri.P3.Wire.encodeKey
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                          P.bounds (77 / 256) l out.1.1
                                          (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                  (CertiFri.P3.ByteLink.byteExperiment verifyM
                                    (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                          (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          (fun d st l =>
                            (∃ G,
                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x),
                                    List.dlookup x l = some y → G x = y) ∧
                                  P.verifyBytesPinnedOf G
                                      (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                      st.2.1 st.2.2 =
                                    true) ∧
                              ¬CertiFri.Exec.Stark.FieldWitness CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                  (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble
                                  (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l d st.2.2))
                          fun M =>
                          ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                              (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                            1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked_unique

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked_unique : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                          (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          (fun d st l =>
                            (∃ G,
                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x),
                                    List.dlookup x l = some y → G x = y) ∧
                                  P.verifyBytesPinnedOf G
                                      (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                      st.2.1 st.2.2 =
                                    true) ∧
                              ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T P.bounds
                                  (77 / 256) l d (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          fun M =>
                          ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                              (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                            1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked_unique

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              CertiFri.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (CertiFri.P3.Wire.encodeKey
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬CertiFri.Exec.Stark.FieldWitness CertiFri.P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                          (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l out.1.1
                                            (output out.1.2).2.2))
                                  (CertiFri.P3.ByteLink.byteExperiment verifyM
                                    (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              CertiFri.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (CertiFri.P3.Wire.encodeKey
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                          P.bounds (37 / 128) l out.1.1
                                          (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                  (CertiFri.P3.ByteLink.byteExperiment verifyM
                                    (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                          (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          (fun d st l =>
                            (∃ G,
                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x),
                                    List.dlookup x l = some y → G x = y) ∧
                                  P.verifyBytesPinnedOf G
                                      (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                      st.2.1 st.2.2 =
                                    true) ∧
                              ¬CertiFri.Exec.Stark.FieldWitness CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                  (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble
                                  (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l d st.2.2))
                          fun M =>
                          ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                              (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                            1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked_unique

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked_unique : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                          (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          (fun d st l =>
                            (∃ G,
                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x),
                                    List.dlookup x l = some y → G x = y) ∧
                                  P.verifyBytesPinnedOf G
                                      (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                      st.2.1 st.2.2 =
                                    true) ∧
                              ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T P.bounds
                                  (37 / 128) l d (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          fun M =>
                          ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                              (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                            1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked_unique

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      CertiFri.Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G
                                                      (CertiFri.P3.Wire.encodeKey
                                                        (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬CertiFri.Exec.Stark.FieldWitness CertiFri.P3.GoldilocksExt3.starkModel
                                                  sys T P.bounds
                                                  (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                        (output out.1.2).2.2).batch.preamble
                                                  (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (569 / 1024)
                                                    l out.1.1 (output out.1.2).2.2))
                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                            (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      CertiFri.Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G
                                                      (CertiFri.P3.Wire.encodeKey
                                                        (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys
                                                  T P.bounds (569 / 1024) l out.1.1
                                                  (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                            (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : CertiFri.P3.Digest),
                              have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                    (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                    (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        CertiFri.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G
                                                        (CertiFri.P3.Wire.encodeKey
                                                          (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬CertiFri.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes
                                                    k₀ sys T P.bounds (569 / 1024) l out.1.1
                                                    (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                              (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                            [] ≤
                                          ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                              (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                  ↑(NT + Q + (NT + N))) /
                                                2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                (↑(c * (NT + Q + (NT + N))) + 1) /
                                              2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                  (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                  (fun d st l =>
                                    (∃ G,
                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                            (y : CertiFri.P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (CertiFri.P3.Wire.encodeKey
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                              st.1 st.2.1 st.2.2 =
                                            true) ∧
                                      ¬CertiFri.Exec.Stark.FieldWitness CertiFri.P3.GoldilocksExt3.starkModel sys T
                                          P.bounds (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble
                                          (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (569 / 1024) l d
                                            st.2.2))
                                  fun M =>
                                  ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                  (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                  (fun d st l =>
                                    (∃ G,
                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                            (y : CertiFri.P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (CertiFri.P3.Wire.encodeKey
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                              st.1 st.2.1 st.2.2 =
                                            true) ∧
                                      ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                          P.bounds (569 / 1024) l d (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                  fun M =>
                                  ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_base

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_base : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : CertiFri.P3.Digest),
                              have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                    (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                    (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                    (fun d st l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                              (y : CertiFri.P3.ByteOracle.ByteAns x),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                st.1 st.2.1 st.2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀
                                            sys T P.bounds (569 / 1024) l d
                                            (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                    fun M =>
                                    ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_base

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (S A : Type) (setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns S)
                                  (NS : ℕ),
                                  setup.QueryBound NS →
                                    ∀
                                      (adv :
                                        S → ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      (∀ (s : S) (vk : ByteArray), (adv s vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (CertiFri.P3.Wire.encodeKey
                                                            (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1.2))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀
                                                      sys T P.bounds (569 / 1024) l out.1.1.2
                                                      (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                (CertiFri.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv) fun p =>
                                                (p.1.2, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                              [] ≤
                                            ↑(5 * (NT + (NS + Q) + (NT + N)) + SQ) / 2 ^ 128 +
                                                  3 * ↑(c * (NT + (NS + Q) + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                (↑(NT + (NS + Q) + (NT + N)) * (↑(NT + (NS + Q) + (NT + N)) - 1) +
                                                    ↑(NT + (NS + Q) + (NT + N))) /
                                                  2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (NT + (NS + Q) + (NT + N))) *
                                                  (↑(c * (NT + (NS + Q) + (NT + N))) + 1) /
                                                2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique_plain_field_base

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique_plain_field_base : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : CertiFri.P3.Digest),
                              have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                    (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  ∀ (S A : Type) (setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns S)
                                    (NS : ℕ),
                                    setup.QueryBound NS →
                                      ∀
                                        (adv :
                                          S → ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (s : S) (vk : ByteArray), (adv s vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G
                                                            (CertiFri.P3.Wire.encodeKey
                                                              (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1.2))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬CertiFri.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes
                                                        k₀ sys T P.bounds (569 / 1024) l out.1.1.2
                                                        (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                  (CertiFri.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv)
                                                  fun p =>
                                                  (p.1.2, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(5 * (NT + (NS + Q) + (NT + N)) + SQ) / 2 ^ 128 +
                                                    3 * ↑(c * (NT + (NS + Q) + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                  (↑(NT + (NS + Q) + (NT + N)) * (↑(NT + (NS + Q) + (NT + N)) - 1) +
                                                      ↑(NT + (NS + Q) + (NT + N))) /
                                                    2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (NT + (NS + Q) + (NT + N))) *
                                                    (↑(c * (NT + (NS + Q) + (NT + N))) + 1) /
                                                  2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique_plain_field_base

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest)
                            (sys' : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest)
                            (T' : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks),
                            have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have NT' :=
                              CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys' T';
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      CertiFri.Oracle.OracleComp.prob
                                          (fun r l =>
                                            (∃ G,
                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G
                                                      (CertiFri.P3.Wire.encodeKey
                                                        (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ r.1.1.2))
                                                      (output r.1.2).1 (output r.1.2).2.1 (output r.1.2).2.2 =
                                                    true) ∧
                                              ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys
                                                  T P.bounds (569 / 1024) l r.1.1.2
                                                  (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output r.1.2).2.2))
                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                            (CertiFri.P3.SetupKeyed.afterSetup
                                              (CertiFri.P3.SetupKeyed.pairSetup
                                                (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sys' T')
                                                (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sys T))
                                              fun k =>
                                              adv
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ k.2)))
                                            fun p => (p.1.2, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + (NT' + Q) + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + (NT' + Q) + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + (NT' + Q) + (NT + N)) * (↑(NT + (NT' + Q) + (NT + N)) - 1) +
                                                ↑(NT + (NT' + Q) + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + (NT' + Q) + (NT + N))) *
                                              (↑(c * (NT + (NT' + Q) + (NT + N))) + 1) /
                                            2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : CertiFri.P3.Digest)
                              (sys' : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest)
                              (T' : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks),
                              have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                              have NT' :=
                                CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys' T';
                              have SQ :=
                                P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                    (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                    (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        CertiFri.Oracle.OracleComp.prob
                                            (fun r l =>
                                              (∃ G,
                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G
                                                        (CertiFri.P3.Wire.encodeKey
                                                          (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ r.1.1.2))
                                                        (output r.1.2).1 (output r.1.2).2.1 (output r.1.2).2.2 =
                                                      true) ∧
                                                ¬CertiFri.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes
                                                    k₀ sys T P.bounds (569 / 1024) l r.1.1.2
                                                    (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output r.1.2).2.2))
                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                              (CertiFri.P3.SetupKeyed.afterSetup
                                                (CertiFri.P3.SetupKeyed.pairSetup
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sys' T')
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keygenRoot sys T))
                                                fun k =>
                                                adv
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ k.2)))
                                              fun p =>
                                              (p.1.2, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                            [] ≤
                                          ↑(5 * (NT + (NT' + Q) + (NT + N)) + SQ) / 2 ^ 128 +
                                                3 * ↑(c * (NT + (NT' + Q) + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                              (↑(NT + (NT' + Q) + (NT + N)) * (↑(NT + (NT' + Q) + (NT + N)) - 1) +
                                                  ↑(NT + (NT' + Q) + (NT + N))) /
                                                2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (NT + (NT' + Q) + (NT + N))) *
                                                (↑(c * (NT + (NT' + Q) + (NT + N))) + 1) /
                                              2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_keyedFamily : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (CertiFri.P3.Wire.encodeKey
                                                            (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬CertiFri.Exec.Stark.StatementWitness
                                                      CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                      (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1.2).2.2).batch.preamble
                                                      (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys
                                                        (569 / 1024) l out.1.1 (output out.1.2).2.2))
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                              [] ≤
                                            ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                  3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                    ↑(NT + Q + (NT + N))) /
                                                  2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                  (↑(c * (NT + Q + (NT + N))) + 1) /
                                                2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (CertiFri.P3.Wire.encodeKey
                                                            (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬CertiFri.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T
                                                      P.bounds (569 / 1024) l out.1.1
                                                      (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                              [] ≤
                                            ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                  3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                    ↑(NT + Q + (NT + N))) /
                                                  2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                  (↑(c * (NT + Q + (NT + N))) + 1) /
                                                2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                      (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                      (fun d st l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                (y : CertiFri.P3.ByteOracle.ByteAns x),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                  st.1 st.2.1 st.2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.StatementWitness CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T P.bounds
                                              (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble
                                              (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (569 / 1024) l d
                                                st.2.2))
                                      fun M =>
                                      ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked_unique

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked_unique : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                      (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                      (fun d st l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                (y : CertiFri.P3.ByteOracle.ByteAns x),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                  st.1 st.2.1 st.2.2 =
                                                true) ∧
                                          ¬CertiFri.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds
                                              (569 / 1024) l d (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                      fun M =>
                                      ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked_unique

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_keyedFamily_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_keyedFamily_of_ideal

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_keyedFamily_of_ideal : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {L : ℕ},
  k₀.WireOk →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 L P.bounds sys = true →
              CertiFri.Stark.Admissible.mainWidthOk sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    (sys.fri = P.fri →
                        ∀ {A : Type}
                          {adv :
                            CertiFri.Oracle.OracleComp
                              (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                                CertiFri.P3.Digest CertiFri.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                              A}
                          {Q Qs : ℕ},
                          adv.QueryBound Q →
                            CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                              ∀
                                (attempt :
                                  A →
                                    CertiFri.P3.Digest ×
                                      CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks
                                        CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      ∃ f,
                                        (∀
                                            (x :
                                              CertiFri.Oracle.SpongeQuery
                                                (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                  CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                CertiFri.P3.Digest
                                                (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                            (y :
                                              CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model 32
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          CertiFri.Exec.Stark.pinnedFixedAccepts s₀
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                              true ∧
                                            CertiFri.Exec.Stark.BatchCoveredPinned
                                                (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                                                (attempt out.1).2 ∧
                                              CertiFri.Stark.Model.statementOk sys
                                                    (CertiFri.Stark.Model.preambleClaims
                                                      (attempt out.1).2.batch.preamble)
                                                    (attempt out.1).2.batch.preamble.messages =
                                                  true ∧
                                                ¬CertiFri.Exec.Stark.BatchStatementHolds
                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                    (attempt out.1).2.batch.preamble)
                                    (CertiFri.Exec.Stark.batchExperimentPinnedFixed s₀
                                      CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                    [] ≤
                                  ↑(Qs +
                                          P.bounds.shards *
                                            CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                      (3 / 4 / 2 ^ 128) +
                                    3 *
                                        ↑(Q +
                                                P.bounds.shards *
                                                  CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                    32 +
                                              CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel
                                                sys T) ^
                                          2 /
                                      (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                      have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                            (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                            (fun d st l =>
                              (∃ G,
                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyBytesPinnedOf G
                                        (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                        st.2.1 st.2.2 =
                                      true) ∧
                                ¬CertiFri.Exec.Stark.BatchStatementHolds CertiFri.P3.GoldilocksExt3.starkModel sys T
                                    P.bounds (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble)
                            fun M =>
                            ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                              1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_keyedFamily_of_ideal

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_keyed_of_ideal_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_keyed_of_ideal_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_keyed_of_ideal_of_keyedFamily : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {L : ℕ},
  k₀.WireOk →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 L P.bounds sys = true →
              CertiFri.Stark.Admissible.mainWidthOk sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    (sys.fri = P.fri →
                        ∀ {A : Type}
                          {adv :
                            CertiFri.Oracle.OracleComp
                              (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                                CertiFri.P3.Digest CertiFri.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                              A}
                          {Q Qs : ℕ},
                          adv.QueryBound Q →
                            CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                              ∀
                                (attempt :
                                  A →
                                    CertiFri.P3.Digest ×
                                      CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks
                                        CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      ∃ f,
                                        (∀
                                            (x :
                                              CertiFri.Oracle.SpongeQuery
                                                (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                  CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                CertiFri.P3.Digest
                                                (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                            (y :
                                              CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model 32
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          CertiFri.Exec.Stark.pinnedFixedAccepts s₀
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                              true ∧
                                            CertiFri.Exec.Stark.BatchCoveredPinned
                                                (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                                                (attempt out.1).2 ∧
                                              CertiFri.Stark.Model.statementOk sys
                                                    (CertiFri.Stark.Model.preambleClaims
                                                      (attempt out.1).2.batch.preamble)
                                                    (attempt out.1).2.batch.preamble.messages =
                                                  true ∧
                                                ¬CertiFri.Exec.Stark.BatchStatementHolds
                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                    (attempt out.1).2.batch.preamble)
                                    (CertiFri.Exec.Stark.batchExperimentPinnedFixed s₀
                                      CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                    [] ≤
                                  ↑(Qs +
                                          P.bounds.shards *
                                            CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                      (3 / 4 / 2 ^ 128) +
                                    3 *
                                        ↑(Q +
                                                P.bounds.shards *
                                                  CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                    32 +
                                              CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel
                                                sys T) ^
                                          2 /
                                      (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                      have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.Exec.Stark.BatchStatementHolds CertiFri.P3.GoldilocksExt3.starkModel
                                            sys T P.bounds
                                            (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                  (output out.1.2).2.2).batch.preamble)
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_keyed_of_ideal_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyedFamily_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyedFamily_of_ideal

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyedFamily_of_ideal : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {L₀ : ℕ} {θ : ℝ},
  k₀.WireOk →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 L₀ P.bounds sys = true →
              CertiFri.Stark.Admissible.mainWidthOk sys = true →
                ∀ (s₀ : CertiFri.P3.Digest),
                  (sys.fri = P.fri →
                      0 < sys.fri.numQueries ∧
                        ∀ {A : Type}
                          {adv :
                            CertiFri.Oracle.OracleComp
                              (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                                CertiFri.P3.Digest CertiFri.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                              A}
                          {Q Qs : ℕ},
                          adv.QueryBound Q →
                            CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                              ∀
                                (attempt :
                                  A →
                                    CertiFri.P3.Digest ×
                                      CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks
                                        CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ f,
                                          (∀
                                              (x :
                                                CertiFri.Oracle.SpongeQuery
                                                  (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                    CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                  CertiFri.P3.Digest
                                                  (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                              (y :
                                                CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                  CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model 32
                                                  (sys.fri.numQueries + 1) 64 x),
                                              List.dlookup x l = some y → f x = y) ∧
                                            CertiFri.Exec.Stark.pinnedFixedAccepts s₀
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                              true) ∧
                                        CertiFri.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1)
                                            P.bounds.toBounds (attempt out.1).2 ∧
                                          ¬CertiFri.Exec.Stark.GoodValidField s₀ CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T θ P.bounds true l (attempt out.1))
                                    (CertiFri.Exec.Stark.batchExperimentPinnedFixed s₀
                                      CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                    [] ≤
                                  ↑(Qs +
                                          P.bounds.shards *
                                            CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                      (3 / 4 / 2 ^ 128) +
                                    3 *
                                        ↑(Q +
                                                P.bounds.shards *
                                                  CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                    32 +
                                              CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel
                                                sys T) ^
                                          2 /
                                      (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                          (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          (fun d st l =>
                            (∃ G,
                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x),
                                    List.dlookup x l = some y → G x = y) ∧
                                  P.verifyBytesPinnedOf G
                                      (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                      st.2.1 st.2.2 =
                                    true) ∧
                              ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T P.bounds θ l
                                  d (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          fun M =>
                          ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                              (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                            1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyedFamily_of_ideal

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {L₀ : ℕ} {θ : ℝ},
  k₀.WireOk →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 L₀ P.bounds sys = true →
              CertiFri.Stark.Admissible.mainWidthOk sys = true →
                ∀ (s₀ : CertiFri.P3.Digest),
                  (sys.fri = P.fri →
                      0 < sys.fri.numQueries ∧
                        ∀ {A : Type}
                          {adv :
                            CertiFri.Oracle.OracleComp
                              (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                                CertiFri.P3.Digest CertiFri.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                              A}
                          {Q Qs : ℕ},
                          adv.QueryBound Q →
                            CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                              ∀
                                (attempt :
                                  A →
                                    CertiFri.P3.Digest ×
                                      CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks
                                        CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ f,
                                          (∀
                                              (x :
                                                CertiFri.Oracle.SpongeQuery
                                                  (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                    CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                  CertiFri.P3.Digest
                                                  (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                              (y :
                                                CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                  CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model 32
                                                  (sys.fri.numQueries + 1) 64 x),
                                              List.dlookup x l = some y → f x = y) ∧
                                            CertiFri.Exec.Stark.pinnedFixedAccepts s₀
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                              true) ∧
                                        CertiFri.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1)
                                            P.bounds.toBounds (attempt out.1).2 ∧
                                          ¬CertiFri.Exec.Stark.GoodValidField s₀ CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T θ P.bounds true l (attempt out.1))
                                    (CertiFri.Exec.Stark.batchExperimentPinnedFixed s₀
                                      CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                    [] ≤
                                  ↑(Qs +
                                          P.bounds.shards *
                                            CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                      (3 / 4 / 2 ^ 128) +
                                    3 *
                                        ↑(Q +
                                                P.bounds.shards *
                                                  CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                    32 +
                                              CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel
                                                sys T) ^
                                          2 /
                                      (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              CertiFri.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (CertiFri.P3.Wire.encodeKey
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                          P.bounds θ l out.1.1
                                          (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                  (CertiFri.P3.ByteLink.byteExperiment verifyM
                                    (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyedFamily_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyedFamily_of_ideal

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyedFamily_of_ideal : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {L₀ : ℕ} {θ : ℝ},
  k₀.WireOk →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 L₀ P.bounds sys = true →
              CertiFri.Stark.Admissible.mainWidthOk sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    (sys.fri = P.fri →
                        0 < sys.fri.numQueries ∧
                          ∀ {A : Type}
                            {adv :
                              CertiFri.Oracle.OracleComp
                                (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                                  CertiFri.P3.Digest CertiFri.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                                A}
                            {Q Qs : ℕ},
                            adv.QueryBound Q →
                              CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                                ∀
                                  (attempt :
                                    A →
                                      CertiFri.P3.Digest ×
                                        CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks
                                          CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ f,
                                            (∀
                                                (x :
                                                  CertiFri.Oracle.SpongeQuery
                                                    (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                      CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                    CertiFri.P3.Digest
                                                    (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                                (y :
                                                  CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                    CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model
                                                    32 (sys.fri.numQueries + 1) 64 x),
                                                List.dlookup x l = some y → f x = y) ∧
                                              CertiFri.Exec.Stark.pinnedFixedAccepts s₀
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                                true) ∧
                                          CertiFri.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1)
                                              P.bounds.toBounds (attempt out.1).2 ∧
                                            CertiFri.Stark.Model.statementOk sys
                                                  (CertiFri.Stark.Model.preambleClaims (attempt out.1).2.batch.preamble)
                                                  (attempt out.1).2.batch.preamble.messages =
                                                true ∧
                                              ¬CertiFri.Exec.Stark.GoodValid s₀ CertiFri.P3.GoldilocksExt3.starkModel
                                                  sys T θ P.bounds true l (attempt out.1))
                                      (CertiFri.Exec.Stark.batchExperimentPinnedFixed s₀
                                        CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                      [] ≤
                                    ↑(Qs +
                                            P.bounds.shards *
                                              CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                        (3 / 4 / 2 ^ 128) +
                                      3 *
                                          ↑(Q +
                                                  P.bounds.shards *
                                                    CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                      32 +
                                                CertiFri.Exec.Stark.fixedRootQueries
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T) ^
                                            2 /
                                        (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                      have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                            (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                            (fun d st l =>
                              (∃ G,
                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyBytesPinnedOf G
                                        (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                        st.2.1 st.2.2 =
                                      true) ∧
                                ¬CertiFri.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds θ l d
                                    (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                            fun M =>
                            ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                              1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyedFamily_of_ideal

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_of_keyedFamily : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {L₀ : ℕ} {θ : ℝ},
  k₀.WireOk →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 L₀ P.bounds sys = true →
              CertiFri.Stark.Admissible.mainWidthOk sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    (sys.fri = P.fri →
                        0 < sys.fri.numQueries ∧
                          ∀ {A : Type}
                            {adv :
                              CertiFri.Oracle.OracleComp
                                (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                                  CertiFri.P3.Digest CertiFri.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                                A}
                            {Q Qs : ℕ},
                            adv.QueryBound Q →
                              CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                                ∀
                                  (attempt :
                                    A →
                                      CertiFri.P3.Digest ×
                                        CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks
                                          CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ f,
                                            (∀
                                                (x :
                                                  CertiFri.Oracle.SpongeQuery
                                                    (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                      CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                    CertiFri.P3.Digest
                                                    (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                                (y :
                                                  CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                    CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model
                                                    32 (sys.fri.numQueries + 1) 64 x),
                                                List.dlookup x l = some y → f x = y) ∧
                                              CertiFri.Exec.Stark.pinnedFixedAccepts s₀
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                                true) ∧
                                          CertiFri.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1)
                                              P.bounds.toBounds (attempt out.1).2 ∧
                                            CertiFri.Stark.Model.statementOk sys
                                                  (CertiFri.Stark.Model.preambleClaims (attempt out.1).2.batch.preamble)
                                                  (attempt out.1).2.batch.preamble.messages =
                                                true ∧
                                              ¬CertiFri.Exec.Stark.GoodValid s₀ CertiFri.P3.GoldilocksExt3.starkModel
                                                  sys T θ P.bounds true l (attempt out.1))
                                      (CertiFri.Exec.Stark.batchExperimentPinnedFixed s₀
                                        CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                      [] ≤
                                    ↑(Qs +
                                            P.bounds.shards *
                                              CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                        (3 / 4 / 2 ^ 128) +
                                      3 *
                                          ↑(Q +
                                                  P.bounds.shards *
                                                    CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                      32 +
                                                CertiFri.Exec.Stark.fixedRootQueries
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T) ^
                                            2 /
                                        (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                      have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds θ l
                                            out.1.1 (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.BatchStatementHolds CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T P.bounds
                                              (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1.2).2.2).batch.preamble)
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyedFamily_checked

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyedFamily_checked : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                              (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              (fun d st l =>
                                (∃ G,
                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → G x = y) ∧
                                      P.verifyBytesPinnedOf G
                                          (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                          st.1 st.2.1 st.2.2 =
                                        true) ∧
                                  ¬CertiFri.Exec.Stark.BatchStatementHolds CertiFri.P3.GoldilocksExt3.starkModel sys T
                                      P.bounds (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble)
                              fun M =>
                              ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyedFamily_checked

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_keyedFamily

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_keyedFamily : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.BatchStatementHolds CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T P.bounds
                                              (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1.2).2.2).batch.preamble)
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_keyedFamily

/-- info: 'CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyedFamily_checked

/-- info: @CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyedFamily_checked : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            CertiFri.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                              (fun d st => (d, CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              (fun d st l =>
                                (∃ G,
                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → G x = y) ∧
                                      P.verifyBytesPinnedOf G
                                          (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                          st.1 st.2.1 st.2.2 =
                                        true) ∧
                                  ¬CertiFri.Exec.Stark.BatchStatementHolds CertiFri.P3.GoldilocksExt3.starkModel sys T
                                      P.bounds (CertiFri.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble)
                              fun M =>
                              ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyedFamily_checked

