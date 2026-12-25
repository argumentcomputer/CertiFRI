import CryptixProofs.CertiFRI.P3.SetupKeyedExtractBase
import CryptixProofs.CertiFRI.P3.SetupKeyedTight
import CryptixProofs.CertiFRI.P3.SetupKeyedMulti
import CryptixProofs.CertiFRI.P3.SetupKeyedUnpinned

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


/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.genRoots_keygenRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.genRoots_keygenRoot

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.genRoots_keygenRoot : ∀ {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiFRI.P3.SetupKeyed.GenRoots sys T (fun d => d) (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sys T) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.genRoots_keygenRoot

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.genRoots_pairSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.genRoots_pairSetup

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.genRoots_pairSetup : ∀ {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {S : Type}
  (setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns S),
  Cryptix.CertiFRI.P3.SetupKeyed.GenRoots sys T Prod.snd
    (Cryptix.CertiFRI.P3.SetupKeyed.pairSetup setup (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sys T)) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.genRoots_pairSetup

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.keyedAdversary_eq_afterSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.keyedAdversary_eq_afterSetup

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.keyedAdversary_eq_afterSetup : ∀
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {A : Type} (k₀ : Cryptix.CertiFRI.P3.Wire.Key)
  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A),
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv =
    Cryptix.CertiFRI.P3.SetupKeyed.afterSetup (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sys T) fun d =>
      adv (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d)) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.keyedAdversary_eq_afterSetup

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.afterGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.afterGen

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.afterGen : ∀
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {Att Stmt : Type}
  {verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool}
  {att : Cryptix.CertiFRI.P3.Digest → Stmt → Att}
  {Ev : Cryptix.CertiFRI.P3.Digest → Stmt → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop} {κ : ℕ → ℝ},
  Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM att Ev κ →
    ∀ {K A : Type} {key : K → Cryptix.CertiFRI.P3.Digest} {gen : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K}
      {NG : ℕ},
      gen.QueryBound NG →
        Cryptix.CertiFRI.P3.SetupKeyed.GenRoots sys T key gen →
          ∀ (adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) {Q : ℕ},
            (∀ (k : K), (adv k).QueryBound Q) →
              ∀ (output : A → Stmt),
                Cryptix.CertiFRI.Oracle.OracleComp.prob (fun out l => Ev (key out.1.1) (output out.1.2) l)
                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.SetupKeyed.afterSetup gen adv) fun p =>
                      att (key p.1) (output p.2))
                    [] ≤
                  κ (NG + Q) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.afterGen

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.keyed

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.keyed : ∀
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {Att Stmt : Type}
  {verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool}
  {att : Cryptix.CertiFRI.P3.Digest → Stmt → Att}
  {Ev : Cryptix.CertiFRI.P3.Digest → Stmt → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop} {κ : ℕ → ℝ},
  Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM att Ev κ →
    ∀ (k₀ : Cryptix.CertiFRI.P3.Wire.Key) {A : Type}
      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) {Q : ℕ},
      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
        ∀ (output : A → Stmt),
          Cryptix.CertiFRI.Oracle.OracleComp.prob (fun out l => Ev out.1.1 (output out.1.2) l)
              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
                fun p => att p.1 (output p.2))
              [] ≤
            κ (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T + Q) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.keyed

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.mono

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.mono : ∀
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {Att Stmt : Type}
  {verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool}
  {att : Cryptix.CertiFRI.P3.Digest → Stmt → Att}
  {Ev : Cryptix.CertiFRI.P3.Digest → Stmt → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop} {κ : ℕ → ℝ},
  Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM att Ev κ →
    ∀ {Ev' : Cryptix.CertiFRI.P3.Digest → Stmt → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop} {κ' : ℕ → ℝ},
      (∀ (d : Cryptix.CertiFRI.P3.Digest) (st : Stmt) (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
          Ev' d st l → Ev d st l) →
        (∀ (M : ℕ), κ M ≤ κ' M) → Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM att Ev' κ' -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.mono

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.setup

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.setup : ∀
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {Att Stmt : Type}
  {verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool}
  {att : Cryptix.CertiFRI.P3.Digest → Stmt → Att}
  {Ev : Cryptix.CertiFRI.P3.Digest → Stmt → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop} {κ : ℕ → ℝ},
  Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM att Ev κ →
    ∀ (k₀ : Cryptix.CertiFRI.P3.Wire.Key) {S A : Type} {setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns S}
      {NS : ℕ},
      setup.QueryBound NS →
        ∀ (adv : S → ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) {Q : ℕ},
          (∀ (s : S) (vk : ByteArray), (adv s vk).QueryBound Q) →
            ∀ (output : A → Stmt),
              Cryptix.CertiFRI.Oracle.OracleComp.prob (fun out l => Ev out.1.1.2 (output out.1.2) l)
                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                    (Cryptix.CertiFRI.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv) fun p => att p.1.2 (output p.2))
                  [] ≤
                κ (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T + (NS + Q)) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.setup

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.twoKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.twoKey

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.twoKey : ∀
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {Att Stmt : Type}
  {verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool}
  {att : Cryptix.CertiFRI.P3.Digest → Stmt → Att}
  {Ev : Cryptix.CertiFRI.P3.Digest → Stmt → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop} {κ : ℕ → ℝ},
  Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM att Ev κ →
    ∀ (k₀ : Cryptix.CertiFRI.P3.Wire.Key) (sys' : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
      (T' : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) {A : Type}
      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) {Q : ℕ},
      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
        ∀ (output : A → Stmt),
          Cryptix.CertiFRI.Oracle.OracleComp.prob (fun r l => Ev r.1.1.2 (output r.1.2) l)
              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                (Cryptix.CertiFRI.P3.SetupKeyed.afterSetup
                  (Cryptix.CertiFRI.P3.SetupKeyed.pairSetup (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sys' T')
                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sys T))
                  fun k => adv (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ k.2)))
                fun p => att p.1.2 (output p.2))
              [] ≤
            κ
              (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T +
                (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys' T' + Q)) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound.twoKey

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound.keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound.keyed

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound.keyed : ∀ {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {Pred : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest → Prop},
  Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound P k₀ sys T Pred →
    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
    have c := P.bounds.shards + 11;
    ∃ verifyM,
      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
          verifyM ∧
        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) (Q : ℕ),
          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
            ∀ (output : A → ByteArray × ByteArray × ByteArray),
              Cryptix.CertiFRI.Oracle.OracleComp.prob
                  (fun out l =>
                    (∃ G,
                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                            List.dlookup x l = some y → G x = y) ∧
                          P.verifyBytesPinnedOf G
                              (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                            true) ∧
                      ¬Pred (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                    (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                  [] ≤
                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound.keyed

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound.mono

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound.mono : ∀ {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {Pred : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest → Prop},
  Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound P k₀ sys T Pred →
    ∀ {Pred' : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest → Prop},
      (∀ (d : Cryptix.CertiFRI.P3.Digest) (st : ByteArray × ByteArray × ByteArray)
          (G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest),
          P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                st.2.1 st.2.2 =
              true →
            Pred (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble →
              Pred' (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble) →
        Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound P k₀ sys T Pred' -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound.mono

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound.setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound.setup

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound.setup : ∀ {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {Pred : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest → Prop},
  Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound P k₀ sys T Pred →
    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
    have c := P.bounds.shards + 11;
    ∃ verifyM,
      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
          verifyM ∧
        ∀ (S A : Type) (setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns S) (NS : ℕ),
          setup.QueryBound NS →
            ∀ (adv : S → ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) (Q : ℕ),
              (∀ (s : S) (vk : ByteArray), (adv s vk).QueryBound Q) →
                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                      (fun out l =>
                        (∃ G,
                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                List.dlookup x l = some y → G x = y) ∧
                              P.verifyBytesPinnedOf G
                                  (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1.2))
                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                true) ∧
                          ¬Pred (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                        (Cryptix.CertiFRI.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv) fun p =>
                        (p.1.2, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                      [] ≤
                    ↑(5 * (NT + (NS + Q) + (NT + N)) + SQ) / 2 ^ 128 +
                          3 * ↑(c * (NT + (NS + Q) + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                        (↑(NT + (NS + Q) + (NT + N)) * (↑(NT + (NS + Q) + (NT + N)) - 1) +
                            ↑(NT + (NS + Q) + (NT + N))) /
                          2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (NT + (NS + Q) + (NT + N))) * (↑(c * (NT + (NS + Q) + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySound.setup

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight.keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight.keyed

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight.keyed : ∀ {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {Pred : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest → Prop},
  Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight P k₀ sys T Pred →
    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
    ∃ verifyM,
      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
          verifyM ∧
        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) (Q W : ℕ),
          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
            (∀ (vk : ByteArray),
                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (P.bounds.shards + 1))
                  (adv vk) W) →
              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                Cryptix.CertiFRI.Oracle.OracleComp.prob
                    (fun out l =>
                      (∃ G,
                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                              List.dlookup x l = some y → G x = y) ∧
                            P.verifyBytesPinnedOf G
                                (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                              true) ∧
                        ¬Pred (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                      (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                    [] ≤
                  Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight.keyed

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight.mono

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight.mono : ∀ {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {Pred : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest → Prop},
  Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight P k₀ sys T Pred →
    ∀ {Pred' : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest → Prop},
      (∀ (d : Cryptix.CertiFRI.P3.Digest) (st : ByteArray × ByteArray × ByteArray)
          (G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest),
          P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                st.2.1 st.2.2 =
              true →
            Pred (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble →
              Pred' (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble) →
        Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight P k₀ sys T Pred' -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight.mono

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight.setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight.setup

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight.setup : ∀ {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {Pred : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest → Prop},
  Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight P k₀ sys T Pred →
    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
    ∃ verifyM,
      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
          verifyM ∧
        ∀ (σ A : Type) (setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns σ) (NS CS : ℕ),
          setup.QueryBound NS →
            Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                (fun x =>
                  Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (P.bounds.shards + 1) x + 9)
                setup CS →
              ∀ (adv : σ → ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) (Q W : ℕ),
                (∀ (s : σ) (vk : ByteArray), (adv s vk).QueryBound Q) →
                  (∀ (s : σ) (vk : ByteArray),
                      Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                        (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (P.bounds.shards + 1))
                        (adv s vk) W) →
                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                          (fun out l =>
                            (∃ G,
                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                    List.dlookup x l = some y → G x = y) ∧
                                  P.verifyBytesPinnedOf G
                                      (Cryptix.CertiFRI.P3.Wire.encodeKey
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1.2))
                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                    true) ∧
                              ¬Pred (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                            (Cryptix.CertiFRI.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv) fun p =>
                            (p.1.2, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                          [] ≤
                        Cryptix.CertiFRI.P3.SetupKeyed.tightBoundOf P.bounds.shards NT N SQ (NT + (NS + Q))
                          (NT * (P.bounds.shards + 10) + (CS + (W + Q * 9))) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.PinnedFamilySoundTight.setup

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.queryBound_afterSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.queryBound_afterSetup

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.queryBound_afterSetup : ∀ {K A : Type}
  {gen : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K} {NG Q : ℕ},
  gen.QueryBound NG →
    ∀ {adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A},
      (∀ (k : K), (adv k).QueryBound Q) → (Cryptix.CertiFRI.P3.SetupKeyed.afterSetup gen adv).QueryBound (NG + Q) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.queryBound_afterSetup

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.queryBound_pairSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.queryBound_pairSetup

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.queryBound_pairSetup : ∀ {S K : Type}
  {setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns S}
  {gen : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K} {NS NG : ℕ},
  setup.QueryBound NS → gen.QueryBound NG → (Cryptix.CertiFRI.P3.SetupKeyed.pairSetup setup gen).QueryBound (NS + NG) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.queryBound_pairSetup

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.queryBound_setupKeyedAdversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.queryBound_setupKeyedAdversary

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.queryBound_setupKeyedAdversary : ∀
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {S A : Type}
  {setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns S} {NS Q : ℕ},
  setup.QueryBound NS →
    ∀ (k₀ : Cryptix.CertiFRI.P3.Wire.Key) {adv : S → ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A},
      (∀ (s : S) (vk : ByteArray), (adv s vk).QueryBound Q) →
        (Cryptix.CertiFRI.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv).QueryBound
          (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T + (NS + Q)) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.queryBound_setupKeyedAdversary

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.queryCost_setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.queryCost_setup

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.queryCost_setup : ∀ {α : Type}
  {setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns α} {NS : ℕ},
  setup.QueryBound NS →
    ∀ (S : ℕ),
      Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
        (fun x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (S + 1) x + 9) setup
        (NS * (S + 10)) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.queryCost_setup

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.queryCost_setupKeyedAdversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.queryCost_setupKeyedAdversary

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.queryCost_setupKeyedAdversary : ∀
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} (S : ℕ) {σ A : Type}
  {setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns σ} {CS : ℕ},
  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
      (fun x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (S + 1) x + 9) setup CS →
    ∀ (k₀ : Cryptix.CertiFRI.P3.Wire.Key) {adv : σ → ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A}
      {Q W : ℕ},
      (∀ (s : σ) (vk : ByteArray), (adv s vk).QueryBound Q) →
        (∀ (s : σ) (vk : ByteArray),
            Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
              (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (S + 1)) (adv s vk) W) →
          Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
            (fun x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch (S + 1) x + 9)
            (Cryptix.CertiFRI.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv)
            (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T * (S + 10) +
              (CS + (W + Q * 9))) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.queryCost_setupKeyedAdversary

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.rootIs_keygenRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.rootIs_keygenRoot

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.rootIs_keygenRoot : ∀ {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {l₀ l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns} {d : Cryptix.CertiFRI.P3.Digest},
  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sys T).Outcome l₀ d l → Cryptix.CertiFRI.P3.SetupKeyed.RootIs sys T l d -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.rootIs_keygenRoot

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.rootIs_of_byteExperiment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.rootIs_of_byteExperiment

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.rootIs_of_byteExperiment : ∀
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {K A Att : Type} {key : K → Cryptix.CertiFRI.P3.Digest}
  {B : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns (K × A)},
  Cryptix.CertiFRI.P3.SetupKeyed.RootsTo sys T key B →
    ∀ {verifyM : Att → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool} {attempt : K × A → Att}
      {out : (K × A) × Bool} {l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns},
      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM B attempt).Outcome [] out l →
        Cryptix.CertiFRI.P3.SetupKeyed.RootIs sys T l (key out.1.1) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.rootIs_of_byteExperiment

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.rootsTo_afterSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.rootsTo_afterSetup

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.rootsTo_afterSetup : ∀ {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {K A : Type} {key : K → Cryptix.CertiFRI.P3.Digest}
  {gen : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K},
  Cryptix.CertiFRI.P3.SetupKeyed.GenRoots sys T key gen →
    ∀ (adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A),
      Cryptix.CertiFRI.P3.SetupKeyed.RootsTo sys T key (Cryptix.CertiFRI.P3.SetupKeyed.afterSetup gen adv) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.rootsTo_afterSetup

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.rootsTo_keyedAdversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.rootsTo_keyedAdversary

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.rootsTo_keyedAdversary : ∀
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {A : Type} (k₀ : Cryptix.CertiFRI.P3.Wire.Key)
  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A),
  Cryptix.CertiFRI.P3.SetupKeyed.RootsTo sys T (fun d => d) (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.rootsTo_keyedAdversary

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.rootsTo_setupKeyedAdversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.rootsTo_setupKeyedAdversary

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.rootsTo_setupKeyedAdversary : ∀
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {S A : Type}
  (setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns S) (k₀ : Cryptix.CertiFRI.P3.Wire.Key)
  (adv : S → ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A),
  Cryptix.CertiFRI.P3.SetupKeyed.RootsTo sys T (fun k => k.2) (Cryptix.CertiFRI.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv) -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.rootsTo_setupKeyedAdversary

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.tightBoundOf_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.tightBoundOf_keyed

/-- info: Cryptix.CertiFRI.P3.SetupKeyed.tightBoundOf_keyed : ∀ (S NT N SQ Q W : ℕ),
  Cryptix.CertiFRI.P3.SetupKeyed.tightBoundOf S NT N SQ (NT + Q) (NT * (S + 10) + (W + Q * 9)) =
    Cryptix.CertiFRI.P3.TightBound.tightBound S NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.tightBoundOf_keyed

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                      (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2))
                                      (fun d st l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                  st.1 st.2.1 st.2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys T (Cryptix.CertiFRI.Exec.Stark.oneShardBounds sys P.bounds)
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2).preamble
                                              (Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (569 / 1024)
                                                l d st.2.2))
                                      fun M =>
                                      ↑(5 * (M + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                            3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_field

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_field : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                  (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2))
                                  (fun d st l =>
                                    (∃ G,
                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                            (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G
                                              (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                              st.1 st.2.1 st.2.2 =
                                            true) ∧
                                      ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T
                                          P.bounds (569 / 1024) l d (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2))
                                  fun M =>
                                  ↑(5 * (M + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_field

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_unique

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_unique : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                      (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2))
                                      (fun d st l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                  st.1 st.2.1 st.2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T P.bounds
                                              (569 / 1024) l d (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2))
                                      fun M =>
                                      ↑(5 * (M + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                            3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyedFamily_unique

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_field_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_field_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_field_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesOf G
                                                      (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T
                                                  P.bounds (569 / 1024) l out.1.1
                                                  (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_field_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_of_keyedFamily : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G
                                                          (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                      (Cryptix.CertiFRI.Exec.Stark.oneShardBounds sys P.bounds)
                                                      (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf
                                                          (output out.1.2).2.2).preamble
                                                      (Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys
                                                        (569 / 1024) l out.1.1 (output out.1.2).2.2))
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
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
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G
                                                          (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T
                                                      P.bounds (569 / 1024) l out.1.1
                                                      (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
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
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                      (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2))
                                      (fun d st l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                  st.1 st.2.1 st.2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHolds
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2).preamble)
                                      fun M =>
                                      ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_field

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_field : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                  (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2))
                                  (fun d st l =>
                                    (∃ G,
                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                            (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G
                                              (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                              st.1 st.2.1 st.2.2 =
                                            true) ∧
                                      ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField
                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                          (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2).preamble)
                                  fun M =>
                                  ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_field

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                  have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT :=
                                    Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards *
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                        (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                        verifyM ∧
                                      Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                        (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2))
                                        (fun d st l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                  (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                    st.1 st.2.1 st.2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsPlain
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2).preamble)
                                        fun M =>
                                        ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain_field

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain_field : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                              have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                    (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                    (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2))
                                    (fun d st l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                              (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                st.1 st.2.1 st.2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlain
                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf st.2.2).preamble)
                                    fun M =>
                                    ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyedFamily_plain_field

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesOf G
                                                      (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                  (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_of_keyedFamily : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G
                                                          (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHolds
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                      (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf
                                                          (output out.1.2).2.2).preamble)
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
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
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                              have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                    (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                    (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G
                                                        (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlain
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                    (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf
                                                        (output out.1.2).2.2).preamble)
                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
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
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                  have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT :=
                                    Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards *
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                        (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                        verifyM ∧
                                      ∀ (A : Type)
                                        (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G
                                                            (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsPlain
                                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                        (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf
                                                            (output out.1.2).2.2).preamble)
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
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
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys T P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1.2).2.2).batch.preamble
                                              (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l
                                                out.1.1 (output out.1.2).2.2))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds
                                              (77 / 256) l out.1.1
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                              (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              (fun d st l =>
                                (∃ G,
                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → G x = y) ∧
                                      P.verifyBytesPinnedOf G
                                          (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                          st.1 st.2.1 st.2.2 =
                                        true) ∧
                                  ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                      P.bounds (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble
                                      (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l d st.2.2))
                              fun M =>
                              ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked_unique

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked_unique : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                              (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              (fun d st l =>
                                (∃ G,
                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → G x = y) ∧
                                      P.verifyBytesPinnedOf G
                                          (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                          st.1 st.2.1 st.2.2 =
                                        true) ∧
                                  ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds (77 / 256)
                                      l d (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              fun M =>
                              ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1Balanced_keyedFamily_checked_unique

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys T P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1.2).2.2).batch.preamble
                                              (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l
                                                out.1.1 (output out.1.2).2.2))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds
                                              (37 / 128) l out.1.1
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                              (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              (fun d st l =>
                                (∃ G,
                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → G x = y) ∧
                                      P.verifyBytesPinnedOf G
                                          (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                          st.1 st.2.1 st.2.2 =
                                        true) ∧
                                  ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                      P.bounds (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble
                                      (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l d st.2.2))
                              fun M =>
                              ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked_unique

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked_unique : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                              (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              (fun d st l =>
                                (∃ G,
                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → G x = y) ∧
                                      P.verifyBytesPinnedOf G
                                          (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                          st.1 st.2.1 st.2.2 =
                                        true) ∧
                                  ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds (37 / 128)
                                      l d (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              fun M =>
                              ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_ep1UltraZk_keyedFamily_checked_unique

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Cryptix.CertiFRI.Exec.Stark.FieldWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                          (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l out.1.1
                                            (output out.1.2).2.2))
                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                          P.bounds (77 / 256) l out.1.1
                                          (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                          (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          (fun d st l =>
                            (∃ G,
                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                    List.dlookup x l = some y → G x = y) ∧
                                  P.verifyBytesPinnedOf G
                                      (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                      st.2.1 st.2.2 =
                                    true) ∧
                              ¬Cryptix.CertiFRI.Exec.Stark.FieldWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                  (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble
                                  (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l d st.2.2))
                          fun M =>
                          ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                              (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                            1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked_unique

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked_unique : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                          (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          (fun d st l =>
                            (∃ G,
                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                    List.dlookup x l = some y → G x = y) ∧
                                  P.verifyBytesPinnedOf G
                                      (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                      st.2.1 st.2.2 =
                                    true) ∧
                              ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T P.bounds
                                  (77 / 256) l d (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          fun M =>
                          ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                              (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                            1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1Balanced_keyedFamily_checked_unique

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Cryptix.CertiFRI.Exec.Stark.FieldWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                          (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l out.1.1
                                            (output out.1.2).2.2))
                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                          P.bounds (37 / 128) l out.1.1
                                          (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                          (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          (fun d st l =>
                            (∃ G,
                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                    List.dlookup x l = some y → G x = y) ∧
                                  P.verifyBytesPinnedOf G
                                      (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                      st.2.1 st.2.2 =
                                    true) ∧
                              ¬Cryptix.CertiFRI.Exec.Stark.FieldWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                  (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble
                                  (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l d st.2.2))
                          fun M =>
                          ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                              (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                            1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked_unique

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked_unique : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                          (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          (fun d st l =>
                            (∃ G,
                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                    List.dlookup x l = some y → G x = y) ∧
                                  P.verifyBytesPinnedOf G
                                      (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                      st.2.1 st.2.2 =
                                    true) ∧
                              ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T P.bounds
                                  (37 / 128) l d (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          fun M =>
                          ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                              (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                            1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_ep1UltraZk_keyedFamily_checked_unique

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G
                                                      (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬Cryptix.CertiFRI.Exec.Stark.FieldWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                  sys T P.bounds
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                        (output out.1.2).2.2).batch.preamble
                                                  (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (569 / 1024)
                                                    l out.1.1 (output out.1.2).2.2))
                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G
                                                      (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys
                                                  T P.bounds (569 / 1024) l out.1.1
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                              have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                    (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G
                                                        (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes
                                                    k₀ sys T P.bounds (569 / 1024) l out.1.1
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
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
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                  (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                  (fun d st l =>
                                    (∃ G,
                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                            (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                              st.1 st.2.1 st.2.2 =
                                            true) ∧
                                      ¬Cryptix.CertiFRI.Exec.Stark.FieldWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                          P.bounds (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble
                                          (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (569 / 1024) l d
                                            st.2.2))
                                  fun M =>
                                  ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                  (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                  (fun d st l =>
                                    (∃ G,
                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                            (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                              st.1 st.2.1 st.2.2 =
                                            true) ∧
                                      ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                          P.bounds (569 / 1024) l d (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                  fun M =>
                                  ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_base

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_base : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                              have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                    (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                    (fun d st l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                              (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                st.1 st.2.1 st.2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀
                                            sys T P.bounds (569 / 1024) l d
                                            (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                    fun M =>
                                    ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_keyedFamily_checked_unique_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (S A : Type) (setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns S)
                                  (NS : ℕ),
                                  setup.QueryBound NS →
                                    ∀
                                      (adv :
                                        S → ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      (∀ (s : S) (vk : ByteArray), (adv s vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1.2))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀
                                                      sys T P.bounds (569 / 1024) l out.1.1.2
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                (Cryptix.CertiFRI.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv) fun p =>
                                                (p.1.2, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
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
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique_plain_field_base

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique_plain_field_base : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                              have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  ∀ (S A : Type) (setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns S)
                                    (NS : ℕ),
                                    setup.QueryBound NS →
                                      ∀
                                        (adv :
                                          S → ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (s : S) (vk : ByteArray), (adv s vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G
                                                            (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1.2))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes
                                                        k₀ sys T P.bounds (569 / 1024) l out.1.1.2
                                                        (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                  (Cryptix.CertiFRI.P3.SetupKeyed.setupKeyedAdversary setup k₀ sys T adv)
                                                  fun p =>
                                                  (p.1.2, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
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
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_setup_checked_unique_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest)
                            (sys' : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
                            (T' : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have NT' :=
                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys' T';
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                          (fun r l =>
                                            (∃ G,
                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G
                                                      (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ r.1.1.2))
                                                      (output r.1.2).1 (output r.1.2).2.1 (output r.1.2).2.2 =
                                                    true) ∧
                                              ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys
                                                  T P.bounds (569 / 1024) l r.1.1.2
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output r.1.2).2.2))
                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                            (Cryptix.CertiFRI.P3.SetupKeyed.afterSetup
                                              (Cryptix.CertiFRI.P3.SetupKeyed.pairSetup
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sys' T')
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sys T))
                                              fun k =>
                                              adv
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ k.2)))
                                            fun p => (p.1.2, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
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
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest)
                              (sys' : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
                              (T' : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks),
                              have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                              have NT' :=
                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys' T';
                              have SQ :=
                                P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                    (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                            (fun r l =>
                                              (∃ G,
                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G
                                                        (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ r.1.1.2))
                                                        (output r.1.2).1 (output r.1.2).2.1 (output r.1.2).2.2 =
                                                      true) ∧
                                                ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes
                                                    k₀ sys T P.bounds (569 / 1024) l r.1.1.2
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output r.1.2).2.2))
                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                              (Cryptix.CertiFRI.P3.SetupKeyed.afterSetup
                                                (Cryptix.CertiFRI.P3.SetupKeyed.pairSetup
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sys' T')
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keygenRoot sys T))
                                                fun k =>
                                                adv
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ k.2)))
                                              fun p =>
                                              (p.1.2, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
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
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_keyedFamily : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1.2).2.2).batch.preamble
                                                      (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys
                                                        (569 / 1024) l out.1.1 (output out.1.2).2.2))
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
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
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T
                                                      P.bounds (569 / 1024) l out.1.1
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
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
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                      (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                      (fun d st l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                  st.1 st.2.1 st.2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys T P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble
                                              (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (569 / 1024) l d
                                                st.2.2))
                                      fun M =>
                                      ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked_unique

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked_unique : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                                      (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                      (fun d st l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                                  st.1 st.2.1 st.2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds
                                              (569 / 1024) l d (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                                      fun M =>
                                      ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledge_v6_569_keyedFamily_checked_unique

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_keyedFamily_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_keyedFamily_of_ideal

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_keyedFamily_of_ideal : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {L : ℕ},
  k₀.WireOk →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L P.bounds sys = true →
              Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    (sys.fri = P.fri →
                        ∀ {A : Type}
                          {adv :
                            Cryptix.CertiFRI.Oracle.OracleComp
                              (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                                Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                              A}
                          {Q Qs : ℕ},
                          adv.QueryBound Q →
                            Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                              ∀
                                (attempt :
                                  A →
                                    Cryptix.CertiFRI.P3.Digest ×
                                      Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks
                                        Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      ∃ f,
                                        (∀
                                            (x :
                                              Cryptix.CertiFRI.Oracle.SpongeQuery
                                                (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                Cryptix.CertiFRI.P3.Digest
                                                (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                            (y :
                                              Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          Cryptix.CertiFRI.Exec.Stark.pinnedFixedAccepts s₀
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                              true ∧
                                            Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned
                                                (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                                                (attempt out.1).2 ∧
                                              Cryptix.CertiFRI.Stark.Model.statementOk sys
                                                    (Cryptix.CertiFRI.Stark.Model.preambleClaims
                                                      (attempt out.1).2.batch.preamble)
                                                    (attempt out.1).2.batch.preamble.messages =
                                                  true ∧
                                                ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                    (attempt out.1).2.batch.preamble)
                                    (Cryptix.CertiFRI.Exec.Stark.batchExperimentPinnedFixed s₀
                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                    [] ≤
                                  ↑(Qs +
                                          P.bounds.shards *
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                      (3 / 4 / 2 ^ 128) +
                                    3 *
                                        ↑(Q +
                                                P.bounds.shards *
                                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                    32 +
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                sys T) ^
                                          2 /
                                      (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                      have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                            (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                            (fun d st l =>
                              (∃ G,
                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyBytesPinnedOf G
                                        (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                        st.2.1 st.2.2 =
                                      true) ∧
                                ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                    P.bounds (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble)
                            fun M =>
                            ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                              1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_keyedFamily_of_ideal

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_keyed_of_ideal_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_keyed_of_ideal_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_keyed_of_ideal_of_keyedFamily : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {L : ℕ},
  k₀.WireOk →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L P.bounds sys = true →
              Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    (sys.fri = P.fri →
                        ∀ {A : Type}
                          {adv :
                            Cryptix.CertiFRI.Oracle.OracleComp
                              (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                                Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                              A}
                          {Q Qs : ℕ},
                          adv.QueryBound Q →
                            Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                              ∀
                                (attempt :
                                  A →
                                    Cryptix.CertiFRI.P3.Digest ×
                                      Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks
                                        Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      ∃ f,
                                        (∀
                                            (x :
                                              Cryptix.CertiFRI.Oracle.SpongeQuery
                                                (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                Cryptix.CertiFRI.P3.Digest
                                                (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                            (y :
                                              Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          Cryptix.CertiFRI.Exec.Stark.pinnedFixedAccepts s₀
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                              true ∧
                                            Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned
                                                (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                                                (attempt out.1).2 ∧
                                              Cryptix.CertiFRI.Stark.Model.statementOk sys
                                                    (Cryptix.CertiFRI.Stark.Model.preambleClaims
                                                      (attempt out.1).2.batch.preamble)
                                                    (attempt out.1).2.batch.preamble.messages =
                                                  true ∧
                                                ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                    (attempt out.1).2.batch.preamble)
                                    (Cryptix.CertiFRI.Exec.Stark.batchExperimentPinnedFixed s₀
                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                    [] ≤
                                  ↑(Qs +
                                          P.bounds.shards *
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                      (3 / 4 / 2 ^ 128) +
                                    3 *
                                        ↑(Q +
                                                P.bounds.shards *
                                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                    32 +
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                sys T) ^
                                          2 /
                                      (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                      have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                            sys T P.bounds
                                            (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                  (output out.1.2).2.2).batch.preamble)
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_keyed_of_ideal_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyedFamily_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyedFamily_of_ideal

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyedFamily_of_ideal : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {L₀ : ℕ} {θ : ℝ},
  k₀.WireOk →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L₀ P.bounds sys = true →
              Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                  (sys.fri = P.fri →
                      0 < sys.fri.numQueries ∧
                        ∀ {A : Type}
                          {adv :
                            Cryptix.CertiFRI.Oracle.OracleComp
                              (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                                Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                              A}
                          {Q Qs : ℕ},
                          adv.QueryBound Q →
                            Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                              ∀
                                (attempt :
                                  A →
                                    Cryptix.CertiFRI.P3.Digest ×
                                      Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks
                                        Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ f,
                                          (∀
                                              (x :
                                                Cryptix.CertiFRI.Oracle.SpongeQuery
                                                  (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                  Cryptix.CertiFRI.P3.Digest
                                                  (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                              (y :
                                                Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32
                                                  (sys.fri.numQueries + 1) 64 x),
                                              List.dlookup x l = some y → f x = y) ∧
                                            Cryptix.CertiFRI.Exec.Stark.pinnedFixedAccepts s₀
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                              true) ∧
                                        Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1)
                                            P.bounds.toBounds (attempt out.1).2 ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.GoodValidField s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys T θ P.bounds true l (attempt out.1))
                                    (Cryptix.CertiFRI.Exec.Stark.batchExperimentPinnedFixed s₀
                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                    [] ≤
                                  ↑(Qs +
                                          P.bounds.shards *
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                      (3 / 4 / 2 ^ 128) +
                                    3 *
                                        ↑(Q +
                                                P.bounds.shards *
                                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                    32 +
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                sys T) ^
                                          2 /
                                      (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                          (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          (fun d st l =>
                            (∃ G,
                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                    List.dlookup x l = some y → G x = y) ∧
                                  P.verifyBytesPinnedOf G
                                      (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                      st.2.1 st.2.2 =
                                    true) ∧
                              ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T P.bounds θ l
                                  d (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                          fun M =>
                          ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                              (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                            1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyedFamily_of_ideal

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {L₀ : ℕ} {θ : ℝ},
  k₀.WireOk →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L₀ P.bounds sys = true →
              Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                  (sys.fri = P.fri →
                      0 < sys.fri.numQueries ∧
                        ∀ {A : Type}
                          {adv :
                            Cryptix.CertiFRI.Oracle.OracleComp
                              (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                                Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                              A}
                          {Q Qs : ℕ},
                          adv.QueryBound Q →
                            Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                              ∀
                                (attempt :
                                  A →
                                    Cryptix.CertiFRI.P3.Digest ×
                                      Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks
                                        Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ f,
                                          (∀
                                              (x :
                                                Cryptix.CertiFRI.Oracle.SpongeQuery
                                                  (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                  Cryptix.CertiFRI.P3.Digest
                                                  (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                              (y :
                                                Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32
                                                  (sys.fri.numQueries + 1) 64 x),
                                              List.dlookup x l = some y → f x = y) ∧
                                            Cryptix.CertiFRI.Exec.Stark.pinnedFixedAccepts s₀
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                              true) ∧
                                        Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1)
                                            P.bounds.toBounds (attempt out.1).2 ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.GoodValidField s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys T θ P.bounds true l (attempt out.1))
                                    (Cryptix.CertiFRI.Exec.Stark.batchExperimentPinnedFixed s₀
                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                    [] ≤
                                  ↑(Qs +
                                          P.bounds.shards *
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                      (3 / 4 / 2 ^ 128) +
                                    3 *
                                        ↑(Q +
                                                P.bounds.shards *
                                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                    32 +
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                sys T) ^
                                          2 /
                                      (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                          P.bounds θ l out.1.1
                                          (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyedFamily_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyedFamily_of_ideal

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyedFamily_of_ideal : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {L₀ : ℕ} {θ : ℝ},
  k₀.WireOk →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L₀ P.bounds sys = true →
              Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    (sys.fri = P.fri →
                        0 < sys.fri.numQueries ∧
                          ∀ {A : Type}
                            {adv :
                              Cryptix.CertiFRI.Oracle.OracleComp
                                (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                                  Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                                A}
                            {Q Qs : ℕ},
                            adv.QueryBound Q →
                              Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                                ∀
                                  (attempt :
                                    A →
                                      Cryptix.CertiFRI.P3.Digest ×
                                        Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks
                                          Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ f,
                                            (∀
                                                (x :
                                                  Cryptix.CertiFRI.Oracle.SpongeQuery
                                                    (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                    Cryptix.CertiFRI.P3.Digest
                                                    (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                                (y :
                                                  Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model
                                                    32 (sys.fri.numQueries + 1) 64 x),
                                                List.dlookup x l = some y → f x = y) ∧
                                              Cryptix.CertiFRI.Exec.Stark.pinnedFixedAccepts s₀
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                                true) ∧
                                          Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1)
                                              P.bounds.toBounds (attempt out.1).2 ∧
                                            Cryptix.CertiFRI.Stark.Model.statementOk sys
                                                  (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt out.1).2.batch.preamble)
                                                  (attempt out.1).2.batch.preamble.messages =
                                                true ∧
                                              ¬Cryptix.CertiFRI.Exec.Stark.GoodValid s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                  sys T θ P.bounds true l (attempt out.1))
                                      (Cryptix.CertiFRI.Exec.Stark.batchExperimentPinnedFixed s₀
                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                      [] ≤
                                    ↑(Qs +
                                            P.bounds.shards *
                                              Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                        (3 / 4 / 2 ^ 128) +
                                      3 *
                                          ↑(Q +
                                                  P.bounds.shards *
                                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                      32 +
                                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^
                                            2 /
                                        (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                      have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                            (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                            (fun d st l =>
                              (∃ G,
                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyBytesPinnedOf G
                                        (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d)) st.1
                                        st.2.1 st.2.2 =
                                      true) ∧
                                ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds θ l d
                                    (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                            fun M =>
                            ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                              1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyedFamily_of_ideal

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_of_keyedFamily : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {L₀ : ℕ} {θ : ℝ},
  k₀.WireOk →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L₀ P.bounds sys = true →
              Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    (sys.fri = P.fri →
                        0 < sys.fri.numQueries ∧
                          ∀ {A : Type}
                            {adv :
                              Cryptix.CertiFRI.Oracle.OracleComp
                                (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                                  Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                                A}
                            {Q Qs : ℕ},
                            adv.QueryBound Q →
                              Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                                ∀
                                  (attempt :
                                    A →
                                      Cryptix.CertiFRI.P3.Digest ×
                                        Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks
                                          Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ f,
                                            (∀
                                                (x :
                                                  Cryptix.CertiFRI.Oracle.SpongeQuery
                                                    (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                    Cryptix.CertiFRI.P3.Digest
                                                    (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                                (y :
                                                  Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model
                                                    32 (sys.fri.numQueries + 1) 64 x),
                                                List.dlookup x l = some y → f x = y) ∧
                                              Cryptix.CertiFRI.Exec.Stark.pinnedFixedAccepts s₀
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                                true) ∧
                                          Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1)
                                              P.bounds.toBounds (attempt out.1).2 ∧
                                            Cryptix.CertiFRI.Stark.Model.statementOk sys
                                                  (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt out.1).2.batch.preamble)
                                                  (attempt out.1).2.batch.preamble.messages =
                                                true ∧
                                              ¬Cryptix.CertiFRI.Exec.Stark.GoodValid s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                  sys T θ P.bounds true l (attempt out.1))
                                      (Cryptix.CertiFRI.Exec.Stark.batchExperimentPinnedFixed s₀
                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                      [] ≤
                                    ↑(Qs +
                                            P.bounds.shards *
                                              Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                        (3 / 4 / 2 ^ 128) +
                                      3 *
                                          ↑(Q +
                                                  P.bounds.shards *
                                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                      32 +
                                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^
                                            2 /
                                        (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                      have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds θ l
                                            out.1.1 (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys T P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1.2).2.2).batch.preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyedFamily_checked

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyedFamily_checked : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                              (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              (fun d st l =>
                                (∃ G,
                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → G x = y) ∧
                                      P.verifyBytesPinnedOf G
                                          (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                          st.1 st.2.1 st.2.2 =
                                        true) ∧
                                  ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                      P.bounds (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble)
                              fun M =>
                              ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1Balanced_keyedFamily_checked

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_keyedFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_keyedFamily

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_keyedFamily : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys T P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1.2).2.2).batch.preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_keyedFamily

/-- info: 'Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyedFamily_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyedFamily_checked

/-- info: @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyedFamily_checked : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            Cryptix.CertiFRI.P3.SetupKeyed.KeyedFamilyBound sys T verifyM
                              (fun d st => (d, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2))
                              (fun d st l =>
                                (∃ G,
                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → G x = y) ∧
                                      P.verifyBytesPinnedOf G
                                          (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
                                          st.1 st.2.1 st.2.2 =
                                        true) ∧
                                  ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                      P.bounds (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf st.2.2).batch.preamble)
                              fun M =>
                              ↑(5 * (M + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (M + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(M + (NT + N)) * (↑(M + (NT + N)) - 1) + ↑(M + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (M + (NT + N))) * (↑(c * (M + (NT + N))) + 1) / 2 -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyedFamily_checked

