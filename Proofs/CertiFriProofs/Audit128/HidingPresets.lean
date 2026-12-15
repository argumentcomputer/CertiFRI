import CertiFriProofs.P3.VerifyCompactZkBytesPreset

/-!
# Audit of the hiding theorems at every hiding preset

Pins, for every theorem of `P3/GoldilocksExt3ZkPreset.lean`, `P3/VerifyBytesZkPresetForms.lean`
and `P3/VerifyCompactZkBytesPreset.lean`, the full signature (`#guard_msgs in #check @…`) and the
axioms (`#print axioms`, the standard three only); the definition of `ZkPreset` (`#print`; the
statements the theorems conclude are locked in `Audit128/HidingSignatures.lean`); the
values of the three presets; and the instantiation of a headline theorem at `compact400KBBalanced`
and `compact400KBFast`. A change to a statement, a hypothesis or a conclusion of any of them fails this file.
-/

/-! ## The presets -/

example : CertiFri.P3.GoldilocksExt3.ZkPreset.ultra.fri = CertiFri.FriParams.ultraCompact400KBZk ∧
    CertiFri.P3.GoldilocksExt3.ZkPreset.ultra.θ = 37 / 128 ∧
    CertiFri.P3.GoldilocksExt3.ZkPreset.ultra.L = 10 :=
  ⟨rfl, rfl, rfl⟩

example :
    CertiFri.P3.GoldilocksExt3.ZkPreset.balanced.fri = CertiFri.FriParams.compact400KBBalanced ∧
    CertiFri.P3.GoldilocksExt3.ZkPreset.balanced.θ = 77 / 256 ∧
    CertiFri.P3.GoldilocksExt3.ZkPreset.balanced.L = 8 :=
  ⟨rfl, rfl, rfl⟩

example : CertiFri.P3.GoldilocksExt3.ZkPreset.fast.fri = CertiFri.FriParams.compact400KBFast ∧
    CertiFri.P3.GoldilocksExt3.ZkPreset.fast.θ = 79 / 256 ∧
    CertiFri.P3.GoldilocksExt3.ZkPreset.fast.L = 8 :=
  ⟨rfl, rfl, rfl⟩

example : CertiFri.P3.GoldilocksExt3.ZkPreset.ultraLb5.fri = CertiFri.FriParams.ultraCompact400KBZkLb5 ∧
    CertiFri.P3.GoldilocksExt3.ZkPreset.ultraLb5.θ = 27 / 128 ∧
    CertiFri.P3.GoldilocksExt3.ZkPreset.ultraLb5.L = 13 :=
  ⟨rfl, rfl, rfl⟩

example :
    CertiFri.P3.GoldilocksExt3.ZkPreset.balancedLb5.fri = CertiFri.FriParams.compact400KBBalancedLb5 ∧
    CertiFri.P3.GoldilocksExt3.ZkPreset.balancedLb5.θ = 109 / 512 ∧
    CertiFri.P3.GoldilocksExt3.ZkPreset.balancedLb5.L = 12 :=
  ⟨rfl, rfl, rfl⟩

example : CertiFri.P3.GoldilocksExt3.ZkPreset.fastLb5.fri = CertiFri.FriParams.compact400KBFastLb5 ∧
    CertiFri.P3.GoldilocksExt3.ZkPreset.fastLb5.θ = 109 / 512 ∧
    CertiFri.P3.GoldilocksExt3.ZkPreset.fastLb5.L = 12 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Instantiation at `compact400KBBalanced`, `compact400KBFast` and the `logBlowup = 5` presets -/

example := @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.balanced)
example := @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.fast)
example := @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.ultraLb5)
example := @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.balancedLb5)
example := @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.fastLb5)
example := @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.balanced)
example := @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.fast)
example := @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.ultraLb5)
example := @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.balancedLb5)
example := @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.fastLb5)
example := @CertiFri.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.balanced)
example := @CertiFri.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.fast)
example := @CertiFri.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.ultraLb5)
example := @CertiFri.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.balancedLb5)
example := @CertiFri.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq
  (pr := CertiFri.P3.GoldilocksExt3.ZkPreset.fastLb5)

/-! ## Signatures and axioms -/

/-- info: CertiFri.P3.GoldilocksExt3.ZkPreset.multiArity : ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset)
  {P : CertiFri.Stark.Profile}, P.fri = pr.fri → P.multiArity = true -/
#guard_msgs in
#check @CertiFri.P3.GoldilocksExt3.ZkPreset.multiArity

/-- info: 'CertiFri.P3.GoldilocksExt3.ZkPreset.multiArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.ZkPreset.multiArity

/-- info: CertiFri.P3.GoldilocksExt3.ZkPreset.heights : ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset) {D : Type}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks D},
  sys.fri = pr.fri →
    sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 →
      sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ CertiFri.TwoAdicOps.twoAdicity CertiFri.P3.Goldilocks ∧
        1 < pr.θ * 2 ^ sys.fri.logBlowup -/
#guard_msgs in
#check @CertiFri.P3.GoldilocksExt3.ZkPreset.heights

/-- info: 'CertiFri.P3.GoldilocksExt3.ZkPreset.heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.ZkPreset.heights

/--
info: @CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq : ∀ {D S : Type}
  [inst : Inhabited D] [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ}
  (B : CertiFri.Exec.Stark.Bounds) (pr : CertiFri.P3.GoldilocksExt3.ZkPreset) (s₀ : D)
  (sys : CertiFri.Stark.System CertiFri.P3.Goldilocks D),
  sys.fri = pr.fri →
    ∀ (prm : CertiFri.Stark.HidingParams) {sw : ℕ} (ι : S → Vector CertiFri.P3.Fp3Model sw),
      (∀ c ∈ sys.circuits, c.LookupsPlain) →
        sys.FixedOk →
          sys.HeightOk →
            sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 →
              B.shards = 1 →
                ∀ {N : ℕ},
                  CertiFri.Exec.Stark.BoundsLE sys B N →
                    N < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys B)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys B * CertiFri.Exec.Stark.lenBound sys B)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              32 ≤ fslots →
                                pr.fri.numQueries + 1 ≤ slots →
                                  32 ≤ width →
                                    ∀ (hcap : 0 < sys.fri.maxLogArity) {A : Type}
                                      {adv :
                                        CertiFri.Oracle.OracleComp
                                          (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                            CertiFri.P3.GoldilocksExt3 D CertiFri.P3.Fp3Model fslots slots width)
                                          A}
                                      {Q Qs : ℕ},
                                      adv.QueryBound Q →
                                        CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                                          ∀
                                            (attempt :
                                              A →
                                                CertiFri.Exec.Stark.BAttemptPrunedZk CertiFri.P3.Goldilocks
                                                  CertiFri.P3.GoldilocksExt3 D S),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  ∃ f,
                                                    (∀
                                                        (x :
                                                          CertiFri.Oracle.SpongeQuery
                                                            (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                              CertiFri.P3.GoldilocksExt3 D)
                                                            D (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model D))
                                                        (y :
                                                          CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                            CertiFri.P3.GoldilocksExt3 D CertiFri.P3.Fp3Model fslots
                                                            slots width x),
                                                        List.dlookup x l = some y → f x = y) ∧
                                                      CertiFri.Exec.Stark.batchTensorMultiArityPrunedSpongeAcceptsZk s₀
                                                            CertiFri.P3.GoldilocksExt3.starkModel sys prm ι f
                                                            (attempt out.1) =
                                                          true ∧
                                                        CertiFri.Exec.Stark.BatchCoveredZk B (attempt out.1) ∧
                                                          CertiFri.Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk
                                                            s₀ CertiFri.P3.GoldilocksExt3.starkModel sys prm pr.θ sw l f
                                                            (attempt out.1))
                                                (CertiFri.Exec.Stark.batchExperimentTensorMultiStarkPrunedSpongeZk s₀
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys prm ι hcap B adv attempt)
                                                [] ≤
                                              ↑(Qs + B.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys B 32) *
                                                  (3 / 4 / 2 ^ 128) +
                                                3 *
                                                    ↑(Q +
                                                          B.shards *
                                                            CertiFri.Exec.Stark.shardQueriesPrunedSponge sys B 32) ^
                                                      2 /
                                                  (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq

/--
info: @CertiFri.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq : ∀ {D S : Type}
  [inst : Inhabited D] [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ}
  (B : CertiFri.Exec.Stark.Bounds) (pr : CertiFri.P3.GoldilocksExt3.ZkPreset) (s₀ : D)
  (sys : CertiFri.Stark.System CertiFri.P3.Goldilocks D),
  sys.fri = pr.fri →
    ∀ (prm : CertiFri.Stark.HidingParams) {sw : ℕ} (ι : S → Vector CertiFri.P3.Fp3Model sw),
      (∀ c ∈ sys.circuits, c.LookupsPlain) →
        sys.FixedOk →
          sys.HeightOk →
            sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 →
              ∀ {N : ℕ},
                CertiFri.Exec.Stark.BoundsLE sys B N →
                  N < CertiFri.P3.Goldilocks.order →
                    4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys B)) ≤
                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys B * CertiFri.Exec.Stark.lenBound sys B)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                  CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            32 ≤ fslots →
                              pr.fri.numQueries + 1 ≤ slots →
                                32 ≤ width →
                                  ∀ (hcap : 0 < sys.fri.maxLogArity) {A : Type}
                                    {adv :
                                      CertiFri.Oracle.OracleComp
                                        (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                          CertiFri.P3.GoldilocksExt3 D CertiFri.P3.Fp3Model fslots slots width)
                                        A}
                                    {Q Qs : ℕ},
                                    adv.QueryBound Q →
                                      CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                                        ∀
                                          (attempt :
                                            A →
                                              CertiFri.Exec.Stark.SAttemptPrunedZk CertiFri.P3.Goldilocks
                                                CertiFri.P3.GoldilocksExt3 D S),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                ∃ f,
                                                  (∀
                                                      (x :
                                                        CertiFri.Oracle.SpongeQuery
                                                          (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                            CertiFri.P3.GoldilocksExt3 D)
                                                          D (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model D))
                                                      (y :
                                                        CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                          CertiFri.P3.GoldilocksExt3 D CertiFri.P3.Fp3Model fslots slots
                                                          width x),
                                                      List.dlookup x l = some y → f x = y) ∧
                                                    CertiFri.Exec.Stark.verifyTensorMultiArityPrunedSpongeAcceptsZk s₀
                                                          CertiFri.P3.GoldilocksExt3.starkModel sys prm ι f
                                                          (attempt out.1) =
                                                        true ∧
                                                      CertiFri.Exec.Stark.SingleCoveredZk B (attempt out.1) ∧
                                                        CertiFri.Exec.Stark.SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk
                                                          s₀ CertiFri.P3.GoldilocksExt3.starkModel sys prm pr.θ sw l f
                                                          (attempt out.1))
                                              (CertiFri.Exec.Stark.experimentTensorMultiStarkPrunedSpongeZk s₀
                                                CertiFri.P3.GoldilocksExt3.starkModel sys prm ι hcap B adv attempt)
                                              [] ≤
                                            ↑(Qs + CertiFri.Exec.Stark.shardQueriesPrunedSponge sys B 32) *
                                                (3 / 4 / 2 ^ 128) +
                                              3 * ↑(Q + CertiFri.Exec.Stark.shardQueriesPrunedSponge sys B 32) ^ 2 /
                                                (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @CertiFri.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq

/--
info: @CertiFri.P3.GoldilocksExt3.soundness_fixedZkBase_preset_sq : ∀ {D S : Type} [inst : Inhabited D]
  [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ} (B : CertiFri.Exec.Stark.Bounds)
  (pr : CertiFri.P3.GoldilocksExt3.ZkPreset) (s₀ : D) (sys : CertiFri.Stark.System CertiFri.P3.Goldilocks D),
  sys.fri = pr.fri →
    ∀ (prm : CertiFri.Stark.HidingParams) {sw : ℕ} (ι : S → Vector CertiFri.P3.Fp3Model sw)
      (T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks) (σ : ℕ → ℕ → Vector CertiFri.P3.Fp3Model sw),
      (∀ c ∈ sys.circuits, c.LookupsPlain) →
        sys.FixedOk →
          sys.HeightOk →
            sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 →
              B.shards = 1 →
                ∀ {N : ℕ},
                  CertiFri.Exec.Stark.BoundsLE sys B N →
                    N < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys B)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys B * CertiFri.Exec.Stark.lenBound sys B)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
                                32 ≤ fslots →
                                  pr.fri.numQueries + 1 ≤ slots →
                                    32 ≤ width →
                                      ∀ (hcap : 0 < sys.fri.maxLogArity) {A : Type}
                                        {adv :
                                          CertiFri.Oracle.OracleComp
                                            (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                              CertiFri.P3.GoldilocksExt3 D CertiFri.P3.Fp3Model fslots slots width)
                                            A}
                                        {Q Qs : ℕ},
                                        adv.QueryBound Q →
                                          CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv
                                              Qs →
                                            ∀
                                              (attempt :
                                                A →
                                                  D ×
                                                    CertiFri.Exec.Stark.BAttemptPrunedZk CertiFri.P3.Goldilocks
                                                      CertiFri.P3.GoldilocksExt3 D S),
                                              CertiFri.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    ∃ f,
                                                      (∀
                                                          (x :
                                                            CertiFri.Oracle.SpongeQuery
                                                              (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                                CertiFri.P3.GoldilocksExt3 D)
                                                              D (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model D))
                                                          (y :
                                                            CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                              CertiFri.P3.GoldilocksExt3 D CertiFri.P3.Fp3Model fslots
                                                              slots width x),
                                                          List.dlookup x l = some y → f x = y) ∧
                                                        CertiFri.Exec.Stark.tensorFixedAcceptsZk s₀
                                                              CertiFri.P3.GoldilocksExt3.starkModel sys prm ι T σ f
                                                              (attempt out.1) =
                                                            true ∧
                                                          CertiFri.Exec.Stark.BatchCoveredZk B (attempt out.1).2 ∧
                                                            ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldFixedBaseZk
                                                                CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                (attempt out.1).2.preamble)
                                                  (CertiFri.Exec.Stark.batchExperimentFixedZk s₀
                                                    CertiFri.P3.GoldilocksExt3.starkModel sys prm ι hcap T σ B adv
                                                    attempt)
                                                  [] ≤
                                                ↑(Qs +
                                                        B.shards *
                                                          CertiFri.Exec.Stark.shardQueriesPrunedSponge sys B 32) *
                                                    (3 / 4 / 2 ^ 128) +
                                                  3 *
                                                      ↑(Q +
                                                              B.shards *
                                                                CertiFri.Exec.Stark.shardQueriesPrunedSponge sys B 32 +
                                                            CertiFri.Exec.Stark.fixedRootQueriesZk
                                                              CertiFri.P3.GoldilocksExt3.starkModel sys T) ^
                                                        2 /
                                                    (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @CertiFri.P3.GoldilocksExt3.soundness_fixedZkBase_preset_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_fixedZkBase_preset_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_fixedZkBase_preset_sq

/--
info: @CertiFri.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq : ∀ {D S : Type} [inst : Inhabited D]
  [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ} (B : CertiFri.Exec.Stark.Bounds)
  (pr : CertiFri.P3.GoldilocksExt3.ZkPreset) (s₀ : D) (sys : CertiFri.Stark.System CertiFri.P3.Goldilocks D),
  sys.fri = pr.fri →
    ∀ (prm : CertiFri.Stark.HidingParams) {sw : ℕ} (ι : S → Vector CertiFri.P3.Fp3Model sw)
      (T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks) (σ : ℕ → ℕ → Vector CertiFri.P3.Fp3Model sw),
      (∀ c ∈ sys.circuits, c.LookupsPlain) →
        sys.FixedOk →
          sys.HeightOk →
            sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 →
              ∀ {N : ℕ},
                CertiFri.Exec.Stark.BoundsLE sys B N →
                  N < CertiFri.P3.Goldilocks.order →
                    4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys B)) ≤
                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys B * CertiFri.Exec.Stark.lenBound sys B)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                  CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
                              32 ≤ fslots →
                                pr.fri.numQueries + 1 ≤ slots →
                                  32 ≤ width →
                                    ∀ (hcap : 0 < sys.fri.maxLogArity) {A : Type}
                                      {adv :
                                        CertiFri.Oracle.OracleComp
                                          (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                            CertiFri.P3.GoldilocksExt3 D CertiFri.P3.Fp3Model fslots slots width)
                                          A}
                                      {Q Qs : ℕ},
                                      adv.QueryBound Q →
                                        CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                                          ∀
                                            (attempt :
                                              A →
                                                D ×
                                                  CertiFri.Exec.Stark.SAttemptPrunedZk CertiFri.P3.Goldilocks
                                                    CertiFri.P3.GoldilocksExt3 D S),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  ∃ f,
                                                    (∀
                                                        (x :
                                                          CertiFri.Oracle.SpongeQuery
                                                            (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                              CertiFri.P3.GoldilocksExt3 D)
                                                            D (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model D))
                                                        (y :
                                                          CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                            CertiFri.P3.GoldilocksExt3 D CertiFri.P3.Fp3Model fslots
                                                            slots width x),
                                                        List.dlookup x l = some y → f x = y) ∧
                                                      CertiFri.Exec.Stark.singleFixedAcceptsZk s₀
                                                            CertiFri.P3.GoldilocksExt3.starkModel sys prm ι T σ f
                                                            (attempt out.1) =
                                                          true ∧
                                                        CertiFri.Exec.Stark.SingleCoveredZk B (attempt out.1).2 ∧
                                                          ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldFixedBaseZk
                                                              CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                              (attempt out.1).2.preamble)
                                                (CertiFri.Exec.Stark.experimentFixedZkSingle s₀
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys prm ι hcap T σ B adv
                                                  attempt)
                                                [] ≤
                                              ↑(Qs + CertiFri.Exec.Stark.shardQueriesPrunedSponge sys B 32) *
                                                  (3 / 4 / 2 ^ 128) +
                                                3 *
                                                    ↑(Q + CertiFri.Exec.Stark.shardQueriesPrunedSponge sys B 32 +
                                                          CertiFri.Exec.Stark.fixedRootQueriesZk
                                                            CertiFri.P3.GoldilocksExt3.starkModel sys T) ^
                                                      2 /
                                                  (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @CertiFri.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq

/-- info: 'CertiFri.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq

/--
info: @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_preset_sq : ∀ {P : CertiFri.Stark.Profile}
  {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                      CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                ∀ (s₀ : CertiFri.P3.Digest),
                                  have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have c := P.bounds.shards + 11;
                                  have SQ :=
                                    P.bounds.shards *
                                      CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b)
                                        N verifyM ∧
                                      ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                                                            (output out.1).2.2 =
                                                          true) ∧
                                                    ∀
                                                      (l' :
                                                        CertiFri.Oracle.Log
                                                          (CertiFri.P3.ByteLinkHybrid.IdealAns 32
                                                            (sys.fri.numQueries + 1) 64))
                                                      (f :
                                                        (x :
                                                            CertiFri.Oracle.SpongeQuery
                                                              (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                                CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                              CertiFri.P3.Digest
                                                              (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model
                                                                CertiFri.P3.Digest)) →
                                                          CertiFri.P3.ByteLinkHybrid.IdealAns 32
                                                            (sys.fri.numQueries + 1) 64 x),
                                                      CertiFri.Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk
                                                        s₀ CertiFri.P3.GoldilocksExt3.starkModel sys key.hidingParams
                                                        pr.θ CertiFri.P3.DomainSep.saltLen l' f
                                                        (CertiFri.P3.VerifyBytesZkSound.zkBatchOf (output out.1).2.2))
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  CertiFri.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                CertiFri.P3.ByteLinkHybrid.hybridLoss c N Q
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq : ∀ {P : CertiFri.Stark.Profile}
  {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                      CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                ∀ (s₀ : CertiFri.P3.Digest),
                                  have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have c := P.bounds.shards + 11;
                                  have SQ :=
                                    P.bounds.shards *
                                      CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b)
                                        N verifyM ∧
                                      ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                                                            (output out.1).2.2 =
                                                          true) ∧
                                                    ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldZk
                                                        CertiFri.P3.GoldilocksExt3.starkModel sys
                                                        (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                            (output out.1).2.2).preamble)
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  CertiFri.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                CertiFri.P3.ByteLinkHybrid.hybridLoss c N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                      CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                  ∀ (s₀ : CertiFri.P3.Digest),
                                    have N :=
                                      CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                    have c := P.bounds.shards + 11;
                                    have SQ :=
                                      P.bounds.shards *
                                        CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                    ∃ verifyM,
                                      CertiFri.P3.ByteLink.ComputesByteVerifier
                                          (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                        ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                          (Q : ℕ),
                                          adv.QueryBound Q →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              CertiFri.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                            (y : CertiFri.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesZkOf G vkBytes (output out.1).1
                                                              (output out.1).2.1 (output out.1).2.2 =
                                                            true) ∧
                                                      ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlainZk
                                                          CertiFri.P3.GoldilocksExt3.starkModel sys
                                                          (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                              (output out.1).2.2).preamble)
                                                  (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                    CertiFri.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                  [] ≤
                                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                    3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  CertiFri.P3.ByteLinkHybrid.hybridLoss c N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_fieldLift_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                      CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                ∀ (s₀ : CertiFri.P3.Digest),
                                  have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have c := P.bounds.shards + 11;
                                  have SQ :=
                                    P.bounds.shards *
                                      CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b)
                                        N verifyM ∧
                                      ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                                                            (output out.1).2.2 =
                                                          true) ∧
                                                    ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldLiftZk
                                                        CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds
                                                        (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                            (output out.1).2.2).preamble)
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  CertiFri.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                CertiFri.P3.ByteLinkHybrid.hybridLoss c N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_fieldLift_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_fieldLift_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_fieldLift_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_preset_sq : ∀ {P : CertiFri.Stark.Profile}
  {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                      CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys =
                                    true →
                                  P.statementChecks = true →
                                    ∀ (s₀ : CertiFri.P3.Digest),
                                      have N :=
                                        CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have c := P.bounds.shards + 11;
                                      have SQ :=
                                        P.bounds.shards *
                                          CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      ∃ verifyM,
                                        CertiFri.P3.ByteLink.ComputesByteVerifier
                                            (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                          ∀ (A : Type)
                                            (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) (Q : ℕ),
                                            adv.QueryBound Q →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                CertiFri.Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                              (y : CertiFri.P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesZkOf G vkBytes (output out.1).1
                                                                (output out.1).2.1 (output out.1).2.2 =
                                                              true) ∧
                                                        ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntZk
                                                            CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds
                                                            (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                (output out.1).2.2).preamble)
                                                    (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                      CertiFri.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                    [] ≤
                                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                      3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                    CertiFri.P3.ByteLinkHybrid.hybridLoss c N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                      CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                ∀ (s₀ : CertiFri.P3.Digest),
                                  have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have c := P.bounds.shards + 11;
                                  have SQ :=
                                    P.bounds.shards *
                                      CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b)
                                        N verifyM ∧
                                      ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                                                            (output out.1).2.2 =
                                                          true) ∧
                                                    ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldLiftBaseZk
                                                        CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds
                                                        (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                            (output out.1).2.2).preamble)
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  CertiFri.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                CertiFri.P3.ByteLinkHybrid.hybridLoss c N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                      CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys =
                                    true →
                                  P.statementChecks = true →
                                    ∀ (s₀ : CertiFri.P3.Digest),
                                      have N :=
                                        CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have c := P.bounds.shards + 11;
                                      have SQ :=
                                        P.bounds.shards *
                                          CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      ∃ verifyM,
                                        CertiFri.P3.ByteLink.ComputesByteVerifier
                                            (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                          ∀ (A : Type)
                                            (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) (Q : ℕ),
                                            adv.QueryBound Q →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                CertiFri.Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                              (y : CertiFri.P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesZkOf G vkBytes (output out.1).1
                                                                (output out.1).2.1 (output out.1).2.2 =
                                                              true) ∧
                                                        ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntBaseZk
                                                            CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds
                                                            (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                (output out.1).2.2).preamble)
                                                    (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                      CertiFri.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                    [] ≤
                                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                      3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                    CertiFri.P3.ByteLinkHybrid.hybridLoss c N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                      CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                  ∀ (s₀ : CertiFri.P3.Digest),
                                    have N :=
                                      CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                    have c := P.bounds.shards + 11;
                                    have SQ :=
                                      P.bounds.shards *
                                        CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                    ∃ verifyM,
                                      CertiFri.P3.ByteLink.ComputesByteVerifier
                                          (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                        ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                          (Q : ℕ),
                                          adv.QueryBound Q →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              CertiFri.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                            (y : CertiFri.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesZkOf G vkBytes (output out.1).1
                                                              (output out.1).2.1 (output out.1).2.2 =
                                                            true) ∧
                                                      ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlainBaseZk
                                                          CertiFri.P3.GoldilocksExt3.starkModel sys
                                                          CertiFri.P3.Goldilocks.toZMod P.bounds
                                                          (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                              (output out.1).2.2).preamble)
                                                  (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                    CertiFri.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                  [] ≤
                                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                    3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  CertiFri.P3.ByteLinkHybrid.hybridLoss c N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_int_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                      CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys =
                                    true →
                                  P.statementChecks = true →
                                    CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                      ∀ (s₀ : CertiFri.P3.Digest),
                                        have N :=
                                          CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                        have c := P.bounds.shards + 11;
                                        have SQ :=
                                          P.bounds.shards *
                                            CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                        ∃ verifyM,
                                          CertiFri.P3.ByteLink.ComputesByteVerifier
                                              (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                            ∀ (A : Type)
                                              (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                              (Q : ℕ),
                                              adv.QueryBound Q →
                                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                  CertiFri.Oracle.OracleComp.prob
                                                      (fun out l =>
                                                        (∃ G,
                                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                (y : CertiFri.P3.Digest),
                                                                List.dlookup x l = some y → G x = y) ∧
                                                              P.verifyBytesZkOf G vkBytes (output out.1).1
                                                                  (output out.1).2.1 (output out.1).2.2 =
                                                                true) ∧
                                                          ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntPlainBaseZk
                                                              CertiFri.P3.GoldilocksExt3.starkModel sys
                                                              CertiFri.P3.Goldilocks.toZMod P.bounds
                                                              (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                  (output out.1).2.2).preamble)
                                                      (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                        CertiFri.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                      [] ≤
                                                    ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                        3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                      CertiFri.P3.ByteLinkHybrid.hybridLoss c N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_int_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_int_base_preset_sq

/--
info: @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                have SQ := CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                    ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      adv.QueryBound Q →
                                        ∀ (output : A → ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                          (output out.1).2 =
                                                        true) ∧
                                                  ∀
                                                    (l' :
                                                      CertiFri.Oracle.Log
                                                        (CertiFri.P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1)
                                                          64))
                                                    (f :
                                                      (x :
                                                          CertiFri.Oracle.SpongeQuery
                                                            (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                              CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                            CertiFri.P3.Digest
                                                            (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model
                                                              CertiFri.P3.Digest)) →
                                                        CertiFri.P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1)
                                                          64 x),
                                                    CertiFri.Exec.Stark.SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk
                                                      s₀ CertiFri.P3.GoldilocksExt3.starkModel sys key.hidingParams pr.θ
                                                      CertiFri.P3.DomainSep.saltLen l' f
                                                      (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf (output out.1).1
                                                        (output out.1).2))
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf (output a).1
                                                  (output a).2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              CertiFri.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                have SQ := CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                    ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      adv.QueryBound Q →
                                        ∀ (output : A → ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                          (output out.1).2 =
                                                        true) ∧
                                                  ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldLiftZk
                                                      CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds
                                                      (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                        (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                          (output out.1).1 (output out.1).2)))
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf (output a).1
                                                  (output a).2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              CertiFri.P3.ByteLinkHybrid.hybridLoss 12 N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_preset_sq : ∀ {P : CertiFri.Stark.Profile}
  {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys =
                                  true →
                                P.statementChecks = true →
                                  ∀ (s₀ : CertiFri.P3.Digest),
                                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                    have SQ := CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                    ∃ verifyM,
                                      CertiFri.P3.ByteLink.ComputesByteVerifier
                                          (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                        ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                          (Q : ℕ),
                                          adv.QueryBound Q →
                                            ∀ (output : A → ByteArray × ByteArray),
                                              CertiFri.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                            (y : CertiFri.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                              (output out.1).2 =
                                                            true) ∧
                                                      ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntZk
                                                          CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds
                                                          (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                            (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                              (output out.1).1 (output out.1).2)))
                                                  (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                    CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf (output a).1
                                                      (output a).2)
                                                  [] ≤
                                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                    3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  CertiFri.P3.ByteLinkHybrid.hybridLoss 12 N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                have SQ := CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                    ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      adv.QueryBound Q →
                                        ∀ (output : A → ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                          (output out.1).2 =
                                                        true) ∧
                                                  ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldLiftBaseZk
                                                      CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds
                                                      (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                        (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                          (output out.1).1 (output out.1).2)))
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf (output a).1
                                                  (output a).2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              CertiFri.P3.ByteLinkHybrid.hybridLoss 12 N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys =
                                  true →
                                P.statementChecks = true →
                                  ∀ (s₀ : CertiFri.P3.Digest),
                                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                    have SQ := CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                    ∃ verifyM,
                                      CertiFri.P3.ByteLink.ComputesByteVerifier
                                          (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                        ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                          (Q : ℕ),
                                          adv.QueryBound Q →
                                            ∀ (output : A → ByteArray × ByteArray),
                                              CertiFri.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                            (y : CertiFri.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                              (output out.1).2 =
                                                            true) ∧
                                                      ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntBaseZk
                                                          CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds
                                                          (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                            (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                              (output out.1).1 (output out.1).2)))
                                                  (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                    CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf (output a).1
                                                      (output a).2)
                                                  [] ≤
                                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                    3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  CertiFri.P3.ByteLinkHybrid.hybridLoss 12 N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : CertiFri.P3.Digest),
                                  have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                  have SQ := CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    CertiFri.P3.ByteLink.ComputesByteVerifier
                                        (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                      ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                            (output out.1).2 =
                                                          true) ∧
                                                    ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlainBaseZk
                                                        CertiFri.P3.GoldilocksExt3.starkModel sys
                                                        CertiFri.P3.Goldilocks.toZMod P.bounds
                                                        (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                          (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                            (output out.1).1 (output out.1).2)))
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf (output a).1
                                                    (output a).2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                CertiFri.P3.ByteLinkHybrid.hybridLoss 12 N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys =
                                  true →
                                P.statementChecks = true →
                                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                    ∀ (s₀ : CertiFri.P3.Digest),
                                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                      have SQ := CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      ∃ verifyM,
                                        CertiFri.P3.ByteLink.ComputesByteVerifier
                                            (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                          ∀ (A : Type)
                                            (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) (Q : ℕ),
                                            adv.QueryBound Q →
                                              ∀ (output : A → ByteArray × ByteArray),
                                                CertiFri.Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                              (y : CertiFri.P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                                (output out.1).2 =
                                                              true) ∧
                                                        ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntPlainBaseZk
                                                            CertiFri.P3.GoldilocksExt3.starkModel sys
                                                            CertiFri.P3.Goldilocks.toZMod P.bounds
                                                            (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                              (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                (output out.1).1 (output out.1).2)))
                                                    (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                      CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf (output a).1
                                                        (output a).2)
                                                    [] ≤
                                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                      3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                    CertiFri.P3.ByteLinkHybrid.hybridLoss 12 N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                                CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                          ∀ (s₀ : CertiFri.P3.Digest),
                                            have N :=
                                              CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                P.bounds.shards;
                                            have NT :=
                                              CertiFri.Exec.Stark.fixedRootQueriesZk
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              P.bounds.shards *
                                                CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                            have c := P.bounds.shards + 11;
                                            ∃ verifyM,
                                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                                  (CertiFri.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                      CertiFri.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                    (y : CertiFri.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesZkOf G
                                                                      (CertiFri.P3.Wire.encodeZkKey
                                                                        (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2.1
                                                                      (output out.1.2).2.2 =
                                                                    true) ∧
                                                              ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldFixedBaseZk
                                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                  (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                      (output out.1.2).2.2).preamble)
                                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                            (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                              adv)
                                                            fun p =>
                                                            (p.1,
                                                              CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                (output p.2).2.2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          CertiFri.P3.ByteLinkHybrid.hybridLoss c (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                                CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                          ∀ (s₀ : CertiFri.P3.Digest),
                                            have N :=
                                              CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                P.bounds.shards;
                                            have NT :=
                                              CertiFri.Exec.Stark.fixedRootQueriesZk
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              P.bounds.shards *
                                                CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                            have c := P.bounds.shards + 11;
                                            ∃ verifyM,
                                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                                  (CertiFri.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                      CertiFri.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                    (y : CertiFri.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesZkOf G
                                                                      (CertiFri.P3.Wire.encodeZkKey
                                                                        (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2.1
                                                                      (output out.1.2).2.2 =
                                                                    true) ∧
                                                              ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldFixedZk
                                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                  (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                      (output out.1.2).2.2).preamble)
                                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                            (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                              adv)
                                                            fun p =>
                                                            (p.1,
                                                              CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                (output p.2).2.2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          CertiFri.P3.ByteLinkHybrid.hybridLoss c (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                                CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                          CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                            ∀ (s₀ : CertiFri.P3.Digest),
                                              have N :=
                                                CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                  P.bounds.shards;
                                              have NT :=
                                                CertiFri.Exec.Stark.fixedRootQueriesZk
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                P.bounds.shards *
                                                  CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                              have c := P.bounds.shards + 11;
                                              ∃ verifyM,
                                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                                    (CertiFri.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys T)
                                                    (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv :
                                                      ByteArray →
                                                        CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                        CertiFri.Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                      (y : CertiFri.P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyBytesZkOf G
                                                                        (CertiFri.P3.Wire.encodeZkKey
                                                                          (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2.1
                                                                        (output out.1.2).2.2 =
                                                                      true) ∧
                                                                ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlainFixedZk
                                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                    (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                        (output out.1.2).2.2).preamble)
                                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                              (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                                adv)
                                                              fun p =>
                                                              (p.1,
                                                                CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                  (output p.2).2.2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                            CertiFri.P3.ByteLinkHybrid.hybridLoss c (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                                CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                          ∀ (s₀ : CertiFri.P3.Digest),
                                            have N :=
                                              CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                P.bounds.shards;
                                            have NT :=
                                              CertiFri.Exec.Stark.fixedRootQueriesZk
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              P.bounds.shards *
                                                CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                            have c := P.bounds.shards + 11;
                                            ∃ verifyM,
                                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                                  (CertiFri.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                      CertiFri.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                    (y : CertiFri.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesZkOf G
                                                                      (CertiFri.P3.Wire.encodeZkKey
                                                                        (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2.1
                                                                      (output out.1.2).2.2 =
                                                                    true) ∧
                                                              ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldLiftFixedZk
                                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                  (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                      (output out.1.2).2.2).preamble)
                                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                            (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                              adv)
                                                            fun p =>
                                                            (p.1,
                                                              CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                (output p.2).2.2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          CertiFri.P3.ByteLinkHybrid.hybridLoss c (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                                CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds
                                                sys =
                                              true →
                                            P.statementChecks = true →
                                              ∀ (s₀ : CertiFri.P3.Digest),
                                                have N :=
                                                  CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                    P.bounds.shards;
                                                have NT :=
                                                  CertiFri.Exec.Stark.fixedRootQueriesZk
                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                                have SQ :=
                                                  P.bounds.shards *
                                                    CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                                      32;
                                                have c := P.bounds.shards + 11;
                                                ∃ verifyM,
                                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                                      (CertiFri.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys T)
                                                      (NT + N) verifyM ∧
                                                    ∀ (A : Type)
                                                      (adv :
                                                        ByteArray →
                                                          CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                      (Q : ℕ),
                                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                          CertiFri.Oracle.OracleComp.prob
                                                              (fun out l =>
                                                                (∃ G,
                                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                        (y : CertiFri.P3.Digest),
                                                                        List.dlookup x l = some y → G x = y) ∧
                                                                      P.verifyBytesZkOf G
                                                                          (CertiFri.P3.Wire.encodeZkKey
                                                                            (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                          (output out.1.2).1 (output out.1.2).2.1
                                                                          (output out.1.2).2.2 =
                                                                        true) ∧
                                                                  ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntFixedZk
                                                                      CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                      P.bounds
                                                                      (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                          (output out.1.2).2.2).preamble)
                                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                                (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys
                                                                  T adv)
                                                                fun p =>
                                                                (p.1,
                                                                  CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                    (output p.2).2.2))
                                                              [] ≤
                                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                              CertiFri.P3.ByteLinkHybrid.hybridLoss c (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                                CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                          ∀ (s₀ : CertiFri.P3.Digest),
                                            have N :=
                                              CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                P.bounds.shards;
                                            have NT :=
                                              CertiFri.Exec.Stark.fixedRootQueriesZk
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              P.bounds.shards *
                                                CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                            have c := P.bounds.shards + 11;
                                            ∃ verifyM,
                                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                                  (CertiFri.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                      CertiFri.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                    (y : CertiFri.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesZkOf G
                                                                      (CertiFri.P3.Wire.encodeZkKey
                                                                        (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2.1
                                                                      (output out.1.2).2.2 =
                                                                    true) ∧
                                                              ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk
                                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                  (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                      (output out.1.2).2.2).preamble)
                                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                            (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                              adv)
                                                            fun p =>
                                                            (p.1,
                                                              CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                (output p.2).2.2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          CertiFri.P3.ByteLinkHybrid.hybridLoss c (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                                CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds
                                                sys =
                                              true →
                                            P.statementChecks = true →
                                              ∀ (s₀ : CertiFri.P3.Digest),
                                                have N :=
                                                  CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                    P.bounds.shards;
                                                have NT :=
                                                  CertiFri.Exec.Stark.fixedRootQueriesZk
                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                                have SQ :=
                                                  P.bounds.shards *
                                                    CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                                      32;
                                                have c := P.bounds.shards + 11;
                                                ∃ verifyM,
                                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                                      (CertiFri.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys T)
                                                      (NT + N) verifyM ∧
                                                    ∀ (A : Type)
                                                      (adv :
                                                        ByteArray →
                                                          CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                      (Q : ℕ),
                                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                          CertiFri.Oracle.OracleComp.prob
                                                              (fun out l =>
                                                                (∃ G,
                                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                        (y : CertiFri.P3.Digest),
                                                                        List.dlookup x l = some y → G x = y) ∧
                                                                      P.verifyBytesZkOf G
                                                                          (CertiFri.P3.Wire.encodeZkKey
                                                                            (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                          (output out.1.2).1 (output out.1.2).2.1
                                                                          (output out.1.2).2.2 =
                                                                        true) ∧
                                                                  ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntFixedBaseZk
                                                                      CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                      P.bounds
                                                                      (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                          (output out.1.2).2.2).preamble)
                                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                                (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys
                                                                  T adv)
                                                                fun p =>
                                                                (p.1,
                                                                  CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                    (output p.2).2.2))
                                                              [] ≤
                                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                              CertiFri.P3.ByteLinkHybrid.hybridLoss c (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                                CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                          CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                            ∀ (s₀ : CertiFri.P3.Digest),
                                              have N :=
                                                CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                  P.bounds.shards;
                                              have NT :=
                                                CertiFri.Exec.Stark.fixedRootQueriesZk
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                P.bounds.shards *
                                                  CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                              have c := P.bounds.shards + 11;
                                              ∃ verifyM,
                                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                                    (CertiFri.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys T)
                                                    (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv :
                                                      ByteArray →
                                                        CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                        CertiFri.Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                      (y : CertiFri.P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyBytesZkOf G
                                                                        (CertiFri.P3.Wire.encodeZkKey
                                                                          (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2.1
                                                                        (output out.1.2).2.2 =
                                                                      true) ∧
                                                                ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk
                                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                    CertiFri.P3.Goldilocks.toZMod P.bounds
                                                                    (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                        (output out.1.2).2.2).preamble)
                                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                              (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                                adv)
                                                              fun p =>
                                                              (p.1,
                                                                CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                  (output p.2).2.2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                            CertiFri.P3.ByteLinkHybrid.hybridLoss c (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_int_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                                CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds
                                                sys =
                                              true →
                                            P.statementChecks = true →
                                              CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                                ∀ (s₀ : CertiFri.P3.Digest),
                                                  have N :=
                                                    CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                      P.bounds.shards;
                                                  have NT :=
                                                    CertiFri.Exec.Stark.fixedRootQueriesZk
                                                      CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                                  have SQ :=
                                                    P.bounds.shards *
                                                      CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                                        32;
                                                  have c := P.bounds.shards + 11;
                                                  ∃ verifyM,
                                                    CertiFri.P3.ByteLink.ComputesByteVerifier
                                                        (CertiFri.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys T)
                                                        (NT + N) verifyM ∧
                                                      ∀ (A : Type)
                                                        (adv :
                                                          ByteArray →
                                                            CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                        (Q : ℕ),
                                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                            CertiFri.Oracle.OracleComp.prob
                                                                (fun out l =>
                                                                  (∃ G,
                                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                          (y : CertiFri.P3.Digest),
                                                                          List.dlookup x l = some y → G x = y) ∧
                                                                        P.verifyBytesZkOf G
                                                                            (CertiFri.P3.Wire.encodeZkKey
                                                                              (CertiFri.P3.KeygenZk.zkKeyWith k₀
                                                                                out.1.1))
                                                                            (output out.1.2).1 (output out.1.2).2.1
                                                                            (output out.1.2).2.2 =
                                                                          true) ∧
                                                                    ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk
                                                                        CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                        CertiFri.P3.Goldilocks.toZMod P.bounds
                                                                        (CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                            (output out.1.2).2.2).preamble)
                                                                (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                                  (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                                    sys T adv)
                                                                  fun p =>
                                                                  (p.1,
                                                                    CertiFri.P3.VerifyBytesZkSound.zkBatchOf
                                                                      (output p.2).2.2))
                                                                [] ≤
                                                              ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                  3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                    2 ^ 257 +
                                                                CertiFri.P3.ByteLinkHybrid.hybridLoss c (NT + N)
                                                                  (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_int_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_int_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : CertiFri.P3.Digest),
                                          have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T;
                                          have SQ :=
                                            CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                          ∃ verifyM,
                                            CertiFri.P3.ByteLink.ComputesByteVerifier
                                                (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    CertiFri.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                  (y : CertiFri.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyBytesZkSingleOf G
                                                                    (CertiFri.P3.Wire.encodeZkKey
                                                                      (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldFixedBaseZk
                                                                CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                          (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : CertiFri.P3.Digest),
                                          have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T;
                                          have SQ :=
                                            CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                          ∃ verifyM,
                                            CertiFri.P3.ByteLink.ComputesByteVerifier
                                                (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    CertiFri.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                  (y : CertiFri.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyBytesZkSingleOf G
                                                                    (CertiFri.P3.Wire.encodeZkKey
                                                                      (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldFixedZk
                                                                CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                          (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                          ∀ (s₀ : CertiFri.P3.Digest),
                                            have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                            have NT :=
                                              CertiFri.Exec.Stark.fixedRootQueriesZk
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                            ∃ verifyM,
                                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                                  (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray),
                                                      CertiFri.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                    (y : CertiFri.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesZkSingleOf G
                                                                      (CertiFri.P3.Wire.encodeZkKey
                                                                        (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2 =
                                                                    true) ∧
                                                              ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlainFixedZk
                                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                  (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                    (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                      (output out.1.2).1 (output out.1.2).2)))
                                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                            (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                              adv)
                                                            fun p =>
                                                            (p.1,
                                                              CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                (output p.2).1 (output p.2).2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : CertiFri.P3.Digest),
                                          have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T;
                                          have SQ :=
                                            CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                          ∃ verifyM,
                                            CertiFri.P3.ByteLink.ComputesByteVerifier
                                                (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    CertiFri.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                  (y : CertiFri.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyBytesZkSingleOf G
                                                                    (CertiFri.P3.Wire.encodeZkKey
                                                                      (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldLiftFixedZk
                                                                CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                          (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds
                                              sys =
                                            true →
                                          P.statementChecks = true →
                                            ∀ (s₀ : CertiFri.P3.Digest),
                                              have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                              have NT :=
                                                CertiFri.Exec.Stark.fixedRootQueriesZk
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                              ∃ verifyM,
                                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                                    (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys
                                                      T)
                                                    (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv :
                                                      ByteArray →
                                                        CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray),
                                                        CertiFri.Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                      (y : CertiFri.P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyBytesZkSingleOf G
                                                                        (CertiFri.P3.Wire.encodeZkKey
                                                                          (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2 =
                                                                      true) ∧
                                                                ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntFixedZk
                                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                    (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                      (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                        (output out.1.2).1 (output out.1.2).2)))
                                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                              (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                                adv)
                                                              fun p =>
                                                              (p.1,
                                                                CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                  (output p.2).1 (output p.2).2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                            CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : CertiFri.P3.Digest),
                                          have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T;
                                          have SQ :=
                                            CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                          ∃ verifyM,
                                            CertiFri.P3.ByteLink.ComputesByteVerifier
                                                (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    CertiFri.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                  (y : CertiFri.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyBytesZkSingleOf G
                                                                    (CertiFri.P3.Wire.encodeZkKey
                                                                      (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk
                                                                CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                          (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds
                                              sys =
                                            true →
                                          P.statementChecks = true →
                                            ∀ (s₀ : CertiFri.P3.Digest),
                                              have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                              have NT :=
                                                CertiFri.Exec.Stark.fixedRootQueriesZk
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                              ∃ verifyM,
                                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                                    (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys
                                                      T)
                                                    (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv :
                                                      ByteArray →
                                                        CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray),
                                                        CertiFri.Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                      (y : CertiFri.P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyBytesZkSingleOf G
                                                                        (CertiFri.P3.Wire.encodeZkKey
                                                                          (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2 =
                                                                      true) ∧
                                                                ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntFixedBaseZk
                                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                    (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                      (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                        (output out.1.2).1 (output out.1.2).2)))
                                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                              (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                                adv)
                                                              fun p =>
                                                              (p.1,
                                                                CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                  (output p.2).1 (output p.2).2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                            CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                          ∀ (s₀ : CertiFri.P3.Digest),
                                            have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                            have NT :=
                                              CertiFri.Exec.Stark.fixedRootQueriesZk
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                            ∃ verifyM,
                                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                                  (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray),
                                                      CertiFri.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                    (y : CertiFri.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesZkSingleOf G
                                                                      (CertiFri.P3.Wire.encodeZkKey
                                                                        (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2 =
                                                                    true) ∧
                                                              ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk
                                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                  CertiFri.P3.Goldilocks.toZMod P.bounds
                                                                  (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                    (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                      (output out.1.2).1 (output out.1.2).2)))
                                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                            (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                              adv)
                                                            fun p =>
                                                            (p.1,
                                                              CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                (output p.2).1 (output p.2).2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq

/-- info: @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds
                                              sys =
                                            true →
                                          P.statementChecks = true →
                                            CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                              ∀ (s₀ : CertiFri.P3.Digest),
                                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                have NT :=
                                                  CertiFri.Exec.Stark.fixedRootQueriesZk
                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                                have SQ :=
                                                  CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                ∃ verifyM,
                                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                                      (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀
                                                        sys T)
                                                      (NT + N) verifyM ∧
                                                    ∀ (A : Type)
                                                      (adv :
                                                        ByteArray →
                                                          CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                      (Q : ℕ),
                                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                        ∀ (output : A → ByteArray × ByteArray),
                                                          CertiFri.Oracle.OracleComp.prob
                                                              (fun out l =>
                                                                (∃ G,
                                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                        (y : CertiFri.P3.Digest),
                                                                        List.dlookup x l = some y → G x = y) ∧
                                                                      P.verifyBytesZkSingleOf G
                                                                          (CertiFri.P3.Wire.encodeZkKey
                                                                            (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                          (output out.1.2).1 (output out.1.2).2 =
                                                                        true) ∧
                                                                  ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk
                                                                      CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                      CertiFri.P3.Goldilocks.toZMod P.bounds
                                                                      (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                        (CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                          (output out.1.2).1 (output out.1.2).2)))
                                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                                (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys
                                                                  T adv)
                                                                fun p =>
                                                                (p.1,
                                                                  CertiFri.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                    (output p.2).1 (output p.2).2))
                                                              [] ≤
                                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                  2 ^ 257 +
                                                              CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_preset_sq

/-- info: 'CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fieldLift_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                have SQ := CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                    ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      adv.QueryBound Q →
                                        ∀ (output : A → ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                          (output out.1).2 =
                                                        true) ∧
                                                  ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldLiftZk
                                                      CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds
                                                      (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                        (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                          key.compactShape (output out.1).1 (output out.1).2)))
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                CertiFri.P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                  (output a).1 (output a).2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              CertiFri.P3.ByteLinkHybrid.hybridLoss 12 N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fieldLift_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fieldLift_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fieldLift_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_preset_sq : ∀ {P : CertiFri.Stark.Profile}
  {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys =
                                  true →
                                P.statementChecks = true →
                                  ∀ (s₀ : CertiFri.P3.Digest),
                                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                    have SQ := CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                    ∃ verifyM,
                                      CertiFri.P3.ByteLink.ComputesByteVerifier
                                          (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                        ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                          (Q : ℕ),
                                          adv.QueryBound Q →
                                            ∀ (output : A → ByteArray × ByteArray),
                                              CertiFri.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                            (y : CertiFri.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                              (output out.1).2 =
                                                            true) ∧
                                                      ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntZk
                                                          CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds
                                                          (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                            (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                              key.compactShape (output out.1).1 (output out.1).2)))
                                                  (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                    CertiFri.P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                      (output a).1 (output a).2)
                                                  [] ≤
                                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                    3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  CertiFri.P3.ByteLinkHybrid.hybridLoss 12 N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_field_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                have SQ := CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                    ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      adv.QueryBound Q →
                                        ∀ (output : A → ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                          (output out.1).2 =
                                                        true) ∧
                                                  ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldLiftBaseZk
                                                      CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds
                                                      (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                        (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                          key.compactShape (output out.1).1 (output out.1).2)))
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                CertiFri.P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                  (output a).1 (output a).2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              CertiFri.P3.ByteLinkHybrid.hybridLoss 12 N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_field_base_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_field_base_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys =
                                  true →
                                P.statementChecks = true →
                                  ∀ (s₀ : CertiFri.P3.Digest),
                                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                    have SQ := CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                    ∃ verifyM,
                                      CertiFri.P3.ByteLink.ComputesByteVerifier
                                          (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                        ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                          (Q : ℕ),
                                          adv.QueryBound Q →
                                            ∀ (output : A → ByteArray × ByteArray),
                                              CertiFri.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                            (y : CertiFri.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                              (output out.1).2 =
                                                            true) ∧
                                                      ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntBaseZk
                                                          CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds
                                                          (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                            (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                              key.compactShape (output out.1).1 (output out.1).2)))
                                                  (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                    CertiFri.P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                      (output a).1 (output a).2)
                                                  [] ≤
                                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                    3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  CertiFri.P3.ByteLinkHybrid.hybridLoss 12 N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_base_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_base_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_field_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : CertiFri.P3.Digest),
                                  have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                  have SQ := CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    CertiFri.P3.ByteLink.ComputesByteVerifier
                                        (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                      ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                            (output out.1).2 =
                                                          true) ∧
                                                    ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlainBaseZk
                                                        CertiFri.P3.GoldilocksExt3.starkModel sys
                                                        CertiFri.P3.Goldilocks.toZMod P.bounds
                                                        (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                          (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                            key.compactShape (output out.1).1 (output out.1).2)))
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  CertiFri.P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                    (output a).1 (output a).2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                CertiFri.P3.ByteLinkHybrid.hybridLoss 12 N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_field_base_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_field_base_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_int_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * CertiFri.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * CertiFri.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                    CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                3 * CertiFri.P3.Goldilocks.order ^ 3 →
                              CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys =
                                  true →
                                P.statementChecks = true →
                                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                    ∀ (s₀ : CertiFri.P3.Digest),
                                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                      have SQ := CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      ∃ verifyM,
                                        CertiFri.P3.ByteLink.ComputesByteVerifier
                                            (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                          ∀ (A : Type)
                                            (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) (Q : ℕ),
                                            adv.QueryBound Q →
                                              ∀ (output : A → ByteArray × ByteArray),
                                                CertiFri.Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                              (y : CertiFri.P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                                (output out.1).2 =
                                                              true) ∧
                                                        ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntPlainBaseZk
                                                            CertiFri.P3.GoldilocksExt3.starkModel sys
                                                            CertiFri.P3.Goldilocks.toZMod P.bounds
                                                            (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                              (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                key.compactShape (output out.1).1 (output out.1).2)))
                                                    (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                      CertiFri.P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                        (output a).1 (output a).2)
                                                    [] ≤
                                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                      3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                    CertiFri.P3.ByteLinkHybrid.hybridLoss 12 N Q -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_int_base_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_int_base_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : CertiFri.P3.Digest),
                                          have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T;
                                          have SQ :=
                                            CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                          ∃ verifyM,
                                            CertiFri.P3.ByteLink.ComputesByteVerifier
                                                (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    CertiFri.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                  (y : CertiFri.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyCompactZkBytesOf G
                                                                    (CertiFri.P3.Wire.encodeZkKey
                                                                      (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldFixedZk
                                                                CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                    (CertiFri.P3.KeygenZk.zkKeyWith k₀
                                                                        default).compactShape
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                          (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                              (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                          ∀ (s₀ : CertiFri.P3.Digest),
                                            have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                            have NT :=
                                              CertiFri.Exec.Stark.fixedRootQueriesZk
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                            ∃ verifyM,
                                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                                  (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray),
                                                      CertiFri.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                    (y : CertiFri.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyCompactZkBytesOf G
                                                                      (CertiFri.P3.Wire.encodeZkKey
                                                                        (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2 =
                                                                    true) ∧
                                                              ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlainFixedZk
                                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                  (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                    (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                      (CertiFri.P3.KeygenZk.zkKeyWith k₀
                                                                          default).compactShape
                                                                      (output out.1.2).1 (output out.1.2).2)))
                                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                            (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                              adv)
                                                            fun p =>
                                                            (p.1,
                                                              CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                (output p.2).1 (output p.2).2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : CertiFri.P3.Digest),
                                          have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T;
                                          have SQ :=
                                            CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                          ∃ verifyM,
                                            CertiFri.P3.ByteLink.ComputesByteVerifier
                                                (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    CertiFri.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                  (y : CertiFri.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyCompactZkBytesOf G
                                                                    (CertiFri.P3.Wire.encodeZkKey
                                                                      (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldFixedBaseZk
                                                                CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                    (CertiFri.P3.KeygenZk.zkKeyWith k₀
                                                                        default).compactShape
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                          (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                              (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_base_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_base_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : CertiFri.P3.Digest),
                                          have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T;
                                          have SQ :=
                                            CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                          ∃ verifyM,
                                            CertiFri.P3.ByteLink.ComputesByteVerifier
                                                (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    CertiFri.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                  (y : CertiFri.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyCompactZkBytesOf G
                                                                    (CertiFri.P3.Wire.encodeZkKey
                                                                      (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldLiftFixedZk
                                                                CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                    (CertiFri.P3.KeygenZk.zkKeyWith k₀
                                                                        default).compactShape
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                          (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                              (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds
                                              sys =
                                            true →
                                          P.statementChecks = true →
                                            ∀ (s₀ : CertiFri.P3.Digest),
                                              have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                              have NT :=
                                                CertiFri.Exec.Stark.fixedRootQueriesZk
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                              ∃ verifyM,
                                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                                    (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys
                                                      T)
                                                    (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv :
                                                      ByteArray →
                                                        CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray),
                                                        CertiFri.Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                      (y : CertiFri.P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyCompactZkBytesOf G
                                                                        (CertiFri.P3.Wire.encodeZkKey
                                                                          (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2 =
                                                                      true) ∧
                                                                ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntFixedZk
                                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                    (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                      (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                        (CertiFri.P3.KeygenZk.zkKeyWith k₀
                                                                            default).compactShape
                                                                        (output out.1.2).1 (output out.1.2).2)))
                                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                              (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                                adv)
                                                              fun p =>
                                                              (p.1,
                                                                CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                  (CertiFri.P3.KeygenZk.zkKeyWith k₀
                                                                      default).compactShape
                                                                  (output p.2).1 (output p.2).2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                            CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : CertiFri.P3.Digest),
                                          have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            CertiFri.Exec.Stark.fixedRootQueriesZk CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T;
                                          have SQ :=
                                            CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                          ∃ verifyM,
                                            CertiFri.P3.ByteLink.ComputesByteVerifier
                                                (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    CertiFri.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                  (y : CertiFri.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyCompactZkBytesOf G
                                                                    (CertiFri.P3.Wire.encodeZkKey
                                                                      (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk
                                                                CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                    (CertiFri.P3.KeygenZk.zkKeyWith k₀
                                                                        default).compactShape
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                          (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                              (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_base_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_base_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds
                                              sys =
                                            true →
                                          P.statementChecks = true →
                                            ∀ (s₀ : CertiFri.P3.Digest),
                                              have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                              have NT :=
                                                CertiFri.Exec.Stark.fixedRootQueriesZk
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                              ∃ verifyM,
                                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                                    (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys
                                                      T)
                                                    (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv :
                                                      ByteArray →
                                                        CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray),
                                                        CertiFri.Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                      (y : CertiFri.P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyCompactZkBytesOf G
                                                                        (CertiFri.P3.Wire.encodeZkKey
                                                                          (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2 =
                                                                      true) ∧
                                                                ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntFixedBaseZk
                                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                    (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                      (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                        (CertiFri.P3.KeygenZk.zkKeyWith k₀
                                                                            default).compactShape
                                                                        (output out.1.2).1 (output out.1.2).2)))
                                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                              (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                                adv)
                                                              fun p =>
                                                              (p.1,
                                                                CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                  (CertiFri.P3.KeygenZk.zkKeyWith k₀
                                                                      default).compactShape
                                                                  (output p.2).1 (output p.2).2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                            CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_base_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_base_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                          ∀ (s₀ : CertiFri.P3.Digest),
                                            have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                            have NT :=
                                              CertiFri.Exec.Stark.fixedRootQueriesZk
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                            ∃ verifyM,
                                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                                  (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray),
                                                      CertiFri.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                    (y : CertiFri.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyCompactZkBytesOf G
                                                                      (CertiFri.P3.Wire.encodeZkKey
                                                                        (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2 =
                                                                    true) ∧
                                                              ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk
                                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                  CertiFri.P3.Goldilocks.toZMod P.bounds
                                                                  (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                    (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                      (CertiFri.P3.KeygenZk.zkKeyWith k₀
                                                                          default).compactShape
                                                                      (output out.1.2).1 (output out.1.2).2)))
                                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                            (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T
                                                              adv)
                                                            fun p =>
                                                            (p.1,
                                                              CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                (output p.2).1 (output p.2).2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_preset_sq

/-- info: @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.ZkKey}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (CertiFri.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            CertiFri.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : CertiFri.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              CertiFri.Stark.Admissible.boundsMax sys P.bounds < CertiFri.P3.Goldilocks.order →
                                4 * 2 ^ 128 * (pr.L * (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * CertiFri.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            CertiFri.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (CertiFri.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * CertiFri.Exec.Stark.zetaBoundZkMasked sys +
                                              CertiFri.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * CertiFri.P3.Goldilocks.order ^ 3 →
                                        CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds
                                              sys =
                                            true →
                                          P.statementChecks = true →
                                            CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                              ∀ (s₀ : CertiFri.P3.Digest),
                                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                have NT :=
                                                  CertiFri.Exec.Stark.fixedRootQueriesZk
                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                                have SQ :=
                                                  CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                ∃ verifyM,
                                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                                      (CertiFri.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀
                                                        sys T)
                                                      (NT + N) verifyM ∧
                                                    ∀ (A : Type)
                                                      (adv :
                                                        ByteArray →
                                                          CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                      (Q : ℕ),
                                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                        ∀ (output : A → ByteArray × ByteArray),
                                                          CertiFri.Oracle.OracleComp.prob
                                                              (fun out l =>
                                                                (∃ G,
                                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                                        (y : CertiFri.P3.Digest),
                                                                        List.dlookup x l = some y → G x = y) ∧
                                                                      P.verifyCompactZkBytesOf G
                                                                          (CertiFri.P3.Wire.encodeZkKey
                                                                            (CertiFri.P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                          (output out.1.2).1 (output out.1.2).2 =
                                                                        true) ∧
                                                                  ¬CertiFri.Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk
                                                                      CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                                      CertiFri.P3.Goldilocks.toZMod P.bounds
                                                                      (CertiFri.Exec.Stark.SAttemptPrunedZk.preamble
                                                                        (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                          (CertiFri.P3.KeygenZk.zkKeyWith k₀
                                                                              default).compactShape
                                                                          (output out.1.2).1 (output out.1.2).2)))
                                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                                (CertiFri.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys
                                                                  T adv)
                                                                fun p =>
                                                                (p.1,
                                                                  CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                                                                    (CertiFri.P3.KeygenZk.zkKeyWith k₀
                                                                        default).compactShape
                                                                    (output p.2).1 (output p.2).2))
                                                              [] ≤
                                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                  2 ^ 257 +
                                                              CertiFri.P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q) -/
#guard_msgs in
#check @CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq

/-- info: 'CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq

/-- info: structure CertiFri.P3.GoldilocksExt3.ZkPreset : Type
number of parameters: 0
fields:
  CertiFri.P3.GoldilocksExt3.ZkPreset.fri : CertiFri.FriParams
  CertiFri.P3.GoldilocksExt3.ZkPreset.θ : ℝ
  CertiFri.P3.GoldilocksExt3.ZkPreset.L : ℕ
  CertiFri.P3.GoldilocksExt3.ZkPreset.lb_pos : 1 ≤ self.fri.logBlowup
  CertiFri.P3.GoldilocksExt3.ZkPreset.lb_le : self.fri.logBlowup ≤ 30
  CertiFri.P3.GoldilocksExt3.ZkPreset.commitPow : self.fri.commitPowBits = 0
  CertiFri.P3.GoldilocksExt3.ZkPreset.queryPow : self.fri.queryPowBits ≤ 32
  CertiFri.P3.GoldilocksExt3.ZkPreset.arity : 1 < self.fri.maxLogArity
  CertiFri.P3.GoldilocksExt3.ZkPreset.θ_pos : 0 < self.θ
  CertiFri.P3.GoldilocksExt3.ZkPreset.θ_le_one : self.θ ≤ 1
  CertiFri.P3.GoldilocksExt3.ZkPreset.gap : (1 / 2) ^ self.fri.logBlowup < self.θ ^ 2
  CertiFri.P3.GoldilocksExt3.ZkPreset.list : (self.θ - (1 / 2) ^ self.fri.logBlowup) /
        (self.θ ^ 2 - (1 / 2) ^ self.fri.logBlowup) <
      ↑self.L + 1
  CertiFri.P3.GoldilocksExt3.ZkPreset.agree : 1 < self.θ * 2 ^ self.fri.logBlowup
  CertiFri.P3.GoldilocksExt3.ZkPreset.rbr : ∀ {D : Type} (sys : CertiFri.Stark.System CertiFri.P3.Goldilocks D),
      sys.fri = self.fri →
        ∀ (hcap : 0 < sys.fri.maxLogArity),
          sys.maxLogDegree + 1 + self.fri.logBlowup ≤ 31 →
            ∀ (prm : CertiFri.Stark.HidingParams)
              (v :
                CertiFri.Exec.Stark.ShardView CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 D CertiFri.P3.Fp3Model)
              (hs : CertiFri.Exec.Stark.SupportedZk CertiFri.P3.GoldilocksExt3.starkModel sys prm v),
              CertiFri.Oracle.RbrSound ((hs.paramsMulti hcap).rounds + 2)
                (CertiFri.PcsRbr.grindDoomed
                  (CertiFri.Exec.powBitsMulti sys.fri
                    (CertiFri.Fri.scheduleOfShape sys.fri
                      (CertiFri.Exec.Stark.ShardView.shapeZk CertiFri.P3.GoldilocksExt3.starkModel sys prm v)))
                  (CertiFri.PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
                    (CertiFri.Exec.Stark.starkTensorCoordMultiZk CertiFri.P3.GoldilocksExt3.starkModel sys prm hs hcap)
                    self.θ (hs.paramsMulti hcap).queries))
                fun x => 3 / 4 / 2 ^ 128
constructor:
  CertiFri.P3.GoldilocksExt3.ZkPreset.mk (fri : CertiFri.FriParams) (θ : ℝ) (L : ℕ) (lb_pos : 1 ≤ fri.logBlowup)
    (lb_le : fri.logBlowup ≤ 30) (commitPow : fri.commitPowBits = 0) (queryPow : fri.queryPowBits ≤ 32)
    (arity : 1 < fri.maxLogArity) (θ_pos : 0 < θ) (θ_le_one : θ ≤ 1) (gap : (1 / 2) ^ fri.logBlowup < θ ^ 2)
    (list : (θ - (1 / 2) ^ fri.logBlowup) / (θ ^ 2 - (1 / 2) ^ fri.logBlowup) < ↑L + 1)
    (agree : 1 < θ * 2 ^ fri.logBlowup)
    (rbr :
      ∀ {D : Type} (sys : CertiFri.Stark.System CertiFri.P3.Goldilocks D),
        sys.fri = fri →
          ∀ (hcap : 0 < sys.fri.maxLogArity),
            sys.maxLogDegree + 1 + fri.logBlowup ≤ 31 →
              ∀ (prm : CertiFri.Stark.HidingParams)
                (v :
                  CertiFri.Exec.Stark.ShardView CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3 D
                    CertiFri.P3.Fp3Model)
                (hs : CertiFri.Exec.Stark.SupportedZk CertiFri.P3.GoldilocksExt3.starkModel sys prm v),
                CertiFri.Oracle.RbrSound ((hs.paramsMulti hcap).rounds + 2)
                  (CertiFri.PcsRbr.grindDoomed
                    (CertiFri.Exec.powBitsMulti sys.fri
                      (CertiFri.Fri.scheduleOfShape sys.fri
                        (CertiFri.Exec.Stark.ShardView.shapeZk CertiFri.P3.GoldilocksExt3.starkModel sys prm v)))
                    (CertiFri.PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
                      (CertiFri.Exec.Stark.starkTensorCoordMultiZk CertiFri.P3.GoldilocksExt3.starkModel sys prm hs
                        hcap)
                      θ (hs.paramsMulti hcap).queries))
                  fun x => 3 / 4 / 2 ^ 128) :
    CertiFri.P3.GoldilocksExt3.ZkPreset -/
#guard_msgs in
#print CertiFri.P3.GoldilocksExt3.ZkPreset

/-! ## The statements -/

/-- info: def CertiFri.Exec.Stark.ZerosZk : {F EF D K : Type} →
  [inst : CertiFri.FieldOps F] →
    [inst_1 : CertiFri.FieldOps EF] →
      [inst_2 : CertiFri.TwoAdicOps F] →
        [inst_3 : CertiFri.ExtensionOps F EF] →
          [inst_4 : Field K] →
            [inst_5 : Inhabited D] →
              CertiFri.Exec.Stark.StarkModel F EF K →
                (sys : CertiFri.Stark.System F D) →
                  (hdr : CertiFri.Stark.ShardHeader F D) →
                    CertiFri.Exec.Stark.ShardTuple sys hdr.active CertiFri.Exec.Stark.w12 K →
                      K → K → K → Array K → Prop :=
fun {F EF D K} [CertiFri.FieldOps F] [CertiFri.FieldOps EF] [CertiFri.TwoAdicOps F] [CertiFri.ExtensionOps F EF]
    [Field K] [Inhabited D] M sys hdr V β γ acc0 accs =>
  ∀ (i : Fin (CertiFri.Stark.activeIndices hdr.active).length),
    ∀ r < 2 ^ hdr.logDegrees.getD (↑i) 0,
      ∀ z ∈ (sys.circuits.getD (CertiFri.Stark.activeIndices hdr.active)[i] default).graph.zeros,
        (CertiFri.Stark.Model.sweep M.base.toModel
                (sys.circuits.getD (CertiFri.Stark.activeIndices hdr.active)[i] default).graph.nodes
                (CertiFri.Stark.Model.pointRow (sys.circuits.getD (CertiFri.Stark.activeIndices hdr.active)[i] default)
                  (2 ^ hdr.logDegrees.getD (↑i) 0) (M.gen (hdr.logDegrees.getD (↑i) 0))
                  (CertiFri.Exec.Stark.colsOfTuple
                    (sys.circuits.getD (CertiFri.Stark.activeIndices hdr.active)[i] default) 0 (V i))
                  (CertiFri.Exec.Stark.shardPublics M β γ acc0 accs ↑i) (M.gen (hdr.logDegrees.getD (↑i) 0) ^ r))).getD
            z 0 =
          0 -/
#guard_msgs in
#print CertiFri.Exec.Stark.ZerosZk

/-- info: def CertiFri.Exec.Stark.FixedZk : {F EF D K : Type} →
  [inst : CertiFri.FieldOps F] →
    [inst_1 : CertiFri.FieldOps EF] →
      [inst_2 : CertiFri.TwoAdicOps F] →
        [inst_3 : CertiFri.ExtensionOps F EF] →
          [inst_4 : Field K] →
            [inst_5 : Inhabited D] →
              CertiFri.Exec.Stark.StarkModel F EF K →
                (sys : CertiFri.Stark.System F D) →
                  CertiFri.Exec.Stark.FixedTrace F →
                    (hdr : CertiFri.Stark.ShardHeader F D) →
                      CertiFri.Exec.Stark.ShardTuple sys hdr.active CertiFri.Exec.Stark.w12 K → Prop :=
fun {F EF D K} [CertiFri.FieldOps F] [CertiFri.FieldOps EF] [CertiFri.TwoAdicOps F] [CertiFri.ExtensionOps F EF]
    [Field K] [Inhabited D] M sys T hdr V =>
  ∀ (i : Fin (CertiFri.Stark.activeIndices hdr.active).length),
    (sys.preprocessedIndices.getD (CertiFri.Stark.activeIndices hdr.active)[i] none).isSome = true →
      ∀ (j : Fin (CertiFri.Exec.Stark.w12 (sys.circuits.getD (CertiFri.Stark.activeIndices hdr.active)[i] default))),
        ↑j < (sys.circuits.getD (CertiFri.Stark.activeIndices hdr.active)[i] default).preprocessedWidth →
          V i j = CertiFri.Exec.Stark.fixedInterp M T (CertiFri.Stark.activeIndices hdr.active)[i] ↑j -/
#guard_msgs in
#print CertiFri.Exec.Stark.FixedZk

