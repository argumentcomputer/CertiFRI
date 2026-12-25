import CryptixProofs.CertiFRI.P3.VerifyCompactZkBytesPreset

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

example : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.ultra.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk ∧
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.ultra.θ = 37 / 128 ∧
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.ultra.L = 10 :=
  ⟨rfl, rfl, rfl⟩

example :
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.balanced.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced ∧
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.balanced.θ = 77 / 256 ∧
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.balanced.L = 8 :=
  ⟨rfl, rfl, rfl⟩

example : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.fast.fri = Cryptix.CertiFRI.FriParams.compact400KBFast ∧
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.fast.θ = 79 / 256 ∧
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.fast.L = 8 :=
  ⟨rfl, rfl, rfl⟩

example : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.ultraLb5.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZkLb5 ∧
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.ultraLb5.θ = 27 / 128 ∧
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.ultraLb5.L = 13 :=
  ⟨rfl, rfl, rfl⟩

example :
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.balancedLb5.fri = Cryptix.CertiFRI.FriParams.compact400KBBalancedLb5 ∧
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.balancedLb5.θ = 109 / 512 ∧
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.balancedLb5.L = 12 :=
  ⟨rfl, rfl, rfl⟩

example : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.fastLb5.fri = Cryptix.CertiFRI.FriParams.compact400KBFastLb5 ∧
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.fastLb5.θ = 109 / 512 ∧
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.fastLb5.L = 12 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Instantiation at `compact400KBBalanced`, `compact400KBFast` and the `logBlowup = 5` presets -/

example := @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.balanced)
example := @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.fast)
example := @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.ultraLb5)
example := @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.balancedLb5)
example := @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.fastLb5)
example := @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.balanced)
example := @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.fast)
example := @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.ultraLb5)
example := @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.balancedLb5)
example := @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.fastLb5)
example := @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.balanced)
example := @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.fast)
example := @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.ultraLb5)
example := @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.balancedLb5)
example := @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq
  (pr := Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.fastLb5)

/-! ## Signatures and axioms -/

/-- info: Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.multiArity : ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset)
  {P : Cryptix.CertiFRI.Stark.Profile}, P.fri = pr.fri → P.multiArity = true -/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.multiArity

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.multiArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.multiArity

/-- info: Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.heights : ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset) {D : Type}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks D},
  sys.fri = pr.fri →
    sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 →
      sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity Cryptix.CertiFRI.P3.Goldilocks ∧
        1 < pr.θ * 2 ^ sys.fri.logBlowup -/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.heights

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.heights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.heights

/--
info: @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq : ∀
  {D S : Type} [inst : Inhabited D] [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ}
  (B : Cryptix.CertiFRI.Exec.Stark.Bounds) (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset) (s₀ : D)
  (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks D),
  sys.fri = pr.fri →
    ∀ (prm : Cryptix.CertiFRI.Stark.HidingParams) {sw : ℕ} (ι : S → Vector Cryptix.CertiFRI.P3.Fp3Model sw),
      (∀ c ∈ sys.circuits, c.LookupsPlain) →
        sys.FixedOk →
          sys.HeightOk →
            sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 →
              B.shards = 1 →
                ∀ {N : ℕ},
                  Cryptix.CertiFRI.Exec.Stark.BoundsLE sys B N →
                    N < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys B)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys B *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys B)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              32 ≤ fslots →
                                pr.fri.numQueries + 1 ≤ slots →
                                  32 ≤ width →
                                    ∀ (hcap : 0 < sys.fri.maxLogArity) {A : Type}
                                      {adv :
                                        Cryptix.CertiFRI.Oracle.OracleComp
                                          (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                            Cryptix.CertiFRI.P3.GoldilocksExt3 D Cryptix.CertiFRI.P3.Fp3Model fslots
                                            slots width)
                                          A}
                                      {Q Qs : ℕ},
                                      adv.QueryBound Q →
                                        Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn
                                            Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                                          ∀
                                            (attempt :
                                              A →
                                                Cryptix.CertiFRI.Exec.Stark.BAttemptPrunedZk
                                                  Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 D
                                                  S),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  ∃ f,
                                                    (∀
                                                        (x :
                                                          Cryptix.CertiFRI.Oracle.SpongeQuery
                                                            (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg
                                                              Cryptix.CertiFRI.P3.Goldilocks
                                                              Cryptix.CertiFRI.P3.GoldilocksExt3 D)
                                                            D
                                                            (Cryptix.CertiFRI.Oracle.HashQuery
                                                              Cryptix.CertiFRI.P3.Fp3Model D))
                                                        (y :
                                                          Cryptix.CertiFRI.Exec.Stark.STAnsSponge
                                                            Cryptix.CertiFRI.P3.Goldilocks
                                                            Cryptix.CertiFRI.P3.GoldilocksExt3 D
                                                            Cryptix.CertiFRI.P3.Fp3Model fslots slots width x),
                                                        List.dlookup x l = some y → f x = y) ∧
                                                      Cryptix.CertiFRI.Exec.Stark.batchTensorMultiArityPrunedSpongeAcceptsZk
                                                            s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys prm ι f
                                                            (attempt out.1) =
                                                          true ∧
                                                        Cryptix.CertiFRI.Exec.Stark.BatchCoveredZk B (attempt out.1) ∧
                                                          Cryptix.CertiFRI.Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk
                                                            s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys prm
                                                            pr.θ sw l f (attempt out.1))
                                                (Cryptix.CertiFRI.Exec.Stark.batchExperimentTensorMultiStarkPrunedSpongeZk
                                                  s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys prm ι hcap B adv
                                                  attempt)
                                                [] ≤
                                              ↑(Qs +
                                                      B.shards *
                                                        Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys B 32) *
                                                  (3 / 4 / 2 ^ 128) +
                                                3 *
                                                    ↑(Q +
                                                          B.shards *
                                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys B
                                                              32) ^
                                                      2 /
                                                  (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq

/--
info: @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq : ∀ {D S : Type}
  [inst : Inhabited D] [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ}
  (B : Cryptix.CertiFRI.Exec.Stark.Bounds) (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset) (s₀ : D)
  (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks D),
  sys.fri = pr.fri →
    ∀ (prm : Cryptix.CertiFRI.Stark.HidingParams) {sw : ℕ} (ι : S → Vector Cryptix.CertiFRI.P3.Fp3Model sw),
      (∀ c ∈ sys.circuits, c.LookupsPlain) →
        sys.FixedOk →
          sys.HeightOk →
            sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 →
              ∀ {N : ℕ},
                Cryptix.CertiFRI.Exec.Stark.BoundsLE sys B N →
                  N < Cryptix.CertiFRI.P3.Goldilocks.order →
                    4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys B)) ≤
                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (pr.L *
                              (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys B *
                                Cryptix.CertiFRI.Exec.Stark.lenBound sys B)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                  Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            32 ≤ fslots →
                              pr.fri.numQueries + 1 ≤ slots →
                                32 ≤ width →
                                  ∀ (hcap : 0 < sys.fri.maxLogArity) {A : Type}
                                    {adv :
                                      Cryptix.CertiFRI.Oracle.OracleComp
                                        (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                          Cryptix.CertiFRI.P3.GoldilocksExt3 D Cryptix.CertiFRI.P3.Fp3Model fslots slots
                                          width)
                                        A}
                                    {Q Qs : ℕ},
                                    adv.QueryBound Q →
                                      Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn
                                          Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                                        ∀
                                          (attempt :
                                            A →
                                              Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk
                                                Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 D S),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                ∃ f,
                                                  (∀
                                                      (x :
                                                        Cryptix.CertiFRI.Oracle.SpongeQuery
                                                          (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg
                                                            Cryptix.CertiFRI.P3.Goldilocks
                                                            Cryptix.CertiFRI.P3.GoldilocksExt3 D)
                                                          D
                                                          (Cryptix.CertiFRI.Oracle.HashQuery
                                                            Cryptix.CertiFRI.P3.Fp3Model D))
                                                      (y :
                                                        Cryptix.CertiFRI.Exec.Stark.STAnsSponge
                                                          Cryptix.CertiFRI.P3.Goldilocks
                                                          Cryptix.CertiFRI.P3.GoldilocksExt3 D
                                                          Cryptix.CertiFRI.P3.Fp3Model fslots slots width x),
                                                      List.dlookup x l = some y → f x = y) ∧
                                                    Cryptix.CertiFRI.Exec.Stark.verifyTensorMultiArityPrunedSpongeAcceptsZk
                                                          s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys prm ι f
                                                          (attempt out.1) =
                                                        true ∧
                                                      Cryptix.CertiFRI.Exec.Stark.SingleCoveredZk B (attempt out.1) ∧
                                                        Cryptix.CertiFRI.Exec.Stark.SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk
                                                          s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys prm pr.θ
                                                          sw l f (attempt out.1))
                                              (Cryptix.CertiFRI.Exec.Stark.experimentTensorMultiStarkPrunedSpongeZk s₀
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys prm ι hcap B adv
                                                attempt)
                                              [] ≤
                                            ↑(Qs + Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys B 32) *
                                                (3 / 4 / 2 ^ 128) +
                                              3 *
                                                  ↑(Q + Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys B 32) ^
                                                    2 /
                                                (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_preset_closed_sq

/--
info: @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkBase_preset_sq : ∀ {D S : Type} [inst : Inhabited D]
  [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ}
  (B : Cryptix.CertiFRI.Exec.Stark.Bounds) (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset) (s₀ : D)
  (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks D),
  sys.fri = pr.fri →
    ∀ (prm : Cryptix.CertiFRI.Stark.HidingParams) {sw : ℕ} (ι : S → Vector Cryptix.CertiFRI.P3.Fp3Model sw)
      (T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks)
      (σ : ℕ → ℕ → Vector Cryptix.CertiFRI.P3.Fp3Model sw),
      (∀ c ∈ sys.circuits, c.LookupsPlain) →
        sys.FixedOk →
          sys.HeightOk →
            sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 →
              B.shards = 1 →
                ∀ {N : ℕ},
                  Cryptix.CertiFRI.Exec.Stark.BoundsLE sys B N →
                    N < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys B)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys B *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys B)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
                                32 ≤ fslots →
                                  pr.fri.numQueries + 1 ≤ slots →
                                    32 ≤ width →
                                      ∀ (hcap : 0 < sys.fri.maxLogArity) {A : Type}
                                        {adv :
                                          Cryptix.CertiFRI.Oracle.OracleComp
                                            (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                              Cryptix.CertiFRI.P3.GoldilocksExt3 D Cryptix.CertiFRI.P3.Fp3Model fslots
                                              slots width)
                                            A}
                                        {Q Qs : ℕ},
                                        adv.QueryBound Q →
                                          Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn
                                              Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                                            ∀
                                              (attempt :
                                                A →
                                                  D ×
                                                    Cryptix.CertiFRI.Exec.Stark.BAttemptPrunedZk
                                                      Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                                                      D S),
                                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    ∃ f,
                                                      (∀
                                                          (x :
                                                            Cryptix.CertiFRI.Oracle.SpongeQuery
                                                              (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg
                                                                Cryptix.CertiFRI.P3.Goldilocks
                                                                Cryptix.CertiFRI.P3.GoldilocksExt3 D)
                                                              D
                                                              (Cryptix.CertiFRI.Oracle.HashQuery
                                                                Cryptix.CertiFRI.P3.Fp3Model D))
                                                          (y :
                                                            Cryptix.CertiFRI.Exec.Stark.STAnsSponge
                                                              Cryptix.CertiFRI.P3.Goldilocks
                                                              Cryptix.CertiFRI.P3.GoldilocksExt3 D
                                                              Cryptix.CertiFRI.P3.Fp3Model fslots slots width x),
                                                          List.dlookup x l = some y → f x = y) ∧
                                                        Cryptix.CertiFRI.Exec.Stark.tensorFixedAcceptsZk s₀
                                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys prm ι T
                                                              σ f (attempt out.1) =
                                                            true ∧
                                                          Cryptix.CertiFRI.Exec.Stark.BatchCoveredZk B
                                                              (attempt out.1).2 ∧
                                                            ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldFixedBaseZk
                                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                (attempt out.1).2.preamble)
                                                  (Cryptix.CertiFRI.Exec.Stark.batchExperimentFixedZk s₀
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys prm ι hcap T σ B
                                                    adv attempt)
                                                  [] ≤
                                                ↑(Qs +
                                                        B.shards *
                                                          Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys B
                                                            32) *
                                                    (3 / 4 / 2 ^ 128) +
                                                  3 *
                                                      ↑(Q +
                                                              B.shards *
                                                                Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                                  B 32 +
                                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^
                                                        2 /
                                                    (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkBase_preset_sq

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkBase_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkBase_preset_sq

/--
info: @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq : ∀ {D S : Type} [inst : Inhabited D]
  [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ}
  (B : Cryptix.CertiFRI.Exec.Stark.Bounds) (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset) (s₀ : D)
  (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks D),
  sys.fri = pr.fri →
    ∀ (prm : Cryptix.CertiFRI.Stark.HidingParams) {sw : ℕ} (ι : S → Vector Cryptix.CertiFRI.P3.Fp3Model sw)
      (T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks)
      (σ : ℕ → ℕ → Vector Cryptix.CertiFRI.P3.Fp3Model sw),
      (∀ c ∈ sys.circuits, c.LookupsPlain) →
        sys.FixedOk →
          sys.HeightOk →
            sys.maxLogDegree + 1 + pr.fri.logBlowup ≤ 31 →
              ∀ {N : ℕ},
                Cryptix.CertiFRI.Exec.Stark.BoundsLE sys B N →
                  N < Cryptix.CertiFRI.P3.Goldilocks.order →
                    4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys B)) ≤
                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (pr.L *
                              (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys B *
                                Cryptix.CertiFRI.Exec.Stark.lenBound sys B)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                  Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
                              32 ≤ fslots →
                                pr.fri.numQueries + 1 ≤ slots →
                                  32 ≤ width →
                                    ∀ (hcap : 0 < sys.fri.maxLogArity) {A : Type}
                                      {adv :
                                        Cryptix.CertiFRI.Oracle.OracleComp
                                          (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                            Cryptix.CertiFRI.P3.GoldilocksExt3 D Cryptix.CertiFRI.P3.Fp3Model fslots
                                            slots width)
                                          A}
                                      {Q Qs : ℕ},
                                      adv.QueryBound Q →
                                        Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn
                                            Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                                          ∀
                                            (attempt :
                                              A →
                                                D ×
                                                  Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk
                                                    Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3 D
                                                    S),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  ∃ f,
                                                    (∀
                                                        (x :
                                                          Cryptix.CertiFRI.Oracle.SpongeQuery
                                                            (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg
                                                              Cryptix.CertiFRI.P3.Goldilocks
                                                              Cryptix.CertiFRI.P3.GoldilocksExt3 D)
                                                            D
                                                            (Cryptix.CertiFRI.Oracle.HashQuery
                                                              Cryptix.CertiFRI.P3.Fp3Model D))
                                                        (y :
                                                          Cryptix.CertiFRI.Exec.Stark.STAnsSponge
                                                            Cryptix.CertiFRI.P3.Goldilocks
                                                            Cryptix.CertiFRI.P3.GoldilocksExt3 D
                                                            Cryptix.CertiFRI.P3.Fp3Model fslots slots width x),
                                                        List.dlookup x l = some y → f x = y) ∧
                                                      Cryptix.CertiFRI.Exec.Stark.singleFixedAcceptsZk s₀
                                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys prm ι T σ
                                                            f (attempt out.1) =
                                                          true ∧
                                                        Cryptix.CertiFRI.Exec.Stark.SingleCoveredZk B
                                                            (attempt out.1).2 ∧
                                                          ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldFixedBaseZk
                                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                              (attempt out.1).2.preamble)
                                                (Cryptix.CertiFRI.Exec.Stark.experimentFixedZkSingle s₀
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys prm ι hcap T σ B adv
                                                  attempt)
                                                [] ≤
                                              ↑(Qs + Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys B 32) *
                                                  (3 / 4 / 2 ^ 128) +
                                                3 *
                                                    ↑(Q +
                                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys B
                                                              32 +
                                                          Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^
                                                      2 /
                                                  (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_fixedZkSingleBase_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                      Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                  have N :=
                                    Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have c := P.bounds.shards + 11;
                                  have SQ :=
                                    P.bounds.shards *
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                        (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                      ∀ (A : Type)
                                        (adv :
                                          Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                                                            (output out.1).2.2 =
                                                          true) ∧
                                                    ∀
                                                      (l' :
                                                        Cryptix.CertiFRI.Oracle.Log
                                                          (Cryptix.CertiFRI.P3.ByteLinkHybrid.IdealAns 32
                                                            (sys.fri.numQueries + 1) 64))
                                                      (f :
                                                        (x :
                                                            Cryptix.CertiFRI.Oracle.SpongeQuery
                                                              (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg
                                                                Cryptix.CertiFRI.P3.Goldilocks
                                                                Cryptix.CertiFRI.P3.GoldilocksExt3
                                                                Cryptix.CertiFRI.P3.Digest)
                                                              Cryptix.CertiFRI.P3.Digest
                                                              (Cryptix.CertiFRI.Oracle.HashQuery
                                                                Cryptix.CertiFRI.P3.Fp3Model
                                                                Cryptix.CertiFRI.P3.Digest)) →
                                                          Cryptix.CertiFRI.P3.ByteLinkHybrid.IdealAns 32
                                                            (sys.fri.numQueries + 1) 64 x),
                                                      Cryptix.CertiFRI.Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1Zk
                                                        s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                        key.hidingParams pr.θ Cryptix.CertiFRI.P3.DomainSep.saltLen l' f
                                                        (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                          (output out.1).2.2))
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_soundness_v6zk_oneShard_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                      Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                  have N :=
                                    Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have c := P.bounds.shards + 11;
                                  have SQ :=
                                    P.bounds.shards *
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                        (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                      ∀ (A : Type)
                                        (adv :
                                          Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                                                            (output out.1).2.2 =
                                                          true) ∧
                                                    ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldZk
                                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                        (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                            (output out.1).2.2).preamble)
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                      Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                    have N :=
                                      Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                        P.bounds.shards;
                                    have c := P.bounds.shards + 11;
                                    have SQ :=
                                      P.bounds.shards *
                                        Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                    ∃ verifyM,
                                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                          (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                        ∀ (A : Type)
                                          (adv :
                                            Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                          (Q : ℕ),
                                          adv.QueryBound Q →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                            (y : Cryptix.CertiFRI.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesZkOf G vkBytes (output out.1).1
                                                              (output out.1).2.1 (output out.1).2.2 =
                                                            true) ∧
                                                      ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainZk
                                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                          (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                              (output out.1).2.2).preamble)
                                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                    Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                  [] ≤
                                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                    3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_fieldLift_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                      Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                  have N :=
                                    Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have c := P.bounds.shards + 11;
                                  have SQ :=
                                    P.bounds.shards *
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                        (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                      ∀ (A : Type)
                                        (adv :
                                          Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                                                            (output out.1).2.2 =
                                                          true) ∧
                                                    ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftZk
                                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds
                                                        (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                            (output out.1).2.2).preamble)
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_fieldLift_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_fieldLift_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_fieldLift_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                      Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order
                                      P.bounds sys =
                                    true →
                                  P.statementChecks = true →
                                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                      have N :=
                                        Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                          P.bounds.shards;
                                      have c := P.bounds.shards + 11;
                                      have SQ :=
                                        P.bounds.shards *
                                          Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      ∃ verifyM,
                                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                            (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                          ∀ (A : Type)
                                            (adv :
                                              Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                                                A)
                                            (Q : ℕ),
                                            adv.QueryBound Q →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                              (y : Cryptix.CertiFRI.P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesZkOf G vkBytes (output out.1).1
                                                                (output out.1).2.1 (output out.1).2.2 =
                                                              true) ∧
                                                        ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntZk
                                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds
                                                            (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                (output out.1).2.2).preamble)
                                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                      Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                    [] ≤
                                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                      3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                    Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                      Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                  have N :=
                                    Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have c := P.bounds.shards + 11;
                                  have SQ :=
                                    P.bounds.shards *
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                        (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                      ∀ (A : Type)
                                        (adv :
                                          Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesZkOf G vkBytes (output out.1).1 (output out.1).2.1
                                                            (output out.1).2.2 =
                                                          true) ∧
                                                    ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftBaseZk
                                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds
                                                        (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                            (output out.1).2.2).preamble)
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_field_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                      Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order
                                      P.bounds sys =
                                    true →
                                  P.statementChecks = true →
                                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                      have N :=
                                        Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                          P.bounds.shards;
                                      have c := P.bounds.shards + 11;
                                      have SQ :=
                                        P.bounds.shards *
                                          Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      ∃ verifyM,
                                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                            (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                          ∀ (A : Type)
                                            (adv :
                                              Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                                                A)
                                            (Q : ℕ),
                                            adv.QueryBound Q →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                              (y : Cryptix.CertiFRI.P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesZkOf G vkBytes (output out.1).1
                                                                (output out.1).2.1 (output out.1).2.2 =
                                                              true) ∧
                                                        ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntBaseZk
                                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds
                                                            (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                (output out.1).2.2).preamble)
                                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                      Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                    [] ≤
                                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                      3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                    Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_int_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                      Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                    have N :=
                                      Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                        P.bounds.shards;
                                    have c := P.bounds.shards + 11;
                                    have SQ :=
                                      P.bounds.shards *
                                        Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                    ∃ verifyM,
                                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                          (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                        ∀ (A : Type)
                                          (adv :
                                            Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                          (Q : ℕ),
                                          adv.QueryBound Q →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                            (y : Cryptix.CertiFRI.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesZkOf G vkBytes (output out.1).1
                                                              (output out.1).2.1 (output out.1).2.2 =
                                                            true) ∧
                                                      ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainBaseZk
                                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                          Cryptix.CertiFRI.P3.Goldilocks.toZMod P.bounds
                                                          (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                              (output out.1).2.2).preamble)
                                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                    Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                  [] ≤
                                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                    3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_field_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_int_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          P.bounds.shards = 1 →
            key.key.params.logBlowup = pr.fri.logBlowup →
              0 < sys.fri.maxLogArity →
                (∀ c ∈ sys.circuits, c.LookupsPlain) →
                  sys.FixedOk →
                    sys.HeightOk →
                      Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                        4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 *
                                (pr.L *
                                  (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                    Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              4 * 2 ^ 128 *
                                    (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                      Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                  3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order
                                      P.bounds sys =
                                    true →
                                  P.statementChecks = true →
                                    Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                        have N :=
                                          Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                            P.bounds.shards;
                                        have c := P.bounds.shards + 11;
                                        have SQ :=
                                          P.bounds.shards *
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                              32;
                                        ∃ verifyM,
                                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                              (fun G b => P.batchCheckZkOf G key sys b) N verifyM ∧
                                            ∀ (A : Type)
                                              (adv :
                                                Cryptix.CertiFRI.Oracle.OracleComp
                                                  Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                              (Q : ℕ),
                                              adv.QueryBound Q →
                                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                      (fun out l =>
                                                        (∃ G,
                                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                (y : Cryptix.CertiFRI.P3.Digest),
                                                                List.dlookup x l = some y → G x = y) ∧
                                                              P.verifyBytesZkOf G vkBytes (output out.1).1
                                                                  (output out.1).2.1 (output out.1).2.2 =
                                                                true) ∧
                                                          ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntPlainBaseZk
                                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                              Cryptix.CertiFRI.P3.Goldilocks.toZMod P.bounds
                                                              (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                  (output out.1).2.2).preamble)
                                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                        Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf (output a).2.2)
                                                      [] ≤
                                                    ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                        3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                      Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_int_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSound.verifyBytesZk_oneShard_soundness_v6zk_plain_int_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                have SQ :=
                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                    ∀ (A : Type)
                                      (adv :
                                        Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      adv.QueryBound Q →
                                        ∀ (output : A → ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                        (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                          (output out.1).2 =
                                                        true) ∧
                                                  ∀
                                                    (l' :
                                                      Cryptix.CertiFRI.Oracle.Log
                                                        (Cryptix.CertiFRI.P3.ByteLinkHybrid.IdealAns 32
                                                          (sys.fri.numQueries + 1) 64))
                                                    (f :
                                                      (x :
                                                          Cryptix.CertiFRI.Oracle.SpongeQuery
                                                            (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg
                                                              Cryptix.CertiFRI.P3.Goldilocks
                                                              Cryptix.CertiFRI.P3.GoldilocksExt3
                                                              Cryptix.CertiFRI.P3.Digest)
                                                            Cryptix.CertiFRI.P3.Digest
                                                            (Cryptix.CertiFRI.Oracle.HashQuery
                                                              Cryptix.CertiFRI.P3.Fp3Model
                                                              Cryptix.CertiFRI.P3.Digest)) →
                                                        Cryptix.CertiFRI.P3.ByteLinkHybrid.IdealAns 32
                                                          (sys.fri.numQueries + 1) 64 x),
                                                    Cryptix.CertiFRI.Exec.Stark.SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk
                                                      s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                      key.hidingParams pr.θ Cryptix.CertiFRI.P3.DomainSep.saltLen l' f
                                                      (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                        (output out.1).1 (output out.1).2))
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf (output a).1
                                                  (output a).2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_lookups_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                have SQ :=
                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                    ∀ (A : Type)
                                      (adv :
                                        Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      adv.QueryBound Q →
                                        ∀ (output : A → ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                        (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                          (output out.1).2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftZk
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds
                                                      (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                        (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                          (output out.1).1 (output out.1).2)))
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf (output a).1
                                                  (output a).2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_fieldLift_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order
                                    P.bounds sys =
                                  true →
                                P.statementChecks = true →
                                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                    have SQ :=
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                    ∃ verifyM,
                                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                          (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                        ∀ (A : Type)
                                          (adv :
                                            Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                          (Q : ℕ),
                                          adv.QueryBound Q →
                                            ∀ (output : A → ByteArray × ByteArray),
                                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                            (y : Cryptix.CertiFRI.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                              (output out.1).2 =
                                                            true) ∧
                                                      ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntZk
                                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds
                                                          (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                            (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                              (output out.1).1 (output out.1).2)))
                                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                    Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf (output a).1
                                                      (output a).2)
                                                  [] ≤
                                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                    3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                have SQ :=
                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                    ∀ (A : Type)
                                      (adv :
                                        Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      adv.QueryBound Q →
                                        ∀ (output : A → ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                        (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                          (output out.1).2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftBaseZk
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds
                                                      (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                        (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                          (output out.1).1 (output out.1).2)))
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf (output a).1
                                                  (output a).2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_field_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order
                                    P.bounds sys =
                                  true →
                                P.statementChecks = true →
                                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                    have SQ :=
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                    ∃ verifyM,
                                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                          (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                        ∀ (A : Type)
                                          (adv :
                                            Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                          (Q : ℕ),
                                          adv.QueryBound Q →
                                            ∀ (output : A → ByteArray × ByteArray),
                                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                            (y : Cryptix.CertiFRI.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                              (output out.1).2 =
                                                            true) ∧
                                                      ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntBaseZk
                                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds
                                                          (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                            (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                              (output out.1).1 (output out.1).2)))
                                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                    Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf (output a).1
                                                      (output a).2)
                                                  [] ≤
                                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                    3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_int_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                  have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                  have SQ :=
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                        (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                      ∀ (A : Type)
                                        (adv :
                                          Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                            (output out.1).2 =
                                                          true) ∧
                                                    ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainBaseZk
                                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                        Cryptix.CertiFRI.P3.Goldilocks.toZMod P.bounds
                                                        (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                          (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                            (output out.1).1 (output out.1).2)))
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf (output a).1
                                                    (output a).2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_field_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order
                                    P.bounds sys =
                                  true →
                                P.statementChecks = true →
                                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                      have SQ :=
                                        Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      ∃ verifyM,
                                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                            (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                          ∀ (A : Type)
                                            (adv :
                                              Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                                                A)
                                            (Q : ℕ),
                                            adv.QueryBound Q →
                                              ∀ (output : A → ByteArray × ByteArray),
                                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                              (y : Cryptix.CertiFRI.P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesZkSingleOf G vkBytes (output out.1).1
                                                                (output out.1).2 =
                                                              true) ∧
                                                        ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntPlainBaseZk
                                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                            Cryptix.CertiFRI.P3.Goldilocks.toZMod P.bounds
                                                            (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                              (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                (output out.1).1 (output out.1).2)))
                                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                      Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                        (output a).1 (output a).2)
                                                    [] ≤
                                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                      3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                    Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.verifyBytesZkSingle_soundness_v6zk_plain_int_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                    Cryptix.CertiFRI.P3.Goldilocks.order →
                                  4 * 2 ^ 128 *
                                        (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                                Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                            have N :=
                                              Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                P.bounds.shards;
                                            have NT :=
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              P.bounds.shards *
                                                Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                  P.bounds.toBounds 32;
                                            have c := P.bounds.shards + 11;
                                            ∃ verifyM,
                                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys
                                                    T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      Cryptix.CertiFRI.Oracle.OracleComp
                                                        Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                    (y : Cryptix.CertiFRI.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesZkOf G
                                                                      (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                          out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2.1
                                                                      (output out.1.2).2.2 =
                                                                    true) ∧
                                                              ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldFixedBaseZk
                                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                      (output out.1.2).2.2).preamble)
                                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                            (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                              sys T adv)
                                                            fun p =>
                                                            (p.1,
                                                              Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                (output p.2).2.2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c (NT + N)
                                                            (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                    Cryptix.CertiFRI.P3.Goldilocks.order →
                                  4 * 2 ^ 128 *
                                        (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                                Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                            have N :=
                                              Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                P.bounds.shards;
                                            have NT :=
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              P.bounds.shards *
                                                Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                  P.bounds.toBounds 32;
                                            have c := P.bounds.shards + 11;
                                            ∃ verifyM,
                                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys
                                                    T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      Cryptix.CertiFRI.Oracle.OracleComp
                                                        Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                    (y : Cryptix.CertiFRI.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesZkOf G
                                                                      (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                          out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2.1
                                                                      (output out.1.2).2.2 =
                                                                    true) ∧
                                                              ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldFixedZk
                                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                      (output out.1.2).2.2).preamble)
                                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                            (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                              sys T adv)
                                                            fun p =>
                                                            (p.1,
                                                              Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                (output p.2).2.2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c (NT + N)
                                                            (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                    Cryptix.CertiFRI.P3.Goldilocks.order →
                                  4 * 2 ^ 128 *
                                        (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                                Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                          Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                              have N :=
                                                Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                  P.bounds.shards;
                                              have NT :=
                                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                P.bounds.shards *
                                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                    P.bounds.toBounds 32;
                                              have c := P.bounds.shards + 11;
                                              ∃ verifyM,
                                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                    (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys
                                                      T)
                                                    (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv :
                                                      ByteArray →
                                                        Cryptix.CertiFRI.Oracle.OracleComp
                                                          Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                      (y : Cryptix.CertiFRI.P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyBytesZkOf G
                                                                        (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                            out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2.1
                                                                        (output out.1.2).2.2 =
                                                                      true) ∧
                                                                ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainFixedZk
                                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                    (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                        (output out.1.2).2.2).preamble)
                                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                              (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk
                                                                k₀ sys T adv)
                                                              fun p =>
                                                              (p.1,
                                                                Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                  (output p.2).2.2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                            Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c (NT + N)
                                                              (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                    Cryptix.CertiFRI.P3.Goldilocks.order →
                                  4 * 2 ^ 128 *
                                        (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                                Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                            have N :=
                                              Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                P.bounds.shards;
                                            have NT :=
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              P.bounds.shards *
                                                Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                  P.bounds.toBounds 32;
                                            have c := P.bounds.shards + 11;
                                            ∃ verifyM,
                                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys
                                                    T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      Cryptix.CertiFRI.Oracle.OracleComp
                                                        Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                    (y : Cryptix.CertiFRI.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesZkOf G
                                                                      (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                          out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2.1
                                                                      (output out.1.2).2.2 =
                                                                    true) ∧
                                                              ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftFixedZk
                                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                  P.bounds
                                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                      (output out.1.2).2.2).preamble)
                                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                            (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                              sys T adv)
                                                            fun p =>
                                                            (p.1,
                                                              Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                (output p.2).2.2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c (NT + N)
                                                            (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_fieldLift_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                    Cryptix.CertiFRI.P3.Goldilocks.order →
                                  4 * 2 ^ 128 *
                                        (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                                Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk
                                                Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys =
                                              true →
                                            P.statementChecks = true →
                                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                                have N :=
                                                  Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                    P.bounds.shards;
                                                have NT :=
                                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                                have SQ :=
                                                  P.bounds.shards *
                                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                      P.bounds.toBounds 32;
                                                have c := P.bounds.shards + 11;
                                                ∃ verifyM,
                                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                      (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀
                                                        sys T)
                                                      (NT + N) verifyM ∧
                                                    ∀ (A : Type)
                                                      (adv :
                                                        ByteArray →
                                                          Cryptix.CertiFRI.Oracle.OracleComp
                                                            Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                      (Q : ℕ),
                                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                              (fun out l =>
                                                                (∃ G,
                                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                        (y : Cryptix.CertiFRI.P3.Digest),
                                                                        List.dlookup x l = some y → G x = y) ∧
                                                                      P.verifyBytesZkOf G
                                                                          (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                            (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                              out.1.1))
                                                                          (output out.1.2).1 (output out.1.2).2.1
                                                                          (output out.1.2).2.2 =
                                                                        true) ∧
                                                                  ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntFixedZk
                                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                                      T P.bounds
                                                                      (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                          (output out.1.2).2.2).preamble)
                                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                                (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk
                                                                  k₀ sys T adv)
                                                                fun p =>
                                                                (p.1,
                                                                  Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                    (output p.2).2.2))
                                                              [] ≤
                                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                              Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c (NT + N)
                                                                (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                    Cryptix.CertiFRI.P3.Goldilocks.order →
                                  4 * 2 ^ 128 *
                                        (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                                Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                            have N :=
                                              Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                P.bounds.shards;
                                            have NT :=
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              P.bounds.shards *
                                                Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                  P.bounds.toBounds 32;
                                            have c := P.bounds.shards + 11;
                                            ∃ verifyM,
                                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys
                                                    T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      Cryptix.CertiFRI.Oracle.OracleComp
                                                        Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                    (y : Cryptix.CertiFRI.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesZkOf G
                                                                      (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                          out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2.1
                                                                      (output out.1.2).2.2 =
                                                                    true) ∧
                                                              ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk
                                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                  P.bounds
                                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                      (output out.1.2).2.2).preamble)
                                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                            (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                              sys T adv)
                                                            fun p =>
                                                            (p.1,
                                                              Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                (output p.2).2.2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c (NT + N)
                                                            (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_field_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                    Cryptix.CertiFRI.P3.Goldilocks.order →
                                  4 * 2 ^ 128 *
                                        (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                                Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk
                                                Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys =
                                              true →
                                            P.statementChecks = true →
                                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                                have N :=
                                                  Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                    P.bounds.shards;
                                                have NT :=
                                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                                have SQ :=
                                                  P.bounds.shards *
                                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                      P.bounds.toBounds 32;
                                                have c := P.bounds.shards + 11;
                                                ∃ verifyM,
                                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                      (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀
                                                        sys T)
                                                      (NT + N) verifyM ∧
                                                    ∀ (A : Type)
                                                      (adv :
                                                        ByteArray →
                                                          Cryptix.CertiFRI.Oracle.OracleComp
                                                            Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                      (Q : ℕ),
                                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                              (fun out l =>
                                                                (∃ G,
                                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                        (y : Cryptix.CertiFRI.P3.Digest),
                                                                        List.dlookup x l = some y → G x = y) ∧
                                                                      P.verifyBytesZkOf G
                                                                          (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                            (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                              out.1.1))
                                                                          (output out.1.2).1 (output out.1.2).2.1
                                                                          (output out.1.2).2.2 =
                                                                        true) ∧
                                                                  ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntFixedBaseZk
                                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                                      T P.bounds
                                                                      (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                          (output out.1.2).2.2).preamble)
                                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                                (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk
                                                                  k₀ sys T adv)
                                                                fun p =>
                                                                (p.1,
                                                                  Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                    (output p.2).2.2))
                                                              [] ≤
                                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                              Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c (NT + N)
                                                                (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_int_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                    Cryptix.CertiFRI.P3.Goldilocks.order →
                                  4 * 2 ^ 128 *
                                        (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                                Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                          Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                              have N :=
                                                Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                  P.bounds.shards;
                                              have NT :=
                                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                P.bounds.shards *
                                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                    P.bounds.toBounds 32;
                                              have c := P.bounds.shards + 11;
                                              ∃ verifyM,
                                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                    (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀ sys
                                                      T)
                                                    (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv :
                                                      ByteArray →
                                                        Cryptix.CertiFRI.Oracle.OracleComp
                                                          Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                      (y : Cryptix.CertiFRI.P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyBytesZkOf G
                                                                        (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                            out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2.1
                                                                        (output out.1.2).2.2 =
                                                                      true) ∧
                                                                ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk
                                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                    Cryptix.CertiFRI.P3.Goldilocks.toZMod P.bounds
                                                                    (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                        (output out.1.2).2.2).preamble)
                                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                              (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk
                                                                k₀ sys T adv)
                                                              fun p =>
                                                              (p.1,
                                                                Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                  (output p.2).2.2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                            Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c (NT + N)
                                                              (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_field_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_int_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    P.bounds.shards = 1 →
                      k₀.key.params.logBlowup = pr.fri.logBlowup →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                    Cryptix.CertiFRI.P3.Goldilocks.order →
                                  4 * 2 ^ 128 *
                                        (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (pr.L *
                                            (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                                Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk
                                                Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys =
                                              true →
                                            P.statementChecks = true →
                                              Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                                  have N :=
                                                    Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries
                                                      P.bounds.shards;
                                                  have NT :=
                                                    Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                                  have SQ :=
                                                    P.bounds.shards *
                                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                        P.bounds.toBounds 32;
                                                  have c := P.bounds.shards + 11;
                                                  ∃ verifyM,
                                                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                        (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedBatchCheckZkOf P k₀
                                                          sys T)
                                                        (NT + N) verifyM ∧
                                                      ∀ (A : Type)
                                                        (adv :
                                                          ByteArray →
                                                            Cryptix.CertiFRI.Oracle.OracleComp
                                                              Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                        (Q : ℕ),
                                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                                (fun out l =>
                                                                  (∃ G,
                                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                                          List.dlookup x l = some y → G x = y) ∧
                                                                        P.verifyBytesZkOf G
                                                                            (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                              (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                                out.1.1))
                                                                            (output out.1.2).1 (output out.1.2).2.1
                                                                            (output out.1.2).2.2 =
                                                                          true) ∧
                                                                    ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk
                                                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                                        sys T Cryptix.CertiFRI.P3.Goldilocks.toZMod
                                                                        P.bounds
                                                                        (Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                            (output out.1.2).2.2).preamble)
                                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk
                                                                    k₀ sys T adv)
                                                                  fun p =>
                                                                  (p.1,
                                                                    Cryptix.CertiFRI.P3.VerifyBytesZkSound.zkBatchOf
                                                                      (output p.2).2.2))
                                                                [] ≤
                                                              ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                  3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                    2 ^ 257 +
                                                                Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss c (NT + N)
                                                                  (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_int_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.verifyBytesZk_oneShard_soundness_v6zk_keyed_plain_int_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                          have N :=
                                            Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                          have SQ :=
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                              32;
                                          ∃ verifyM,
                                            Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀
                                                  sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    Cryptix.CertiFRI.Oracle.OracleComp
                                                      Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                  (y : Cryptix.CertiFRI.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyBytesZkSingleOf G
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                        out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldFixedBaseZk
                                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                          (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                            sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                          (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                          have N :=
                                            Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                          have SQ :=
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                              32;
                                          ∃ verifyM,
                                            Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀
                                                  sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    Cryptix.CertiFRI.Oracle.OracleComp
                                                      Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                  (y : Cryptix.CertiFRI.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyBytesZkSingleOf G
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                        out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldFixedZk
                                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                          (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                            sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                          (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                            have N :=
                                              Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                            have NT :=
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                                32;
                                            ∃ verifyM,
                                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P
                                                    k₀ sys T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      Cryptix.CertiFRI.Oracle.OracleComp
                                                        Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray),
                                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                    (y : Cryptix.CertiFRI.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesZkSingleOf G
                                                                      (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                          out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2 =
                                                                    true) ∧
                                                              ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainFixedZk
                                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                  (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                    (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                      (output out.1.2).1 (output out.1.2).2)))
                                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                            (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                              sys T adv)
                                                            fun p =>
                                                            (p.1,
                                                              Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                (output p.2).1 (output p.2).2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                            (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                          have N :=
                                            Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                          have SQ :=
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                              32;
                                          ∃ verifyM,
                                            Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀
                                                  sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    Cryptix.CertiFRI.Oracle.OracleComp
                                                      Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                  (y : Cryptix.CertiFRI.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyBytesZkSingleOf G
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                        out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftFixedZk
                                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                P.bounds
                                                                (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                          (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                            sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                          (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_fieldLift_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk
                                              Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys =
                                            true →
                                          P.statementChecks = true →
                                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                              have N :=
                                                Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                              have NT :=
                                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                  P.bounds.toBounds 32;
                                              ∃ verifyM,
                                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                    (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P
                                                      k₀ sys T)
                                                    (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv :
                                                      ByteArray →
                                                        Cryptix.CertiFRI.Oracle.OracleComp
                                                          Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray),
                                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                      (y : Cryptix.CertiFRI.P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyBytesZkSingleOf G
                                                                        (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                            out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2 =
                                                                      true) ∧
                                                                ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntFixedZk
                                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                    P.bounds
                                                                    (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                      (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                        (output out.1.2).1 (output out.1.2).2)))
                                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                              (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk
                                                                k₀ sys T adv)
                                                              fun p =>
                                                              (p.1,
                                                                Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                  (output p.2).1 (output p.2).2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                            Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                              (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                          have N :=
                                            Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                          have SQ :=
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                              32;
                                          ∃ verifyM,
                                            Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀
                                                  sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    Cryptix.CertiFRI.Oracle.OracleComp
                                                      Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                  (y : Cryptix.CertiFRI.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyBytesZkSingleOf G
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                        out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk
                                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                P.bounds
                                                                (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                          (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                            sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                          (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_field_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk
                                              Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys =
                                            true →
                                          P.statementChecks = true →
                                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                              have N :=
                                                Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                              have NT :=
                                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                  P.bounds.toBounds 32;
                                              ∃ verifyM,
                                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                    (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P
                                                      k₀ sys T)
                                                    (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv :
                                                      ByteArray →
                                                        Cryptix.CertiFRI.Oracle.OracleComp
                                                          Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray),
                                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                      (y : Cryptix.CertiFRI.P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyBytesZkSingleOf G
                                                                        (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                            out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2 =
                                                                      true) ∧
                                                                ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntFixedBaseZk
                                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                    P.bounds
                                                                    (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                      (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                        (output out.1.2).1 (output out.1.2).2)))
                                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                              (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk
                                                                k₀ sys T adv)
                                                              fun p =>
                                                              (p.1,
                                                                Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                  (output p.2).1 (output p.2).2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                            Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                              (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_int_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                            have N :=
                                              Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                            have NT :=
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                                32;
                                            ∃ verifyM,
                                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P
                                                    k₀ sys T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      Cryptix.CertiFRI.Oracle.OracleComp
                                                        Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray),
                                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                    (y : Cryptix.CertiFRI.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesZkSingleOf G
                                                                      (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                          out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2 =
                                                                    true) ∧
                                                              ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk
                                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                  Cryptix.CertiFRI.P3.Goldilocks.toZMod P.bounds
                                                                  (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                    (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                      (output out.1.2).1 (output out.1.2).2)))
                                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                            (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                              sys T adv)
                                                            fun p =>
                                                            (p.1,
                                                              Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                (output p.2).1 (output p.2).2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                            (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_field_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk
                                              Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys =
                                            true →
                                          P.statementChecks = true →
                                            Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                                have N :=
                                                  Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                have NT :=
                                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                                have SQ :=
                                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                    P.bounds.toBounds 32;
                                                ∃ verifyM,
                                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                      (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf
                                                        P k₀ sys T)
                                                      (NT + N) verifyM ∧
                                                    ∀ (A : Type)
                                                      (adv :
                                                        ByteArray →
                                                          Cryptix.CertiFRI.Oracle.OracleComp
                                                            Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                      (Q : ℕ),
                                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                        ∀ (output : A → ByteArray × ByteArray),
                                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                              (fun out l =>
                                                                (∃ G,
                                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                        (y : Cryptix.CertiFRI.P3.Digest),
                                                                        List.dlookup x l = some y → G x = y) ∧
                                                                      P.verifyBytesZkSingleOf G
                                                                          (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                            (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                              out.1.1))
                                                                          (output out.1.2).1 (output out.1.2).2 =
                                                                        true) ∧
                                                                  ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk
                                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                                      T Cryptix.CertiFRI.P3.Goldilocks.toZMod P.bounds
                                                                      (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                        (Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                          (output out.1.2).1 (output out.1.2).2)))
                                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                                (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk
                                                                  k₀ sys T adv)
                                                                fun p =>
                                                                (p.1,
                                                                  Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound.zkSingleOf
                                                                    (output p.2).1 (output p.2).2))
                                                              [] ≤
                                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                  2 ^ 257 +
                                                              Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                                (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.verifyBytesZkSingle_soundness_v6zk_keyed_plain_int_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fieldLift_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                have SQ :=
                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                    ∀ (A : Type)
                                      (adv :
                                        Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      adv.QueryBound Q →
                                        ∀ (output : A → ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                        (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                          (output out.1).2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftZk
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds
                                                      (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                        (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                          key.compactShape (output out.1).1 (output out.1).2)))
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                  (output a).1 (output a).2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fieldLift_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fieldLift_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fieldLift_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order
                                    P.bounds sys =
                                  true →
                                P.statementChecks = true →
                                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                    have SQ :=
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                    ∃ verifyM,
                                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                          (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                        ∀ (A : Type)
                                          (adv :
                                            Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                          (Q : ℕ),
                                          adv.QueryBound Q →
                                            ∀ (output : A → ByteArray × ByteArray),
                                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                            (y : Cryptix.CertiFRI.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                              (output out.1).2 =
                                                            true) ∧
                                                      ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntZk
                                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds
                                                          (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                            (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                              key.compactShape (output out.1).1 (output out.1).2)))
                                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                    Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                      key.compactShape (output a).1 (output a).2)
                                                  [] ≤
                                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                    3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_field_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                have SQ :=
                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                    ∀ (A : Type)
                                      (adv :
                                        Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      adv.QueryBound Q →
                                        ∀ (output : A → ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                        (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                          (output out.1).2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftBaseZk
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds
                                                      (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                        (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                          key.compactShape (output out.1).1 (output out.1).2)))
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                  (output a).1 (output a).2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_field_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_field_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order
                                    P.bounds sys =
                                  true →
                                P.statementChecks = true →
                                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                    have SQ :=
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                    ∃ verifyM,
                                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                          (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                        ∀ (A : Type)
                                          (adv :
                                            Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                          (Q : ℕ),
                                          adv.QueryBound Q →
                                            ∀ (output : A → ByteArray × ByteArray),
                                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                            (y : Cryptix.CertiFRI.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                              (output out.1).2 =
                                                            true) ∧
                                                      ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntBaseZk
                                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds
                                                          (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                            (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                              key.compactShape (output out.1).1 (output out.1).2)))
                                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                    Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                      key.compactShape (output a).1 (output a).2)
                                                  [] ≤
                                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                    3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_field_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                  have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                  have SQ :=
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                        (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                      ∀ (A : Type)
                                        (adv :
                                          Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                            (output out.1).2 =
                                                          true) ∧
                                                    ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainBaseZk
                                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                        Cryptix.CertiFRI.P3.Goldilocks.toZMod P.bounds
                                                        (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                          (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                            key.compactShape (output out.1).1 (output out.1).2)))
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                    key.compactShape (output a).1 (output a).2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_field_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_field_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_int_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
        P.fri = pr.fri →
          key.key.params.logBlowup = pr.fri.logBlowup →
            0 < sys.fri.maxLogArity →
              (∀ c ∈ sys.circuits, c.LookupsPlain) →
                sys.FixedOk →
                  sys.HeightOk →
                    Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds < Cryptix.CertiFRI.P3.Goldilocks.order →
                      4 * 2 ^ 128 * (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 *
                              (pr.L *
                                (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                  Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                            3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                              3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                            4 * 2 ^ 128 *
                                  (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                    Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                              Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order
                                    P.bounds sys =
                                  true →
                                P.statementChecks = true →
                                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                      have SQ :=
                                        Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      ∃ verifyM,
                                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                            (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                          ∀ (A : Type)
                                            (adv :
                                              Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                                                A)
                                            (Q : ℕ),
                                            adv.QueryBound Q →
                                              ∀ (output : A → ByteArray × ByteArray),
                                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                              (y : Cryptix.CertiFRI.P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                                (output out.1).2 =
                                                              true) ∧
                                                        ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntPlainBaseZk
                                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                            Cryptix.CertiFRI.P3.Goldilocks.toZMod P.bounds
                                                            (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                              (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                key.compactShape (output out.1).1 (output out.1).2)))
                                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                      Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                        key.compactShape (output a).1 (output a).2)
                                                    [] ≤
                                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                      3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                    Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_int_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_int_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                          have N :=
                                            Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                          have SQ :=
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                              32;
                                          ∃ verifyM,
                                            Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀
                                                  sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    Cryptix.CertiFRI.Oracle.OracleComp
                                                      Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                  (y : Cryptix.CertiFRI.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyCompactZkBytesOf G
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                        out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldFixedZk
                                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                        default).compactShape
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                          (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                            sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                              (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                  default).compactShape
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                          (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                            have N :=
                                              Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                            have NT :=
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                                32;
                                            ∃ verifyM,
                                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P
                                                    k₀ sys T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      Cryptix.CertiFRI.Oracle.OracleComp
                                                        Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray),
                                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                    (y : Cryptix.CertiFRI.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyCompactZkBytesOf G
                                                                      (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                          out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2 =
                                                                    true) ∧
                                                              ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainFixedZk
                                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                  (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                    (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                          default).compactShape
                                                                      (output out.1.2).1 (output out.1.2).2)))
                                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                            (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                              sys T adv)
                                                            fun p =>
                                                            (p.1,
                                                              Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                    default).compactShape
                                                                (output p.2).1 (output p.2).2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                            (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                          have N :=
                                            Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                          have SQ :=
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                              32;
                                          ∃ verifyM,
                                            Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀
                                                  sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    Cryptix.CertiFRI.Oracle.OracleComp
                                                      Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                  (y : Cryptix.CertiFRI.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyCompactZkBytesOf G
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                        out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldFixedBaseZk
                                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                        default).compactShape
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                          (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                            sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                              (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                  default).compactShape
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                          (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                          have N :=
                                            Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                          have SQ :=
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                              32;
                                          ∃ verifyM,
                                            Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀
                                                  sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    Cryptix.CertiFRI.Oracle.OracleComp
                                                      Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                  (y : Cryptix.CertiFRI.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyCompactZkBytesOf G
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                        out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftFixedZk
                                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                P.bounds
                                                                (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                        default).compactShape
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                          (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                            sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                              (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                  default).compactShape
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                          (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk
                                              Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys =
                                            true →
                                          P.statementChecks = true →
                                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                              have N :=
                                                Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                              have NT :=
                                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                  P.bounds.toBounds 32;
                                              ∃ verifyM,
                                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                    (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P
                                                      k₀ sys T)
                                                    (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv :
                                                      ByteArray →
                                                        Cryptix.CertiFRI.Oracle.OracleComp
                                                          Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray),
                                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                      (y : Cryptix.CertiFRI.P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyCompactZkBytesOf G
                                                                        (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                            out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2 =
                                                                      true) ∧
                                                                ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntFixedZk
                                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                    P.bounds
                                                                    (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                      (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                            default).compactShape
                                                                        (output out.1.2).1 (output out.1.2).2)))
                                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                              (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk
                                                                k₀ sys T adv)
                                                              fun p =>
                                                              (p.1,
                                                                Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                  (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                      default).compactShape
                                                                  (output p.2).1 (output p.2).2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                            Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                              (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                          have N :=
                                            Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT :=
                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                          have SQ :=
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                              32;
                                          ∃ verifyM,
                                            Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀
                                                  sys T)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type)
                                                (adv :
                                                  ByteArray →
                                                    Cryptix.CertiFRI.Oracle.OracleComp
                                                      Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                  (y : Cryptix.CertiFRI.P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyCompactZkBytesOf G
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                        out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk
                                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                P.bounds
                                                                (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                        default).compactShape
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                          (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                            sys T adv)
                                                          fun p =>
                                                          (p.1,
                                                            Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                              (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                  default).compactShape
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                          (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk
                                              Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys =
                                            true →
                                          P.statementChecks = true →
                                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                              have N :=
                                                Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                              have NT :=
                                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                  P.bounds.toBounds 32;
                                              ∃ verifyM,
                                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                    (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P
                                                      k₀ sys T)
                                                    (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv :
                                                      ByteArray →
                                                        Cryptix.CertiFRI.Oracle.OracleComp
                                                          Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray),
                                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                      (y : Cryptix.CertiFRI.P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyCompactZkBytesOf G
                                                                        (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                            out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2 =
                                                                      true) ∧
                                                                ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntFixedBaseZk
                                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                    P.bounds
                                                                    (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                      (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                            default).compactShape
                                                                        (output out.1.2).1 (output out.1.2).2)))
                                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                              (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk
                                                                k₀ sys T adv)
                                                              fun p =>
                                                              (p.1,
                                                                Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                  (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                      default).compactShape
                                                                  (output p.2).1 (output p.2).2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                            Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                              (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                            have N :=
                                              Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                            have NT :=
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                            have SQ :=
                                              Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                                32;
                                            ∃ verifyM,
                                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                  (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P
                                                    k₀ sys T)
                                                  (NT + N) verifyM ∧
                                                ∀ (A : Type)
                                                  (adv :
                                                    ByteArray →
                                                      Cryptix.CertiFRI.Oracle.OracleComp
                                                        Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                  (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray),
                                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                    (y : Cryptix.CertiFRI.P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyCompactZkBytesOf G
                                                                      (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                          out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2 =
                                                                    true) ∧
                                                              ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk
                                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                                  Cryptix.CertiFRI.P3.Goldilocks.toZMod P.bounds
                                                                  (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                    (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                      (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                          default).compactShape
                                                                      (output out.1.2).1 (output out.1.2).2)))
                                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                            (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀
                                                              sys T adv)
                                                            fun p =>
                                                            (p.1,
                                                              Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                    default).compactShape
                                                                (output p.2).1 (output p.2).2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                            (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_preset_sq

/--
info: @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.ZkKey}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                ∀ (pr : Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset),
                  P.fri = pr.fri →
                    k₀.key.params.logBlowup = pr.fri.logBlowup →
                      0 < sys.fri.maxLogArity →
                        (∀ c ∈ sys.circuits, c.LookupsPlain) →
                          sys.FixedOk →
                            sys.HeightOk →
                              Cryptix.CertiFRI.Stark.Admissible.boundsMax sys P.bounds <
                                  Cryptix.CertiFRI.P3.Goldilocks.order →
                                4 * 2 ^ 128 *
                                      (pr.L * (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                    3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 *
                                        (pr.L *
                                          (2 * Cryptix.CertiFRI.Exec.Stark.itemBound sys P.bounds.toBounds *
                                            Cryptix.CertiFRI.Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                      3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 * (pr.L * (Cryptix.CertiFRI.Exec.Stark.constraintBound sys 3 - 1)) ≤
                                        3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 *
                                            (pr.L * Cryptix.CertiFRI.Exec.Stark.zetaBoundZkMasked sys +
                                              Cryptix.CertiFRI.Exec.Stark.cosetBoundZk sys) ≤
                                          3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 3 →
                                        Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk
                                              Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys =
                                            true →
                                          P.statementChecks = true →
                                            Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                                have N :=
                                                  Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                have NT :=
                                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueriesZk
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                                have SQ :=
                                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys
                                                    P.bounds.toBounds 32;
                                                ∃ verifyM,
                                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                      (Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf
                                                        P k₀ sys T)
                                                      (NT + N) verifyM ∧
                                                    ∀ (A : Type)
                                                      (adv :
                                                        ByteArray →
                                                          Cryptix.CertiFRI.Oracle.OracleComp
                                                            Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                                      (Q : ℕ),
                                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                        ∀ (output : A → ByteArray × ByteArray),
                                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                              (fun out l =>
                                                                (∃ G,
                                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                                        (y : Cryptix.CertiFRI.P3.Digest),
                                                                        List.dlookup x l = some y → G x = y) ∧
                                                                      P.verifyCompactZkBytesOf G
                                                                          (Cryptix.CertiFRI.P3.Wire.encodeZkKey
                                                                            (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                              out.1.1))
                                                                          (output out.1.2).1 (output out.1.2).2 =
                                                                        true) ∧
                                                                  ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk
                                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                                      T Cryptix.CertiFRI.P3.Goldilocks.toZMod P.bounds
                                                                      (Cryptix.CertiFRI.Exec.Stark.SAttemptPrunedZk.preamble
                                                                        (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                          (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                              default).compactShape
                                                                          (output out.1.2).1 (output out.1.2).2)))
                                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                                (Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.keyedAdversaryZk
                                                                  k₀ sys T adv)
                                                                fun p =>
                                                                (p.1,
                                                                  Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
                                                                    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k₀
                                                                        default).compactShape
                                                                    (output p.2).1 (output p.2).2))
                                                              [] ≤
                                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                  2 ^ 257 +
                                                              Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLoss 12 (NT + N)
                                                                (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_preset_sq

/--
info: structure Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset : Type
number of parameters: 0
fields:
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.fri : Cryptix.CertiFRI.FriParams
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.θ : ℝ
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.L : ℕ
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.lb_pos : 1 ≤ self.fri.logBlowup
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.lb_le : self.fri.logBlowup ≤ 30
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.commitPow : self.fri.commitPowBits = 0
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.queryPow : self.fri.queryPowBits ≤ 32
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.arity : 1 < self.fri.maxLogArity
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.θ_pos : 0 < self.θ
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.θ_le_one : self.θ ≤ 1
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.gap : (1 / 2) ^ self.fri.logBlowup < self.θ ^ 2
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.list : (self.θ - (1 / 2) ^ self.fri.logBlowup) /
        (self.θ ^ 2 - (1 / 2) ^ self.fri.logBlowup) <
      ↑self.L + 1
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.agree : 1 < self.θ * 2 ^ self.fri.logBlowup
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.rbr : ∀ {D : Type}
      (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks D),
      sys.fri = self.fri →
        ∀ (hcap : 0 < sys.fri.maxLogArity),
          sys.maxLogDegree + 1 + self.fri.logBlowup ≤ 31 →
            ∀ (prm : Cryptix.CertiFRI.Stark.HidingParams)
              (v :
                Cryptix.CertiFRI.Exec.Stark.ShardView Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                  D Cryptix.CertiFRI.P3.Fp3Model)
              (hs : Cryptix.CertiFRI.Exec.Stark.SupportedZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys prm v),
              Cryptix.CertiFRI.Oracle.RbrSound ((hs.paramsMulti hcap).rounds + 2)
                (Cryptix.CertiFRI.PcsRbr.grindDoomed
                  (Cryptix.CertiFRI.Exec.powBitsMulti sys.fri
                    (Cryptix.CertiFRI.Fri.scheduleOfShape sys.fri
                      (Cryptix.CertiFRI.Exec.Stark.ShardView.shapeZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                        prm v)))
                  (Cryptix.CertiFRI.PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
                    (Cryptix.CertiFRI.Exec.Stark.starkTensorCoordMultiZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                      sys prm hs hcap)
                    self.θ (hs.paramsMulti hcap).queries))
                fun x => 3 / 4 / 2 ^ 128
constructor:
  Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset.mk (fri : Cryptix.CertiFRI.FriParams) (θ : ℝ) (L : ℕ)
    (lb_pos : 1 ≤ fri.logBlowup) (lb_le : fri.logBlowup ≤ 30) (commitPow : fri.commitPowBits = 0)
    (queryPow : fri.queryPowBits ≤ 32) (arity : 1 < fri.maxLogArity) (θ_pos : 0 < θ) (θ_le_one : θ ≤ 1)
    (gap : (1 / 2) ^ fri.logBlowup < θ ^ 2)
    (list : (θ - (1 / 2) ^ fri.logBlowup) / (θ ^ 2 - (1 / 2) ^ fri.logBlowup) < ↑L + 1)
    (agree : 1 < θ * 2 ^ fri.logBlowup)
    (rbr :
      ∀ {D : Type} (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks D),
        sys.fri = fri →
          ∀ (hcap : 0 < sys.fri.maxLogArity),
            sys.maxLogDegree + 1 + fri.logBlowup ≤ 31 →
              ∀ (prm : Cryptix.CertiFRI.Stark.HidingParams)
                (v :
                  Cryptix.CertiFRI.Exec.Stark.ShardView Cryptix.CertiFRI.P3.Goldilocks
                    Cryptix.CertiFRI.P3.GoldilocksExt3 D Cryptix.CertiFRI.P3.Fp3Model)
                (hs : Cryptix.CertiFRI.Exec.Stark.SupportedZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys prm v),
                Cryptix.CertiFRI.Oracle.RbrSound ((hs.paramsMulti hcap).rounds + 2)
                  (Cryptix.CertiFRI.PcsRbr.grindDoomed
                    (Cryptix.CertiFRI.Exec.powBitsMulti sys.fri
                      (Cryptix.CertiFRI.Fri.scheduleOfShape sys.fri
                        (Cryptix.CertiFRI.Exec.Stark.ShardView.shapeZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                          prm v)))
                    (Cryptix.CertiFRI.PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt
                      (hs.paramsMulti hcap).shift
                      (Cryptix.CertiFRI.Exec.Stark.starkTensorCoordMultiZk Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                        sys prm hs hcap)
                      θ (hs.paramsMulti hcap).queries))
                  fun x => 3 / 4 / 2 ^ 128) :
    Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.GoldilocksExt3.ZkPreset

/-! ## The statements -/

/--
info: def Cryptix.CertiFRI.Exec.Stark.ZerosZk : {F EF D K : Type} →
  [inst : Cryptix.CertiFRI.FieldOps F] →
    [inst_1 : Cryptix.CertiFRI.FieldOps EF] →
      [inst_2 : Cryptix.CertiFRI.TwoAdicOps F] →
        [inst_3 : Cryptix.CertiFRI.ExtensionOps F EF] →
          [inst_4 : Field K] →
            [inst_5 : Inhabited D] →
              Cryptix.CertiFRI.Exec.Stark.StarkModel F EF K →
                (sys : Cryptix.CertiFRI.Stark.System F D) →
                  (hdr : Cryptix.CertiFRI.Stark.ShardHeader F D) →
                    Cryptix.CertiFRI.Exec.Stark.ShardTuple sys hdr.active Cryptix.CertiFRI.Exec.Stark.w12 K →
                      K → K → K → Array K → Prop :=
fun {F EF D K} [Cryptix.CertiFRI.FieldOps F] [Cryptix.CertiFRI.FieldOps EF] [Cryptix.CertiFRI.TwoAdicOps F]
    [Cryptix.CertiFRI.ExtensionOps F EF] [Field K] [Inhabited D] M sys hdr V β γ acc0 accs =>
  ∀ (i : Fin (Cryptix.CertiFRI.Stark.activeIndices hdr.active).length),
    ∀ r < 2 ^ hdr.logDegrees.getD (↑i) 0,
      ∀ z ∈ (sys.circuits.getD (Cryptix.CertiFRI.Stark.activeIndices hdr.active)[i] default).graph.zeros,
        (Cryptix.CertiFRI.Stark.Model.sweep M.base.toModel
                (sys.circuits.getD (Cryptix.CertiFRI.Stark.activeIndices hdr.active)[i] default).graph.nodes
                (Cryptix.CertiFRI.Stark.Model.pointRow
                  (sys.circuits.getD (Cryptix.CertiFRI.Stark.activeIndices hdr.active)[i] default)
                  (2 ^ hdr.logDegrees.getD (↑i) 0) (M.gen (hdr.logDegrees.getD (↑i) 0))
                  (Cryptix.CertiFRI.Exec.Stark.colsOfTuple
                    (sys.circuits.getD (Cryptix.CertiFRI.Stark.activeIndices hdr.active)[i] default) 0 (V i))
                  (Cryptix.CertiFRI.Exec.Stark.shardPublics M β γ acc0 accs ↑i)
                  (M.gen (hdr.logDegrees.getD (↑i) 0) ^ r))).getD
            z 0 =
          0
-/
#guard_msgs in
#print Cryptix.CertiFRI.Exec.Stark.ZerosZk

/--
info: def Cryptix.CertiFRI.Exec.Stark.FixedZk : {F EF D K : Type} →
  [inst : Cryptix.CertiFRI.FieldOps F] →
    [inst_1 : Cryptix.CertiFRI.FieldOps EF] →
      [inst_2 : Cryptix.CertiFRI.TwoAdicOps F] →
        [inst_3 : Cryptix.CertiFRI.ExtensionOps F EF] →
          [inst_4 : Field K] →
            [inst_5 : Inhabited D] →
              Cryptix.CertiFRI.Exec.Stark.StarkModel F EF K →
                (sys : Cryptix.CertiFRI.Stark.System F D) →
                  Cryptix.CertiFRI.Exec.Stark.FixedTrace F →
                    (hdr : Cryptix.CertiFRI.Stark.ShardHeader F D) →
                      Cryptix.CertiFRI.Exec.Stark.ShardTuple sys hdr.active Cryptix.CertiFRI.Exec.Stark.w12 K → Prop :=
fun {F EF D K} [Cryptix.CertiFRI.FieldOps F] [Cryptix.CertiFRI.FieldOps EF] [Cryptix.CertiFRI.TwoAdicOps F]
    [Cryptix.CertiFRI.ExtensionOps F EF] [Field K] [Inhabited D] M sys T hdr V =>
  ∀ (i : Fin (Cryptix.CertiFRI.Stark.activeIndices hdr.active).length),
    (sys.preprocessedIndices.getD (Cryptix.CertiFRI.Stark.activeIndices hdr.active)[i] none).isSome = true →
      ∀
        (j :
          Fin
            (Cryptix.CertiFRI.Exec.Stark.w12
              (sys.circuits.getD (Cryptix.CertiFRI.Stark.activeIndices hdr.active)[i] default))),
        ↑j < (sys.circuits.getD (Cryptix.CertiFRI.Stark.activeIndices hdr.active)[i] default).preprocessedWidth →
          V i j = Cryptix.CertiFRI.Exec.Stark.fixedInterp M T (Cryptix.CertiFRI.Stark.activeIndices hdr.active)[i] ↑j
-/
#guard_msgs in
#print Cryptix.CertiFRI.Exec.Stark.FixedZk

