import CertiFriProofs.P3.VerifyBytesPinnedWeak

/-!
# Statement locks and axiom pins for the pinned verifier without the quotient-domain bound
(`CertiFri/Stark/PinnedWeak.lean`, `CertiFriP3/VerifyBytesPinnedWeak.lean`,
`Exec/Stark/PinnedWeak.lean`, `P3/VerifyBytesPinnedWeak.lean`)

* The shape check with a quotient-domain bound `qlog` (`shapeOkWith`), the shape check without it
  (`shapeOkWeak`), and the pinned verifiers built on them; the shipped verifiers are the instances
  at `quotientLog`.
* A smaller bound accepts more: every proof and batch the shipped verifiers accept, the weak
  verifiers accept.
* The pinned byte-level soundness theorems for every `qlog`, and their instances for the weak
  verifier, with the bounds and conclusions of the shipped theorems.
-/

namespace CertiFri.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000

/--
info: @Stark.quotientLog : {F : Type} → Stark.Circuit F → ℕ
-/
#guard_msgs in
#check @CertiFri.Stark.quotientLog

/--
info: 'CertiFri.Stark.quotientLog' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.quotientLog

/--
info: @Stark.shapeOkWith : {F EF D InputProof CommitProof : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] →
      [ExtensionOps F EF] → (Stark.Circuit F → ℕ) → Stark.System F D → Stark.Proof F EF D InputProof CommitProof → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.shapeOkWith

/--
info: 'CertiFri.Stark.shapeOkWith' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.shapeOkWith

/--
info: @Stark.shapeOkWeak : {F EF D InputProof CommitProof : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] → [ExtensionOps F EF] → Stark.System F D → Stark.Proof F EF D InputProof CommitProof → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.shapeOkWeak

/--
info: 'CertiFri.Stark.shapeOkWeak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.shapeOkWeak

/--
info: @Stark.shardOkPinnedWith : {σ F EF D : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] →
      [TwoAdicOps F] →
        [ExtensionOps F EF] →
          [Inhabited D] →
            [BEq D] →
              (Stark.Circuit F → ℕ) →
                Bool →
                  (inputMmcs : Mmcs F D) →
                    (friMmcs : Mmcs EF D) →
                      Challenger σ F EF D →
                        Stark.System F D →
                          σ →
                            EF →
                              EF →
                                EF →
                                  ℕ →
                                    Stark.ShardHeader F D →
                                      Array (Array EF) →
                                        Stark.Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.shardOkPinnedWith

/--
info: 'CertiFri.Stark.shardOkPinnedWith' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.shardOkPinnedWith

/--
info: @Stark.verifyBatchPinnedWith : {σ F EF D : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] →
      [TwoAdicOps F] →
        [ExtensionOps F EF] →
          [Inhabited D] →
            [BEq D] →
              (Stark.Circuit F → ℕ) →
                Bool →
                  (inputMmcs : Mmcs F D) →
                    (friMmcs : Mmcs EF D) →
                      Challenger σ F EF D →
                        σ →
                          Stark.System F D →
                            Stark.PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.verifyBatchPinnedWith

/--
info: 'CertiFri.Stark.verifyBatchPinnedWith' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.verifyBatchPinnedWith

/--
info: @Stark.verifyBatchPinnedWeak : {σ F EF D : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] →
      [TwoAdicOps F] →
        [ExtensionOps F EF] →
          [Inhabited D] →
            [BEq D] →
              Bool →
                (inputMmcs : Mmcs F D) →
                  (friMmcs : Mmcs EF D) →
                    Challenger σ F EF D →
                      σ →
                        Stark.System F D → Stark.PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.verifyBatchPinnedWeak

/--
info: 'CertiFri.Stark.verifyBatchPinnedWeak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.verifyBatchPinnedWeak

/--
info: @Stark.verifyBatchTensorPinnedWeak : {σ F EF D : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] →
      [TwoAdicOps F] →
        [ExtensionOps F EF] →
          [Inhabited D] →
            [BEq D] →
              (inputMmcs : Mmcs F D) →
                (friMmcs : Mmcs EF D) →
                  Challenger σ F EF D →
                    σ → Stark.System F D → Stark.PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.verifyBatchTensorPinnedWeak

/--
info: 'CertiFri.Stark.verifyBatchTensorPinnedWeak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.verifyBatchTensorPinnedWeak

/--
info: @Stark.verifyBatchTensorMultiArityPinnedWeak : {σ F EF D : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] →
      [TwoAdicOps F] →
        [ExtensionOps F EF] →
          [Inhabited D] →
            [BEq D] →
              (inputMmcs : Mmcs F D) →
                (friMmcs : Mmcs EF D) →
                  Challenger σ F EF D →
                    σ → Stark.System F D → Stark.PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.verifyBatchTensorMultiArityPinnedWeak

/--
info: 'CertiFri.Stark.verifyBatchTensorMultiArityPinnedWeak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.verifyBatchTensorMultiArityPinnedWeak

/--
info: Stark.Profile.verifyBatchPinnedWith : (Stark.Circuit P3.Goldilocks → ℕ) →
  Stark.Profile → P3.ChallengerState → Stark.System P3.Goldilocks P3.Digest → P3.Wire.PinnedBatch → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyBatchPinnedWith

/--
info: 'CertiFri.Stark.Profile.verifyBatchPinnedWith' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyBatchPinnedWith

/--
info: Stark.Profile.verifyBytesPinnedWith : (Stark.Circuit P3.Goldilocks → ℕ) →
  Stark.Profile → ByteArray → ByteArray → ByteArray → ByteArray → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyBytesPinnedWith

/--
info: 'CertiFri.Stark.Profile.verifyBytesPinnedWith' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyBytesPinnedWith

/--
info: Stark.Profile.verifyBatchPinnedWeak : Stark.Profile →
  P3.ChallengerState → Stark.System P3.Goldilocks P3.Digest → P3.Wire.PinnedBatch → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyBatchPinnedWeak

/--
info: 'CertiFri.Stark.Profile.verifyBatchPinnedWeak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyBatchPinnedWeak

/--
info: Stark.Profile.verifyBytesPinnedWeak : Stark.Profile → ByteArray → ByteArray → ByteArray → ByteArray → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyBytesPinnedWeak

/--
info: 'CertiFri.Stark.Profile.verifyBytesPinnedWeak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyBytesPinnedWeak

/--
info: @Stark.shapeOk_eq_shapeOkWith : ∀ {F EF D InputProof CommitProof : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : ExtensionOps F EF] (sys : Stark.System F D) (proof : Stark.Proof F EF D InputProof CommitProof),
  Stark.shapeOk sys proof = Stark.shapeOkWith Stark.quotientLog sys proof
-/
#guard_msgs in
#check @CertiFri.Stark.shapeOk_eq_shapeOkWith

/--
info: 'CertiFri.Stark.shapeOk_eq_shapeOkWith' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.shapeOk_eq_shapeOkWith

/--
info: @Stark.shapeOkWeak_eq_shapeOkWith : ∀ {F EF D InputProof CommitProof : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : ExtensionOps F EF] (sys : Stark.System F D) (proof : Stark.Proof F EF D InputProof CommitProof),
  Stark.shapeOkWeak sys proof = Stark.shapeOkWith (fun x => 0) sys proof
-/
#guard_msgs in
#check @CertiFri.Stark.shapeOkWeak_eq_shapeOkWith

/--
info: 'CertiFri.Stark.shapeOkWeak_eq_shapeOkWith' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.shapeOkWeak_eq_shapeOkWith

/--
info: @Stark.shardOkPinned_eq_with : ∀ {σ F EF D : Type} [inst : FieldOps F] [inst_1 : FieldOps EF] [inst_2 : TwoAdicOps F]
  [inst_3 : ExtensionOps F EF] [inst_4 : Inhabited D] [inst_5 : BEq D] (multiArity : Bool) (inputMmcs : Mmcs F D)
  (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (sys : Stark.System F D) (s : σ) (beta gamma z0 : EF) (shard : ℕ)
  (header : Stark.ShardHeader F D) (pins : Array (Array EF))
  (proof : Stark.Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof),
  Stark.shardOkPinned multiArity inputMmcs friMmcs chal sys s beta gamma z0 shard header pins proof =
    Stark.shardOkPinnedWith Stark.quotientLog multiArity inputMmcs friMmcs chal sys s beta gamma z0 shard header pins
      proof
-/
#guard_msgs in
#check @CertiFri.Stark.shardOkPinned_eq_with

/--
info: 'CertiFri.Stark.shardOkPinned_eq_with' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.shardOkPinned_eq_with

/--
info: @Stark.verifyBatchPinned_eq_with : ∀ {σ F EF D : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Inhabited D] [inst_5 : BEq D] (multiArity : Bool)
  (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D) (init : σ) (sys : Stark.System F D)
  (pb : Stark.PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof),
  Stark.verifyBatchPinned multiArity inputMmcs friMmcs chal init sys pb =
    Stark.verifyBatchPinnedWith Stark.quotientLog multiArity inputMmcs friMmcs chal init sys pb
-/
#guard_msgs in
#check @CertiFri.Stark.verifyBatchPinned_eq_with

/--
info: 'CertiFri.Stark.verifyBatchPinned_eq_with' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.verifyBatchPinned_eq_with

/--
info: Stark.Profile.verifyBatchPinned_eq_with : ∀ (P : Stark.Profile) (init : P3.ChallengerState)
  (sys : Stark.System P3.Goldilocks P3.Digest) (pb : P3.Wire.PinnedBatch),
  P.verifyBatchPinned init sys pb = Stark.Profile.verifyBatchPinnedWith Stark.quotientLog P init sys pb
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyBatchPinned_eq_with

/--
info: 'CertiFri.Stark.Profile.verifyBatchPinned_eq_with' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyBatchPinned_eq_with

/--
info: Stark.Profile.verifyBytesPinned_eq_with : ∀ (P : Stark.Profile)
  (vkBytes claimsBytes messagesBytes proofBytes : ByteArray),
  P.verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes =
    Stark.Profile.verifyBytesPinnedWith Stark.quotientLog P vkBytes claimsBytes messagesBytes proofBytes
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyBytesPinned_eq_with

/--
info: 'CertiFri.Stark.Profile.verifyBytesPinned_eq_with' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyBytesPinned_eq_with

/--
info: @Exec.Stark.shapeOkWith_mono : ∀ {F EF D InputProof CommitProof : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : ExtensionOps F EF] {qlog qlog' : Stark.Circuit F → ℕ},
  (∀ (c : Stark.Circuit F), qlog' c ≤ qlog c) →
    ∀ {sys : Stark.System F D} {proof : Stark.Proof F EF D InputProof CommitProof},
      Stark.shapeOkWith qlog sys proof = true → Stark.shapeOkWith qlog' sys proof = true
-/
#guard_msgs in
#check @CertiFri.Exec.Stark.shapeOkWith_mono

/--
info: 'CertiFri.Exec.Stark.shapeOkWith_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.shapeOkWith_mono

/--
info: @Exec.Stark.shapeOkWeak_of_shapeOkWith : ∀ {F EF D InputProof CommitProof : Type} [inst : FieldOps F]
  [inst_1 : FieldOps EF] [inst_2 : ExtensionOps F EF] {qlog : Stark.Circuit F → ℕ} {sys : Stark.System F D}
  {proof : Stark.Proof F EF D InputProof CommitProof},
  Stark.shapeOkWith qlog sys proof = true → Stark.shapeOkWeak sys proof = true
-/
#guard_msgs in
#check @CertiFri.Exec.Stark.shapeOkWeak_of_shapeOkWith

/--
info: 'CertiFri.Exec.Stark.shapeOkWeak_of_shapeOkWith' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.shapeOkWeak_of_shapeOkWith

/--
info: @Exec.Stark.shapeOkWeak_of_shapeOk : ∀ {F EF D InputProof CommitProof : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : ExtensionOps F EF] {sys : Stark.System F D} {proof : Stark.Proof F EF D InputProof CommitProof},
  Stark.shapeOk sys proof = true → Stark.shapeOkWeak sys proof = true
-/
#guard_msgs in
#check @CertiFri.Exec.Stark.shapeOkWeak_of_shapeOk

/--
info: 'CertiFri.Exec.Stark.shapeOkWeak_of_shapeOk' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.shapeOkWeak_of_shapeOk

/--
info: @Exec.Stark.shardOkPinnedWith_mono : ∀ {σ F EF D : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Inhabited D] [inst_5 : BEq D]
  {qlog qlog' : Stark.Circuit F → ℕ},
  (∀ (c : Stark.Circuit F), qlog' c ≤ qlog c) →
    ∀ {multiArity : Bool} {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D}
      {sys : Stark.System F D} {s : σ} {beta gamma z0 : EF} {shard : ℕ} {header : Stark.ShardHeader F D}
      {pins : Array (Array EF)} {proof : Stark.Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof},
      Stark.shardOkPinnedWith qlog multiArity inputMmcs friMmcs chal sys s beta gamma z0 shard header pins proof =
          true →
        Stark.shardOkPinnedWith qlog' multiArity inputMmcs friMmcs chal sys s beta gamma z0 shard header pins proof =
          true
-/
#guard_msgs in
#check @CertiFri.Exec.Stark.shardOkPinnedWith_mono

/--
info: 'CertiFri.Exec.Stark.shardOkPinnedWith_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.shardOkPinnedWith_mono

/--
info: @Exec.Stark.verifyBatchPinnedWith_mono : ∀ {σ F EF D : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Inhabited D] [inst_5 : BEq D]
  {qlog qlog' : Stark.Circuit F → ℕ},
  (∀ (c : Stark.Circuit F), qlog' c ≤ qlog c) →
    ∀ {multiArity : Bool} {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {init : σ}
      {sys : Stark.System F D} {pb : Stark.PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof},
      Stark.verifyBatchPinnedWith qlog multiArity inputMmcs friMmcs chal init sys pb = true →
        Stark.verifyBatchPinnedWith qlog' multiArity inputMmcs friMmcs chal init sys pb = true
-/
#guard_msgs in
#check @CertiFri.Exec.Stark.verifyBatchPinnedWith_mono

/--
info: 'CertiFri.Exec.Stark.verifyBatchPinnedWith_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.verifyBatchPinnedWith_mono

/--
info: @Exec.Stark.verifyBatchPinnedWeak_of_verifyBatchPinned : ∀ {σ F EF D : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Inhabited D] [inst_5 : BEq D] {multiArity : Bool}
  {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {init : σ} {sys : Stark.System F D}
  {pb : Stark.PinnedBatchProof F EF D inputMmcs.MultiProof friMmcs.MultiProof},
  Stark.verifyBatchPinned multiArity inputMmcs friMmcs chal init sys pb = true →
    Stark.verifyBatchPinnedWeak multiArity inputMmcs friMmcs chal init sys pb = true
-/
#guard_msgs in
#check @CertiFri.Exec.Stark.verifyBatchPinnedWeak_of_verifyBatchPinned

/--
info: 'CertiFri.Exec.Stark.verifyBatchPinnedWeak_of_verifyBatchPinned' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Exec.Stark.verifyBatchPinnedWeak_of_verifyBatchPinned

/--
info: Stark.Profile.verifyBytesPinnedOfWith : (Stark.Circuit P3.Goldilocks → ℕ) →
  Stark.Profile → (P3.DomainSep.KeyedInput → P3.Digest) → ByteArray → ByteArray → ByteArray → ByteArray → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyBytesPinnedOfWith

/--
info: 'CertiFri.Stark.Profile.verifyBytesPinnedOfWith' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyBytesPinnedOfWith

/--
info: @Stark.Profile.verifyBytesPinnedOf_keyedDigestWith : ∀ {qlog : Stark.Circuit P3.Goldilocks → ℕ} (P : Stark.Profile)
  (vkBytes claimsBytes messagesBytes proofBytes : ByteArray),
  Stark.Profile.verifyBytesPinnedOfWith qlog P P3.Encoding.keyedDigest vkBytes claimsBytes messagesBytes proofBytes =
    Stark.Profile.verifyBytesPinnedWith qlog P vkBytes claimsBytes messagesBytes proofBytes
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyBytesPinnedOf_keyedDigestWith

/--
info: 'CertiFri.Stark.Profile.verifyBytesPinnedOf_keyedDigestWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyBytesPinnedOf_keyedDigestWith

/--
info: Stark.Profile.verifyBytesPinnedWeakOf : Stark.Profile →
  (P3.DomainSep.KeyedInput → P3.Digest) → ByteArray → ByteArray → ByteArray → ByteArray → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyBytesPinnedWeakOf

/--
info: 'CertiFri.Stark.Profile.verifyBytesPinnedWeakOf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyBytesPinnedWeakOf

/--
info: Stark.Profile.pinnedBatchCheckWeakOf : Stark.Profile →
  P3.Wire.Key →
    Stark.System P3.Goldilocks P3.Digest → (P3.DomainSep.KeyedInput → P3.Digest) → P3.Wire.PinnedBatch → Bool
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.pinnedBatchCheckWeakOf

/--
info: 'CertiFri.Stark.Profile.pinnedBatchCheckWeakOf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.pinnedBatchCheckWeakOf

/--
info: Stark.Profile.verifyBytesPinnedWeakOf_keyedDigest : ∀ (P : Stark.Profile)
  (vkBytes claimsBytes messagesBytes proofBytes : ByteArray),
  P.verifyBytesPinnedWeakOf P3.Encoding.keyedDigest vkBytes claimsBytes messagesBytes proofBytes =
    P.verifyBytesPinnedWeak vkBytes claimsBytes messagesBytes proofBytes
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyBytesPinnedWeakOf_keyedDigest

/--
info: 'CertiFri.Stark.Profile.verifyBytesPinnedWeakOf_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyBytesPinnedWeakOf_keyedDigest

/--
info: @Stark.Profile.verifyBatchPinnedWith_mono : ∀ {qlog qlog' : Stark.Circuit P3.Goldilocks → ℕ},
  (∀ (c : Stark.Circuit P3.Goldilocks), qlog' c ≤ qlog c) →
    ∀ {P : Stark.Profile} {init : P3.ChallengerState} {sys : Stark.System P3.Goldilocks P3.Digest}
      {pb : P3.Wire.PinnedBatch},
      Stark.Profile.verifyBatchPinnedWith qlog P init sys pb = true →
        Stark.Profile.verifyBatchPinnedWith qlog' P init sys pb = true
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyBatchPinnedWith_mono

/--
info: 'CertiFri.Stark.Profile.verifyBatchPinnedWith_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyBatchPinnedWith_mono

/--
info: @Stark.Profile.verifyBytesPinnedWith_mono : ∀ {qlog qlog' : Stark.Circuit P3.Goldilocks → ℕ},
  (∀ (c : Stark.Circuit P3.Goldilocks), qlog' c ≤ qlog c) →
    ∀ {P : Stark.Profile} {vkBytes claimsBytes messagesBytes proofBytes : ByteArray},
      Stark.Profile.verifyBytesPinnedWith qlog P vkBytes claimsBytes messagesBytes proofBytes = true →
        Stark.Profile.verifyBytesPinnedWith qlog' P vkBytes claimsBytes messagesBytes proofBytes = true
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyBytesPinnedWith_mono

/--
info: 'CertiFri.Stark.Profile.verifyBytesPinnedWith_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyBytesPinnedWith_mono

/--
info: @Stark.Profile.verifyBytesPinnedWeak_of_verifyBytesPinned : ∀ {P : Stark.Profile}
  {vkBytes claimsBytes messagesBytes proofBytes : ByteArray},
  P.verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes = true →
    P.verifyBytesPinnedWeak vkBytes claimsBytes messagesBytes proofBytes = true
-/
#guard_msgs in
#check @CertiFri.Stark.Profile.verifyBytesPinnedWeak_of_verifyBytesPinned

/--
info: 'CertiFri.Stark.Profile.verifyBytesPinnedWeak_of_verifyBytesPinned' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Stark.Profile.verifyBytesPinnedWeak_of_verifyBytesPinned

/--
info: P3.VerifyBytesPinnedWeak.fixedCheckWeakOf : Stark.Profile →
  P3.Wire.Key →
    Stark.System P3.Goldilocks P3.Digest →
      Exec.Stark.FixedTrace P3.Goldilocks →
        (P3.DomainSep.KeyedInput → P3.Digest) → P3.Digest × P3.Wire.PinnedBatch → Bool
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedWeak.fixedCheckWeakOf

/--
info: 'CertiFri.P3.VerifyBytesPinnedWeak.fixedCheckWeakOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedWeak.fixedCheckWeakOf

/--
info: @P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_finalWith : ∀ {qlog : Stark.Circuit P3.Goldilocks → ℕ}
  {P : Stark.Profile} {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                        have c := P.bounds.shards + 11;
                        have slots := max P.fri.numQueries sys.fri.numQueries + 1;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier
                              (fun G pb => Stark.Profile.pinnedBatchCheckOfWith qlog P key sys G pb) N verifyM ∧
                            ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              adv.QueryBound Q →
                                6 *
                                      (c * (Q + N) +
                                        P.bounds.shards *
                                          Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) ≤
                                    2 ^ 128 →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                Stark.Profile.verifyBytesPinnedOfWith qlog P G vkBytes (output out.1).1
                                                    (output out.1).2.1 (output out.1).2.2 =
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
                                      ↑(c * (Q + N) +
                                              P.bounds.shards *
                                                Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) /
                                          2 ^ 128 +
                                        ((↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2)
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_finalWith

/--
info: 'CertiFri.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_finalWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_finalWith

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checkedWith : ∀
  {qlog : Stark.Circuit P3.Goldilocks → ℕ} {P : Stark.Profile} {k₀ : P3.Wire.Key}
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
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier
                                      (P3.ByteLinkPinnedFixed.fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      Stark.Profile.verifyBytesPinnedOfWith qlog P G
                                                          (P3.Wire.encodeKey
                                                            (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                      P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1.2).2.2).batch.preamble)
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
#check @CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checkedWith

/--
info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checkedWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checkedWith

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_fieldWith : ∀
  {qlog : Stark.Circuit P3.Goldilocks → ℕ} {P : Stark.Profile} {k₀ : P3.Wire.Key}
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
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier
                                    (P3.ByteLinkPinnedFixed.fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    Stark.Profile.verifyBytesPinnedOfWith qlog P G
                                                        (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬Exec.Stark.BatchStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel
                                                    sys T P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf
                                                          (output out.1.2).2.2).batch.preamble)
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
#check @CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_fieldWith

/--
info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_fieldWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_fieldWith

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tightWith : ∀
  {qlog : Stark.Circuit P3.Goldilocks → ℕ} {P : Stark.Profile} {k₀ : P3.Wire.Key}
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
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier
                                    (P3.ByteLinkPinnedFixed.fixedCheckOfWith qlog P k₀ sys T) (NT + N) verifyM ∧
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
                                                      Stark.Profile.verifyBytesPinnedOfWith qlog P G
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
#check @CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tightWith

/--
info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tightWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tightWith

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixedWith : ∀ {qlog : Stark.Circuit P3.Goldilocks → ℕ}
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
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier
                                      (fun G pb => Stark.Profile.pinnedBatchCheckOfWith qlog P k sys G pb) N verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      Stark.Profile.verifyBytesPinnedOfWith qlog P G
                                                          (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                                          (output out.1).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHolds P3.GoldilocksExt3.starkModel sys
                                                      (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1).2.2).batch.preamble)
                                              (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixedWith

/--
info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixedWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixedWith

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_fieldWith : ∀
  {qlog : Stark.Circuit P3.Goldilocks → ℕ} {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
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
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier
                                    (fun G pb => Stark.Profile.pinnedBatchCheckOfWith qlog P k sys G pb) N verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    Stark.Profile.verifyBytesPinnedOfWith qlog P G (P3.Wire.encodeKey k)
                                                        (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬Exec.Stark.BatchStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel
                                                    sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                              P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_fieldWith

/--
info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_fieldWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_fieldWith

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tightWith : ∀
  {qlog : Stark.Circuit P3.Goldilocks → ℕ} {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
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
                                P3.ByteLink.ComputesByteVerifier
                                    (fun G pb => Stark.Profile.pinnedBatchCheckOfWith qlog P k sys G pb) N verifyM ∧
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
                                                      Stark.Profile.verifyBytesPinnedOfWith qlog P G
                                                          (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                                          (output out.1).2.2 =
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
#check @CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tightWith

/--
info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tightWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tightWith

/--
info: @P3.KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checkedWith : ∀
  {qlog : Stark.Circuit P3.Goldilocks → ℕ} {P : Stark.Profile} {vkBytes : ByteArray}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinnedImported Stark.Preset.binary vkBytes T false true = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toPinnedSystem = some sys ∧
          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                P3.Wire.encodeKey k ∧
              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                  (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                  (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                          attempt).Outcome
                      [] out l →
                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
                    Stark.Profile.verifyBytesPinnedOfWith qlog P G vkBytes claimsBytes messagesBytes proofBytes =
                      Stark.Profile.verifyBytesPinnedOfWith qlog P G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                        proofBytes) ∧
                  have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                  have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOfWith qlog P k sys T) (NT + N)
                        verifyM ∧
                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                          (∀ (vk : ByteArray),
                              Oracle.OracleComp.QueryCost
                                (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk)
                                W) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          Stark.Profile.verifyBytesPinnedOfWith qlog P G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T
                                          P3.Goldilocks.toZMod P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checkedWith

/--
info: 'CertiFri.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checkedWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checkedWith

/--
info: @P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_final : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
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
                        have c := P.bounds.shards + 11;
                        have slots := max P.fri.numQueries sys.fri.numQueries + 1;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckWeakOf key sys G pb) N
                              verifyM ∧
                            ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              adv.QueryBound Q →
                                6 *
                                      (c * (Q + N) +
                                        P.bounds.shards *
                                          Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) ≤
                                    2 ^ 128 →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedWeakOf G vkBytes (output out.1).1 (output out.1).2.1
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
                                      ↑(c * (Q + N) +
                                              P.bounds.shards *
                                                Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) /
                                          2 ^ 128 +
                                        ((↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2)
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_final

/--
info: 'CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_final

/--
info: @P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_keyed_checked : ∀ {P : Stark.Profile}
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
                                  P3.ByteLink.ComputesByteVerifier
                                      (P3.VerifyBytesPinnedWeak.fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedWeakOf G
                                                          (P3.Wire.encodeKey
                                                            (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                      P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1.2).2.2).batch.preamble)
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
#check @CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_keyed_checked

/--
info: 'CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_keyed_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_keyed_checked

/--
info: @P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field : ∀ {P : Stark.Profile}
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
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesPinnedWeak.fixedCheckWeakOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedWeakOf G
                                                        (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬Exec.Stark.BatchStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel
                                                    sys T P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf
                                                          (output out.1.2).2.2).batch.preamble)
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
#check @CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field

/--
info: 'CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field

/--
info: @P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field_base_tight : ∀ {P : Stark.Profile}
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
                                P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesPinnedWeak.fixedCheckWeakOf P k₀ sys T)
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
                                                      P.verifyBytesPinnedWeakOf G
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
#check @CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field_base_tight

/--
info: 'CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field_base_tight

/--
info: @P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_noFixed : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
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
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckWeakOf k sys G pb) N
                                      verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedWeakOf G (P3.Wire.encodeKey k) (output out.1).1
                                                          (output out.1).2.1 (output out.1).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHolds P3.GoldilocksExt3.starkModel sys
                                                      (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1).2.2).batch.preamble)
                                              (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_noFixed

/--
info: 'CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_noFixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_noFixed

/--
info: @P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field : ∀ {P : Stark.Profile}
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
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckWeakOf k sys G pb) N
                                    verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedWeakOf G (P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬Exec.Stark.BatchStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel
                                                    sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                              P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field

/--
info: 'CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field

/--
info: @P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field_base_tight : ∀ {P : Stark.Profile}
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
                                P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckWeakOf k sys G pb) N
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
                                                      P.verifyBytesPinnedWeakOf G (P3.Wire.encodeKey k) (output out.1).1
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
#check @CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field_base_tight

/--
info: 'CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field_base_tight

/--
info: @P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_imported_plain_field_base_tight_checked : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinnedImported Stark.Preset.binary vkBytes T false true = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toPinnedSystem = some sys ∧
          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                P3.Wire.encodeKey k ∧
              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                  (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                  (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                          attempt).Outcome
                      [] out l →
                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
                    P.verifyBytesPinnedWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
                      P.verifyBytesPinnedWeakOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes) ∧
                  have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                  have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesPinnedWeak.fixedCheckWeakOf P k sys T) (NT + N)
                        verifyM ∧
                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                          (∀ (vk : ByteArray),
                              Oracle.OracleComp.QueryCost
                                (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk)
                                W) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedWeakOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T
                                          P3.Goldilocks.toZMod P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_imported_plain_field_base_tight_checked

/--
info: 'CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_imported_plain_field_base_tight_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedWeak_soundness_v6_569_imported_plain_field_base_tight_checked

/--
info: @P3.VerifyBytesPinnedWeak.heights_of_verifyBytesPinnedOf_weak : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d)) →
      ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest} {claimsBytes messagesBytes proofBytes : ByteArray},
        P.verifyBytesPinnedWeakOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes messagesBytes
              proofBytes =
            true →
          ∀ q ∈ Exec.Stark.shardPairs (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble,
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
              2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedWeak.heights_of_verifyBytesPinnedOf_weak

/--
info: 'CertiFri.P3.VerifyBytesPinnedWeak.heights_of_verifyBytesPinnedOf_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedWeak.heights_of_verifyBytesPinnedOf_weak

/--
info: @P3.VerifyBytesPinnedWeak.twoAdic_of_verifyBytesPinnedOf_weak : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d)) →
      sys.FixedOk →
        ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest} {claimsBytes messagesBytes proofBytes : ByteArray},
          P.verifyBytesPinnedWeakOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes
                messagesBytes proofBytes =
              true →
            ∀ q ∈ Exec.Stark.shardPairs (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble,
              q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity P3.Goldilocks
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedWeak.twoAdic_of_verifyBytesPinnedOf_weak

/--
info: 'CertiFri.P3.VerifyBytesPinnedWeak.twoAdic_of_verifyBytesPinnedOf_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedWeak.twoAdic_of_verifyBytesPinnedOf_weak

/--
info: @P3.VerifyBytesPinnedWeak.verifyBytesPinnedOf_congr_key_weak : ∀ {P : Stark.Profile}
  {G : P3.DomainSep.KeyedInput → P3.Digest} {a b : ByteArray},
  P3.Wire.decodeKey a = P3.Wire.decodeKey b →
    ∀ (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesPinnedWeakOf G a claimsBytes messagesBytes proofBytes =
        P.verifyBytesPinnedWeakOf G b claimsBytes messagesBytes proofBytes
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedOf_congr_key_weak

/--
info: 'CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedOf_congr_key_weak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedWeak.verifyBytesPinnedOf_congr_key_weak

end CertiFri.Audit128
