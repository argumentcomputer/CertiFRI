import Cryptix.CertiFRI.P3.Compact
import CryptixProofs.CertiFRI.P3.ByteLinkSoundness
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# The compact verifiers against a byte-level oracle

The two verifiers of compact proofs (`Cryptix/CertiFRI/P3/Compact.lean`) with every keyed BLAKE3
evaluation answered by an oracle `G : DomainSep.KeyedInput → Digest`, as `Profile.verifyBytesOf`
is `Profile.verifyBytes` against `G`:

* `Profile.verifyCompactBytesOf`: the compact bytes as a batch of one shard, checked by
  `Profile.verifyBytesOf`;
* `Profile.verifySingleOf`, `Profile.singleCheckOf`, `Profile.verifyCompactSingleBytesOf`: the
  single-proof verifier, its check of a decoded proof, and the byte-level single-proof verifier.

At `G = keyedDigest` each is the executable verifier (`verifyCompactBytesOf_keyedDigest`,
`verifyCompactSingleBytesOf_keyedDigest`).

## Main definitions

* `compactSingleOf sh claimsBytes compactBytes`: the decoded claims and proof, the attempt the
  single-proof theorems are about (no claims and the empty proof if the bytes do not decode).

## Main results

* `decodeCompactWith_canonical`, `decodeCompactV6_canonical`: an accepted encoding is the encoding
  of the decoded proof.
* `Profile.verifyCompactSingleBytesOf_eq_true`, `verifyCompactSingleBytesOf_singleCheck`: what
  acceptance of the single-proof verifier means.
* `Profile.verifyCompactBytesOf_eq_true`: what acceptance of the one-shard verifier means.
-/

namespace Cryptix.CertiFRI.P3.Wire

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark

/-! ## Canonicity -/

/-- **An accepted compact encoding is the encoding of the decoded proof**: every proof has at
most one encoding the decoder accepts. -/
theorem decodeCompactWith_canonical {IP CP : Type} {sh : CompactShape} {ip : Decoder IP}
    {cp : Decoder CP} {encIP : IP → List UInt8} {encCP : CP → List UInt8} {bytes : ByteArray}
    {p : Proof Goldilocks GoldilocksExt3 Digest IP CP}
    (h : decodeCompactWith sh ip cp encIP encCP bytes = some p) :
    encCompactProof encIP encCP p = bytes.data.toList := by
  unfold decodeCompactWith at h
  split at h
  · rename_i p' _
    by_cases he : (encCompactProof encIP encCP p' == bytes.data.toList) = true
    · simp only [he, ↓reduceIte] at h
      cases h
      exact beq_iff_eq.mp he
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **Canonicity of the transparent compact decoder**: `decodeCompactV6 sh b = some p` implies
`encodeCompactV6 p = b`. -/
theorem decodeCompactV6_canonical {sh : CompactShape} {bytes : ByteArray} {p : ShardProof}
    (h : decodeCompactV6 sh bytes = some p) : encodeCompactV6 p = bytes := by
  have e := decodeCompactWith_canonical h
  unfold encodeCompactV6
  rw [e]

/-- Two keys with the same compact layout decode compact bytes alike. -/
theorem decodeCompactV6_congr {sh sh' : CompactShape} (h : sh = sh') (bytes : ByteArray) :
    decodeCompactV6 sh bytes = decodeCompactV6 sh' bytes := by
  rw [h]

/-- The proof of a decoded single attempt whose bytes do not decode. -/
def emptyShardProof : ShardProof where
  active := #[]
  stage1Commit := default
  stage2Commit := default
  quotientCommit := default
  intermediateAccumulators := #[]
  logDegrees := #[]
  quotientOpened := #[]
  preprocessedOpened := #[]
  stage1Opened := #[]
  stage2Opened := #[]
  openingProof := ⟨#[], #[], #[], #[], #[], 0⟩

/-- The decoded claims and compact single proof, for the layout `sh` (no claims and the empty
proof if they do not decode). -/
def compactSingleOf (sh : CompactShape) (claimsBytes compactBytes : ByteArray) :
    Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
  match decodeClaims claimsBytes, decodeCompactV6 sh compactBytes with
  | some claims, some p => ⟨claims, p⟩
  | _, _ => ⟨#[], emptyShardProof⟩

end Cryptix.CertiFRI.P3.Wire

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Encoding

/-! ## The one-shard verifier against an oracle -/

/-- `Profile.verifyCompactBytes` with keyed BLAKE3 answered by `G`. -/
def Profile.verifyCompactBytesOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  match decodeKey vkBytes with
  | none => false
  | some key =>
    match compactToBatchBytes key claimsBytes compactBytes with
    | some batchBytes => P.verifyBytesOf G vkBytes claimsBytes (encodeMessages #[]) batchBytes
    | none => false

/-- **At the keyed BLAKE3 digest, the oracle form is `Profile.verifyCompactBytes`.** -/
theorem Profile.verifyCompactBytesOf_keyedDigest (P : Profile)
    (vkBytes claimsBytes compactBytes : ByteArray) :
    P.verifyCompactBytesOf keyedDigest vkBytes claimsBytes compactBytes =
      P.verifyCompactBytes vkBytes claimsBytes compactBytes := by
  unfold Profile.verifyCompactBytesOf Profile.verifyCompactBytes
  rcases decodeKey vkBytes with _ | key <;> simp only
  rcases compactToBatchBytes key claimsBytes compactBytes with _ | bb <;> simp only
  exact Profile.verifyBytesOf_keyedDigest P _ _ _ _

/-- **What acceptance by `verifyCompactBytesOf P G` means**: the key decodes, the compact bytes
and the claims describe a batch of one shard fitting the batch format, and the byte-level batch
verifier accepts its encoding with no messages. -/
theorem Profile.verifyCompactBytesOf_eq_true {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes compactBytes : ByteArray}
    (h : P.verifyCompactBytesOf G vkBytes claimsBytes compactBytes = true) :
    ∃ key batchBytes, decodeKey vkBytes = some key
      ∧ compactToBatchBytes key claimsBytes compactBytes = some batchBytes
      ∧ P.verifyBytesOf G vkBytes claimsBytes (encodeMessages #[]) batchBytes = true := by
  unfold Profile.verifyCompactBytesOf at h
  rcases hk : decodeKey vkBytes with _ | key
  · simp only [hk] at h; exact absurd h Bool.false_ne_true
  · rcases hb : compactToBatchBytes key claimsBytes compactBytes with _ | bb
    · simp only [hk, hb] at h; exact absurd h Bool.false_ne_true
    · simp only [hk, hb] at h
      exact ⟨key, bb, rfl, hb, h⟩

/-! ## The single-proof verifier against an oracle -/

/-- `Profile.verifySingle` with keyed BLAKE3 answered by `G`, in the `v6` single-proof domain. -/
def Profile.verifySingleOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (init : ChallengerState) (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (p : ShardProof) : Bool :=
  if P.multiArity then
    verifyTensorMultiArity (prunedMmcs (baseHasherOf .v6Single G))
      (prunedMmcs (ext3HasherOf .v6Single G)) (challengerOf .v6Single G) init sys claims p
  else
    verifyTensor (prunedMmcs (baseHasherOf .v6Single G)) (prunedMmcs (ext3HasherOf .v6Single G))
      (challengerOf .v6Single G) init sys claims p

/-- `verifySingleOf` with the shape check `shapeOkWith qlog`. -/
def Profile.verifySingleOfWith (qlog : Stark.Circuit Goldilocks → ℕ) (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (init : ChallengerState) (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (p : ShardProof) : Bool :=
  if P.multiArity then
    verifyTensorMultiArityWith qlog (prunedMmcs (baseHasherOf .v6Single G))
      (prunedMmcs (ext3HasherOf .v6Single G)) (challengerOf .v6Single G) init sys claims p
  else
    verifyTensorWith qlog (prunedMmcs (baseHasherOf .v6Single G)) (prunedMmcs (ext3HasherOf .v6Single G))
      (challengerOf .v6Single G) init sys claims p

/-- `Profile.singleCheck` with keyed BLAKE3 answered by `G`. -/
def Profile.singleCheckOf (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : Key)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (p : ShardProof) :
    Bool :=
  P.preambleChecks sys (oneShardBatch claims p) &&
    P.verifySingleOf G (v6SingleInit key) sys claims p

/-- `singleCheckOf` with the shape check `shapeOkWith qlog`. -/
def Profile.singleCheckOfWith (qlog : Stark.Circuit Goldilocks → ℕ) (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : Key)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (p : ShardProof) :
    Bool :=
  P.preambleChecks sys (oneShardBatch claims p) &&
    P.verifySingleOfWith (qlog := qlog) G (v6SingleInit key) sys claims p

/-- `Profile.verifyCompactSingleBytes` with keyed BLAKE3 answered by `G`. -/
def Profile.verifyCompactSingleBytesOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  if P.zk || P.stage1Pinning then false
  else
    match decodeKey vkBytes with
    | none => false
    | some key =>
      match key.toSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeCompactV6 key.compactShape compactBytes with
          | some claims, some p =>
            P.singleCheckOf G key sys claims p && P.statementAdmitted sys claims #[]
          | _, _ => false

/-- `verifyCompactSingleBytesOf` with the shape check `shapeOkWith qlog`. -/
def Profile.verifyCompactSingleBytesOfWith (qlog : Stark.Circuit Goldilocks → ℕ) (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  if P.zk || P.stage1Pinning then false
  else
    match decodeKey vkBytes with
    | none => false
    | some key =>
      match key.toSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeCompactV6 key.compactShape compactBytes with
          | some claims, some p =>
            P.singleCheckOfWith (qlog := qlog) G key sys claims p && P.statementAdmitted sys claims #[]
          | _, _ => false

/-- The single-proof Merkle hashers are those of the batch domain: the two domains share their
leaf and node keys. -/
theorem baseHasherOf_v6Single (G : DomainSep.KeyedInput → Digest) :
    baseHasherOf .v6Single G = baseHasherOf .v6Batch G := rfl

theorem ext3HasherOf_v6Single (G : DomainSep.KeyedInput → Digest) :
    ext3HasherOf .v6Single G = ext3HasherOf .v6Batch G := rfl

theorem Profile.verifySingleOf_keyedDigest (P : Profile) (init : ChallengerState)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (p : ShardProof) :
    P.verifySingleOf keyedDigest init sys claims p = P.verifySingle init sys claims p := by
  unfold Profile.verifySingleOf Profile.verifySingle v6InputMmcs v6FriMmcs challenger3V6Single
  rw [baseHasherOf_keyedDigest, ext3HasherOf_keyedDigest, challengerOf_keyedDigest]
  rfl

/-- **At the keyed BLAKE3 digest, the oracle form is `Profile.verifyCompactSingleBytes`.** -/
theorem Profile.verifyCompactSingleBytesOf_keyedDigest (P : Profile)
    (vkBytes claimsBytes compactBytes : ByteArray) :
    P.verifyCompactSingleBytesOf keyedDigest vkBytes claimsBytes compactBytes =
      P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes := by
  have hc : P.singleCheckOf keyedDigest = P.singleCheck := by
    funext key sys claims p
    unfold Profile.singleCheckOf Profile.singleCheck
    rw [Profile.verifySingleOf_keyedDigest]
  unfold Profile.verifyCompactSingleBytesOf Profile.verifyCompactSingleBytes
  rw [hc]
  rfl

/-- `verifyCompactSingleBytesOf_eq_true`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem Profile.verifyCompactSingleBytesOf_eq_trueWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile}
    {G : DomainSep.KeyedInput → Digest} {vkBytes claimsBytes compactBytes : ByteArray}
    (h : P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes = true) :
    P.zk = false ∧ P.stage1Pinning = false ∧ ∃ key sys claims p,
      decodeKey vkBytes = some key ∧ key.toSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some claims
        ∧ decodeCompactV6 key.compactShape compactBytes = some p
        ∧ P.singleCheckOfWith (qlog := qlog) G key sys claims p = true
        ∧ P.statementAdmitted sys claims #[] = true := by
  unfold Profile.verifyCompactSingleBytesOfWith at h
  cases hzk : P.zk <;> cases hp : P.stage1Pinning <;>
    simp only [hzk, hp, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨rfl, rfl, ?_⟩
  rcases hk : decodeKey vkBytes with _ | key
  · simp only [hk] at h; exact absurd h Bool.false_ne_true
  · simp only [hk] at h
    rcases hs : key.toSystem with _ | sys
    · simp only [hs] at h; exact absurd h Bool.false_ne_true
    · simp only [hs] at h
      by_cases hf : sys.fri = P.fri
      · simp only [hf, ne_eq, not_true_eq_false, ↓reduceIte] at h
        rcases hc : decodeClaims claimsBytes with _ | claims
        · simp only [hc] at h; exact absurd h Bool.false_ne_true
        · rcases hd : decodeCompactV6 key.compactShape compactBytes with _ | p
          · simp only [hc, hd] at h; exact absurd h Bool.false_ne_true
          · simp only [hc, hd, Bool.and_eq_true] at h
            exact ⟨key, sys, claims, p, rfl, hs, hf, rfl, hd,
              h.1, h.2⟩
      · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte] at h
        exact absurd h Bool.false_ne_true

/-- **What acceptance by `verifyCompactSingleBytesOf P G` means**, unfolded. -/
theorem Profile.verifyCompactSingleBytesOf_eq_true {P : Profile}
    {G : DomainSep.KeyedInput → Digest} {vkBytes claimsBytes compactBytes : ByteArray}
    (h : P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes = true) :
    P.zk = false ∧ P.stage1Pinning = false ∧ ∃ key sys claims p,
      decodeKey vkBytes = some key ∧ key.toSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some claims
        ∧ decodeCompactV6 key.compactShape compactBytes = some p
        ∧ P.singleCheckOf G key sys claims p = true
        ∧ P.statementAdmitted sys claims #[] = true :=
  Profile.verifyCompactSingleBytesOf_eq_trueWith (qlog := Stark.quotientLog) (h := h)

/-- `verifyCompactSingleBytesOf_singleCheck`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyCompactSingleBytesOf_singleCheckWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes compactBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (h : P.verifyCompactSingleBytesOfWith (qlog := qlog) G vkBytes claimsBytes compactBytes = true) :
    sys.fri = P.fri ∧
      P.singleCheckOfWith (qlog := qlog) G key sys (compactSingleOf key.compactShape claimsBytes compactBytes).claims
        (compactSingleOf key.compactShape claimsBytes compactBytes).proof = true ∧
      P.statementAdmitted sys (compactSingleOf key.compactShape claimsBytes compactBytes).claims
        #[] = true := by
  obtain ⟨-, -, key', sys', claims, p, hk', hs', hf, hc, hp, hchk, hst⟩ :=
    (Profile.verifyCompactSingleBytesOf_eq_trueWith (qlog := qlog)) h
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  have ho : compactSingleOf key.compactShape claimsBytes compactBytes = ⟨claims, p⟩ := by
    simp only [compactSingleOf, hc, hp]
  rw [ho]
  exact ⟨hf, hchk, hst⟩

/-- What acceptance by `verifyCompactSingleBytesOf P G` gives for the decoded attempt. -/
theorem verifyCompactSingleBytesOf_singleCheck {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes compactBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (h : P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes = true) :
    sys.fri = P.fri ∧
      P.singleCheckOf G key sys (compactSingleOf key.compactShape claimsBytes compactBytes).claims
        (compactSingleOf key.compactShape claimsBytes compactBytes).proof = true ∧
      P.statementAdmitted sys (compactSingleOf key.compactShape claimsBytes compactBytes).claims
        #[] = true :=
  verifyCompactSingleBytesOf_singleCheckWith (qlog := Stark.quotientLog) (hk := hk) (hs := hs) (h := h)

/-- The single check's preamble is the preamble of the decoded attempt. -/
theorem oneShardBatch_preamble (claims : Array (Array Goldilocks)) (p : ShardProof) :
    (oneShardBatch claims p).preamble =
      (⟨claims, p⟩ : Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest).preamble := rfl

end Cryptix.CertiFRI.Stark
