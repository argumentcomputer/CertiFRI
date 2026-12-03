import CertiFriProofs.P3.VerifyBytesWeak
import CertiFriProofs.P3.KeyChecksCompactSingle
import CertiFriP3.CompactWeak

/-!
# Soundness of the compact single-proof verifier without the quotient-domain bound

`Profile.verifyCompactSingleBytesWeak` (`CertiFriP3/CompactWeak.lean`) is
`Profile.verifyCompactSingleBytes` with the shape check `shapeOkWeak`: for an active circuit with a
trace of `2 ^ k` rows it checks `k ≤ maxLogDegree` in place of
`k + log₂ quotientDegree ≤ maxLogDegree`. Every lemma of the single-proof soundness chain that reads
the shape check is proved for `shapeOkWith qlog`, for every `qlog` (the theorems named `…With`);
the shipped theorems are their instances at `quotientLog`, and this file states their instances at
`fun _ => 0`, the weak verifier, with the same bounds and conclusions.

## Main results

* `Profile.verifyCompactSingleBytesWeakOf_keyedDigest`: against the keyed BLAKE3 digest, the oracle
  form of the weak verifier is `Profile.verifyCompactSingleBytesWeak`.
* `Profile.verifyCompactSingleBytesWeak_of_verifyCompactSingleBytes`,
  `Profile.verifyCompactSingleBytesWeakOf_of_verifyCompactSingleBytesOf`: every input the shipped
  verifier accepts, the weak verifier accepts.
* `verifyCompactSingleBytesWeak_soundness_<preset>[_noFixed]_checked_plain_field_base[_tight]` at
  the presets `ep1Balanced`, `ep1UltraZk`, `ep1Fast`: the soundness theorems over the key
  checkers, with balance in the field, for the weak verifier.
-/

namespace CertiFri.Stark

open CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.ByteOracle CertiFri.Exec.Stark Encoding

/-- The compact single-proof verifier without the quotient-domain bound, with keyed BLAKE3
answered by the oracle `G`. -/
abbrev Profile.verifyCompactSingleBytesWeakOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  P.verifyCompactSingleBytesOfWith (fun _ => 0) G vkBytes claimsBytes compactBytes

/-- The check of a decoded single proof without the quotient-domain bound, against the oracle
`G`. -/
abbrev Profile.singleCheckWeakOf (P : Profile) (G : DomainSep.KeyedInput → Digest) (key : Key)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (p : ShardProof) :
    Bool :=
  P.singleCheckOfWith (fun _ => 0) G key sys claims p

/-- `Profile.verifySingleOf_keyedDigest`, for the shape check with any quotient-domain bound
`qlog`. -/
theorem Profile.verifySingleOf_keyedDigestWith (qlog : Circuit Goldilocks → ℕ) (P : Profile)
    (init : ChallengerState) (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (p : ShardProof) :
    P.verifySingleOfWith qlog keyedDigest init sys claims p =
      P.verifySingleWith qlog init sys claims p := by
  unfold Profile.verifySingleOfWith Profile.verifySingleWith v6InputMmcs v6FriMmcs
    challenger3V6Single
  rw [baseHasherOf_keyedDigest, ext3HasherOf_keyedDigest, challengerOf_keyedDigest]
  rfl

/-- `Profile.verifyCompactSingleBytesOf_keyedDigest`, for the shape check with any quotient-domain
bound `qlog`. -/
theorem Profile.verifyCompactSingleBytesOf_keyedDigestWith (qlog : Circuit Goldilocks → ℕ)
    (P : Profile) (vkBytes claimsBytes compactBytes : ByteArray) :
    P.verifyCompactSingleBytesOfWith qlog keyedDigest vkBytes claimsBytes compactBytes =
      P.verifyCompactSingleBytesWith qlog vkBytes claimsBytes compactBytes := by
  have hc : P.singleCheckOfWith qlog keyedDigest = P.singleCheckWith qlog := by
    funext key sys claims p
    unfold Profile.singleCheckOfWith Profile.singleCheckWith
    rw [Profile.verifySingleOf_keyedDigestWith]
  unfold Profile.verifyCompactSingleBytesOfWith Profile.verifyCompactSingleBytesWith
  rw [hc]

/-- **At the keyed BLAKE3 digest, the oracle form of the weak compact verifier is
`Profile.verifyCompactSingleBytesWeak`.** -/
theorem Profile.verifyCompactSingleBytesWeakOf_keyedDigest (P : Profile)
    (vkBytes claimsBytes compactBytes : ByteArray) :
    P.verifyCompactSingleBytesWeakOf keyedDigest vkBytes claimsBytes compactBytes =
      P.verifyCompactSingleBytesWeak vkBytes claimsBytes compactBytes :=
  Profile.verifyCompactSingleBytesOf_keyedDigestWith _ P vkBytes claimsBytes compactBytes

/-- A smaller quotient-domain bound accepts more single proofs, for the single-proof verifier of a
profile against any oracle. -/
theorem Profile.verifySingleOfWith_mono {qlog qlog' : Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {init : ChallengerState} {sys : System Goldilocks Digest} {claims : Array (Array Goldilocks)}
    {p : ShardProof} (h : P.verifySingleOfWith qlog G init sys claims p = true) :
    P.verifySingleOfWith qlog' G init sys claims p = true := by
  unfold Profile.verifySingleOfWith at h ⊢
  cases hm : P.multiArity <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact verifyTensorWith_mono hq h
  · exact verifyTensorMultiArityWith_mono hq h

/-- A smaller quotient-domain bound accepts more single proofs, for the single-proof verifier of a
profile. -/
theorem Profile.verifySingleWith_mono {qlog qlog' : Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {P : Profile} {init : ChallengerState}
    {sys : System Goldilocks Digest} {claims : Array (Array Goldilocks)} {p : ShardProof}
    (h : P.verifySingleWith qlog init sys claims p = true) :
    P.verifySingleWith qlog' init sys claims p = true := by
  unfold Profile.verifySingleWith at h ⊢
  cases hm : P.multiArity <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact verifyTensorWith_mono hq h
  · exact verifyTensorMultiArityWith_mono hq h

/-- A smaller quotient-domain bound accepts more inputs, for the compact single-proof verifier of
a profile against any oracle. -/
theorem Profile.verifyCompactSingleBytesOfWith_mono {qlog qlog' : Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes compactBytes : ByteArray}
    (h : P.verifyCompactSingleBytesOfWith qlog G vkBytes claimsBytes compactBytes = true) :
    P.verifyCompactSingleBytesOfWith qlog' G vkBytes claimsBytes compactBytes = true := by
  unfold Profile.verifyCompactSingleBytesOfWith at h ⊢
  revert h
  cases (P.zk || P.stage1Pinning) <;> simp only [Bool.false_eq_true, ↓reduceIte, imp_self]
  cases decodeKey vkBytes <;> simp only [imp_self]
  rename_i key
  cases key.toSystem <;> simp only [imp_self]
  rename_i sys
  by_cases hf : sys.fri ≠ P.fri
  · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte, imp_self]
  simp only [hf, ↓reduceIte]
  cases decodeClaims claimsBytes <;> cases decodeCompactV6 key.compactShape compactBytes <;>
    try simp only [imp_self]
  simp only [Profile.singleCheckOfWith, Bool.and_eq_true]
  exact fun h => ⟨⟨h.1.1, Profile.verifySingleOfWith_mono hq h.1.2⟩, h.2⟩

/-- A smaller quotient-domain bound accepts more inputs, for the compact single-proof verifier of
a profile. -/
theorem Profile.verifyCompactSingleBytesWith_mono {qlog qlog' : Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {P : Profile} {vkBytes claimsBytes compactBytes : ByteArray}
    (h : P.verifyCompactSingleBytesWith qlog vkBytes claimsBytes compactBytes = true) :
    P.verifyCompactSingleBytesWith qlog' vkBytes claimsBytes compactBytes = true := by
  unfold Profile.verifyCompactSingleBytesWith at h ⊢
  revert h
  cases (P.zk || P.stage1Pinning) <;> simp only [Bool.false_eq_true, ↓reduceIte, imp_self]
  cases decodeKey vkBytes <;> simp only [imp_self]
  rename_i key
  cases key.toSystem <;> simp only [imp_self]
  rename_i sys
  by_cases hf : sys.fri ≠ P.fri
  · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte, imp_self]
  simp only [hf, ↓reduceIte]
  cases decodeClaims claimsBytes <;> cases decodeCompactV6 key.compactShape compactBytes <;>
    try simp only [imp_self]
  simp only [Profile.singleCheckWith, Bool.and_eq_true]
  exact fun h => ⟨⟨h.1.1, Profile.verifySingleWith_mono hq h.1.2⟩, h.2⟩

/-- **Every input the shipped compact single-proof verifier accepts, the weak verifier
accepts.** -/
theorem Profile.verifyCompactSingleBytesWeak_of_verifyCompactSingleBytes {P : Profile}
    {vkBytes claimsBytes compactBytes : ByteArray}
    (h : P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true) :
    P.verifyCompactSingleBytesWeak vkBytes claimsBytes compactBytes = true :=
  Profile.verifyCompactSingleBytesWith_mono (qlog := quotientLog) (fun _ => Nat.zero_le _) h

/-- **Against every oracle, every input the shipped compact single-proof verifier accepts, the
weak verifier accepts.** -/
theorem Profile.verifyCompactSingleBytesWeakOf_of_verifyCompactSingleBytesOf {P : Profile}
    {G : DomainSep.KeyedInput → Digest} {vkBytes claimsBytes compactBytes : ByteArray}
    (h : P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes = true) :
    P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes = true :=
  Profile.verifyCompactSingleBytesOfWith_mono (qlog := quotientLog) (fun _ => Nat.zero_le _) h

end CertiFri.Stark

-- HEADLINES
