import Cryptix.CertiFRI.P3.CompactZk
import Cryptix.CertiFRI.MultiArityFast
import CryptixProofs.CertiFRI.P3.CompactZkTransfer

/-!
# The hiding verifiers accept only canonical grinding witnesses

At zero grinding bits the challenger neither absorbs nor checks a grinding
witness (`Challenger.checkWitness`), so the STARK verifier accepts a proof
whatever witness it carries there. Every hiding byte-level verifier rejects a
proof that carries a nonzero witness in a phase the profile does not grind, as
multi-stark's verifier does (`pow_witnesses_admissible`) and as the transparent
byte-level verifier does (`Profile.powWitnessesCanonical`). Each disabled
grinding phase therefore has a unique accepted witness.

* `verifyBytesZkSingleOf_rejects_nonzero_pow`: the hiding single-proof
  verifier, against every `G`;
* `verifyBytesZkOf_rejects_nonzero_pow`: the hiding batch verifier, for a
  nonzero witness in any shard proof;
* `verifyCompactZkBytesOf_rejects_nonzero_pow`: the hiding compact verifier;
* the same at keyed BLAKE3 (`verifyBytesZkSingle_rejects_nonzero_pow`,
  `verifyBytesZk_rejects_nonzero_pow`, `verifyCompactZkBytes_rejects_nonzero_pow`);
* `compactPresets_commitPowBits_zero`: the three Endpoint 1 presets do not
  grind in the commit phase, so at a profile of any of them every nonzero
  commit witness is rejected
  (`verifyCompactZkBytesOf_rejects_nonzero_commitPow_preset`).
-/

namespace Cryptix.CertiFRI.P3.HidingCanonical

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire

/-- An accepted hiding batch check has canonical grinding witnesses in every
shard proof. -/
theorem batchCheckZkOf_powWitnessCanonicalZk {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {key : ZkKey} {sys : System Goldilocks Digest} {b : ZkBatch}
    (h : P.batchCheckZkOf G key sys b = true) :
    ∀ p ∈ b.proofs, P.powWitnessCanonicalZk p = true := by
  simp only [Profile.batchCheckZkOf, Bool.and_eq_true] at h
  exact (Profile.preambleChecksZk_spec h.1).2.2

/-- **The hiding single-proof verifier rejects a nonzero grinding witness at
zero grinding bits**, against every `G`: if the proof bytes decode to a proof
with a nonzero commit witness and the profile does not grind in the commit
phase, or with a nonzero query witness and the profile does not grind in the
query phase, the verifier rejects. -/
theorem verifyBytesZkSingleOf_rejects_nonzero_pow {P : Profile}
    {G : DomainSep.KeyedInput → Digest} {vkBytes claimsBytes proofBytes : ByteArray}
    {p : ZkShardProof} (hd : decodeZkSingle proofBytes = some p)
    (h : (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
      (P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0)) :
    P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes = false := by
  cases hv : P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes with
  | false => rfl
  | true =>
    obtain ⟨-, -, _, _, _, p', -, -, -, -, hd', hc, -⟩ := Profile.verifyBytesZkSingleOf_eq_true hv
    obtain rfl := Option.some.inj (hd.symm.trans hd')
    have hcan := Profile.singleCheckZkOf_powWitnessCanonicalZk hc
    rw [Profile.powWitnessCanonicalZk_eq_false h] at hcan
    exact absurd hcan Bool.false_ne_true

/-- **The hiding batch verifier rejects a nonzero grinding witness at zero
grinding bits**, against every `G`, in any shard proof of the batch. -/
theorem verifyBytesZkOf_rejects_nonzero_pow {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray} {b : ZkBatch} {p : ZkShardProof}
    (hd : decodeZkBatch proofBytes = some b) (hp : p ∈ b.proofs)
    (h : (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
      (P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0)) :
    P.verifyBytesZkOf G vkBytes claimsBytes messagesBytes proofBytes = false := by
  cases hv : P.verifyBytesZkOf G vkBytes claimsBytes messagesBytes proofBytes with
  | false => rfl
  | true =>
    obtain ⟨-, -, _, _, _, _, b', -, -, -, -, -, hd', hc, -⟩ := Profile.verifyBytesZkOf_eq_true hv
    obtain rfl := Option.some.inj (hd.symm.trans hd')
    have hcan := batchCheckZkOf_powWitnessCanonicalZk hc p hp
    rw [Profile.powWitnessCanonicalZk_eq_false h] at hcan
    exact absurd hcan Bool.false_ne_true

/-- **The hiding compact verifier rejects a nonzero grinding witness at zero
grinding bits**, against every `G`: if the compact bytes decode, for the
layout of the key, to a proof with a nonzero witness in a phase the profile
does not grind, the verifier rejects. -/
theorem verifyCompactZkBytesOf_rejects_nonzero_pow {P : Profile}
    {G : DomainSep.KeyedInput → Digest} {vkBytes claimsBytes compactBytes : ByteArray}
    {key : ZkKey} {p : ZkShardProof} (hk : decodeZkKey vkBytes = some key)
    (hd : decodeCompactV6Zk key.compactShape compactBytes = some p)
    (h : (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
      (P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0)) :
    P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes = false := by
  cases hv : P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes with
  | false => rfl
  | true =>
    obtain ⟨key', pb, hk', hb, hv'⟩ :=
      CompactZkTransfer.Profile.verifyCompactZkBytesOf_eq_true hv
    obtain rfl := Option.some.inj (hk.symm.trans hk')
    unfold compactZkToSingleBytes at hb
    rw [hd] at hb
    by_cases hw : zkSingleWireOk p = true
    · simp only [hw, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      rw [verifyBytesZkSingleOf_rejects_nonzero_pow
        (decodeZkSingle_encodeZkSingle p (zkSingleWireOk_spec hw)) h] at hv'
      exact absurd hv' Bool.false_ne_true
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hb

/-- `verifyBytesZkSingleOf_rejects_nonzero_pow` at keyed BLAKE3. -/
theorem verifyBytesZkSingle_rejects_nonzero_pow {P : Profile}
    {vkBytes claimsBytes proofBytes : ByteArray} {p : ZkShardProof}
    (hd : decodeZkSingle proofBytes = some p)
    (h : (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
      (P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0)) :
    P.verifyBytesZkSingle vkBytes claimsBytes proofBytes = false :=
  verifyBytesZkSingleOf_rejects_nonzero_pow hd h

/-- `verifyBytesZkOf_rejects_nonzero_pow` at keyed BLAKE3. -/
theorem verifyBytesZk_rejects_nonzero_pow {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray} {b : ZkBatch} {p : ZkShardProof}
    (hd : decodeZkBatch proofBytes = some b) (hp : p ∈ b.proofs)
    (h : (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
      (P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0)) :
    P.verifyBytesZk vkBytes claimsBytes messagesBytes proofBytes = false :=
  verifyBytesZkOf_rejects_nonzero_pow hd hp h

/-- `verifyCompactZkBytesOf_rejects_nonzero_pow` at keyed BLAKE3. -/
theorem verifyCompactZkBytes_rejects_nonzero_pow {P : Profile}
    {vkBytes claimsBytes compactBytes : ByteArray} {key : ZkKey} {p : ZkShardProof}
    (hk : decodeZkKey vkBytes = some key)
    (hd : decodeCompactV6Zk key.compactShape compactBytes = some p)
    (h : (P.fri.commitPowBits = 0 ∧ ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) ∨
      (P.fri.queryPowBits = 0 ∧ p.openingProof.queryPowWitness ≠ 0)) :
    P.verifyCompactZkBytes vkBytes claimsBytes compactBytes = false :=
  verifyCompactZkBytesOf_rejects_nonzero_pow hk hd h

/-- The three Endpoint 1 presets do not grind in the commit phase. -/
theorem compactPresets_commitPowBits_zero :
    FriParams.compact400KBBalanced.commitPowBits = 0 ∧
      FriParams.ultraCompact400KBZk.commitPowBits = 0 ∧
      FriParams.compact400KBFast.commitPowBits = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- **At a profile of an Endpoint 1 preset, the hiding compact verifier rejects
every nonzero commit grinding witness**, against every `G`. -/
theorem verifyCompactZkBytesOf_rejects_nonzero_commitPow_preset {P : Profile}
    (hP : P.fri = FriParams.compact400KBBalanced ∨ P.fri = FriParams.ultraCompact400KBZk ∨
      P.fri = FriParams.compact400KBFast)
    {G : DomainSep.KeyedInput → Digest} {vkBytes claimsBytes compactBytes : ByteArray}
    {key : ZkKey} {p : ZkShardProof} (hk : decodeZkKey vkBytes = some key)
    (hd : decodeCompactV6Zk key.compactShape compactBytes = some p)
    (hw : ∃ w ∈ p.openingProof.commitPowWitnesses, w ≠ 0) :
    P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes = false := by
  have h0 : P.fri.commitPowBits = 0 := by
    rcases hP with hP | hP | hP <;> rw [hP] <;> rfl
  exact verifyCompactZkBytesOf_rejects_nonzero_pow hk hd (Or.inl ⟨h0, hw⟩)

end Cryptix.CertiFRI.P3.HidingCanonical
