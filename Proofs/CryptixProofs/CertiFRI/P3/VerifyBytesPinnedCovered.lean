import Cryptix.CertiFRI.P3.VerifyBytes
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedBatch

/-!
# Acceptance by the pinned byte-level verifier implies coverage

The soundness theorems of the pinned batch verifier bound the probability of an event of the
form `accepts ∧ BatchCoveredPinned sys B a ∧ bad`. The pinned byte-level verifier of a profile
(`Profile.verifyBytesPinned`) checks the size bounds and the row budgets on the decoded headers
before it runs the STARK verifier (`Profile.pinnedPreambleChecks`), so the coverage conjunct holds
for every batch it accepts: `Profile.verifyBytesPinned_covered`.
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- **Acceptance by the pinned byte-level verifier.** If `P.verifyBytesPinned` accepts, the
profile is not hiding and asks for pinning, the key, the expected claims, the expected messages
and the batch decode, the key carries the pinning flag and describes a system with the profile's
FRI parameters, the batch is within the profile's size bounds and row budgets
(`BatchCoveredPinned`), the profile's pinned STARK verifier accepts it from the key's initial
challenger state, and it carries exactly the expected claims and messages. -/
theorem Profile.verifyBytesPinned_covered {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.zk = false ∧ P.stage1Pinning = true ∧ ∃ key sys expected msgs pb,
      decodeKey vkBytes = some key ∧ key.params.stage1Pinning = true
        ∧ key.toPinnedSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs
        ∧ decodeBatchPinned proofBytes = some pb
        ∧ BatchCoveredPinned sys P.bounds.toBounds pb
        ∧ P.verifyBatchPinned (v6BatchInit key) sys pb = true
        ∧ batchClaims pb.batch = expected ∧ pb.batch.preamble.messages = msgs
        ∧ P.statementAdmitted sys expected msgs = true := by
  obtain ⟨hzk, hpin, key, sys, expected, msgs, pb, hk, hflag, hs, hf, hc, hm, hb, hpre, hv, hcl,
    hms, hadm⟩ :=
    Profile.verifyBytesPinned_eq_true h
  simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true] at hpre
  exact ⟨hzk, hpin, key, sys, expected, msgs, pb, hk, hflag, hs, hf, hc, hm, hb,
    ⟨Admissible.batchCoveredOk_sound hpre.1.1, Admissible.rowBudgetOk_sound hpre.2⟩, hv, hcl, hms,
    hadm⟩

end Cryptix.CertiFRI.Stark
