import CertiFriProofs.P3.KeyChecksCompactSingle
import CertiFriTest.Stark.CompactChecked

/-!
# The checked compact single-proof theorems on the compact fixtures

The theorems of `P3/KeyChecksCompactSingle.lean` instantiated at the compact fixtures written by
multi-stark (`CertiFriTest/Stark/Compact.lean`): the key bytes, the fixed trace and the profile
under which the verifier accepts the fixture's single proof. The checker each theorem takes is
evaluated on the same arguments by `#guard`, so the instances below apply to these keys; the
kernel does not re-run the checker.
-/

namespace CertiFri.Audit128.CompactCheckedFixtures

open CertiFri CertiFri.Stark CertiFri.Exec.Stark CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.KeyChecked
open CertiFriTest.Stark.Compact

#guard (profile FriParams.compact400KBBalanced false).keyChecksOneShardImported .balanced
  balancedFixed.system fixedT false true
#guard (profile FriParams.ultraCompact400KBZk false).keyChecksOneShardImported .ultraZk
  ultraFixed.system fixedT false true
#guard (profile FriParams.compact400KBFast false).keyChecksOneShardImported .fast
  fastFixed.system fixedT false true
#guard (profile FriParams.compact400KBBalanced false).keyChecksOneShardNoFixed .balanced
  (key balanced) true
#guard decodeKey balanced.system == some (key balanced)

/-- `compact_balanced_fixed` at `compact400KBBalanced`: the checked imported theorem at the
fixture's key bytes and fixed trace. -/
theorem balancedFixed_checked
    (hchk : (profile FriParams.compact400KBBalanced false).keyChecksOneShardImported .balanced
      balancedFixed.system fixedT false true = true) (s₀ : Digest) :=
  verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_tight hchk s₀

/-- `compact_ultra_fixed` at `ultraCompact400KBZk`. -/
theorem ultraFixed_checked
    (hchk : (profile FriParams.ultraCompact400KBZk false).keyChecksOneShardImported .ultraZk
      ultraFixed.system fixedT false true = true) (s₀ : Digest) :=
  verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_tight hchk s₀

/-- `compact_fast_fixed` at `compact400KBFast`. -/
theorem fastFixed_checked
    (hchk : (profile FriParams.compact400KBFast false).keyChecksOneShardImported .fast
      fastFixed.system fixedT false true = true) (s₀ : Digest) :=
  verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_tight hchk s₀

/-- `compact_balanced` (no fixed trace) at `compact400KBBalanced`: the checked theorem for keys
without fixed traces at the fixture's key bytes. -/
theorem balancedNoFixed_checked
    (hchk : (profile FriParams.compact400KBBalanced false).keyChecksOneShardNoFixed .balanced
      (key balanced) true = true) (hdec : decodeKey balanced.system = some (key balanced))
    (s₀ : Digest) :=
  verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_tight hdec hchk
    s₀

end CertiFri.Audit128.CompactCheckedFixtures
