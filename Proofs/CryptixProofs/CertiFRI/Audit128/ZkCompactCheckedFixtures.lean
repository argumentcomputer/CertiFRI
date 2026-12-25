import CryptixProofs.CertiFRI.P3.ZkKeyChecksCompact
import CryptixTest.CertiFRI.Stark.ZkKeyChecks

/-!
# The checked compact hiding theorems on the compact hiding fixtures

The theorems of `P3/ZkKeyChecksCompact.lean` instantiated at the compact hiding fixtures written by
multi-stark (`CryptixTest/CertiFRI/Stark/CompactZk.lean`) at their presets: the key bytes, the fixed table
of `512` rows and the fixture's profile with the statement checks on, under which the compact
hiding verifier accepts the fixture's proof. The checker each theorem takes is evaluated on the
same arguments by `#guard`, so the instances below apply to these keys; the kernel does not re-run
the checker.
-/

namespace Cryptix.CertiFRI.Audit128.ZkCompactCheckedFixtures

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
  Cryptix.CertiFRI.P3.ZkKeyChecksSound
open CryptixTest.CertiFRI.Stark.CompactZk CryptixTest.CertiFRI.Stark.ZkKeyChecks
open CryptixTest.CertiFRI.Stark.KeygenZk (tableTrace)

#guard (withStatementChecks (zkProfile balanced)).zkKeyChecksSingleImported .balanced
  balanced.system (tableTrace 512) false true
#guard (withStatementChecks (zkProfile ultra)).zkKeyChecksSingleImported .ultra
  ultra.system (tableTrace 512) false true
#guard (withStatementChecks (zkProfile fast)).zkKeyChecksSingleImported .fast
  fast.system (tableTrace 512) false true
#guard (withStatementChecks (zkProfile balanced)).zkKeyChecksSingleImported .balanced
  balanced.system (tableTrace 512) true true
#guard [balanced, ultra, fast].all fun f =>
  (withStatementChecks (zkProfile f)).verifyCompactZkBytes f.system f.claims f.compact

-- The compact hiding fixture at `compact400KBBalanced`, with plain constraints and balance in the
-- field.
example
    (hchk : (withStatementChecks (zkProfile balanced)).zkKeyChecksSingleImported .balanced
      balanced.system (tableTrace 512) false true = true) :=
  verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked .balanced hchk

-- At `ultraCompact400KBZk`.
example
    (hchk : (withStatementChecks (zkProfile ultra)).zkKeyChecksSingleImported .ultra
      ultra.system (tableTrace 512) false true = true) :=
  verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked .ultra hchk

-- At `compact400KBFast`.
example
    (hchk : (withStatementChecks (zkProfile fast)).zkKeyChecksSingleImported .fast
      fast.system (tableTrace 512) false true = true) :=
  verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked .fast hchk

-- The other three conclusions at `compact400KBBalanced`.
example
    (hchk : (withStatementChecks (zkProfile balanced)).zkKeyChecksSingleImported .balanced
      balanced.system (tableTrace 512) false true = true) :=
  verifyCompactZkBytes_soundness_v6zk_imported_field_base_preset_sq_checked .balanced hchk

example
    (hchk : (withStatementChecks (zkProfile balanced)).zkKeyChecksSingleImported .balanced
      balanced.system (tableTrace 512) true true = true) :=
  verifyCompactZkBytes_soundness_v6zk_imported_int_base_preset_sq_checked .balanced hchk

example
    (hchk : (withStatementChecks (zkProfile balanced)).zkKeyChecksSingleImported .balanced
      balanced.system (tableTrace 512) true true = true) :=
  verifyCompactZkBytes_soundness_v6zk_imported_plain_int_base_preset_sq_checked .balanced hchk

end Cryptix.CertiFRI.Audit128.ZkCompactCheckedFixtures
