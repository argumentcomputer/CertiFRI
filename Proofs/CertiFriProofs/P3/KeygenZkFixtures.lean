import CertiFriProofs.P3.VerifyBytesZkSingleImported
import CertiFriTest.Stark.V6ZkSingle

/-!
# The key checks of the imported-key theorem on the hiding single-proof fixtures

`VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_field_sq` assumes of the
hiding key bytes and of the fixed traces `T` only runnable checks. This file runs the checks on the
key and the fixed traces (`hdec`, `hw`, `hrw`, `hml`, `hck`, `hks`, `hT`, `hroot`, `hfix1`) on the
keys of the `three_circuit`, `three_circuit_8ary` and `ultra_compact_400kb_zk` hiding single-proof
fixtures (`CertiFriTest/vectors/stark/v6-zk-single`, written by
`multi-stark/tests/v6_zk_single_fixtures.rs`), whose circuit `1` is the fixed table of `n` rows
`(i, i²)`, `i = 1, …, n` (`n = 32`, `128` and `512`). The checks of the system and the profile
(`hfriP`, `hlb`, `hNp`, `hB`, `hG`, `hC`, `hZ`, …) are not run here: only the last fixture has the
parameters `ultraCompact400KBZk`.
-/

namespace CertiFri.P3.KeygenZkFixtures

open CertiFri.Stark CertiFri.Exec.Stark CertiFri.P3.Wire

/-- The fixed traces of the three-circuit keys: none for circuits `0` and `2`, the table
`(i, i²)` of `n` rows for circuit `1`. -/
def tableTrace (n : Nat) : FixedTrace Goldilocks :=
  #[#[], (Array.range n).map (fun r => #[Goldilocks.ofNat (r + 1), Goldilocks.ofNat ((r + 1) ^ 2)]),
    #[]]

/-- **The checks of the imported-key theorem on the key bytes `vk` and the fixed traces `T`**:
the key decodes, fits the wire format and passes its checks, describes a system with a fixed
trace, `T` passes the shape check of a hiding key, and the key commits to the root that
`KeygenZk.fixedRootZk` computes from `T`. -/
def importedKeyChecks (vk : ByteArray) (T : FixedTrace Goldilocks) : Bool :=
  match decodeZkKey vk with
  | none => false
  | some k =>
    match k.toSystem with
    | none => false
    | some sys =>
      k.key.wireOk && decide (k.randomizerWidth < 65536) && decide (k.minLogDegree < 65536) &&
        k.check && fixedTraceOkZk sys T &&
        ((List.range sys.circuits.size).any fun ci =>
          (sys.preprocessedIndices.getD ci none).isSome) &&
        k.key.preprocessedCommit == some #[KeygenZk.fixedRootZk sys T]

#guard importedKeyChecks CertiFriTest.Stark.V6ZkSingle.threeCircuit.system (tableTrace 32)
#guard importedKeyChecks CertiFriTest.Stark.V6ZkSingle.threeCircuit8ary.system (tableTrace 128)
#guard importedKeyChecks CertiFriTest.Stark.V6ZkSingle.ultraCompact.system (tableTrace 512)
#guard !importedKeyChecks CertiFriTest.Stark.V6ZkSingle.ultraCompact.system (tableTrace 256)

end CertiFri.P3.KeygenZkFixtures
