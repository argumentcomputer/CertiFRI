import CryptixTest.CertiFRI.Stark.KeygenZk
import CryptixTest.CertiFRI.Stark.ZkHypotheses

/-!
# The hypotheses of the imported-key hiding single-proof theorems on real keys

`VerifyBytesZkSingleImported.verifyBytesZkSingle_soundness_v6zk_imported_{field,plain_field}_sq`
(`Proofs/CryptixProofs/CertiFRI/P3/VerifyBytesZkSingleImported.lean`) take as hypotheses runnable checks on
the hiding key bytes, its system, the fixed traces `T` and the profile. This file evaluates them,
over the executable definitions:

* the key checks (`hdec`, `hw`, `hrw`, `hml`, `hck`, `hks`), the shape check of the fixed traces of
  a hiding key (`hT`: `fixedTraceOk` of the system read with the blowup of the doubled coset), a
  circuit with a fixed trace (`hfix1`), and the commitment `KeygenZk.fixedRootZk sys T` (`hroot`),
  on the keys of the `three_circuit`, `three_circuit_8ary` and `ultra_compact_400kb_zk` hiding
  single-proof fixtures, whose circuit `1` is the fixed table of `n` rows `(i, i²)`,
  `i = 1, …, n` (`n = 32`, `128` and `512`);
* on `ultra_compact_400kb_zk`, the only one at `FriParams.ultraCompact400KBZk`, every check of the
  system and the profile as well (`hfriP`, `hlb`, `hcap`, `hplain`, `hfixed`, `hheightOk`, `hNp`,
  `hB`, `hG`, `hC`, `hZ`, `hplainC`: `ZkHypotheses.systemChecks`, whose numeric checks
  `Admissible.numericOkZk` the proofs package turns into `hB`, `hG`, `hC`, `hZ` and `hNp`), and
  that the byte-level single-proof verifier accepts the fixture under the profile.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.KeygenZkFixtures

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.FixedKeygen
  Cryptix.CertiFRI.P3.KeygenZk
open CryptixTest.CertiFRI.Stark.StatementHypotheses CryptixTest.CertiFRI.Stark.ZkHypotheses
open CryptixTest.CertiFRI.Stark.KeygenZk (tableTrace)
open Cryptix.CertiFRI.Stark.KeyChecks (fixedTraceOk)

/-- The system read with the blowup of the doubled coset (`System.zkFixedView`), against which the
fixed traces of a hiding key are checked. -/
def zkFixedView (sys : System Goldilocks Digest) : System Goldilocks Digest :=
  { sys with fri := { sys.fri with logBlowup := sys.fri.logBlowup + 1 } }

/-- **The key and trace hypotheses of the imported-key theorems** on the key bytes `vk` and the
fixed traces `T`, with the value of each. -/
def importedKeyChecks (vk : ByteArray) (T : FixedTrace Goldilocks) : List (String × Bool) :=
  match decodeZkKey vk with
  | none => [("decodeZkKey vkBytes = some k", false)]
  | some k =>
    match k.toSystem with
    | none => [("k.toSystem = some sys", false)]
    | some sys =>
      [ ("k.key.wireOk", k.key.wireOk),
        ("k.randomizerWidth < 65536", decide (k.randomizerWidth < 65536)),
        ("k.minLogDegree < 65536", decide (k.minLogDegree < 65536)),
        ("k.check", k.check),
        ("fixedTraceOkZk sys T", fixedTraceOk (zkFixedView sys) T),
        ("some circuit has a fixed trace (hfix1)",
          (List.range sys.circuits.size).any fun ci =>
            (sys.preprocessedIndices.getD ci none).isSome),
        ("k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]",
          k.key.preprocessedCommit == some #[fixedRootZk sys T]) ]

#guard (importedKeyChecks V6ZkSingle.threeCircuit.system (tableTrace 32)).all (·.2)
#guard (importedKeyChecks V6ZkSingle.threeCircuit8ary.system (tableTrace 128)).all (·.2)
#guard (importedKeyChecks V6ZkSingle.ultraCompact.system (tableTrace 512)).all (·.2)
#guard !(importedKeyChecks V6ZkSingle.ultraCompact.system (tableTrace 256)).all (·.2)

/-! ## Every hypothesis on `ultra_compact_400kb_zk` -/

/-- The profile `Profile.ultraCompact400KBZk` at the sizes of the single fixture. -/
def singleProfileUltra : Profile := Profile.ultraCompact400KBZk singleFixture.bounds

/-- Every hypothesis of the imported-key theorems on the single fixture at `ultraCompact400KBZk`
under the profile `P`, with the value of each. -/
def importedChecks (P : Profile) : List (String × Bool) :=
  importedKeyChecks singleFixture.system (tableTrace 512) ++
    systemChecks P singleKey singleSys

#guard (importedChecks singleProfile).all (·.2)
#guard (importedChecks singleProfileUltra).all (·.2)
#guard V6ZkSingle.accepts singleProfile singleFixture
#guard singleProfileUltra.verifyBytesZkSingle singleFixture.system singleFixture.claims
  singleFixture.proof

#eval importedChecks singleProfileUltra

end CryptixTest.CertiFRI.Stark.KeygenZkFixtures
