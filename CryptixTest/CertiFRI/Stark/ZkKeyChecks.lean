import Cryptix.CertiFRI.P3.ZkKeyChecks
import CryptixTest.CertiFRI.Stark.CompactZk

/-!
# The checker of imported hiding keys on real keys

`Profile.zkKeyChecksSingleImported` (`Cryptix/CertiFRI/P3/ZkKeyChecks.lean`) bundles the hypotheses of the
imported-key theorems for hiding single proofs, bincode and compact. This file runs it:

* its key part (`ZkKeyChecks.keyOk`: wire and key checks, blowup `16`, a fixed trace, the shape of
  the fixed traces, and the commitment `KeygenZk.fixedRootZk sys T`, evaluated by the radix-2 coset
  transform of the hiding key generator) on the keys of the three hiding single-proof fixtures
  `three_circuit`, `three_circuit_8ary` and `ultra_compact_400kb_zk` (`v6-zk-single`), whose
  circuit `1` is the fixed table of `n` rows `(i, i²)` (`n = 32`, `128`, `512`);
* the whole checker, with and without integer balance and plain statements, on
  `ultra_compact_400kb_zk` at `ultraCompact400KBZk` and on the three hiding compact fixtures
  (`v6-zk-compact`) at their presets, under the fixture's profile with the statement checks on;
  and that the bincode and compact verifiers accept the fixtures under these profiles;
* that it rejects the wrong table, the wrong preset, and a profile with another preset's parameters
  or flags, under which the verifiers reject the honest proof.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.ZkKeyChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open CryptixTest.CertiFRI.Stark.KeygenZk (tableTrace)

/-- The key part of the checker on key bytes and fixed traces. -/
def keyOkOf (vk : ByteArray) (T : FixedKeygen.FixedTrace Goldilocks) : Bool :=
  match decodeZkKey vk with
  | none => false
  | some k =>
    match k.toSystem with
    | none => false
    | some sys => ZkKeyChecks.keyOk k sys T

#guard keyOkOf V6ZkSingle.threeCircuit.system (tableTrace 32)
#guard keyOkOf V6ZkSingle.threeCircuit8ary.system (tableTrace 128)
#guard keyOkOf V6ZkSingle.ultraCompact.system (tableTrace 512)
#guard !keyOkOf V6ZkSingle.ultraCompact.system (tableTrace 256)
#guard !keyOkOf V6ZkSingle.threeCircuit.system (CryptixTest.CertiFRI.Stark.KeygenZk.perturbed (tableTrace 32) 0 0)

/-- The profile `P` with the statement checks on, which the theorems with integer balance
assume. -/
def withStatementChecks (P : Profile) : Profile := { P with statementChecks := true }

/-- The checker with every combination of integer balance and plain statements. -/
def allFlags (P : Profile) (pre : HidingPreset) (vk : ByteArray)
    (T : FixedKeygen.FixedTrace Goldilocks) : Bool :=
  [(false, false), (false, true), (true, false), (true, true)].all fun (b, p) =>
    P.zkKeyChecksSingleImported pre vk T b p

/-! ## `ultra_compact_400kb_zk` -/

def singleProfile : Profile := withStatementChecks (V6ZkSingle.profile V6ZkSingle.ultraCompact)

#guard allFlags singleProfile .ultra V6ZkSingle.ultraCompact.system (tableTrace 512)
#guard V6ZkSingle.accepts singleProfile V6ZkSingle.ultraCompact
#guard V6ZkSingle.accepts (V6ZkSingle.profile V6ZkSingle.ultraCompact) V6ZkSingle.ultraCompact
#guard !singleProfile.zkKeyChecksSingleImported .ultra V6ZkSingle.ultraCompact.system
  (tableTrace 256) false false
#guard !singleProfile.zkKeyChecksSingleImported .balanced V6ZkSingle.ultraCompact.system
  (tableTrace 512) false false

/-! ## The compact fixtures -/

open CryptixTest.CertiFRI.Stark.CompactZk in
/-- The compact fixtures with their presets. -/
def compactFixtures : List (ZkCompactFixture × HidingPreset) :=
  [(balanced, .balanced), (ultra, .ultra), (fast, .fast)]

open CryptixTest.CertiFRI.Stark.CompactZk in
#guard compactFixtures.all fun (f, pre) =>
  allFlags (withStatementChecks (zkProfile f)) pre f.system (tableTrace 512)

open CryptixTest.CertiFRI.Stark.CompactZk in
#guard compactFixtures.all fun (f, _) =>
  (withStatementChecks (zkProfile f)).verifyCompactZkBytes f.system f.claims f.compact
    && (withStatementChecks (zkProfile f)).verifyBytesZkSingle f.system f.claims f.proof

open CryptixTest.CertiFRI.Stark.CompactZk in
#guard compactFixtures.all fun (f, pre) =>
  [HidingPreset.ultra, .balanced, .fast, .ultraLb5, .balancedLb5, .fastLb5].all fun pre' =>
    pre' == pre || !(withStatementChecks (zkProfile f)).zkKeyChecksSingleImported pre' f.system
      (tableTrace 512) false false

-- A key checked for another preset, under a profile with that preset's parameters, fails the
-- checker, as the verifiers reject the key's proof under that profile; so does a key under a
-- profile that is not hiding or is pinned.
open CryptixTest.CertiFRI.Stark.CompactZk in
#guard compactFixtures.all fun (f, pre) =>
  [HidingPreset.ultra, .balanced, .fast, .ultraLb5, .balancedLb5, .fastLb5].all fun pre' =>
    let P : Profile := { withStatementChecks (zkProfile f) with fri := pre'.fri }
    pre' == pre ||
      (!P.zkKeyChecksSingleImported pre' f.system (tableTrace 512) false false
        && !P.verifyCompactZkBytes f.system f.claims f.compact
        && !P.verifyBytesZkSingle f.system f.claims f.proof)

open CryptixTest.CertiFRI.Stark.CompactZk in
#guard compactFixtures.all fun (f, pre) =>
  [{ withStatementChecks (zkProfile f) with zk := false },
    { withStatementChecks (zkProfile f) with stage1Pinning := true }].all fun P =>
      !P.zkKeyChecksSingleImported pre f.system (tableTrace 512) false false
        && !P.verifyCompactZkBytes f.system f.claims f.compact

/-- `singleProfile` at the parameters of `compact400KBBalanced`. -/
def balancedProfile : Profile := { singleProfile with fri := FriParams.compact400KBBalanced }

#guard !balancedProfile.zkKeyChecksSingleImported .balanced V6ZkSingle.ultraCompact.system
  (tableTrace 512) false false
#guard !V6ZkSingle.accepts balancedProfile V6ZkSingle.ultraCompact

end CryptixTest.CertiFRI.Stark.ZkKeyChecks
