import CryptixTest.CertiFRI.Stark.Compact

/-!
# The key checkers on the compact fixtures

The checked forms of the soundness theorems of `Profile.verifyCompactSingleBytes` with balance in
the field (`Proofs/CryptixProofs/CertiFRI/P3/KeyChecksCompactSingle.lean`) take, as their only hypothesis
on the key, the fixed traces and the profile, `Profile.keyChecksOneShardImported pre vkBytes T
false true` (keys with fixed traces) or `Profile.keyChecksOneShardNoFixed pre k true` (keys
without). This file evaluates both on the compact fixtures of `Compact.lean` at the three 8-ary
presets, with the profile under which the verifier accepts their single proofs.
-/

namespace CryptixTest.CertiFRI.Stark.CompactChecked

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire CryptixTest.CertiFRI.Stark.Compact

/-- A preset, its FRI parameters, and the compact fixtures without and with a fixed column. -/
def presets : List (Preset × FriParams × CompactFixture × CompactFixture) :=
  [ (.balanced, FriParams.compact400KBBalanced, balanced, balancedFixed),
    (.ultraZk, FriParams.ultraCompact400KBZk, ultra, ultraFixed),
    (.fast, FriParams.compact400KBFast, fast, fastFixed) ]

-- The imported-key checker, with balance in the field and plain constraints, holds on every key
-- with a fixed column, the root recomputed from its fixed trace; the verifier accepts its proof.
#guard presets.all fun (pre, fri, _, f) =>
  (profile fri false).keyChecksOneShardImported pre f.system fixedT false true
    && (profile fri false).verifyCompactSingleBytes f.system f.claims f.single

-- The checker of keys without fixed traces holds on every key without one.
#guard presets.all fun (pre, fri, f, _) =>
  (decodeKey f.system).isSome
    && (profile fri false).keyChecksOneShardNoFixed pre (key f) true
    && (profile fri false).verifyCompactSingleBytes f.system f.claims f.single

-- Another fixed trace fails the root recomputation, and another preset fails the profile check.
#guard !(profile FriParams.compact400KBBalanced false).keyChecksOneShardImported .balanced
  balancedFixed.system #[(Array.range 512).map fun i => #[Goldilocks.ofNat (i + 4)]] false true
#guard !(profile FriParams.compact400KBBalanced false).keyChecksOneShardImported .fast
  balancedFixed.system fixedT false true

-- A key checked for another preset, under a profile with that preset's parameters, fails the
-- checker, as the verifier rejects the key's proof under that profile; so does a key under a
-- hiding or a pinned profile.
#guard presets.all fun (pre, _, _, f) =>
  presets.all fun (pre', fri', _, _) =>
    pre' == pre ||
      (!(profile fri' false).keyChecksOneShardImported pre' f.system fixedT false true
        && !(profile fri' false).verifyCompactSingleBytes f.system f.claims f.single)
#guard presets.all fun (pre, fri, g, f) =>
  [{ profile fri false with zk := true }, { profile fri false with stage1Pinning := true }].all
    fun P =>
      !P.keyChecksOneShardImported pre f.system fixedT false true
        && !P.keyChecksOneShardNoFixed pre (key g) true
        && !P.verifyCompactSingleBytes f.system f.claims f.single

end CryptixTest.CertiFRI.Stark.CompactChecked
