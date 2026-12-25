import Cryptix.CertiFRI.P3.GoldilocksExt3
import Cryptix.CertiFRI.P3.GoldilocksExt5
import Cryptix.CertiFRI.P3.Blake2b
import Cryptix.CertiFRI.P3.V7Transcript
import Cryptix.CertiFRI.P3.Hashers
import Cryptix.CertiFRI.P3.Challenger
import Cryptix.CertiFRI.P3.DomainSep
import Cryptix.CertiFRI.P3.Pruned
import Cryptix.CertiFRI.P3.PrimeField
import Cryptix.CertiFRI.P3.Quartic
import Cryptix.CertiFRI.P3.BabyBear
import Cryptix.CertiFRI.P3.Bn254
import Cryptix.CertiFRI.P3.VerifyBytes
import Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak
import Cryptix.CertiFRI.P3.VerifyBytesWeak
import Cryptix.CertiFRI.P3.Wire
import Cryptix.CertiFRI.P3.Compact
import Cryptix.CertiFRI.P3.CompactWeak
import Cryptix.CertiFRI.P3.CompactZk
import Cryptix.CertiFRI.P3.WireZk
import Cryptix.CertiFRI.P3.WireBatch
import Cryptix.CertiFRI.P3.VerifyBytesZk
import Cryptix.CertiFRI.P3.FixedKeygen
import Cryptix.CertiFRI.P3.KeyChecks
import Cryptix.CertiFRI.P3.WireZkSingle
import Cryptix.CertiFRI.P3.ZkFreshChecks
import Cryptix.CertiFRI.P3.ZkConcreteChecks
import Cryptix.CertiFRI.P3.ZkConcreteChecksTight
import Cryptix.CertiFRI.P3.ZkShapeOracle
import Cryptix.CertiFRI.P3.ZkShapeOraclePer
import Cryptix.CertiFRI.P3.ZkShapeOraclePerRows
import Cryptix.CertiFRI.P3.ZkFixedChecks
import Cryptix.CertiFRI.P3.ZkFixedLevels
import Cryptix.CertiFRI.P3.ZkInputLevels
import Cryptix.CertiFRI.P3.ZkStreamChecks
import Cryptix.CertiFRI.P3.ZkCompleteChecks
import Cryptix.CertiFRI.P3.ZkSizeChecksPer
import Cryptix.CertiFRI.P3.ZkLossChecks
import Cryptix.CertiFRI.P3.VerifyBytesZkSingle
import Cryptix.CertiFRI.P3.KeygenZk
import Cryptix.CertiFRI.P3.ZkKeyChecks

/-!
# The Plonky3 instantiation

The primitives that make the generic verifier of `Cryptix.CertiFRI` check proofs
produced by Plonky3: the Goldilocks field and its quadratic extension, BLAKE3,
the Merkle hashers, the challenger, Plonky3's pruned Merkle proofs, and the
decoding of proofs.

Two more of Plonky3's fields are here, with the instances the verifier is
written against: the BabyBear field with its quartic extension
(`BabyBear.lean`) and the scalar field of BN254 (`Bn254.lean`). They are built
from the prime field on natural numbers below the order (`PrimeField.lean`) and
from the quartic binomial extension of a field (`Quartic.lean`). These fields
have no hasher and no challenger here: the hashers and the challenger of this
library are those of Goldilocks.

This library is tested against values computed by Plonky3 (`CryptixTest.CertiFRI`). The
one theorem in it, `P3.prunedMmcs_accepts`, says that a pruned Merkle proof is
accepted only through the certified Merkle check. The laws of the fields are
proved in the proofs package, under `Proofs/CryptixProofs/CertiFRI/P3/`; nothing is
proved about BLAKE3, the hashers or the challenger.
-/
