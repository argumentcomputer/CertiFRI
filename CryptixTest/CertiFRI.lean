import CryptixTest.CertiFRI.Merkle
import CryptixTest.CertiFRI.Fri
import CryptixTest.CertiFRI.P3.Goldilocks
import CryptixTest.CertiFRI.P3.GoldilocksExt
import CryptixTest.CertiFRI.P3.BabyBear
import CryptixTest.CertiFRI.P3.Bn254
import CryptixTest.CertiFRI.P3.GoldilocksExt3
import CryptixTest.CertiFRI.P3.Blake3
import CryptixTest.CertiFRI.P3.Blake2b
import CryptixTest.CertiFRI.P3.Hashers
import CryptixTest.CertiFRI.P3.Challenger
import CryptixTest.CertiFRI.P3.DomainSep
import CryptixTest.CertiFRI.P3.TensorBatching
import CryptixTest.CertiFRI.P3.Pruned
import CryptixTest.CertiFRI.P3.Fri
import CryptixTest.CertiFRI.P3.FriTensor
import CryptixTest.CertiFRI.Stark.Arith
import CryptixTest.CertiFRI.Stark.MultiStark
import CryptixTest.CertiFRI.Stark.V6Bytes
import CryptixTest.CertiFRI.Stark.PinnedWeakBytes
import CryptixTest.CertiFRI.Stark.WeakBytes
import CryptixTest.CertiFRI.Stark.V6ZkBytes
import CryptixTest.CertiFRI.Stark.V6ZkSingle
import CryptixTest.CertiFRI.Stark.V6ZkWholeProofZk
import CryptixTest.CertiFRI.Stark.V6ZkFreshChecks
import CryptixTest.CertiFRI.Stark.V6ZkFloor
import CryptixTest.CertiFRI.Stark.V6ZkMaskCount
import CryptixTest.CertiFRI.Stark.V6ZkWholeProofZkMemo
import CryptixTest.CertiFRI.Stark.V6ZkConcrete
import CryptixTest.CertiFRI.Stark.V6ZkSlicesFit
import CryptixTest.CertiFRI.Stark.V6ZkSlicesFitTight
import CryptixTest.CertiFRI.Stark.V6ZkRounds
import CryptixTest.CertiFRI.Stark.V6ZkRoundsT
import CryptixTest.CertiFRI.Stark.V6ZkShapeOracle
import CryptixTest.CertiFRI.Stark.V6ZkOpensNextRow
import CryptixTest.CertiFRI.Stark.V6ZkShapeOraclePer
import CryptixTest.CertiFRI.Stark.V6ZkShapeOraclePerRows
import CryptixTest.CertiFRI.Stark.V6ZkFixedChecks
import CryptixTest.CertiFRI.Stark.V6ZkFixedLevels
import CryptixTest.CertiFRI.Stark.V6ZkInputLevels
import CryptixTest.CertiFRI.Stark.V6ZkStreamKey
import CryptixTest.CertiFRI.Stark.V6ZkCompleteChecks
import CryptixTest.CertiFRI.Stark.V6ZkSizeChecksPer
import CryptixTest.CertiFRI.Stark.ZkLossChecks
import CryptixTest.CertiFRI.Stark.V6ZkShapeOracleAccsN
import CryptixTest.CertiFRI.Stark.FixedKeygen
import CryptixTest.CertiFRI.Stark.KeygenZk
import CryptixTest.CertiFRI.Stark.KeygenZkFixtures
import CryptixTest.CertiFRI.Stark.StatementHypotheses
import CryptixTest.CertiFRI.Stark.FieldBalanceHypotheses
import CryptixTest.CertiFRI.Stark.UnpinnedOneShardHypotheses
import CryptixTest.CertiFRI.Stark.UnpinnedOneShardExtractHypotheses
import CryptixTest.CertiFRI.Stark.ZkHypotheses
import CryptixTest.CertiFRI.Stark.ConstraintsPlain
import CryptixTest.CertiFRI.Stark.PinnedPresetHypotheses
import CryptixTest.CertiFRI.Stark.OneShardPresetHypotheses
import CryptixTest.CertiFRI.Stark.Compact
import CryptixTest.CertiFRI.Stark.CompactChecked
import CryptixTest.CertiFRI.Stark.CompactZk
import CryptixTest.CertiFRI.Stark.ZkKeyChecks
import CryptixTest.CertiFRI.Stark.ZkStatementChecks

/-!
# Tests

Executable checks of the verifier against reference code. They run when the
package is built: a failing `#guard` fails the build.
-/
