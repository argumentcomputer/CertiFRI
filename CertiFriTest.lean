import CertiFriTest.Merkle
import CertiFriTest.Fri
import CertiFriTest.P3.Goldilocks
import CertiFriTest.P3.GoldilocksExt
import CertiFriTest.P3.BabyBear
import CertiFriTest.P3.Bn254
import CertiFriTest.P3.GoldilocksExt3
import CertiFriTest.P3.Blake3
import CertiFriTest.P3.Blake2b
import CertiFriTest.P3.Hashers
import CertiFriTest.P3.Challenger
import CertiFriTest.P3.DomainSep
import CertiFriTest.P3.TensorBatching
import CertiFriTest.P3.Pruned
import CertiFriTest.P3.Fri
import CertiFriTest.P3.FriTensor
import CertiFriTest.Stark.Arith
import CertiFriTest.Stark.MultiStark
import CertiFriTest.Stark.V6Bytes
import CertiFriTest.Stark.PinnedWeakBytes
import CertiFriTest.Stark.WeakBytes
import CertiFriTest.Stark.V6ZkBytes
import CertiFriTest.Stark.V6ZkSingle
import CertiFriTest.Stark.V6ZkWholeProofZk
import CertiFriTest.Stark.V6ZkFreshChecks
import CertiFriTest.Stark.V6ZkFloor
import CertiFriTest.Stark.V6ZkMaskCount
import CertiFriTest.Stark.V6ZkWholeProofZkMemo
import CertiFriTest.Stark.V6ZkConcrete
import CertiFriTest.Stark.V6ZkSlicesFit
import CertiFriTest.Stark.V6ZkSlicesFitTight
import CertiFriTest.Stark.V6ZkRounds
import CertiFriTest.Stark.V6ZkRoundsT
import CertiFriTest.Stark.V6ZkShapeOracle
import CertiFriTest.Stark.V6ZkOpensNextRow
import CertiFriTest.Stark.V6ZkShapeOraclePer
import CertiFriTest.Stark.V6ZkShapeOraclePerRows
import CertiFriTest.Stark.V6ZkFixedChecks
import CertiFriTest.Stark.V6ZkFixedLevels
import CertiFriTest.Stark.V6ZkInputLevels
import CertiFriTest.Stark.V6ZkStreamKey
import CertiFriTest.Stark.V6ZkCompleteChecks
import CertiFriTest.Stark.V6ZkSizeChecksPer
import CertiFriTest.Stark.ZkLossChecks
import CertiFriTest.Stark.V6ZkShapeOracleAccsN
import CertiFriTest.Stark.FixedKeygen
import CertiFriTest.Stark.KeygenZk
import CertiFriTest.Stark.KeygenZkFixtures
import CertiFriTest.Stark.StatementHypotheses
import CertiFriTest.Stark.FieldBalanceHypotheses
import CertiFriTest.Stark.UnpinnedOneShardHypotheses
import CertiFriTest.Stark.UnpinnedOneShardExtractHypotheses
import CertiFriTest.Stark.ZkHypotheses
import CertiFriTest.Stark.ConstraintsPlain
import CertiFriTest.Stark.PinnedPresetHypotheses
import CertiFriTest.Stark.OneShardPresetHypotheses
import CertiFriTest.Stark.Compact
import CertiFriTest.Stark.CompactChecked
import CertiFriTest.Stark.CompactZk
import CertiFriTest.Stark.ZkKeyChecks
import CertiFriTest.Stark.ZkStatementChecks

/-!
# Tests

Executable checks of the verifier against reference code. They run when the
package is built: a failing `#guard` fails the build.
-/
