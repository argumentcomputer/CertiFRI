import CertiFriP3.WireZkSingle
import CertiFriProofs.P3.WireZkRoundTrip

/-!
# Round trip of the hiding single-proof codec

`decodeZkSingle_encodeZkSingle`: the decoder of a hiding single proof
(`CertiFriP3/WireZkSingle.lean`) reads back what its encoder writes, for every
proof whose lengths fit a `u64` and whose log trace heights and folding
arities fit a byte (`ZkSingleWireOk`). The codec is that of one shard of a
hiding batch, so this is `shardProofWith_inverts` at the hiding multi-proofs.
-/

namespace CertiFri.P3.Wire

open CertiFri CertiFri.Stark Decoder

/-- A hiding single proof fits the wire format: every length fits a `u64`, and
every log trace height and folding arity a byte. -/
def ZkSingleWireOk (p : ZkShardProof) : Prop := ShardProofWireOk HidingPathsWireOk p

theorem zkSingle_inverts : Inverts zkSingle encZkSingle ZkSingleWireOk :=
  shardProofWith_inverts hidingPaths_inverts

/-- **The hiding single-proof decoder reads back the hiding single-proof
encoder.** -/
theorem decodeZkSingle_encodeZkSingle (p : ZkShardProof) (h : ZkSingleWireOk p) :
    decodeZkSingle (encodeZkSingle p) = some p :=
  run_mk (zkSingle_inverts p h [])

end CertiFri.P3.Wire
