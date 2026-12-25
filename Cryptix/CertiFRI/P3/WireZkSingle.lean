import Cryptix.CertiFRI.P3.WireZk

/-!
# Decoding hiding single proofs of multi-stark `v6-zk`

A hiding single proof is what multi-stark's `System::prove` /
`prove_multiple_claims` writes under `GoldilocksBlake3V6ZkConfig`
(`Proof::to_bytes`) and what `System::verify` / `verify_multiple_claims`
reads: one `Proof`, bincode with fixed-width little-endian integers, every
Merkle multi-proof (of the input commitments and of the folding rounds) a
`HidingMultiProof`. Ix ships its hiding proofs in this form
(`ZkBackend::prove`, `ZkBackend::verify`).

## The layout

The bytes of a single proof are exactly those of one shard proof of a hiding
batch (`shardProofWith hidingPaths`, `Cryptix/CertiFRI/P3/WireZk.lean`), with nothing
before or after it:

```text
Vec<bool>                     active
[u64 = 1, [u8; 32]] x 3       stage-1, stage-2 and quotient commitments
Vec<[u64; 3]>                 intermediate accumulators
Vec<u8>                       log trace heights
FriProof                      the opening proof (hiding multi-proofs)
Vec<Vec<Vec<[u64; 3]>>>       quotient opened values
Option<Vec<Vec<Vec<[u64; 3]>>>>  fixed-trace opened values
Vec<Vec<Vec<[u64; 3]>>>       stage-1 opened values
Vec<Vec<Vec<[u64; 3]>>>       stage-2 opened values
```

A batch proof (`BatchProof::to_bytes`) is the headers, the messages and a
vector of such shard proofs. A single proof carries no header, no claims and no
messages: the claims are an input of the verifier, absorbed into the
transcript, and the lookup sum of the proof must vanish on its own.

The decoder fails closed as the batch decoder does (input that ends early,
bytes left over, a field element of `p` or more, an unknown tag, an opening of
the fixed traces with no matrix).
-/

namespace Cryptix.CertiFRI.P3.Wire

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Decoder

/-- A hiding single proof (`Proof` under `GoldilocksBlake3V6ZkConfig`). -/
def zkSingle : Decoder ZkShardProof := shardProofWith hidingPaths

/-- Decode a hiding single proof; fails on trailing bytes. -/
def decodeZkSingle (bytes : ByteArray) : Option ZkShardProof := run zkSingle bytes

/-- A hiding single proof, as multi-stark writes it (`Proof::to_bytes`). -/
def encZkSingle (p : ZkShardProof) : List UInt8 := encShardProofWith encHidingPaths p

/-- Encode a hiding single proof. -/
def encodeZkSingle (p : ZkShardProof) : ByteArray := ⟨(encZkSingle p).toArray⟩

end Cryptix.CertiFRI.P3.Wire
