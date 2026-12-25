import Cryptix.CertiFRI.P3.Compact
import Cryptix.CertiFRI.P3.VerifyBytesZkSingle

/-!
# The compact format of hiding outer proofs

Ix ships the hiding (`v6-zk`, `--stark-128-zk`) outer proof of Endpoint 1 in the compact format of
`compact_codec.rs` (`encode_v6_zk` / `decode_v6_zk`): the layout of `Cryptix/CertiFRI/P3/Compact.lean` at
the hiding settings, with the hiding Merkle multi-proofs. It is one hiding single proof
(`System::verify_multiple_claims` under `v6-zk`, transcript domain
`multi-stark/v6-zk/transcript/single`), which is the protocol `Profile.verifyBytesZkSingle` checks
from the bincode encoding (`Cryptix/CertiFRI/P3/WireZkSingle.lean`). So the compact bytes are decoded,
re-encoded in bincode (`encodeZkSingle`), and checked by `Profile.verifyBytesZkSingleOf`.

## What the hiding layout adds

`ZkKey.compactShape`:

* every committed polynomial has twice its trace height, so the log height of the largest LDE is
  the largest log trace height plus `1` plus `logBlowup` (`ldeShift = 1`);
* the quotient of a circuit has `2 q_zk` chunks of three coordinates, `q_zk` the least power of two
  at least `max(maxConstraintDegree, 1)` (`quotient_degree_for(true)`);
* when more than one circuit is active, stage 2 carries a mask matrix of width `3 (m - 1)` opened
  at one point (`stage2Mask`);
* the quotient round carries the randomizer matrix of width `randomizerWidth`, opened at one point
  (`quotientRandomizer`).

The hiding multi-proof (`compactHiding`) is a `u16` number of salt groups (at most `64`), each a
`u32` count of salts of `DomainSep.saltLen` bytes, then the transparent multi-proof
(`prunedHashes`).
-/

namespace Cryptix.CertiFRI.P3.Wire

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Decoder

/-- The compact layout of a hiding key. -/
def ZkKey.compactShape (k : ZkKey) : CompactShape :=
  { k.key.compactShape with
    circuits := (k.key.circuits.zipIdx).map fun (c, ci) =>
      { mainWidth := c.mainWidth
        stage2Width := c.stage2Width
        quotientWidth := 2 * (max c.maxConstraintDegree 1).nextPowerOfTwo * 3
        preprocessedWidth := c.preprocessedWidth
        hasPreprocessed := (k.key.preprocessedIndices.getD ci none).isSome }
    ldeShift := 1
    stage2Mask := true
    quotientRandomizer := some k.randomizerWidth }

/-- The largest number of salt groups of a hiding multi-proof the decoder reads. -/
def maxSaltGroups : Nat := 64

/-- The hiding Merkle multi-proof in the compact format. -/
def compactHiding : Decoder HidingPaths := do
  let groups ← u16
  ensure (decide (groups ≤ maxSaltGroups))
  let salts ← many (do
    let n ← u32
    many salt n) groups
  let pruned ← prunedHashes
  pure { salts, pruned }

/-- The hiding Merkle multi-proof in the compact format. -/
def encCompactHiding (h : HidingPaths) : List UInt8 :=
  encU16 h.salts.size ++ encMany (fun g => encU32 g.size ++ encMany encSalt g) h.salts
    ++ encPrunedHashes h.pruned

/-- **Decode a hiding compact proof** (`decode_v6_zk`, with the re-encoding check of Ix's
`decode_outer_proof`). -/
def decodeCompactV6Zk (sh : CompactShape) (bytes : ByteArray) : Option ZkShardProof :=
  decodeCompactWith sh compactHiding compactHiding encCompactHiding encCompactHiding bytes

/-- **Encode a hiding compact proof** (`encode_v6_zk`). -/
def encodeCompactV6Zk (p : ZkShardProof) : ByteArray :=
  ⟨(encCompactProof encCompactHiding encCompactHiding p).toArray⟩

/-- A hiding multi-proof fits the bincode format: its lengths fit a `u64`. -/
def hidingWireOk (h : HidingPaths) : Bool :=
  vecOk (vecOk anyOk) h.salts && prunedPathsWireOk h.pruned

/-- A hiding single proof fits the bincode format. -/
def zkSingleWireOk (p : ZkShardProof) : Bool := shardProofWireOkWith hidingWireOk p

/-- The bincode bytes of the hiding single proof that compact bytes describe for the key `key`,
if they decode and the proof fits the bincode format. -/
def compactZkToSingleBytes (key : ZkKey) (compactBytes : ByteArray) : Option ByteArray :=
  match decodeCompactV6Zk key.compactShape compactBytes with
  | some p => if zkSingleWireOk p then some (encodeZkSingle p) else none
  | none => none

end Cryptix.CertiFRI.P3.Wire

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- **The byte-level verifier of hiding compact proofs, against `G`.** The key decodes
(`decodeZkKey`), the compact bytes decode for its layout and fit the bincode format, and
`Profile.verifyBytesZkSingleOf` accepts the bincode encoding of the proof for the key and the
claims. -/
def Profile.verifyCompactZkBytesOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  match decodeZkKey vkBytes with
  | none => false
  | some key =>
    match compactZkToSingleBytes key compactBytes with
    | some proofBytes => P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes
    | none => false

/-- **The byte-level verifier of hiding compact proofs**: `Profile.verifyCompactZkBytesOf` with
keyed BLAKE3. -/
def Profile.verifyCompactZkBytes (P : Profile) (vkBytes claimsBytes compactBytes : ByteArray) :
    Bool :=
  P.verifyCompactZkBytesOf keyedBlake3 vkBytes claimsBytes compactBytes

end Cryptix.CertiFRI.Stark
