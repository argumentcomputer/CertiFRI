import Cryptix.CertiFRI.P3.Digest

/-!
# BLAKE3

The BLAKE3 hash function in its plain mode (no key, no key derivation), with
an output of 32 bytes: `blake3`. This is what Plonky3's `Blake3` hasher
computes (`blake3/src/lib.rs`, which calls the `blake3` crate).

## The function

The input is cut into chunks of 1024 bytes, the last one possibly shorter (an
empty input is one empty chunk). A chunk is cut into blocks of 64 bytes, the
last one padded with zeros, and its blocks are compressed in a chain that
starts from the initialization vector; the compression is keyed by the index
of the chunk. The chaining values of the chunks are the leaves of a binary
tree, in which a parent is the compression of the two chaining values of its
children and the left subtree of a node holds the largest power of two of
chunks that leaves the right subtree nonempty. The digest is the output of the
last compression, the one of the root, which is flagged as such.

## This implementation

The tree is built with the stack of the reference implementation: the chaining
value of every chunk but the last is pushed, after merging it with the top of
the stack once for every factor two of the number of chunks seen so far; the
last chunk is then merged with what is left on the stack, top first.

The message is read through a function that gives the block at an index, as 16
little-endian words (`hashBlocks`). The Merkle hashers use this to hash field
elements and digests without first writing them as bytes.

Nothing is proved here. Plain, keyed, and `derive_key` modes are tested against
the official BLAKE3 test vectors and `multi-stark` context keys
(`CryptixTest/CertiFRI/P3/Blake3.lean`, `CryptixTest/CertiFRI/P3/DomainSep.lean`).

Not covered: outputs longer than 48 bytes and hashing a message in several
incremental updates.
-/

namespace Cryptix.CertiFRI.P3

namespace Blake3

/-- A message block of 64 bytes, as 16 little-endian 32-bit words: `mK` is
bytes `4 * K` to `4 * K + 3`. -/
structure Block where
  m0 : UInt32
  m1 : UInt32
  m2 : UInt32
  m3 : UInt32
  m4 : UInt32
  m5 : UInt32
  m6 : UInt32
  m7 : UInt32
  m8 : UInt32
  m9 : UInt32
  m10 : UInt32
  m11 : UInt32
  m12 : UInt32
  m13 : UInt32
  m14 : UInt32
  m15 : UInt32
  deriving Inhabited, DecidableEq

/-- The 16 words of state of the compression function, `v0` to `v15`. -/
structure State where
  v0 : UInt32
  v1 : UInt32
  v2 : UInt32
  v3 : UInt32
  v4 : UInt32
  v5 : UInt32
  v6 : UInt32
  v7 : UInt32
  v8 : UInt32
  v9 : UInt32
  v10 : UInt32
  v11 : UInt32
  v12 : UInt32
  v13 : UInt32
  v14 : UInt32
  v15 : UInt32
  deriving DecidableEq

/-- The initialization vector, which is the key of the plain mode. -/
def iv : Digest :=
  ⟨0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19⟩

/-- Flag of the first block of a chunk. -/
def flagChunkStart : UInt32 := 1

/-- Flag of the last block of a chunk. -/
def flagChunkEnd : UInt32 := 2

/-- Flag of the compression of a parent node. -/
def flagParent : UInt32 := 4

/-- Flag of the last compression of all. -/
def flagRoot : UInt32 := 8

/-- Flag of the keyed hash mode (`1 << 4`). -/
def flagKeyedHash : UInt32 := 16

/-- Flag for hashing a `derive_key` context string into a 32-byte context key (`1 << 5`). -/
def flagDeriveKeyContext : UInt32 := 32

/-- Flag for hashing key material under a `derive_key` context key (`1 << 6`). -/
def flagDeriveKeyMaterial : UInt32 := 64

/-- The quarter round: mixes two message words into four words of state. The
rotations are to the right by 16, 12, 8 and 7 bits. -/
@[inline] def quarter (a b c d x y : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b + x
  let d := d ^^^ a
  let d := (d >>> 16) ||| (d <<< 16)
  let c := c + d
  let b := b ^^^ c
  let b := (b >>> 12) ||| (b <<< 20)
  let a := a + b + y
  let d := d ^^^ a
  let d := (d >>> 8) ||| (d <<< 24)
  let c := c + d
  let b := b ^^^ c
  let b := (b >>> 7) ||| (b <<< 25)
  (a, b, c, d)

/-- One round: the quarter round on the four columns of the state, then on its
four diagonals. -/
def round (s : State) (m : Block) : State :=
  let (v0, v4, v8, v12) := quarter s.v0 s.v4 s.v8 s.v12 m.m0 m.m1
  let (v1, v5, v9, v13) := quarter s.v1 s.v5 s.v9 s.v13 m.m2 m.m3
  let (v2, v6, v10, v14) := quarter s.v2 s.v6 s.v10 s.v14 m.m4 m.m5
  let (v3, v7, v11, v15) := quarter s.v3 s.v7 s.v11 s.v15 m.m6 m.m7
  let (v0, v5, v10, v15) := quarter v0 v5 v10 v15 m.m8 m.m9
  let (v1, v6, v11, v12) := quarter v1 v6 v11 v12 m.m10 m.m11
  let (v2, v7, v8, v13) := quarter v2 v7 v8 v13 m.m12 m.m13
  let (v3, v4, v9, v14) := quarter v3 v4 v9 v14 m.m14 m.m15
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

/-- The permutation of the message words between two rounds: word `i` of the
result is word `2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8` of the
block, for `i = 0, …, 15`. -/
def permute (m : Block) : Block :=
  ⟨m.m2, m.m6, m.m3, m.m10, m.m7, m.m0, m.m4, m.m13, m.m1, m.m11, m.m12, m.m5, m.m9, m.m14, m.m15,
    m.m8⟩

/-- `count` rounds, permuting the message words after each. -/
def rounds : (count : Nat) → State → Block → State
  | 0, s, _ => s
  | count + 1, s, m => rounds count (round s m) (permute m)

/-- The compression function, truncated to its first eight words of output:
the next chaining value, or the digest when `flags` has `flagRoot`.

`cv` is the chaining value so far, `m` the block, `counter` the index of the
chunk (zero for a parent node), `blockLen` the number of bytes of the block
before padding, and `flags` the flags of the block. -/
def compress (cv : Digest) (m : Block) (counter : UInt64) (blockLen flags : UInt32) : Digest :=
  let s := rounds 7
    ⟨cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7, iv.w0, iv.w1, iv.w2, iv.w3,
      counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags⟩ m
  ⟨s.v0 ^^^ s.v8, s.v1 ^^^ s.v9, s.v2 ^^^ s.v10, s.v3 ^^^ s.v11, s.v4 ^^^ s.v12, s.v5 ^^^ s.v13,
    s.v6 ^^^ s.v14, s.v7 ^^^ s.v15⟩

/-- The block whose 64 bytes are those of two digests, `a` first. -/
def pairBlock (a b : Digest) : Block :=
  ⟨a.w0, a.w1, a.w2, a.w3, a.w4, a.w5, a.w6, a.w7, b.w0, b.w1, b.w2, b.w3, b.w4, b.w5, b.w6, b.w7⟩

/-- A compression that has not been done yet, so that it can still be flagged
as the root: the last block of a chunk, or a parent node. -/
structure Node where
  /-- The chaining value that enters the compression. -/
  cv : Digest
  /-- The block. -/
  block : Block
  /-- The index of the chunk, or zero for a parent node. -/
  counter : UInt64
  /-- The number of bytes of the block before padding. -/
  blockLen : UInt32
  /-- The flags of the block, without `flagRoot`. -/
  flags : UInt32

/-- The chaining value of a node that is not the root. -/
def Node.chainingValue (n : Node) : Digest :=
  compress n.cv n.block n.counter n.blockLen n.flags

/-- The digest of the node that is the root. -/
def Node.rootDigest (n : Node) : Digest :=
  compress n.cv n.block n.counter n.blockLen (n.flags ||| flagRoot)

/-- The parent of two chaining values. -/
def parentNode (left right : Digest) : Node :=
  { cv := iv, block := pairBlock left right, counter := 0, blockLen := 64, flags := flagParent }

/-- Compress `count` full blocks of a chunk that are not its last, from block
`j` of the chunk on. `block` gives the blocks of the message, `first` is the
index in the message of the first block of the chunk, and `counter` the index
of the chunk. -/
def chainBlocks (block : Nat → Block) (first : Nat) (counter : UInt64) :
    (count j : Nat) → Digest → Digest
  | 0, _, cv => cv
  | count + 1, j, cv =>
    chainBlocks block first counter count (j + 1)
      (compress cv (block (first + j)) counter 64 (if j = 0 then flagChunkStart else 0))

/-- Chunk `chunk` of a message of `len` bytes whose blocks are given by
`block`, up to its last compression. -/
def chunkNode (len : Nat) (block : Nat → Block) (chunk : Nat) : Node :=
  let chunkLen := min 1024 (len - 1024 * chunk)
  let blocks := max 1 ((chunkLen + 63) / 64)
  let counter := chunk.toUInt64
  { cv := chainBlocks block (16 * chunk) counter (blocks - 1) 0 iv
    block := block (16 * chunk + (blocks - 1))
    counter := counter
    blockLen := (chunkLen - 64 * (blocks - 1)).toUInt32
    flags := if blocks = 1 then flagChunkStart ||| flagChunkEnd else flagChunkEnd }

/-- Push the chaining value of a chunk that is not the last on the stack of
subtrees. `total` is the number of chunks pushed so far, this one included:
the chunk completes one subtree for every factor two of `total`, and is merged
with the top of the stack as many times. -/
def pushChunk : (stack : List Digest) → (cv : Digest) → (total : Nat) → List Digest
  | [], cv, _ => [cv]
  | top :: stack, cv, total =>
    if total % 2 = 0 then pushChunk stack (parentNode top cv).chainingValue (total / 2)
    else cv :: top :: stack

/-- Push the chaining values of `count` chunks that are not the last, from
chunk `chunk` on. -/
def pushChunks (len : Nat) (block : Nat → Block) :
    (count chunk : Nat) → (stack : List Digest) → List Digest
  | 0, _, stack => stack
  | count + 1, chunk, stack =>
    pushChunks len block count (chunk + 1)
      (pushChunk stack (chunkNode len block chunk).chainingValue (chunk + 1))

/-- Merge the last node with the subtrees left on the stack, top first, and
flag the last compression as the root. -/
def finish : (stack : List Digest) → Node → Digest
  | [], node => node.rootDigest
  | top :: stack, node => finish stack (parentNode top node.chainingValue)

/-- The BLAKE3 digest of a message of `len` bytes, read through `block`:
`block i` must be bytes `64 * i` to `64 * i + 63` of the message as 16
little-endian words, with zeros past the end of the message. -/
def hashBlocks (len : Nat) (block : Nat → Block) : Digest :=
  let chunks := max 1 ((len + 1023) / 1024)
  finish (pushChunks len block (chunks - 1) 0 []) (chunkNode len block (chunks - 1))

/-- Block `i` of a message given as bytes, padded with zeros. -/
def bytesBlock (bytes : ByteArray) (i : Nat) : Block :=
  let word := fun (k : Nat) => LittleEndian.word32 bytes (64 * i + 4 * k)
  ⟨word 0, word 1, word 2, word 3, word 4, word 5, word 6, word 7, word 8, word 9, word 10,
    word 11, word 12, word 13, word 14, word 15⟩

/-- The BLAKE3 digest of a message. -/
def hash (bytes : ByteArray) : Digest :=
  hashBlocks bytes.size (bytesBlock bytes)

/-- The BLAKE3 digest of the 64 bytes of two digests, `a` first: one
compression, which is both the only block of the only chunk and the root. -/
def hashPair (a b : Digest) : Digest :=
  compress iv (pairBlock a b) 0 64 (flagChunkStart ||| flagChunkEnd ||| flagRoot)

/-! ## Keyed / `derive_key` mode and 48-byte (384-bit) XOF output

Native BLAKE3 `derive_key` replaces `iv` with the 8-word context key derived
under `flagDeriveKeyContext` and ORs `flagDeriveKeyMaterial` into every block
and parent compression. A 64-byte Merkle internal node (`left || right`) stays
a single 1-block compression (`deriveKeyPair`).

A legacy 48-byte XOF digest (`Digest48`) reads words `0..11` of the single 16-word
root compression output block (zero extra root compressions), and compressing
two 48-byte digests (`96` bytes) takes two 64-byte blocks (`deriveKeyPairXof48`).
**Note:** because BLAKE3's internal chaining value (`cv`) remains 256 bits,
`BLAKE3-XOF48` (and `BLAKE3-XOF64`) do **not** provide concrete 128-bit
post-quantum collision resistance (concrete BHT collision resistance is capped at
`85.3` bits on every `> 64`-byte input). Use RFC 7693 `BLAKE2b-512` (`Cryptix.CertiFRI.P3.Blake2b`,
`Digest64`, true 512-bit internal state) for certified 128-bit post-quantum proofs,
and 32-byte `BLAKE3-256` (`Digest`) for 128-bit classical proofs. -/

/-- The root compression function producing 48 bytes (words `0..11` of the
16-word BLAKE3 output block, `counter = 0`). Words `0..7` coincide with
`compress`, and words `8..11` are `s.v8 ^^^ cv.w0` through `s.v11 ^^^ cv.w3`. -/
def compressXof48 (cv : Digest) (m : Block) (counter : UInt64) (blockLen flags : UInt32) :
    Digest48 :=
  let s := rounds 7
    ⟨cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7, iv.w0, iv.w1, iv.w2, iv.w3,
      counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags⟩ m
  ⟨s.v0 ^^^ s.v8, s.v1 ^^^ s.v9, s.v2 ^^^ s.v10, s.v3 ^^^ s.v11,
   s.v4 ^^^ s.v12, s.v5 ^^^ s.v13, s.v6 ^^^ s.v14, s.v7 ^^^ s.v15,
   s.v8 ^^^ cv.w0, s.v9 ^^^ cv.w1, s.v10 ^^^ cv.w2, s.v11 ^^^ cv.w3⟩

/-- The 48-byte XOF digest of a root node (`counter = 0` root output block). -/
def Node.rootDigest48 (n : Node) : Digest48 :=
  compressXof48 n.cv n.block n.counter n.blockLen (n.flags ||| flagRoot)

/-- The parent of two chaining values under explicit key and domain flags. -/
def parentNodeWith (key : Digest) (flags : UInt32) (left right : Digest) : Node :=
  { cv := key, block := pairBlock left right, counter := 0, blockLen := 64,
    flags := flagParent ||| flags }

/-- Compress `count` non-final blocks of a chunk under explicit domain `flags`. -/
def chainBlocksWith (flags : UInt32) (block : Nat → Block) (first : Nat) (counter : UInt64) :
    (count j : Nat) → Digest → Digest
  | 0, _, cv => cv
  | count + 1, j, cv =>
    chainBlocksWith flags block first counter count (j + 1)
      (compress cv (block (first + j)) counter 64
        (flags ||| if j = 0 then flagChunkStart else 0))

/-- Chunk `chunk` of a message under explicit `key` and domain `flags`. -/
def chunkNodeWith (key : Digest) (flags : UInt32) (len : Nat) (block : Nat → Block)
    (chunk : Nat) : Node :=
  let chunkLen := min 1024 (len - 1024 * chunk)
  let blocks := max 1 ((chunkLen + 63) / 64)
  let counter := chunk.toUInt64
  { cv := chainBlocksWith flags block (16 * chunk) counter (blocks - 1) 0 key
    block := block (16 * chunk + (blocks - 1))
    counter := counter
    blockLen := (chunkLen - 64 * (blocks - 1)).toUInt32
    flags := flags ||| if blocks = 1 then flagChunkStart ||| flagChunkEnd else flagChunkEnd }

/-- Push a non-final chunk chaining value onto the Merkle stack under `key` and `flags`. -/
def pushChunkWith (key : Digest) (flags : UInt32) :
    (stack : List Digest) → (cv : Digest) → (total : Nat) → List Digest
  | [], cv, _ => [cv]
  | top :: stack, cv, total =>
    if total % 2 = 0 then
      pushChunkWith key flags stack (parentNodeWith key flags top cv).chainingValue (total / 2)
    else cv :: top :: stack

/-- Push `count` non-final chunks onto the stack under `key` and `flags`. -/
def pushChunksWith (key : Digest) (flags : UInt32) (len : Nat) (block : Nat → Block) :
    (count chunk : Nat) → (stack : List Digest) → List Digest
  | 0, _, stack => stack
  | count + 1, chunk, stack =>
    pushChunksWith key flags len block count (chunk + 1)
      (pushChunkWith key flags stack (chunkNodeWith key flags len block chunk).chainingValue
        (chunk + 1))

/-- Merge the last node with the stack under `key` and `flags`, returning the root `Node`. -/
def finishNodeWith (key : Digest) (flags : UInt32) : (stack : List Digest) → Node → Node
  | [], node => node
  | top :: stack, node => finishNodeWith key flags stack
      (parentNodeWith key flags top node.chainingValue)

/-- Root compression node for a message of `len` bytes under `key` and domain `flags`. -/
def rootNodeWith (key : Digest) (flags : UInt32) (len : Nat) (block : Nat → Block) : Node :=
  let chunks := max 1 ((len + 1023) / 1024)
  finishNodeWith key flags (pushChunksWith key flags len block (chunks - 1) 0 [])
    (chunkNodeWith key flags len block (chunks - 1))

/-- 32-byte BLAKE3 digest of a message under explicit `key` and domain `flags`. -/
def hashBlocksWith (key : Digest) (flags : UInt32) (len : Nat) (block : Nat → Block) : Digest :=
  (rootNodeWith key flags len block).rootDigest

/-- 48-byte BLAKE3 XOF digest of a message under explicit `key` and domain `flags`. -/
def hashBlocksWithXof48 (key : Digest) (flags : UInt32) (len : Nat) (block : Nat → Block) :
    Digest48 :=
  (rootNodeWith key flags len block).rootDigest48

/-- 32-byte BLAKE3 keyed hash (`flagKeyedHash`) from a 32-byte key and block reader. -/
def keyedHashBlocks (key : Digest) (len : Nat) (block : Nat → Block) : Digest :=
  hashBlocksWith key flagKeyedHash len block

/-- 32-byte BLAKE3 keyed hash (`blake3::keyed_hash`) of `bytes` under 32-byte `key`. -/
def keyedHash (key : Digest) (bytes : ByteArray) : Digest :=
  keyedHashBlocks key bytes.size (bytesBlock bytes)

/-- Precompute the 8-word BLAKE3 `derive_key` context key for a UTF-8 context string
using `iv` and `flagDeriveKeyContext` (`1 << 5`). Matches `blake3::derive_key` and
`multi-stark`'s `derive_context_key` for every context string. -/
def deriveContextKey (ctx : String) : Digest :=
  let bs := ctx.toUTF8
  hashBlocksWith iv flagDeriveKeyContext bs.size (bytesBlock bs)

/-- 32-byte BLAKE3 `derive_key` hash from a precomputed `contextKey` and block reader. -/
def deriveKeyBlocks (contextKey : Digest) (len : Nat) (block : Nat → Block) : Digest :=
  hashBlocksWith contextKey flagDeriveKeyMaterial len block

/-- 32-byte BLAKE3 `derive_key` hash of a byte array under a precomputed `contextKey`. -/
def deriveKeyWithKey (contextKey : Digest) (bytes : ByteArray) : Digest :=
  deriveKeyBlocks contextKey bytes.size (bytesBlock bytes)

/-- 32-byte BLAKE3 `derive_key` hash of `bytes` under context string `ctx`. -/
def deriveKey (ctx : String) (bytes : ByteArray) : Digest :=
  deriveKeyWithKey (deriveContextKey ctx) bytes

/-- 32-byte BLAKE3 `derive_key` 2-to-1 compression of two 32-byte digests:
**one** 64-byte compression block using the precomputed `contextKey` and
`flagChunkStart ||| flagChunkEnd ||| flagRoot ||| flagDeriveKeyMaterial`. -/
def deriveKeyPair (contextKey : Digest) (a b : Digest) : Digest :=
  compress contextKey (pairBlock a b) 0 64
    (flagChunkStart ||| flagChunkEnd ||| flagRoot ||| flagDeriveKeyMaterial)

/-- 48-byte BLAKE3 XOF hash in plain mode (`iv`, `flags = 0`). -/
def hashXof48 (bytes : ByteArray) : Digest48 :=
  hashBlocksWithXof48 iv 0 bytes.size (bytesBlock bytes)

/-- 48-byte BLAKE3 `derive_key` XOF hash from a precomputed `contextKey` and block reader. -/
def deriveKeyBlocksXof48 (contextKey : Digest) (len : Nat) (block : Nat → Block) : Digest48 :=
  hashBlocksWithXof48 contextKey flagDeriveKeyMaterial len block

/-- 48-byte BLAKE3 `derive_key` XOF hash of `bytes` under a precomputed `contextKey`. -/
def deriveKeyWithKeyXof48 (contextKey : Digest) (bytes : ByteArray) : Digest48 :=
  deriveKeyBlocksXof48 contextKey bytes.size (bytesBlock bytes)

/-- 48-byte BLAKE3 `derive_key` XOF hash of `bytes` under context string `ctx`. -/
def deriveKeyXof48 (ctx : String) (bytes : ByteArray) : Digest48 :=
  deriveKeyWithKeyXof48 (deriveContextKey ctx) bytes

/-- First 64-byte block of two 48-byte digests (`a` = 12 words, `b.w0..b.w3` = 4 words). -/
def pair48Block0 (a b : Digest48) : Block :=
  ⟨a.w0, a.w1, a.w2, a.w3, a.w4, a.w5, a.w6, a.w7, a.w8, a.w9, a.w10, a.w11,
   b.w0, b.w1, b.w2, b.w3⟩

/-- Second 64-byte block of two 48-byte digests (`b.w4..b.w11` = 8 words = 32 bytes, zero-padded). -/
def pair48Block1 (b : Digest48) : Block :=
  ⟨b.w4, b.w5, b.w6, b.w7, b.w8, b.w9, b.w10, b.w11, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- 48-byte BLAKE3 `derive_key` XOF 2-to-1 compression of two 48-byte digests
(`96` bytes = 2 compression blocks, 1 root output block). -/
def deriveKeyPairXof48 (contextKey : Digest) (a b : Digest48) : Digest48 :=
  let cv1 := compress contextKey (pair48Block0 a b) 0 64
    (flagChunkStart ||| flagDeriveKeyMaterial)
  compressXof48 cv1 (pair48Block1 b) 0 32
    (flagChunkEnd ||| flagRoot ||| flagDeriveKeyMaterial)

/-- The first 32 bytes of `compressXof48` coincide with `compress`. -/
theorem compressXof48_prefix32 (cv : Digest) (m : Block) (counter : UInt64)
    (blockLen flags : UInt32) :
    (compressXof48 cv m counter blockLen flags).prefix32 =
      compress cv m counter blockLen flags :=
  rfl

end Blake3

/-- BLAKE3 in its plain mode: the 32-byte digest of a message of any length. -/
def blake3 (bytes : ByteArray) : ByteArray :=
  (Blake3.hash bytes).toBytes

/-- BLAKE3 in its keyed hash mode: the 32-byte MAC/digest under 32-byte `key`. -/
def blake3KeyedHash (key : Digest) (bytes : ByteArray) : ByteArray :=
  (Blake3.keyedHash key bytes).toBytes

/-- BLAKE3 in its native `derive_key` mode: the 32-byte digest under context `ctx`. -/
def blake3DeriveKey (ctx : String) (bytes : ByteArray) : ByteArray :=
  (Blake3.deriveKey ctx bytes).toBytes

/-- BLAKE3 in its native `derive_key` mode with 48-byte (384-bit) XOF output. -/
def blake3DeriveKeyXof48 (ctx : String) (bytes : ByteArray) : ByteArray :=
  (Blake3.deriveKeyXof48 ctx bytes).toBytes

end Cryptix.CertiFRI.P3
