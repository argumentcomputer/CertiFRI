import Cryptix.CertiFRI.P3.V7Transcript
import Cryptix.CertiFRI.P3.DomainSep
import Cryptix.CertiBlake2b
import Cryptix.CertiBlake2b.Proofs
import Cryptix.CertiBlake2b.P3Bridge
import Cryptix.B2M16
import Cryptix.B2M16.Proofs
import Cryptix.Hcbpt512
import Cryptix.BlackQuartz
import Cryptix.CertiXChaCha20

/-!
# Cryptix Primitive KATs, Negative Controls & Cross-Library Domain Disjointness

Executable `#guard` checks (run during `lake build CryptixTest`) covering:
* `Cryptix.CertiBlake2b`: RFC 7693 KATs, `salt`/`personal` orthogonality,
  `hashChecked` bounds rejection, and live cross-library disjointness across
  ALL `CertiBlake2b.DomainTag` (31), `CertiFRI` v7/v7zk/plain (15),
  `CertiWHIR` `ix/whir/*` (10), and `CertiFRI` v6/v6zk `Blake2b512Domain` (10 non-plain) tags = 66 total.
* `Cryptix.B2M16`: `E9 08` outboard round-trips across chunk boundaries (`0`, `1`,
  `16384`, `16385`, `32768`), single-chunk verification, and fail-closed rejection of
  `0xFF.*` dev versions, wrong tag, wrong version, trailing bytes, truncation, and 1-bit flips.
* `Cryptix.Hcbpt512`: empty/singleton/deep shared-prefix splits (`0`, `1`, `7`, `8`, `128`, `511`),
  insert/delete permutation invariance, `F8 40`/`F8 41`/`F8 42` proof & wire codec round-trips,
  and tamper/malformed-encoding rejection.
* `Cryptix.BlackQuartz`: FIPS 202 `SHAKE256` KATs (empty, `"abc"`, 200 B -> 160 B),
  `params_consistent`, and `F9 20` / `F9 21` envelope round-trips & fail-closed rejections.
* `Cryptix.CertiXChaCha20`: RFC 8439 §2.3.2 ChaCha20 block KAT, `draft-irtf-cfrg-xchacha`
  §2.2.1 `HChaCha20` KAT, `ctEq`, `EA 09` `CMT-4` seal/open round-trips, cross-key commitment,
  and full tamper/truncation/version rejection matrix.
-/

namespace CryptixTest.Primitives

private def pad16 (bs : ByteArray) : List UInt8 :=
  let l := bs.data.toList
  l ++ List.replicate (16 - l.length) 0

private def flipByte (bs : ByteArray) (idx : Nat) (mask : UInt8 := 0x01) : ByteArray :=
  if h : idx < bs.size then bs.set idx (bs[idx]'h ^^^ mask) h else bs

private def mkSeqBytes (start len : Nat) : ByteArray :=
  ByteArray.mk <| (List.range len).toArray.map (fun i => ((start + i) % 256).toUInt8)

private def hexOfBytes (bs : ByteArray) : String :=
  String.ofList <| bs.data.toList.flatMap fun (b : UInt8) =>
    [Cryptix.CertiBlake2b.Digest64.hexDigit (b >>> 4),
     Cryptix.CertiBlake2b.Digest64.hexDigit (b &&& 15)]

private def hexToBytes! (hex : String) : ByteArray :=
  (Cryptix.CertiBlake2b.Digest64.hexBytes? hex.toList ByteArray.empty).getD ByteArray.empty

/-! ## 1. Cross-Library `BLAKE2b-512` Domain-Tag Disjointness (66 Live Tags) -/

section DomainDisjointness
open Cryptix.CertiBlake2b
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7

private def liveV7Domains : List Blake2bDomain := [
  .plain,
  .v7MerkleLeaf, .v7MerkleCompress,
  .v7TranscriptAbsorbSingle, .v7TranscriptSqueezeSingle,
  .v7TranscriptAbsorbBatch, .v7TranscriptSqueezeBatch,
  .v7VerifyingKey,
  .v7ZkMerkleLeaf, .v7ZkMerkleCompress,
  .v7ZkTranscriptAbsorbSingle, .v7ZkTranscriptSqueezeSingle,
  .v7ZkTranscriptAbsorbBatch, .v7ZkTranscriptSqueezeBatch,
  .v7ZkVerifyingKey
]

private def liveWhirDomains : List Blake2bDomain := [
  .whirTranscriptInit, .whirAbsorb, .whirSqueeze,
  .whirLeaf, .whirZkLeaf, .whirNode,
  .whirPow, .whirOod, .whirSumcheck, .whirShift
]

private def liveV6NonPlainDomains : List Blake2b512Domain := [
  .merkleLeaf, .merkleCompress, .transcriptSingle, .transcriptBatch, .verifyingKey,
  .zkMerkleLeaf, .zkMerkleCompress, .zkTranscriptSingle, .zkTranscriptBatch, .zkVerifyingKey
]

-- Live enums match the kernel-checked byte lists in `Cryptix.CertiBlake2b` exactly.
#guard liveV7Domains.map (fun d => pad16 d.personalBytes) == certifriV7PersonalLists
#guard liveWhirDomains.map (fun d => pad16 d.personalBytes) == certiwhirPersonalLists

-- All 68 tags across `CertiBlake2b` (31) ∪ `CertiFRI v7` (15) ∪ `Hop 3 VK auth / Claim` (2)
-- ∪ `CertiWHIR` (10) ∪ `CertiFRI v6/v6zk b2b` (10 non-plain) are exact 16 bytes and pairwise disjoint.
private def all68LiveTags : List (List UInt8) :=
  DomainTag.all.map DomainTag.personalList ++
  liveV7Domains.map (fun d => pad16 d.personalBytes) ++
  [pad16 Blake2bDomain.v7VkAuth.personalBytes, pad16 Blake2bDomain.v7Claim.personalBytes] ++
  liveWhirDomains.map (fun d => pad16 d.personalBytes) ++
  liveV6NonPlainDomains.map (fun d => pad16 d.personalBytes)

#guard all68LiveTags.length == 68
#guard all68LiveTags.all (fun t => t.length == 16)
#guard all68LiveTags.length == all68LiveTags.eraseDups.length

-- RFC 7693 `CertiBlake2b` KATs & fail-closed `hashChecked` bounds checks.
#guard (Cryptix.CertiBlake2b.hash ByteArray.empty) == katDigestEmpty
#guard (Cryptix.CertiBlake2b.hash katBytesAbc) == katDigestAbc
#guard (hashChecked 0 ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty).isOk == false
#guard (hashChecked 65 ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty).isOk == false
#guard (hashChecked 64 (mkSeqBytes 0 65) ByteArray.empty ByteArray.empty ByteArray.empty).isOk == false
#guard (hashChecked 64 ByteArray.empty (mkSeqBytes 0 17) ByteArray.empty ByteArray.empty).isOk == false
#guard (hashChecked 64 ByteArray.empty ByteArray.empty (mkSeqBytes 0 17) ByteArray.empty).isOk == false
#guard (hashChecked 64 ByteArray.empty ByteArray.empty ByteArray.empty katBytesAbc).toOption ==
  some katDigestAbc.toBytes

-- `CertiBlake2b` codec, `hashPair64WithSaltPersonal`, `hashChecked` truncation, & `P3Bridge` checks.
private def certiBlake2bBridgeChecks : Bool :=
  let salt := mkSeqBytes 0x11 16
  let pers := DomainTag.ixB2mNode.personal
  let key := mkSeqBytes 0x22 32
  let m0 := ByteArray.empty
  let m128 := mkSeqBytes 0x00 128
  let m129 := mkSeqBytes 0x00 129
  let m257 := mkSeqBytes 0x05 257
  let d1 := Cryptix.CertiBlake2b.hash m128
  let d2 := Cryptix.CertiBlake2b.hash m129
  let pairDirect := hashPair64WithSaltPersonal salt pers d1 d2
  let pairStream := hashWithSaltPersonal salt pers (d1.toBytes ++ d2.toBytes)
  let p3Ok :=
    P3Bridge.toP3Digest (Cryptix.CertiBlake2b.hash m0) == Cryptix.CertiFRI.P3.Blake2b.hash m0 &&
    P3Bridge.toP3Digest (Cryptix.CertiBlake2b.hash m128) == Cryptix.CertiFRI.P3.Blake2b.hash m128 &&
    P3Bridge.toP3Digest (Cryptix.CertiBlake2b.hash m129) == Cryptix.CertiFRI.P3.Blake2b.hash m129 &&
    P3Bridge.toP3Digest (Cryptix.CertiBlake2b.hash m257) == Cryptix.CertiFRI.P3.Blake2b.hash m257 &&
    P3Bridge.toP3Digest (Cryptix.CertiBlake2b.hashWithPersonal pers m257) ==
      Cryptix.CertiFRI.P3.Blake2b.hashWithPersonal pers m257 &&
    P3Bridge.toP3Digest (Cryptix.CertiBlake2b.hashKeyed key pers m257) ==
      Cryptix.CertiFRI.P3.Blake2b.hashKeyed key pers m257 &&
    P3Bridge.toP3Digest (hashPair64WithSaltPersonal ByteArray.empty pers d1 d2) ==
      Cryptix.CertiFRI.P3.Blake2b.hashPair64WithPersonal pers
        (P3Bridge.toP3Digest d1) (P3Bridge.toP3Digest d2)
  let checkedOk :=
    (match hashChecked 32 key salt pers m129 with | .ok b => b.size == 32 | .error _ => false) &&
    (match hashChecked 1 key salt pers m0 with | .ok b => b.size == 1 | .error _ => false) &&
    (hashChecked 64 key salt pers m129).toOption ==
      some (hashKeyedWithSaltPersonal key salt pers m129).toBytes
  Cryptix.CertiBlake2b.Digest64.ofBytes? d1.toBytes == some d1 &&
  Cryptix.CertiBlake2b.Digest64.ofBytesAt? (d1.toBytes ++ d2.toBytes) 64 == some d2 &&
  pairDirect == pairStream &&
  p3Ok && checkedOk

#guard certiBlake2bBridgeChecks

end DomainDisjointness

/-! ## 2. `Cryptix.B2M16` (`E9 08` Streaming Merkle Tree) -/

section B2M16Checks
open Cryptix.B2M16

private def b2mRoundtrip (len : Nat) : Bool :=
  let data := mkSeqBytes 0x37 len
  let (r, ob) := hashAndOutboard data
  ob.size == expectedOutboardSize len &&
  ob.extract 0 4 == ByteArray.mk #[0xE9, 0x08, 0x00, 0x06] &&
  (verifyWithOutboard r ob data).isOk

#guard b2mRoundtrip 0
#guard b2mRoundtrip 1
#guard b2mRoundtrip 16384
#guard b2mRoundtrip 16385
#guard b2mRoundtrip 32768
#guard b2mRoundtrip 49153
#guard b2mRoundtrip 81920

private def b2mStreamMatchesRoot (len : Nat) : Bool :=
  let data := mkSeqBytes 0x73 len
  streamRoot data == root data

#guard b2mStreamMatchesRoot 0
#guard b2mStreamMatchesRoot 1
#guard b2mStreamMatchesRoot 16384
#guard b2mStreamMatchesRoot 16385
#guard b2mStreamMatchesRoot 32768
#guard b2mStreamMatchesRoot 32769
#guard b2mStreamMatchesRoot 49153
#guard b2mStreamMatchesRoot 65536
#guard b2mStreamMatchesRoot 81920

private def b2mNegativeControls : Bool :=
  let data := mkSeqBytes 0x51 16385
  let (r, ob) := hashAndOutboard data
  let badTag := flipByte ob 0 0x01
  let badDev := (ob.set! 2 0xFF)
  let badMinor := (ob.set! 3 0x05)
  let badData := flipByte data 16384 0x01
  let badNode := flipByte ob outboardHeaderSize 0x01
  let badRoot := Cryptix.CertiBlake2b.Digest64.mk (r.w0 ^^^ 1) r.w1 r.w2 r.w3 r.w4 r.w5 r.w6 r.w7
  let leaf0 := hashLeaf (data.extract 0 16384) 0 false
  let leaf1 := hashLeaf (data.extract 16384 16385) 1 false
  !(verifyWithOutboard r badTag data).isOk &&
  !(verifyWithOutboard r badDev data).isOk &&
  !(verifyWithOutboard r badMinor data).isOk &&
  !(verifyWithOutboard r (ob.push 0) data).isOk &&
  !(verifyWithOutboard r (ob.extract 0 (ob.size - 1)) data).isOk &&
  !(verifyWithOutboard r ob badData).isOk &&
  !(verifyWithOutboard r badNode data).isOk &&
  !(verifyWithOutboard badRoot ob data).isOk &&
  (verifySingleChunk leaf0 16385 0 (data.extract 0 16384)).isOk &&
  (verifySingleChunk leaf1 16385 1 (data.extract 16384 16385)).isOk &&
  !(verifySingleChunk leaf0 16385 0 (flipByte (data.extract 0 16384) 0)).isOk &&
  !(verifySingleChunk leaf0 16385 2 (data.extract 0 16384)).isOk

#guard b2mNegativeControls

end B2M16Checks

/-! ## 3. `Cryptix.Hcbpt512` (`F8 40` / `F8 41` / `F8 42`) -/

section HcbptChecks
open Cryptix.CertiBlake2b
open Cryptix.Hcbpt512

private def flipDigestByte (d : Digest64) (idx : Nat) (mask : UInt8) : Digest64 :=
  (Digest64.ofBytes? (flipByte d.toBytes idx mask)).getD Digest64.zero

private def valOf (n : Nat) : Digest64 :=
  Cryptix.CertiBlake2b.hash (ByteArray.mk #[n.toUInt8, (n >>> 8).toUInt8])

private def hcbptChecks : Bool :=
  let kBase : Digest64 := ⟨0xAA00000000000000, 0x1122334455667788, 0, 0, 0, 0, 0, 0⟩
  let kDiff0   := flipDigestByte kBase 0 0x80
  let kDiff1   := flipDigestByte kBase 0 0x40
  let kDiff7   := flipDigestByte kBase 0 0x01
  let kDiff8   := flipDigestByte kBase 1 0x80
  let kDiff128 := flipDigestByte kBase 16 0x80
  let kDiff511 := flipDigestByte kBase 63 0x01
  let kAbsB    := flipDigestByte kBase 16 0x40
  let kAbsL    := flipDigestByte kDiff128 63 0x01
  let entries := [
    (kBase, valOf 10), (kDiff0, valOf 20), (kDiff1, valOf 30),
    (kDiff7, valOf 40), (kDiff8, valOf 50), (kDiff128, valOf 60), (kDiff511, valOf 70)
  ]
  let trie := entries.foldl (fun t (k, v) => insert t k v) empty
  let t1 := insert (insert (insert empty kBase (valOf 1)) kDiff128 (valOf 2)) kDiff511 (valOf 3)
  let t2 := insert (insert (insert empty kDiff511 (valOf 3)) kBase (valOf 1)) kDiff128 (valOf 2)
  let delOk := delete (delete t1 kBase) kDiff511 == insert empty kDiff128 (valOf 2)
  let incOk := match proveInclusion trie kBase with
    | some p =>
      let w := encodeInclusionProof p
      verifyInclusion (root trie) p &&
      !verifyInclusion (root trie) { p with value := valOf 99 } &&
      w.extract 0 2 == ByteArray.mk #[0xF8, 0x40] &&
      decodeInclusionProof? w == some p &&
      decodeNonInclusionProof? w == none &&
      decodeInclusionProof? (w.push 0) == none &&
      decodeInclusionProof? (w.extract 0 (w.size - 1)) == none
    | none => false
  let nonIncOk := match proveNonInclusion trie kAbsB, proveNonInclusion trie kAbsL with
    | some pb, some pl =>
      let wb := encodeNonInclusionProof pb
      let wl := encodeNonInclusionProof pl
      verifyNonInclusion (root trie) pb &&
      verifyNonInclusion (root trie) pl &&
      !verifyNonInclusion (root trie) ⟨kAbsL, pl.steps, .differentLeaf kAbsL (valOf 1)⟩ &&
      wb.extract 0 2 == ByteArray.mk #[0xF8, 0x41] &&
      decodeNonInclusionProof? wb == some pb &&
      decodeNonInclusionProof? wl == some pl &&
      decodeInclusionProof? wl == none
    | _, _ => false
  let prefOk :=
    let pp := provePrefixListing trie ((keyBits kBase).take 511)
    let wp := encodePrefixListingProof pp
    verifyPrefixListing (root trie) pp &&
    pp.entries.length == 2 &&
    wp.extract 0 2 == ByteArray.mk #[0xF8, 0x42] &&
    decodePrefixListingProof? wp == some pp &&
    !verifyPrefixListing (root trie) ⟨(keyBits kBase).take 511, [], .emptyTrie⟩
  let badPad := decodeBitsAt? (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0x81]) 0 == none
  wfBool trie && t1 == t2 && root t1 == root t2 && delOk &&
  entries.all (fun (k, v) => get trie k == some v) &&
  get trie kAbsB == none && get trie kAbsL == none &&
  incOk && nonIncOk && prefOk && badPad

#guard hcbptChecks

end HcbptChecks

/-! ## 4. `Cryptix.BlackQuartz` (`SHAKE256` KATs + `F9 20` / `F9 21` Envelope) -/

section BlackQuartzChecks
open Cryptix.BlackQuartz
open Cryptix.BlackQuartz.Shake256
open Cryptix.BlackQuartz.Envelope

#guard bytesToHex (shake256 ByteArray.empty 32) ==
  "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
#guard bytesToHex (shake256 (ByteArray.mk #[0x61, 0x62, 0x63]) 32) ==
  "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"
#guard bytesToHex (shake256 (ByteArray.mk (Array.replicate 200 0xA5)) 160) ==
  "43d4d2e9a142d050383bdbc9c5f21a10b01003e6fc95d0b0d84a073a8cb2ef500fa90ad51f8d7f4a958865ee82e851be4043681357823aab168a4860baa09597e34975fffe819e39a257be051f8671e6925b7324deeea0b98d6227be189a25d8baa0b6b842be4b752bb7aded74b946fe65f24de519995cce44c0ee73a4ce4415575d593588cce8c7158c3ec8cae2188e823ee66b860e343a6fda76723739a16c"

private def bqEnvelopeChecks : Bool :=
  let fakeSig := ByteArray.mk (Array.replicate sigBytes 0xAB)
  match encode .blake2b256s fakeSig, encode .shake256s fakeSig with
  | .ok w20, .ok w21 =>
    w20.size == envelopeBytes &&
    w21.size == envelopeBytes &&
    w20.extract 0 4 == ByteArray.mk #[0xF9, 0x20, 0x00, 0x06] &&
    w21.extract 0 4 == ByteArray.mk #[0xF9, 0x21, 0x00, 0x06] &&
    (match decodeFor .blake2b256s w20 with | .ok s => s == fakeSig | .error _ => false) &&
    (match decodeFor .shake256s w21 with | .ok s => s == fakeSig | .error _ => false) &&
    (match decodeFor .shake256s w20 with
     | .error (.unexpectedAlgorithm .shake256s .blake2b256s) => true
     | _ => false) &&
    (decode (w20.set! 2 0xFF)).isOk == false &&
    (decode (w20.set! 3 0x05)).isOk == false &&
    (decode (w20.push 0x00)).isOk == false &&
    (decode (w20.extract 0 (w20.size - 1))).isOk == false
  | _, _ => false

#guard bqEnvelopeChecks

end BlackQuartzChecks

/-! ## 5. `Cryptix.CertiXChaCha20` (`EA 09` `CMT-4` AEAD) -/

section XChaChaChecks
open Cryptix.CertiXChaCha20

private def rfc8439Key : ByteArray := mkSeqBytes 0 32
private def rfc8439Nonce12 : ByteArray :=
  ByteArray.mk #[0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00]
private def rfc8439ExpectedHex : String :=
  "10f1e7e4d13b5915500fdd1fa32071c4" ++
  "c7d1f4c733c068030422aa9ac3d46c4e" ++
  "d2826446079faa0914c2d705d98b02a2" ++
  "b5129cd1de164eb9cbd083e8a2503c4e"

private def xchachaNonce16 : ByteArray :=
  ByteArray.mk #[
    0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a,
    0x00, 0x00, 0x00, 0x00, 0x31, 0x41, 0x59, 0x27
  ]
private def hchachaExpectedHex : String :=
  "82413b4227b27bfed30e42508a877d73" ++
  "a0f9e4d58a74a853c12ec41326d3ecdc"

#guard hexOfBytes (chacha20Block rfc8439Key 1 rfc8439Nonce12) == rfc8439ExpectedHex
#guard hexOfBytes (hchacha20 rfc8439Key xchachaNonce16) == hchachaExpectedHex

private def aeadChecks : Bool :=
  let key1 := mkSeqBytes 0x10 32
  let key2 := flipByte key1 31 0x01
  let nonce1 := mkSeqBytes 0x40 24
  let aad1 := mkSeqBytes 0xA0 17
  let aad2 := flipByte aad1 0 0x01
  let pt := mkSeqBytes 0x55 130
  let rtOk := [0, 1, 64, 130].all fun len =>
    let p := mkSeqBytes 0x21 len
    match sealEnvelope key1 nonce1 aad1 p with
    | some env =>
      env.size == 92 + len &&
      env.extract 0 4 == ByteArray.mk #[0xEA, 0x09, 0x00, 0x06] &&
      open? key1 aad1 env == some p
    | none => false
  let tamperOk := match sealEnvelope key1 nonce1 aad1 pt, sealEnvelope key2 nonce1 aad1 pt with
    | some env, some env2 =>
      open? key1 aad1 (flipByte env 0) == none &&
      open? key1 aad1 (flipByte env 2) == none &&
      open? key1 aad1 (flipByte env 3) == none &&
      open? key1 aad1 (flipByte env 2 0xFF) == none &&
      open? key1 aad1 (flipByte env 4) == none &&
      open? key1 aad1 (flipByte env 28) == none &&
      open? key1 aad1 (flipByte env 92) == none &&
      open? key1 aad2 env == none &&
      open? key2 aad1 env == none &&
      open? key1 aad1 env2 == none &&
      env.extract 28 92 != env2.extract 28 92 &&
      open? key1 aad1 (env.extract 0 91) == none &&
      sealEnvelope (key1.extract 0 31) nonce1 aad1 pt == none
    | _, _ => false
  rtOk && tamperOk &&
  ctEq (chacha20Block rfc8439Key 1 rfc8439Nonce12) (hexToBytes! rfc8439ExpectedHex) &&
  !ctEq rfc8439Key (flipByte rfc8439Key 31)

#guard aeadChecks

end XChaChaChecks

end CryptixTest.Primitives
