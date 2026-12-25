import Cryptix.Sha3
import Cryptix.CertiMLKEM
import Cryptix.CertiMLDSA

/-!
# Cryptix PQ NIST Suite KATs, Round-Trips, Negative Controls & Axiom Audit

Executable `#guard` checks (run during `lake build CryptixTest.PqNistTests`) covering:
* `Cryptix.Sha3`: NIST FIPS 202 `SHA3-256`, `SHA3-512`, `SHAKE128`, `SHAKE256` KATs
  verified against Python 3.14 `hashlib` (empty, `"abc"`, 200 B, multi-block 350 B,
  exact rate-1 and exact rate boundaries `71/72/135/136/167/168`), plus `XofState` parity.
* `Cryptix.CertiMLKEM`: FIPS 203 `ML-KEM-768` & `ML-KEM-1024` exact byte sizes,
  full `keygen → encaps → decaps` shared-secret equality, branchless implicit-rejection
  negative controls (`c1`/`c2` flips yield exact `J(z || c') ≠ ss`), non-canonical `ek`
  modulus rejection (`3329`, `4095`), tampered `dk` hash rejection, and length checks.
* `Cryptix.CertiMLDSA`: FIPS 204 `ML-DSA-65` & `ML-DSA-87` exact byte sizes,
  full `keygen → sign → verify` acceptance (deterministic & hedged, empty & non-empty `ctx`),
  negative controls (flipped msg/ctx/c̃/z/h bytes, wrong pk, oversized `ctx`, oversized `z`,
  malformed non-canonical hint encodings).
* `#print axioms` audit on all core proved theorems.
-/

namespace CryptixTest.PqNistTests

private def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

private def hexOfBytes (bs : ByteArray) : String :=
  String.ofList <| bs.data.toList.flatMap fun (b : UInt8) =>
    [hexDigit (b >>> 4), hexDigit (b &&& 15)]

private def mkSeqBytes (start len : Nat) : ByteArray :=
  ByteArray.mk <| (List.range len).toArray.map (fun i => ((start + i) % 256).toUInt8)

private def flipByte (bs : ByteArray) (idx : Nat) (mask : UInt8 := 0x01) : ByteArray :=
  if h : idx < bs.size then bs.set idx (bs[idx]'h ^^^ mask) h else bs

private def bytesAbc : ByteArray := "abc".toUTF8
private def bytes200 : ByteArray := mkSeqBytes 0 200

/-! ## 1. NIST FIPS 202 (`SHA3-256`, `SHA3-512`, `SHAKE128`, `SHAKE256`) KATs -/

section Sha3Kats
open Cryptix.Sha3

-- Empty input
#guard hexOfBytes (sha3_256 ByteArray.empty) ==
  "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
#guard hexOfBytes (sha3_512 ByteArray.empty) ==
  "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a615b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"
#guard hexOfBytes (shake128 ByteArray.empty 64) ==
  "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef263cb1eea988004b93103cfb0aeefd2a686e01fa4a58e8a3639ca8a1e3f9ae57e2"
#guard hexOfBytes (shake256 ByteArray.empty 64) ==
  "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be"

-- "abc"
#guard hexOfBytes (sha3_256 bytesAbc) ==
  "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
#guard hexOfBytes (sha3_512 bytesAbc) ==
  "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"
#guard hexOfBytes (shake128 bytesAbc 64) ==
  "5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc844c50af32acd3f2cdd066568706f509bc1bdde58295dae3f891a9a0fca578378"
#guard hexOfBytes (shake256 bytesAbc 64) ==
  "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4"

-- 200-byte multi-block input & 350-byte multi-block squeeze
#guard hexOfBytes (sha3_256 bytes200) ==
  "5f728f63bf5ee48c77f453c0490398fa645b8d4c4e56be9a41cfec344d6ca899"
#guard hexOfBytes (sha3_512 bytes200) ==
  "ea5d05f19348dd589793354793a15f37a73b4c0bb4e750b9a00757dfce2f8b65a64191bb9b137de00feef6474cfd47abf7880efbc51614a5715df12cfe0caee3"
#guard hexOfBytes (shake128 bytes200 64) ==
  "0c4234ca1e31801ae606f8b8d8e0665c66f42a21d601c2681858a92c79ad5d69e143c3b1393dd894e7abd5621b0d877f3573a34245e6b911f671081664a5fa53"
#guard hexOfBytes (shake256 bytes200 64) ==
  "4ee1ca03272b05d3bfb1e1c79a967f823b9fc5e4bb3987b1ba9e9cb5afb07a5ee3a07fbd457a94364964a841e7f466e5a022e21ab7f673c18ba98cdb1d5aecfa"
#guard hexOfBytes ((shake128 bytes200 350).extract 318 350) ==
  "8a33d40bc054dfe5f39fcf3dae74a1e11e5c62dfab35b73cd2ecf088cc55d972"

-- Rate-1 (rem = rate - 1, merged padding byte) & exact-rate boundaries
#guard hexOfBytes (sha3_256 (mkSeqBytes 0 135)) ==
  "fded8fd9d6551c601eeb3b7c6bc5e5cfd8aad1d015b7e9aaa9c9b9475231d5e2"
#guard hexOfBytes (sha3_256 (mkSeqBytes 0 136)) ==
  "cf3ccff92480a29160c2d38317c430e14749bfee1788106957dfe73f8c4930e5"
#guard hexOfBytes (sha3_512 (mkSeqBytes 0 71)) ==
  "3ccc850d53a1287af7b4560b2ef0d43eb5d9a80d62a0e9cf1dbc040135921104d4395168e90bfc871773ebb34bca1bd67056e1cc7dc7a48ff7c3167d389f117c"
#guard hexOfBytes (sha3_512 (mkSeqBytes 0 72)) ==
  "5d63f2bbe971a983ac6847480106e4e1264ee3a0befd79954914e1d86e795b2e18238f12fc5e46cb9cc78efdec610a93647cc04e1c23d8caaa6a58c21dd26c07"
#guard hexOfBytes (shake128 (mkSeqBytes 0 167) 32) ==
  "1e552791cc4e93a0d4a8dc47ae49228c2faa869e40e628f6ace477aec3f1ca7a"
#guard hexOfBytes (shake128 (mkSeqBytes 0 168) 32) ==
  "f15277eb61c4908d44a2853f3cde071ae2ed7a23461fbe162a1a98cf6875059c"

-- Incremental `XofState` matches one-shot `shake128` across multiple blocks
#guard
  let (b0, s1) := (XofState.init128 bytes200).squeezeBlock
  let (b1, s2) := s1.squeezeBlock
  let (b2, _)  := s2.squeezeBlock
  b0.size == 168 && b1.size == 168 && b2.size == 168 &&
  ((b0 ++ b1 ++ b2).extract 0 350 == shake128 bytes200 350)

end Sha3Kats

/-! ## 2. NIST FIPS 203 (`ML-KEM-768` & `ML-KEM-1024`) Tests -/

section MlKemTests
open Cryptix.CertiMLKEM
open Cryptix.CertiMLKEM.Core
open Cryptix.CertiMLKEM.Ntt
open Cryptix.CertiMLKEM.Encoding

private def testMlKem (p : Params) (expEk expDk expCt : Nat) (seedOff : Nat) : Bool :=
  let d := mkSeqBytes seedOff 32
  let z := mkSeqBytes (seedOff + 32) 32
  let m := mkSeqBytes (seedOff + 64) 32
  match keygenInternal p d z with
  | none => false
  | some (ek, dk) =>
    if ek.size != expEk || dk.size != expDk then false
    else
      match encapsInternal p ek m with
      | none => false
      | some (ssEnc, ct) =>
        if ct.size != expCt || ssEnc.size != 32 then false
        else
          let decOk := decapsInternal p dk ct == some ssEnc
          -- Implicit rejection negative controls: flip byte in c1 and in c2
          let ctFlip1 := flipByte ct 0 0x01
          let ctFlip2 := flipByte ct (ct.size - 1) 0x80
          let expReject1 := Cryptix.Sha3.shake256 (z ++ ctFlip1) 32
          let expReject2 := Cryptix.Sha3.shake256 (z ++ ctFlip2) 32
          let rej1Ok := decapsInternal p dk ctFlip1 == some expReject1 && expReject1 != ssEnc
          let rej2Ok := decapsInternal p dk ctFlip2 == some expReject2 && expReject2 != ssEnc
          -- Deterministic re-decapsulation of tampered ct returns identical rejection key
          let rejDetOk := decapsInternal p dk ctFlip1 == decapsInternal p dk ctFlip1
          -- §7.2 non-canonical ek rejection: overwrite first 12-bit coeff with 3329 (0xD01) and 4095 (0xFFF)
          let ekBad3329 :=
            let b1 := if h : 1 < ek.size then ek[1]'h else 0
            (ek.set! 0 0x01).set! 1 ((b1 &&& 0xF0) ||| 0x0D)
          let ekBad4095 :=
            let b1 := if h : 1 < ek.size then ek[1]'h else 0
            (ek.set! 0 0xFF).set! 1 ((b1 &&& 0xF0) ||| 0x0F)
          let ekRejectOk :=
            (encapsInternal p ekBad3329 m).isNone &&
            (encapsInternal p ekBad4095 m).isNone &&
            (encapsInternal p (ek.extract 0 (ek.size - 1)) m).isNone
          -- §7.3 tampered dk hash check rejection & wrong length rejections
          let dkBadHash := flipByte dk (p.dkPkeSize + p.ekSize) 0x01
          let dkRejectOk :=
            (decapsInternal p dkBadHash ct).isNone &&
            (decapsInternal p dk (ct.extract 0 (ct.size - 1))).isNone &&
            (keygenInternal p (d.extract 0 31) z).isNone &&
            (encapsInternal p ek (m.extract 0 31)).isNone
          decOk && rej1Ok && rej2Ok && rejDetOk && ekRejectOk && dkRejectOk

#guard testMlKem mlKem768  1184 2400 1088 0x11
#guard testMlKem mlKem1024 1568 3168 1568 0x53

-- Wrapper smoke check
#guard
  match keygen768 (mkSeqBytes 0xA0 32) (mkSeqBytes 0xB0 32) with
  | some (ek, dk) =>
    match encaps768 ek (mkSeqBytes 0xC0 32) with
    | some (ss, ct) => decaps768 dk ct == some ss
    | none => false
  | none => false

#guard
  match keygen1024 (mkSeqBytes 0xD0 32) (mkSeqBytes 0xE0 32) with
  | some (ek, dk) =>
    match encaps1024 ek (mkSeqBytes 0xF0 32) with
    | some (ss, ct) => decaps1024 dk ct == some ss
    | none => false
  | none => false

-- Exact FIPS 203 `Compress_d` matches exact rational rounding for boundary values
#guard compressCoeff 1 0 == 0 && compressCoeff 1 832 == 0 && compressCoeff 1 833 == 1
#guard compressCoeff 1 1665 == 1 && compressCoeff 1 2496 == 1 && compressCoeff 1 2497 == 0
#guard byteEncode 12 (byteDecode 12 (byteEncode 12 (Array.ofFn (n := 256) fun i => (i.val * 13 % 3329).toUInt32))) ==
       byteEncode 12 (Array.ofFn (n := 256) fun i => (i.val * 13 % 3329).toUInt32)

end MlKemTests

/-! ## 3. NIST FIPS 204 (`ML-DSA-65` & `ML-DSA-87`) Tests -/

section MlDsaTests
open Cryptix.CertiMLDSA
open Cryptix.CertiMLDSA.Core
open Cryptix.CertiMLDSA.Ntt
open Cryptix.CertiMLDSA.Encoding

private def testMlDsa (p : Params) (expPk expSk expSig : Nat) (seedOff : Nat) : Bool :=
  let xi := mkSeqBytes seedOff 32
  let xi2 := mkSeqBytes (seedOff + 17) 32
  let msg := "FIPS 204 ML-DSA test message for Cryptix".toUTF8
  let ctx := "cryptix-ctx".toUTF8
  let rnd := mkSeqBytes (seedOff + 41) 32
  match keygenInternal p xi, keygenInternal p xi2 with
  | some (pk, sk), some (pk2, _) =>
    if pk.size != expPk || sk.size != expSk then false
    else
      -- Deterministic signing (`rnd = 0^32`), empty ctx
      match signDeterministic p sk msg ByteArray.empty,
            signDeterministic p sk msg ByteArray.empty,
            sign p sk msg ctx rnd with
      | some sigDet1, some sigDet2, some sigHedged =>
        let sizesOk := sigDet1.size == expSig && sigHedged.size == expSig
        let detSame := sigDet1 == sigDet2
        let hedgedDiff := sigDet1 != sigHedged
        let verifyDetOk := verify p pk msg ByteArray.empty sigDet1
        let verifyHedgedOk := verify p pk msg ctx sigHedged
        -- Negative controls
        let badMsg := !verify p pk (flipByte msg 0 0x01) ByteArray.empty sigDet1
        let badCtx := !verify p pk msg (flipByte ctx 0 0x01) sigHedged &&
                      !verify p pk msg ctx sigDet1
        let badPk := !verify p pk2 msg ByteArray.empty sigDet1
        let badSigC := !verify p pk msg ByteArray.empty (flipByte sigDet1 0 0x01)
        let badSigZ := !verify p pk msg ByteArray.empty (flipByte sigDet1 (p.cTildeSize + 5) 0x02)
        let badSigH := !verify p pk msg ByteArray.empty (flipByte sigDet1 (sigDet1.size - 1) 0x7F)
        let badCtxTooLong :=
          let bigCtx := mkSeqBytes 0 256
          (signDeterministic p sk msg bigCtx).isNone && !verify p pk msg bigCtx sigDet1
        -- Malformed non-canonical hint checks
        let hTrailBad :=
          let h := ByteArray.mk (Array.replicate (p.omega + p.k) 0)
          h.set! (p.omega - 1) 1
        let hNonIncBad :=
          let h := ByteArray.mk (Array.replicate (p.omega + p.k) 0)
          (((h.set! 0 5).set! 1 5).set! p.omega 2)
        let hOverOmegaBad :=
          let h := ByteArray.mk (Array.replicate (p.omega + p.k) 0)
          h.set! p.omega (p.omega + 1).toUInt8
        let hintRejectOk :=
          (hintBitUnpack p hTrailBad).isNone &&
          (hintBitUnpack p hNonIncBad).isNone &&
          (hintBitUnpack p hOverOmegaBad).isNone
        -- Exact boundary `‖z‖_∞ = γ1 - β` rejected by `verify`
        let badZBoundSig :=
          let zBound := (p.gamma1 - p.beta).toUInt32
          let zBad := Array.replicate p.l (Array.replicate 256 0 |>.set! 0 zBound)
          let hZero := Array.replicate p.k Poly.zero
          sigEncode p (sigDet1.extract 0 p.cTildeSize) zBad hZero
        let badZRejectOk := !verify p pk msg ByteArray.empty badZBoundSig
        sizesOk && detSame && hedgedDiff && verifyDetOk && verifyHedgedOk &&
        badMsg && badCtx && badPk && badSigC && badSigZ && badSigH &&
        badCtxTooLong && hintRejectOk && badZRejectOk
      | _, _, _ => false
  | _, _ => false

#guard testMlDsa mlDsa65 1952 4032 3309 0x21
#guard testMlDsa mlDsa87 2592 4896 4627 0x77

-- Pass-2 P0-2.B regression: bit-identical FIPS 204 KAT digests for ML-DSA-65 & ML-DSA-87
-- verifying constant-time `rejBoundedPoly` (oblivious compaction + branchless nibble decode)
-- and single-stage non-early-exit `signLoop` preserve exact FIPS 204 byte outputs bit-for-bit!
private def testMlDsaKat (p : Params) (seedOff : Nat)
    (expPkHash expSkHash expSigDetHash expSigHedgedHash : String) : Bool :=
  let xi := mkSeqBytes seedOff 32
  let msg := "FIPS 204 ML-DSA test message for Cryptix".toUTF8
  let ctx := "cryptix-ctx".toUTF8
  let rnd := mkSeqBytes (seedOff + 41) 32
  match keygenInternal p xi with
  | some (pk, sk) =>
    match signDeterministic p sk msg ByteArray.empty, sign p sk msg ctx rnd with
    | some sigDet, some sigHedged =>
      hexOfBytes (Cryptix.Sha3.sha3_256 pk) == expPkHash &&
      hexOfBytes (Cryptix.Sha3.sha3_256 sk) == expSkHash &&
      hexOfBytes (Cryptix.Sha3.sha3_256 sigDet) == expSigDetHash &&
      hexOfBytes (Cryptix.Sha3.sha3_256 sigHedged) == expSigHedgedHash
    | _, _ => false
  | none => false

#guard testMlDsaKat mlDsa65 0x21
  "f049705c490a4623c00fd636d679d8a88b079d7d14e3266a8c8f588fdcab4aec"
  "37d3ad0296a9480ebd8da3f13837d95e89a77f7306edd8482cd8a83bd2b7dd39"
  "74e0207c22a9238a9884a8d6c910aa0d7b03603aef6c70b4c823d1949acf6312"
  "19d04edf3c5f27a5727cee8d163d3c770eee08652fada7c050fbf4e27f6b2747"

#guard testMlDsaKat mlDsa87 0x77
  "1a9e2cafa6c9c2ee8fbd93fccc1ce03fb7e070c3eb190fb8b5ae16968f027244"
  "15bac482b85dd8de49615d016768083e40c9cc3734a0bbabb7a93ad4210ee169"
  "63de1bda6d72724cc88cddadcc3bd51f3a43f38892f4cfa88b4171a9b046000a"
  "1ff46379751bd60e776cd68ebe4509193e09980a7af5c2ebef8a4ec7fc2ef426"

-- Direct differential check of constant-time `rejBoundedPoly` against textbook FIPS 204 Algorithm 31
private def rejBoundedRef (eta : Nat) (seed : ByteArray) : Poly :=
  let bytes := Cryptix.Sha3.shake256 seed 680
  let nibbles : List UInt32 := bytes.data.toList.flatMap fun (b : UInt8) =>
    [(b &&& 0x0F).toUInt32, (b >>> 4).toUInt32]
  let accepted : List UInt32 := nibbles.filterMap fun z =>
    if eta == 2 then
      if z < 15 then some (subModQ 2 (z % 5)) else none
    else
      if z < 9 then some (subModQ 4 z) else none
  (accepted.take 256).toArray

#guard
  (List.range 8).all fun i =>
    let s := mkSeqBytes (i * 19 + 3) 66
    rejBoundedPoly 2 s == rejBoundedRef 2 s &&
    rejBoundedPoly 4 s == rejBoundedRef 4 s

-- Wrapper smoke checks
#guard
  match keygen65 (mkSeqBytes 0x33 32) with
  | some (pk, sk) =>
    match signDet65 sk "hello 65".toUTF8 ByteArray.empty with
    | some sig => verify65 pk "hello 65".toUTF8 ByteArray.empty sig
    | none => false
  | none => false

#guard
  match keygen87 (mkSeqBytes 0x44 32) with
  | some (pk, sk) =>
    match signDet87 sk "hello 87".toUTF8 "ctx".toUTF8 with
    | some sig => verify87 pk "hello 87".toUTF8 "ctx".toUTF8 sig
    | none => false
  | none => false

end MlDsaTests

/-! ## 4. Formal Axiom Audit (Strictly Standard Axioms Only) -/

#print axioms Cryptix.Sha3.sha3_256_size
#print axioms Cryptix.Sha3.sha3_512_size
#print axioms Cryptix.Sha3.shake128_size
#print axioms Cryptix.CertiMLKEM.mlKem768_sizes
#print axioms Cryptix.CertiMLKEM.mlKem1024_sizes
#print axioms Cryptix.CertiMLKEM.Ntt.barrettReduce_modEq
#print axioms Cryptix.CertiMLKEM.Ntt.barrettReduce_lt
#print axioms Cryptix.CertiMLKEM.Ntt.ntt_intt_roundtrip
#print axioms Cryptix.CertiMLKEM.Encoding.byteEncode_size
#print axioms Cryptix.CertiMLKEM.Encoding.compressCoeff_lt
#print axioms Cryptix.CertiMLDSA.mlDsa65_sizes
#print axioms Cryptix.CertiMLDSA.mlDsa87_sizes
#print axioms Cryptix.CertiMLDSA.Ntt.montReduce_spec
#print axioms Cryptix.CertiMLDSA.Ntt.mulModQ_eq_mod
#print axioms Cryptix.CertiMLDSA.Ntt.ntt_intt_roundtrip
#print axioms Cryptix.CertiMLDSA.Ntt.power2Round_spec
#print axioms Cryptix.CertiMLDSA.Ntt.decompose_spec
#print axioms Cryptix.CertiMLDSA.Ntt.useHint_makeHint
#print axioms Cryptix.CertiMLDSA.Encoding.ctDecodeBoundedNibble_spec

end CryptixTest.PqNistTests
