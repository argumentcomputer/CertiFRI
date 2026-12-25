import CryptixTest.CertiWHIR.Vectors

/-!
# `Cryptix.CertiWHIR` Round-Trip Checks & Surgical Negative Controls

Executes via `#guard` during `lake build CryptixTest.CertiWHIR`:
1. Transparent `v7-whir-128` (`[0xF9, 0x04, 0x00, 0x06]`) real proof acceptance.
2. Hiding `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`) real proof acceptance
   (single combined round-0 tree, ZOOK blinded sumcheck, `64 B` leaf salts).
3. Odd-characteristic fold check (`foldPair α a b ≠ a + α * (a + b)`!).
4. 1-bit flip rejection in EVERY field:
   - `root_0`
   - `ood_0`
   - sumcheck `c_0`
   - PoW nonce
   - round-0 Merkle sibling
   - round-0 leaf payload
   - round-0 ZK `64 B` leaf salt
5. Framing & cursor rejection:
   - trailing byte appended (`front != back`)
   - truncated proof (`front > back`)
   - wrong header version `[0x01, 0x00]` (instead of `[0x00, 0x06]`)
   - mode swap (`0x04` vs `0x05`)
6. Rejected dyadic Johnson parameter certificate (insufficient queries / wrong bracket).
-/

namespace CryptixTest.CertiWHIR

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR

/-- Flip bit 0 of byte `idx` in `bs`. -/
def flipBit (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then
    bs.set! idx (bs[idx] ^^^ 0x01)
  else
    bs

/-- Replace the 2-byte `IxVersion` header bytes `[2..3]` with `[0x01, 0x00]`. -/
def setVersion0100 (bs : ByteArray) : ByteArray :=
  if bs.size >= 4 then
    (bs.set! 2 0x01).set! 3 0x00
  else
    bs

/-- Swap mode header byte `[1]` between `0x04` (transparent) and `0x05` (ZK). -/
def swapModeByte (bs : ByteArray) : ByteArray :=
  if bs.size >= 2 then
    bs.set! 1 (if bs[1]! == 0x04 then 0x05 else 0x04)
  else
    bs

/-- Verify a `ProofBundle`. -/
def checkBundle (b : ProofBundle) (proof : ByteArray := b.proof) : Bool :=
  verifyMulti b.params b.evalPoint b.targets proof

/-! ## 1. Odd-characteristic math sanity checks -/

#guard
  let a := GoldilocksExt5.embed (Goldilocks.ofNat 5)
  let b := GoldilocksExt5.embed (Goldilocks.ofNat 11)
  let α := GoldilocksExt5.embed (Goldilocks.ofNat 3)
  let odd := foldPair α a b
  let char2 := a.add (α.mul (a.add b))
  odd == GoldilocksExt5.embed (Goldilocks.ofNat 23) && odd != char2

#guard
  let claim := GoldilocksExt5.embed (Goldilocks.ofNat 10)
  let c0 := GoldilocksExt5.embed (Goldilocks.ofNat 2)
  let c2 := GoldilocksExt5.embed (Goldilocks.ofNat 3)
  let c1 := sumcheckRecoverC1 claim c0 c2
  c1 == GoldilocksExt5.embed (Goldilocks.ofNat 3) && sumcheckCheckDeg2 claim c0 c1 c2

/-! ## 2. Real small-domain round-trip acceptance (transparent & ZK) -/

#guard checkBundle validTransparentBundle
#guard checkBundle validZkBundle

/-! ## 3. Surgical 1-bit-flip negative controls (transparent) -/

#guard !checkBundle validTransparentBundle (flipBit validTransparentBundle.proof validTransparentBundle.root0Offset)
#guard !checkBundle validTransparentBundle (flipBit validTransparentBundle.proof validTransparentBundle.ood0Offset)
#guard !checkBundle validTransparentBundle (flipBit validTransparentBundle.proof validTransparentBundle.sumcheckOffset)
#guard !checkBundle validTransparentBundle (flipBit validTransparentBundle.proof validTransparentBundle.powNonceOffset)
#guard !checkBundle validTransparentBundle (flipBit validTransparentBundle.proof validTransparentBundle.r0SiblingOffset)
#guard !checkBundle validTransparentBundle (flipBit validTransparentBundle.proof validTransparentBundle.r0LeafOffset)
#guard !checkBundle validTransparentBundle (validTransparentBundle.proof.push 0x00)
#guard !checkBundle validTransparentBundle (validTransparentBundle.proof.extract 0 (validTransparentBundle.proof.size - 1))
#guard !checkBundle validTransparentBundle (setVersion0100 validTransparentBundle.proof)
#guard !checkBundle validTransparentBundle (swapModeByte validTransparentBundle.proof)

/-! ## 4. Surgical 1-bit-flip negative controls (ZK + `64 B` leaf salt) -/

#guard !checkBundle validZkBundle (flipBit validZkBundle.proof validZkBundle.root0Offset)
#guard !checkBundle validZkBundle (flipBit validZkBundle.proof validZkBundle.ood0Offset)
#guard !checkBundle validZkBundle (flipBit validZkBundle.proof validZkBundle.sumcheckOffset)
#guard !checkBundle validZkBundle (flipBit validZkBundle.proof validZkBundle.powNonceOffset)
#guard !checkBundle validZkBundle (flipBit validZkBundle.proof validZkBundle.r0SiblingOffset)
#guard !checkBundle validZkBundle (flipBit validZkBundle.proof validZkBundle.r0LeafOffset)
#guard match validZkBundle.r0SaltOffset with
  | some off => !checkBundle validZkBundle (flipBit validZkBundle.proof off)
  | none => false
#guard !checkBundle validZkBundle (validZkBundle.proof.push 0x00)
#guard !checkBundle validZkBundle (setVersion0100 validZkBundle.proof)
#guard !checkBundle validZkBundle (swapModeByte validZkBundle.proof)

/-! ## 5. Rejected dyadic Johnson parameter certificates -/

/-- Under-queried `v7-J` cert (99 instead of 100 queries on round 0? Check even stricter: 80). -/
def badUnderQueriedCert : WhirParamCert :=
  let base := v7JCert .transparent
  { base with
    params := { base.params with queries := [80, 70, 54, 44] }
    rounds :=
      match base.rounds with
      | r0 :: rest => { r0 with numQueries := 80 } :: rest
      | [] => [] }

/-- Corrupted `sqrtNum` bracket on round 0. -/
def badBracketCert : WhirParamCert :=
  let base := v7JCert .transparent
  { base with
    rounds :=
      match base.rounds with
      | r0 :: rest => { r0 with sqrtNum := r0.sqrtNum + 1000 } :: rest
      | [] => [] }

#guard !(badUnderQueriedCert.checkOK)
#guard !(badBracketCert.checkOK)

/-! ## 6. Cross-language Rust `whir-prover` → Lean `Cryptix.CertiWHIR` KAT parity checks -/

#guard rustKatTransparentProof.size == 5940
#guard rustKatZkProof.size == 7772
#guard verifyTransparentMulti rustKatParamsTransparent rustKatEvalPoint rustKatTargets rustKatTransparentProof
#guard verifyZkMulti rustKatParamsZk rustKatEvalPoint rustKatTargets rustKatZkProof
#guard !verifyTransparentMulti rustKatParamsTransparent rustKatEvalPoint rustKatTargets (flipBit rustKatTransparentProof 4)
#guard !verifyTransparentMulti rustKatParamsTransparent rustKatEvalPoint rustKatTargets (flipBit rustKatTransparentProof (rustKatTransparentProof.size - 1))
#guard !verifyTransparentMulti rustKatParamsTransparent rustKatEvalPoint rustKatTargets (rustKatTransparentProof.push 0x00)
#guard !verifyTransparentMulti rustKatParamsTransparent rustKatEvalPoint rustKatTargets (setVersion0100 rustKatTransparentProof)
#guard !verifyTransparentMulti rustKatParamsTransparent rustKatEvalPoint rustKatTargets (swapModeByte rustKatTransparentProof)
#guard !verifyZkMulti rustKatParamsZk rustKatEvalPoint rustKatTargets (flipBit rustKatZkProof 4)
#guard !verifyZkMulti rustKatParamsZk rustKatEvalPoint rustKatTargets (flipBit rustKatZkProof (rustKatZkProof.size - 1))
#guard !verifyZkMulti rustKatParamsZk rustKatEvalPoint rustKatTargets (rustKatZkProof.push 0x00)
#guard !verifyZkMulti rustKatParamsZk rustKatEvalPoint rustKatTargets (setVersion0100 rustKatZkProof)
#guard !verifyZkMulti rustKatParamsZk rustKatEvalPoint rustKatTargets (swapModeByte rustKatZkProof)

end CryptixTest.CertiWHIR
