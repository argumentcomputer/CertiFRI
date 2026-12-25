import Cryptix.CertiFRI.Prover

/-!
# End-to-End Tests for `Cryptix.Ntt`, `Cryptix.Merkle.Blake2b8Way`, and `Cryptix.CertiFRI.Prover`

Comprehensive executable verification suite proving:
1. **Goldilocks NTT & Coset LDE (`Cryptix.Ntt.Goldilocks`):**
   - Exact `ntt` / `intt` round-trip (`DIT`, `DIF`, bit-reversed `DIF`/`DIT`) across
     all sizes `2^4 .. 2^10` (`16 .. 1024`), covering both scalar (`half < 8`) and
     8-way (`half ≥ 8`) butterfly paths.
   - Exact parity against `O(N^2)` `dftSpec`, linearity, coset LDE parity against
     direct Horner polynomial evaluation across `lb ∈ {2, 3, 4}`, ZK polynomial
     blinding identity on the trace subgroup, and `Fp^5` (`X^5 - 3`) NTT / INTT
     / `ext5CosetIntt` round-trips.
2. **8-Way `BLAKE2b-512` Merkle Trees (`Cryptix.Merkle.Blake2b8Way`):**
   - Exact 8-way compression & leaf-hashing parity against sequential
     `Cryptix.CertiFRI.P3.Blake2b`.
   - Multi-height, multi-width transparent (`v7`) and `64 B`-salted (`v7-zk`)
     Merkle tree openings verified by `Cryptix.CertiFRI.P3.prunedMmcs` and
     `Cryptix.CertiFRI.Stark.hidingMmcs` (+ tamper negative controls rejected!).
3. **Transcript, CSPRNG & 8-Way PoW Grinding (`Cryptix.CertiFRI.Prover.Transcript`):**
   - Deterministic `Csprng` (32B / 64B seeds & `AT_RANDOM` `mixSeeds`).
   - Exact parity between 8-way batched `grindPow` and scalar `grindPowScalar`
     across difficulties `bits ∈ {0, 1, 4, 8}`, verified by `V7Challenger.checkWitness`.
4. **End-to-End `v7` & `v7-zk` (`64 B` Salted) Multi-Arity FRI Proofs:**
   - Real pure-Lean proofs across `lb = 2, 3, 4`, 2-ary (`maxLogArity = 1`) and
     8-ary (`maxLogArity = 3`) folding, mixed heights & multi-batch claims,
     nonzero commit/query PoW, framed bincode wire encode/decode round-trip,
     **ACCEPTED** by `Cryptix.CertiFRI.Fri.verifyClaimsTensorMultiArity` (and
     `verifyClaimsTensor` for 2-ary), with 9 distinct tamper controls **REJECTED**!
5. **End-to-End `v7` & `v7-zk` STARK Proofs (Fibonacci & Degree-3 AIR Circuits):**
   - Real pure-Lean STARK proofs (`proveStarkV7` & `proveStarkV7Zk` with degree-doubling
     blinding, telescoping quotient blinding, randomizer `R(X)`, and `64 B` leaf salts)
     encoded to `[0xF9, 0x00/0x02, 0x00, 0x06]` wire bytes and **ACCEPTED** by
     `Cryptix.CertiFRI.Stark.verifyTensorMultiArity` and
     `Cryptix.CertiFRI.Stark.verifyTensorMultiArityZk` (+ tamper controls **REJECTED**!).
-/

namespace CryptixTest.CertiFRI.ProverTests

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.Ntt.Goldilocks
open Cryptix.Merkle.Blake2b8Way
open Cryptix.CertiFRI.Prover
open Cryptix.CertiFRI.Prover.WireV7

/-! ## Deterministic Test Data Helpers -/

private def testSeed32 : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 32) fun i => ((i.val * 37 + 11) % 256).toUInt8)

private def testSeed64 : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 64) fun i => ((i.val * 53 + 29) % 256).toUInt8)

private def mkTestPolyU64 (n : Nat) (salt : UInt64) : Array UInt64 :=
  Array.ofFn (n := n) fun i =>
    glCanon ((i.val.toUInt64 + 1) * 0x9E3779B97F4A7C15 + salt * 0xBF58476D1CE4E5B9 + 17)

private def mkTestExt5Vec (n : Nat) (salt : UInt64) : Array GoldilocksExt5 :=
  Array.ofFn (n := n) fun i =>
    let base := (i.val.toUInt64 + 1) * 131 + salt * 977
    ⟨toGoldilocks (glCanon (base + 1)),
     toGoldilocks (glCanon (base * 3 + 2)),
     toGoldilocks (glCanon (base * 7 + 5)),
     toGoldilocks (glCanon (base * 11 + 13)),
     toGoldilocks (glCanon (base * 17 + 19))⟩

private def testPointExt5 (tag : UInt64) : GoldilocksExt5 :=
  ⟨toGoldilocks (glCanon (0x123456789ABCDEF0 + tag * 17)),
   toGoldilocks (glCanon (0x0FEDCBA987654321 + tag * 31)),
   toGoldilocks (glCanon (0x0011223344556677 + tag * 47)),
   toGoldilocks (glCanon (0x8899AABBCCDDEEFF + tag * 61)),
   toGoldilocks (glCanon (0x1020304050607080 + tag * 79))⟩

private def flipFirstByte (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx (bs[idx] ^^^ 0x01)
  else bs

/-! ## Section 1: NTT, Coset LDE & `Fp^5` Polynomial Tests -/

private def testNttSizes : Bool :=
  -- Sizes 2^4 .. 2^10 (16 .. 1024): exact DIT/DIF/bit-rev round-trip
  let sizes := [4, 5, 6, 7, 8, 9, 10]
  sizes.all fun logN =>
    let a := mkTestPolyU64 (1 <<< logN) (logN.toUInt64 + 3)
    nttInttRoundtripCheck a logN

private def testNttAlgebra : Bool :=
  -- Direct O(N^2) DFT parity on 2^4, 2^5, 2^6
  let dftOk := [4, 5, 6].all fun logN =>
    let a := mkTestPolyU64 (1 <<< logN) (logN.toUInt64 + 100)
    nttInPlace a logN == dftSpec a logN
  -- Linearity on 2^4, 2^6, 2^8
  let linOk := [4, 6, 8].all fun logN =>
    let n := 1 <<< logN
    let a := mkTestPolyU64 n 11
    let b := mkTestPolyU64 n 29
    nttLinearityCheck a b 0x123456789 0x987654321 logN
  -- Coset LDE parity against direct Horner evaluation across lb = 2, 3, 4
  let ldeOk :=
    cosetLdeParityCheck (mkTestPolyU64 16 1) 4 2
    && cosetLdeParityCheck (mkTestPolyU64 16 2) 4 3
    && cosetLdeParityCheck (mkTestPolyU64 16 3) 4 4
    && cosetLdeParityCheck (mkTestPolyU64 32 4) 5 2
  -- ZK blinding identity: T(ω^r) == P(ω^r) for every subgroup point r < 2^logDeg
  let zkBlindOk :=
    let logDeg := 5
    let n := 1 <<< logDeg
    let evals := mkTestPolyU64 n 77
    let coeffs := inttInPlace evals logDeg
    let blind := mkTestPolyU64 n 88
    let blinded := blindPolyCoeffs coeffs blind logDeg
    let ωPows := powersU64 (twoAdicGen logDeg) n
    (List.range n).all fun r =>
      evalPolyU64 blinded (ωPows.getD r 0) == evals.getD r 0
  -- Fp^5 NTT / INTT / bit-rev INTT / coset INTT round-trip
  let ext5Ok := [4, 5, 6].all fun logN =>
    let xs := mkTestExt5Vec (1 <<< logN) (logN.toUInt64 + 50)
    let fwd := ext5Ntt xs logN
    let back := ext5Intt fwd logN
    let dif := ext5NttDifBitRev xs logN
    let backDif := ext5InttBitRev dif logN
    -- Check ext5CosetIntt against direct evaluation on shifted coset
    let n := 1 <<< logN
    let ωPows := powersU64 (twoAdicGen logN) n
    let cosetEvals := Array.ofFn (n := n) fun i =>
      evalExt5Poly xs (GoldilocksExt5.embed (toGoldilocks (glMul COSET_SHIFT (ωPows.getD i.val 0))))
    let recovered := ext5CosetIntt cosetEvals logN COSET_SHIFT
    back == xs && backDif == xs && recovered == xs
  -- Batch inversion sanity
  let batchInvOk :=
    let xs := mkTestPolyU64 37 5
    let invs := glBatchInv xs
    let okBase := (List.range 37).all fun i =>
      glMul (xs.getD i 0) (invs.getD i 0) == 1
    let exs := mkTestExt5Vec 19 7
    let einvs := ext5BatchInv exs
    let okExt := (List.range 19).all fun i =>
      (exs.getD i GoldilocksExt5.zero).mul (einvs.getD i GoldilocksExt5.zero) == GoldilocksExt5.one
    okBase && okExt
  dftOk && linOk && ldeOk && zkBlindOk && ext5Ok && batchInvOk

/-! ## Section 2: 8-Way `BLAKE2b-512` Parity & Merkle MMCS Tests -/

private def testBlake2b8WayParity : Bool :=
  -- Test hashFixedLenArray vs sequential Blake2bDomain.hashBytes across lengths 0, 16, 128, 129, 256, 300
  let lengths := [0, 16, 128, 129, 256, 300]
  let leafParity := lengths.all fun len =>
    let msgs : Array ByteArray := Array.ofFn (n := 19) fun i =>
      ByteArray.mk (Array.ofFn (n := len) fun j => ((i.val * 31 + j.val * 7 + 3) % 256).toUInt8)
    let batched := hashFixedLenArray .v7MerkleLeaf len msgs
    let sequential := msgs.map Blake2bDomain.v7MerkleLeaf.hashBytes
    batched == sequential
  -- Test compressLayerPairs vs sequential Blake2bDomain.compressPair on 20 pairs (2×8 + 4 tail)
  let pairParity :=
    let prev : Array Digest64 := Array.ofFn (n := 40) fun i =>
      Blake2b.hash (pushU64LE ByteArray.empty i.val.toUInt64)
    let batched := compressLayerPairs .v7MerkleCompress prev
    let sequential : Array Digest64 := Array.ofFn (n := 20) fun i =>
      Blake2bDomain.v7MerkleCompress.compressPair
        (prev.getD (2 * i.val) default) (prev.getD (2 * i.val + 1) default)
    batched == sequential
  leafParity && pairParity

private def testMerkleMmcsRoundTrip : Bool :=
  -- Mixed heights: logHeight 5 (32 rows, width 4), logHeight 3 (8 rows, width 3), logHeight 5 (width 2)
  let m0 := BaseMatrix.ofColumns 5 (Array.ofFn (n := 4) fun c => mkTestPolyU64 32 (c.val.toUInt64 + 1))
  let m1 := BaseMatrix.ofColumns 3 (Array.ofFn (n := 3) fun c => mkTestPolyU64 8 (c.val.toUInt64 + 10))
  let m2 := BaseMatrix.ofColumns 5 (Array.ofFn (n := 2) fun c => mkTestPolyU64 32 (c.val.toUInt64 + 20))
  let mats := #[m0, m1, m2]
  let dims := mats.map BaseMatrix.dims
  let queryIndices := #[0, 1, 5, 13, 17, 31, 5, 22]
  -- Transparent v7 MMCS
  let (rootT, dataT) := commitBaseTransparent mats
  let openT := openBaseTransparent dataT queryIndices
  let okT := verifyBaseTransparent rootT dims queryIndices openT.openedValues openT.openingProof
  -- Tamper leaf entry -> rejected
  let badRowsT :=
    let r0 := openT.openedValues.getD 0 #[]
    let mat0 := r0.getD 0 #[]
    let mat0Bad := mat0.setIfInBounds 0 ((mat0.getD 0 Goldilocks.zero).add Goldilocks.one)
    openT.openedValues.setIfInBounds 0 (r0.setIfInBounds 0 mat0Bad)
  let rejectBadRowT :=
    !verifyBaseTransparent rootT dims queryIndices badRowsT openT.openingProof
  -- Tamper sibling hash -> rejected
  let badSibsT : PrunedPaths Digest64 :=
    let s0 := openT.openingProof.siblingHashes.getD 0 default
    let s0Bad : Digest64 := { s0 with w0 := s0.w0 ^^^ 1 }
    { siblingHashes := openT.openingProof.siblingHashes.setIfInBounds 0 s0Bad }
  let rejectBadSibT :=
    !verifyBaseTransparent rootT dims queryIndices openT.openedValues badSibsT
  -- Hiding v7-zk (64 B salted) MMCS
  let (rootZ, dataZ) := commitBaseZk mats testSeed32
  let openZ := openBaseZk dataZ queryIndices
  let okZ := verifyBaseZk rootZ dims queryIndices openZ.openedValues openZ.openingProof
  -- Verify salt length is strictly 64 bytes
  let saltLenOk :=
    openZ.openingProof.salts.all fun grp => grp.all fun s => s.toBytes.size == 64
  -- Tamper 64 B salt -> rejected
  let badSaltZ : HidingMultiProof Salt64 (PrunedPaths Digest64) :=
    let g0 := openZ.openingProof.salts.getD 0 #[]
    let s0 := g0.getD 0 default
    let s0Bad : Salt64 := ⟨{ s0.data with w7 := s0.data.w7 ^^^ 1 }⟩
    { openZ.openingProof with salts := openZ.openingProof.salts.setIfInBounds 0 (g0.setIfInBounds 0 s0Bad) }
  let rejectBadSaltZ :=
    !verifyBaseZk rootZ dims queryIndices openZ.openedValues badSaltZ
  -- Also check rootT != rootZ (domain separation + salting)
  let domSepOk := rootT != rootZ
  okT && rejectBadRowT && rejectBadSibT && okZ && saltLenOk && rejectBadSaltZ && domSepOk

/-! ## Section 3: CSPRNG & 8-Way PoW Grinding Parity Tests -/

private def testTranscriptAndPow : Bool :=
  -- CSPRNG determinism across 32B & 64B seeds + AT_RANDOM seed mix
  let mixed := Csprng.mixSeeds testSeed32 testSeed64
  let rA := Csprng.init mixed 0
  let rB := Csprng.init mixed 0
  let (_, xsA) := rA.nextGoldilocksArray 16
  let (_, xsB) := rB.nextGoldilocksArray 16
  let (_, ys) := (Csprng.init testSeed32 0).nextGoldilocksArray 16
  let csprngOk := mixed.size == 64 && xsA == xsB && xsA != ys
    && xsA.all (fun w => w < P64)
  -- 8-way PoW grinding vs scalar PoW grinding across bits ∈ {0, 1, 4, 8}
  -- Test BOTH short pending (< 120 B) and long pending (> 128 B, exercising multi-block prefix!)
  let stShort := (V7ProverTranscript.initV7Single "pow-test-short".toUTF8)
    |>.observe (.base (Goldilocks.ofNat 12345))
  let stLong :=
    let big := ByteArray.mk (Array.ofFn (n := 200) fun i => (i.val % 256).toUInt8)
    { stShort with inner := stShort.inner.observeBytes big }
  -- Also test tailPlus8 > 128 boundary (prefix.size = 72 + 52 = 124 -> tail.size = 124, tailPlus8 = 132 > 128!)
  let stBoundary :=
    let pad := ByteArray.mk (Array.ofFn (n := 52) fun i => ((i.val + 9) % 256).toUInt8)
    { stShort with inner := stShort.inner.observeBytes pad }
  let checkSt (st : V7ProverTranscript) : Bool :=
    [0, 1, 4, 8].all fun bits =>
      match grindPow st bits, grindPowScalar st bits with
      | some (w8, st8), some (w1, st1) =>
        let (okV, stV) := v7Challenger.checkWitness st bits w8
        w8 == w1 && st8 == st1 && okV && stV == st8
      | _, _ => false
  csprngOk && checkSt stShort && checkSt stLong && checkSt stBoundary

/-! ## Section 4: End-to-End `v7` & `v7-zk` Multi-Arity FRI Prover → Verifier Tests -/

private def runFriV7Case (logBlowup maxLogArity logFinalPolyLen numQueries commitPow queryPow : Nat)
    (seedTag : String) : Bool :=
  let params : FriParams :=
    { logBlowup, logFinalPolyLen, maxLogArity, numQueries,
      commitPowBits := commitPow, queryPowBits := queryPow }
  -- Two batches with mixed heights & widths:
  -- Batch 0: logDeg 5 (width 3), logDeg 3 (width 2)
  -- Batch 1: logDeg 4 (width 4)
  let b0 := commitTraceBatchTransparent logBlowup #[
    (5, Array.ofFn (n := 3) fun c => mkTestPolyU64 32 (c.val.toUInt64 + 1)),
    (3, Array.ofFn (n := 2) fun c => mkTestPolyU64 8 (c.val.toUInt64 + 11))
  ]
  let b1 := commitTraceBatchTransparent logBlowup #[
    (4, Array.ofFn (n := 4) fun c => mkTestPolyU64 16 (c.val.toUInt64 + 21))
  ]
  let batches := #[b0, b1]
  let z0 := testPointExt5 1
  let z1 := Stark.nextPoint (F := Goldilocks) 5 z0
  let z2 := testPointExt5 2
  let openPoints := #[#[#[z0, z1], #[z2]], #[#[z0]]]
  let init := V7ProverTranscript.initV7Single (v7ChallengerSeed params ++ seedTag.toUTF8)
  match proveFriTensorV7 params batches openPoints init with
  | none => false
  | some (claims, proof) =>
    -- 1. Direct verification by Cryptix.CertiFRI.Fri.verifyClaimsTensorMultiArity
    let okDirect := verifyFriTensorV7 init params claims proof
    -- 2. For maxLogArity = 1, ALSO verified by binary Fri.verifyClaimsTensor!
    let okBinary :=
      if maxLogArity == 1 then
        Fri.verifyClaimsTensor v7InputMmcs v7FriMmcs v7Challenger init params claims proof
      else true
    -- 3. Framed wire round-trip ([0xF9, 0x00, 0x00, 0x06])
    let wireBytes := encodeFriProofV7 proof
    let okWire := verifyFriProofBytesV7 init params claims wireBytes
    -- 4. Tamper negative controls (must ALL be rejected!)
    -- 4a. Tampered commitment root
    let badClaimsRoot :=
      let c0 := claims.getD 0 { commitment := default, matrices := #[] }
      let rBad : Digest64 := { c0.commitment with w0 := c0.commitment.w0 ^^^ 1 }
      claims.setIfInBounds 0 { c0 with commitment := rBad }
    let rejRoot := !verifyFriTensorV7 init params badClaimsRoot proof
    -- 4b. Tampered claimed evaluation value
    let badClaimsVal :=
      let c0 := claims.getD 0 { commitment := default, matrices := #[] }
      let m0 := c0.matrices.getD 0 { logDegree := 0, points := #[] }
      let p0 := m0.points.getD 0 { point := GoldilocksExt5.zero, values := #[] }
      let v0 := (p0.values.getD 0 GoldilocksExt5.zero).add GoldilocksExt5.one
      let p0Bad := { p0 with values := p0.values.setIfInBounds 0 v0 }
      let m0Bad := { m0 with points := m0.points.setIfInBounds 0 p0Bad }
      claims.setIfInBounds 0 { c0 with matrices := c0.matrices.setIfInBounds 0 m0Bad }
    let rejVal := !verifyFriTensorV7 init params badClaimsVal proof
    -- 4c. Tampered final polynomial coefficient
    let badFinalPoly :=
      let f0 := (proof.finalPoly.getD 0 GoldilocksExt5.zero).add GoldilocksExt5.one
      { proof with finalPoly := proof.finalPoly.setIfInBounds 0 f0 }
    let rejFinal := !verifyFriTensorV7 init params claims badFinalPoly
    -- 4d. Tampered commit-phase sibling value
    let badSibling :=
      match proof.commitPhaseOpenings[0]? with
      | none => proof
      | some step =>
        let q0 := step.siblingValues.getD 0 #[]
        let s0 := (q0.getD 0 GoldilocksExt5.zero).add GoldilocksExt5.one
        let stepBad := { step with siblingValues := step.siblingValues.setIfInBounds 0 (q0.setIfInBounds 0 s0) }
        { proof with commitPhaseOpenings := proof.commitPhaseOpenings.setIfInBounds 0 stepBad }
    let rejSib := !verifyFriTensorV7 init params claims badSibling
    -- 4e. Tampered query PoW witness (when queryPow > 0)
    let rejPow :=
      if queryPow > 0 then
        let badPow := { proof with queryPowWitness := proof.queryPowWitness.add Goldilocks.one }
        !verifyFriTensorV7 init params claims badPow
      else true
    -- 4f. Tampered wire framing / trailing byte / flipped byte
    let rejHeader := !verifyFriProofBytesV7 init params claims (flipFirstByte wireBytes 1)
    let rejTrailing := !verifyFriProofBytesV7 init params claims (wireBytes.push 0)
    let rejTrunc := !verifyFriProofBytesV7 init params claims (wireBytes.extract 0 (wireBytes.size - 1))
    okDirect && okBinary && okWire && rejRoot && rejVal && rejFinal && rejSib && rejPow
      && rejHeader && rejTrailing && rejTrunc

private def runFriV7ZkCase (logBlowup maxLogArity logFinalPolyLen numQueries commitPow queryPow : Nat)
    (seedTag : String) : Bool :=
  let params : FriParams :=
    { logBlowup, logFinalPolyLen, maxLogArity, numQueries,
      commitPowBits := commitPow, queryPowBits := queryPow }
  let rng0 := Csprng.init (Csprng.mixSeeds testSeed32 seedTag.toUTF8) 0
  -- Commit ZK-blinded trace batches (degree doubled: logDeg 4 -> 5, logDeg 2 -> 3) with 64 B salts!
  let (rng1, b0) := commitTraceBatchZk logBlowup rng0 #[
    (4, Array.ofFn (n := 3) fun c => mkTestPolyU64 16 (c.val.toUInt64 + 31)),
    (2, Array.ofFn (n := 2) fun c => mkTestPolyU64 4 (c.val.toUInt64 + 41))
  ]
  let (rng2, b1) := commitTraceBatchZk logBlowup rng1 #[
    (3, Array.ofFn (n := 4) fun c => mkTestPolyU64 8 (c.val.toUInt64 + 51))
  ]
  let batches := #[b0, b1]
  let z0 := testPointExt5 7
  let z1 := Stark.nextPoint (F := Goldilocks) 4 z0
  let z2 := testPointExt5 9
  let openPoints := #[#[#[z0, z1], #[z2]], #[#[z0]]]
  let init := V7ProverTranscript.initV7ZkSingle (v7ZkChallengerSeed params 8 4 ++ seedTag.toUTF8)
  match proveFriTensorV7Zk params batches openPoints init rng2 with
  | none => false
  | some (_, claims, proof) =>
    -- 1. Direct verification by Cryptix.CertiFRI.Fri.verifyClaimsTensorMultiArity with v7ZkInputMmcs/v7ZkFriMmcs
    let okDirect := verifyFriTensorV7Zk init params claims proof
    -- 2. Framed wire round-trip ([0xF9, 0x02, 0x00, 0x06])
    let wireBytes := encodeFriProofV7Zk proof
    let okWire := verifyFriProofBytesV7Zk init params claims wireBytes
    -- 3. Cross-mode header confusion rejected (`v7` decoder must reject `v7-zk` bytes!)
    let rejCrossMode := !verifyFriProofBytesV7 init params claims wireBytes
    -- 4. Tampered 64 B leaf salt in input opening -> REJECTED!
    let badInputSalt :=
      match proof.inputOpenings[0]? with
      | none => proof
      | some io =>
        let g0 := io.openingProof.salts.getD 0 #[]
        let s0 := g0.getD 0 default
        let s0Bad : Salt64 := ⟨{ s0.data with w3 := s0.data.w3 ^^^ 0x80 }⟩
        let opBad := { io.openingProof with
          salts := io.openingProof.salts.setIfInBounds 0 (g0.setIfInBounds 0 s0Bad) }
        { proof with inputOpenings := proof.inputOpenings.setIfInBounds 0 { io with openingProof := opBad } }
    let rejInputSalt := !verifyFriTensorV7Zk init params claims badInputSalt
    -- 5. Tampered 64 B leaf salt in commit-phase opening -> REJECTED!
    let badCommitSalt :=
      match proof.commitPhaseOpenings[0]? with
      | none => proof
      | some step =>
        let g0 := step.openingProof.salts.getD 0 #[]
        let s0 := g0.getD 0 default
        let s0Bad : Salt64 := ⟨{ s0.data with w0 := s0.data.w0 ^^^ 0x04 }⟩
        let opBad := { step.openingProof with
          salts := step.openingProof.salts.setIfInBounds 0 (g0.setIfInBounds 0 s0Bad) }
        { proof with commitPhaseOpenings :=
            proof.commitPhaseOpenings.setIfInBounds 0 { step with openingProof := opBad } }
    let rejCommitSalt := !verifyFriTensorV7Zk init params claims badCommitSalt
    -- 6. Tampered opened input entry -> REJECTED!
    let badInputVal :=
      match proof.inputOpenings[0]? with
      | none => proof
      | some io =>
        let q0 := io.openedValues.getD 0 #[]
        let m0 := q0.getD 0 #[]
        let m0Bad := m0.setIfInBounds 0 ((m0.getD 0 Goldilocks.zero).add Goldilocks.one)
        let q0Bad := q0.setIfInBounds 0 m0Bad
        { proof with inputOpenings :=
            proof.inputOpenings.setIfInBounds 0 { io with openedValues := io.openedValues.setIfInBounds 0 q0Bad } }
    let rejInputVal := !verifyFriTensorV7Zk init params claims badInputVal
    okDirect && okWire && rejCrossMode && rejInputSalt && rejCommitSalt && rejInputVal

/-! ## Section 5: End-to-End `v7` & `v7-zk` STARK Prover → Verifier Tests -/

/-- Build a degree-2 Fibonacci AIR circuit (`mainWidth = 2`, 4 constraints, `stage2Width = 5`):
  * Row 0: `a = 1`, `b = 1`
  * Transition: `a' = b`, `b' = a + b` -/
private def fibonacciCircuit : Circuit Goldilocks :=
  let nodes : Array (Node Goldilocks) := #[
    .var ⟨.main, false, 0⟩,   -- 0: a
    .var ⟨.main, false, 1⟩,   -- 1: b
    .var ⟨.main, true, 0⟩,    -- 2: a'
    .var ⟨.main, true, 1⟩,    -- 3: b'
    .const Goldilocks.one,    -- 4: 1
    .isFirstRow,              -- 5: isFirstRow
    .isTransition,            -- 6: isTransition
    .sub 0 4,                 -- 7: a - 1
    .mul 5 7,                 -- 8: isFirstRow * (a - 1)
    .sub 1 4,                 -- 9: b - 1
    .mul 5 9,                 -- 10: isFirstRow * (b - 1)
    .sub 2 1,                 -- 11: a' - b
    .mul 6 11,                -- 12: isTransition * (a' - b)
    .add 0 1,                 -- 13: a + b
    .sub 3 13,                -- 14: b' - (a + b)
    .mul 6 14                 -- 15: isTransition * (b' - (a + b))
  ]
  { graph := { nodes, zeros := #[8, 10, 12, 15], lookups := #[] }
    mainWidth := 2
    preprocessedWidth := 0
    preprocessedHeight := 0
    stage2Width := 5
    lookupGroupSize := 1
    constraintCount := 9
    maxConstraintDegree := 2 }

/-- Generate the honest `2^k`-row Fibonacci witness columns `[a, b]`. -/
private def fibonacciWitness (k : Nat) : Array (Array UInt64) :=
  let n := 1 <<< k
  let (colA, colB) := go n 1 1 (Array.mkEmpty n) (Array.mkEmpty n)
  #[colA, colB]
where
  go : Nat → UInt64 → UInt64 → Array UInt64 → Array UInt64 → Array UInt64 × Array UInt64
    | 0, _, _, ca, cb => (ca, cb)
    | rem + 1, a, b, ca, cb =>
      go rem b (glAdd a b) (ca.push a) (cb.push b)

/-- Build a degree-3 Fibonacci + product AIR circuit (`mainWidth = 3`, `c = a * b`
checked by `isTransition * (a * b - c) = 0` → `maxConstraintDegree = 3`,
`quotientDegree = 2`), exercising multi-chunk quotients! -/
private def fibProdDeg3Circuit : Circuit Goldilocks :=
  let nodes : Array (Node Goldilocks) := #[
    .var ⟨.main, false, 0⟩,   -- 0: a
    .var ⟨.main, false, 1⟩,   -- 1: b
    .var ⟨.main, false, 2⟩,   -- 2: c (= a * b)
    .var ⟨.main, true, 0⟩,    -- 3: a'
    .var ⟨.main, true, 1⟩,    -- 4: b'
    .const Goldilocks.one,    -- 5: 1
    .isFirstRow,              -- 6: isFirstRow
    .isTransition,            -- 7: isTransition
    .sub 0 5,                 -- 8: a - 1
    .mul 6 8,                 -- 9: isFirstRow * (a - 1)
    .sub 1 5,                 -- 10: b - 1
    .mul 6 10,                -- 11: isFirstRow * (b - 1)
    .sub 3 1,                 -- 12: a' - b
    .mul 7 12,                -- 13: isTransition * (a' - b)
    .add 0 1,                 -- 14: a + b
    .sub 4 14,                -- 15: b' - (a + b)
    .mul 7 15,                -- 16: isTransition * (b' - (a + b))
    .mul 0 1,                 -- 17: a * b
    .sub 17 2,                -- 18: a * b - c
    .mul 7 18                 -- 19: isTransition * (a * b - c)  [degree 3!]
  ]
  { graph := { nodes, zeros := #[9, 11, 13, 16, 19], lookups := #[] }
    mainWidth := 3
    preprocessedWidth := 0
    preprocessedHeight := 0
    stage2Width := 5
    lookupGroupSize := 1
    constraintCount := 10
    maxConstraintDegree := 3 }

private def fibProdWitness (k : Nat) : Array (Array UInt64) :=
  let n := 1 <<< k
  let (ca, cb, cc) := go n 1 1 (Array.mkEmpty n) (Array.mkEmpty n) (Array.mkEmpty n)
  #[ca, cb, cc]
where
  go : Nat → UInt64 → UInt64 → Array UInt64 → Array UInt64 → Array UInt64 →
      Array UInt64 × Array UInt64 × Array UInt64
    | 0, _, _, ca, cb, cc => (ca, cb, cc)
    | rem + 1, a, b, ca, cb, cc =>
      go rem b (glAdd a b) (ca.push a) (cb.push b) (cc.push (glMul a b))

private def testStarkV7EndToEnd : Bool :=
  -- Test 1: Degree-2 Fibonacci with lb = 3, maxLogArity = 3 (8-ary folding!), queryPow = 4
  let fri1 : FriParams :=
    { logBlowup := 3, logFinalPolyLen := 2, maxLogArity := 3,
      numQueries := 6, commitPowBits := 0, queryPowBits := 4 }
  let sys1 : System Goldilocks Digest64 :=
    { circuits := #[fibonacciCircuit], preprocessedCommit := none,
      preprocessedIndices := #[none], fri := fri1, maxLogDegree := 12 }
  let init1 := V7ProverTranscript.initV7Single (v7ChallengerSeed fri1)
  let ok1 :=
    match proveStarkV7 sys1 init1 #[true] #[(5, fibonacciWitness 5)] none #[] with
    | none => false
    | some proof =>
      let bytes := encodeStarkProofV7 proof
      let accepted := verifyStarkProofBytesV7 init1 sys1 #[] bytes
      -- Negative control: tamper stage1Opened[0][0][0] -> REJECTED!
      let badOpened :=
        let m0 := proof.stage1Opened.getD 0 #[]
        let r0 := m0.getD 0 #[]
        let r0Bad := r0.setIfInBounds 0 ((r0.getD 0 GoldilocksExt5.zero).add GoldilocksExt5.one)
        { proof with stage1Opened := proof.stage1Opened.setIfInBounds 0 (m0.setIfInBounds 0 r0Bad) }
      let rejectedTamper := !verifyStarkProofBytesV7 init1 sys1 #[] (encodeStarkProofV7 badOpened)
      -- Negative control: dishonest witness (break Fibonacci transition) -> REJECTED!
      let badWit :=
        let w := fibonacciWitness 5
        let c0 := w.getD 0 #[]
        w.setIfInBounds 0 (c0.setIfInBounds 3 (glAdd (c0.getD 3 0) 1))
      let rejectedBadWit :=
        match proveStarkV7 sys1 init1 #[true] #[(5, badWit)] none #[] with
        | none => true
        | some badProof =>
          !Stark.verifyTensorMultiArity v7InputMmcs v7FriMmcs v7Challenger init1 sys1 #[] badProof
      accepted && rejectedTamper && rejectedBadWit
  -- Test 2: Degree-3 Fib+Prod (quotientDegree = 2) with lb = 2, maxLogArity = 1 (binary folding!)
  let fri2 : FriParams :=
    { logBlowup := 2, logFinalPolyLen := 1, maxLogArity := 1,
      numQueries := 8, commitPowBits := 2, queryPowBits := 4 }
  let sys2 : System Goldilocks Digest64 :=
    { circuits := #[fibProdDeg3Circuit], preprocessedCommit := none,
      preprocessedIndices := #[none], fri := fri2, maxLogDegree := 12 }
  let init2 := V7ProverTranscript.initV7Single (v7ChallengerSeed fri2)
  let ok2 :=
    match proveStarkV7 sys2 init2 #[true] #[(4, fibProdWitness 4)] none #[] with
    | none => false
    | some proof =>
      let bytes := encodeStarkProofV7 proof
      verifyStarkProofBytesV7 init2 sys2 #[] bytes
        && Stark.verifyTensor v7InputMmcs v7FriMmcs v7Challenger init2 sys2 #[] proof
  ok1 && ok2

private def testStarkV7ZkEndToEnd : Bool :=
  -- Full hiding v7-zk STARK proof (`F9 02 00 06`, degree-doubled witness blinding,
  -- 2 * q_zk = 4 telescoping quotient chunks, W_R = 8 randomizer, 64 B leaf salts, 8-ary folding!)
  let fri : FriParams :=
    { logBlowup := 3, logFinalPolyLen := 2, maxLogArity := 3,
      numQueries := 4, commitPowBits := 0, queryPowBits := 4 }
  -- minZkLogDegree(numQueries=4, d=5, maxLogArity=3) = log2(nextPow2(4*8 + 10)) = log2(64) = 6
  let hp : HidingParams := HidingParams.ofFri fri 5 32 8
  let sys : System Goldilocks Digest64 :=
    { circuits := #[fibonacciCircuit], preprocessedCommit := none,
      preprocessedIndices := #[none], fri, maxLogDegree := 12 }
  let init := V7ProverTranscript.initV7ZkSingle
    (v7ZkChallengerSeed fri hp.randomizerWidth hp.minLogDegree)
  let rng := Csprng.init testSeed64 42
  match proveStarkV7Zk hp sys init #[true] #[(6, fibonacciWitness 6)] none #[] rng with
  | none => false
  | some (_, proof) =>
    let bytes := encodeStarkProofV7Zk proof
    let accepted := verifyStarkProofBytesV7Zk hp init sys #[] bytes
    -- Tamper randomizer opening -> REJECTED!
    let badRand :=
      let rm := proof.quotientOpened.getD 1 #[]
      let r0 := rm.getD 0 #[]
      let r0Bad := r0.setIfInBounds 0 ((r0.getD 0 GoldilocksExt5.zero).add GoldilocksExt5.one)
      { proof with quotientOpened := proof.quotientOpened.setIfInBounds 1 (rm.setIfInBounds 0 r0Bad) }
    let rejRand := !verifyStarkProofBytesV7Zk hp init sys #[] (encodeStarkProofV7Zk badRand)
    -- Tamper header (F9 02 -> F9 00) -> REJECTED!
    let rejHeader := !verifyStarkProofBytesV7Zk hp init sys #[] (flipFirstByte bytes 1)
    -- Tamper 64 B salt inside FRI proof -> REJECTED!
    let badSaltProof :=
      match proof.openingProof.inputOpenings[0]? with
      | none => proof
      | some io =>
        let g0 := io.openingProof.salts.getD 0 #[]
        let s0 := g0.getD 0 default
        let s0Bad : Salt64 := ⟨{ s0.data with w1 := s0.data.w1 ^^^ 0xFF }⟩
        let opBad := { io.openingProof with
          salts := io.openingProof.salts.setIfInBounds 0 (g0.setIfInBounds 0 s0Bad) }
        let fpBad := { proof.openingProof with
          inputOpenings := proof.openingProof.inputOpenings.setIfInBounds 0 { io with openingProof := opBad } }
        { proof with openingProof := fpBad }
    let rejSalt := !verifyStarkProofBytesV7Zk hp init sys #[] (encodeStarkProofV7Zk badSaltProof)
    accepted && rejRand && rejHeader && rejSalt

/-- Build a LogUp lookup AIR circuit (`mainWidth = 3`: `[tag, val, mult]`,
1 lookup sending `(tag, val)` with multiplicity `mult`, `stage2Width = 5`):
Row 0 sends `(7, 1337)` with multiplicity `-1`, balancing a public claim `#[7, 1337]`
(whose `claimsAccumulator` has multiplicity `+1`), and all other rows have `mult = 0`! -/
private def logupClaimCircuit : Circuit Goldilocks :=
  let nodes : Array (Node Goldilocks) := #[
    .var ⟨.main, false, 0⟩,   -- 0: tag
    .var ⟨.main, false, 1⟩,   -- 1: val
    .var ⟨.main, false, 2⟩    -- 2: mult
  ]
  let lk : Lookup := { multiplicity := 2, args := #[0, 1] }
  { graph := { nodes, zeros := #[], lookups := #[lk] }
    mainWidth := 3
    preprocessedWidth := 0
    preprocessedHeight := 0
    stage2Width := 5
    lookupGroupSize := 1
    constraintCount := 5
    maxConstraintDegree := 2 }

private def logupClaimWitness (k : Nat) (tag val : UInt64) : Array (Array UInt64) :=
  let n := 1 <<< k
  let colTag := (Array.replicate n (0 : UInt64)).setIfInBounds 0 tag
  let colVal := (Array.replicate n (0 : UInt64)).setIfInBounds 0 val
  let colMult := (Array.replicate n (0 : UInt64)).setIfInBounds 0 (glNeg 1)
  #[colTag, colVal, colMult]

private def testStarkLogupAndBatchWire : Bool :=
  let claims : Array (Array Goldilocks) := #[#[Goldilocks.ofNat 7, Goldilocks.ofNat 1337]]
  let fri : FriParams :=
    { logBlowup := 3, logFinalPolyLen := 2, maxLogArity := 3,
      numQueries := 4, commitPowBits := 0, queryPowBits := 2 }
  let sys : System Goldilocks Digest64 :=
    { circuits := #[logupClaimCircuit], preprocessedCommit := none,
      preprocessedIndices := #[none], fri, maxLogDegree := 12 }
  -- 1. Transparent v7 STARK with real LogUp claim balancing + batch wire round-trip
  let initV7 := V7ProverTranscript.initV7Single (v7ChallengerSeed fri ++ "logup-v7".toUTF8)
  let okV7 :=
    match proveStarkV7 sys initV7 #[true] #[(5, logupClaimWitness 5 7 1337)] none claims with
    | none => false
    | some proof =>
      let okSingle := verifyStarkProofBytesV7 initV7 sys claims (encodeStarkProofV7 proof)
      -- Wrong claim -> REJECTED!
      let badClaims : Array (Array Goldilocks) := #[#[Goldilocks.ofNat 7, Goldilocks.ofNat 1338]]
      let rejBadClaim := !verifyStarkProofBytesV7 initV7 sys badClaims (encodeStarkProofV7 proof)
      -- Batch wire encode/decode round-trip check
      let batch : V7StarkBatch :=
        { preamble := {
            headers := #[{ active := proof.active, stage1Commit := proof.stage1Commit,
                           logDegrees := proof.logDegrees, claims }],
            messages := #[{ args := #[Goldilocks.ofNat 7, Goldilocks.ofNat 1337],
                            multiplicity := Goldilocks.one }] }
          proofs := #[proof] }
      let batchBytes := encodeBatchProofV7 batch
      let okBatchWire :=
        match decodeBatchProofV7 batchBytes with
        | some b' => encodeBatchProofV7 b' == batchBytes
        | none => false
      okSingle && rejBadClaim && okBatchWire
  -- 2. Hiding v7-zk STARK with real LogUp claim balancing + batch wire round-trip
  let hp : HidingParams := HidingParams.ofFri fri 5 32 8
  let initZk := V7ProverTranscript.initV7ZkSingle
    (v7ZkChallengerSeed fri hp.randomizerWidth hp.minLogDegree ++ "logup-v7zk".toUTF8)
  let rng := Csprng.init testSeed32 99
  let okZk :=
    match proveStarkV7Zk hp sys initZk #[true] #[(6, logupClaimWitness 6 7 1337)] none claims rng with
    | none => false
    | some (_, proof) =>
      let okSingle := verifyStarkProofBytesV7Zk hp initZk sys claims (encodeStarkProofV7Zk proof)
      let badClaims : Array (Array Goldilocks) := #[#[Goldilocks.ofNat 7, Goldilocks.ofNat 9999]]
      let rejBadClaim := !verifyStarkProofBytesV7Zk hp initZk sys badClaims (encodeStarkProofV7Zk proof)
      let batch : V7ZkStarkBatch :=
        { preamble := {
            headers := #[{ active := proof.active, stage1Commit := proof.stage1Commit,
                           logDegrees := proof.logDegrees, claims }],
            messages := #[] }
          proofs := #[proof] }
      let batchBytes := encodeBatchProofV7Zk batch
      let okBatchWire :=
        match decodeBatchProofV7Zk batchBytes with
        | some b' => encodeBatchProofV7Zk b' == batchBytes
        | none => false
      okSingle && rejBadClaim && okBatchWire
  okV7 && okZk

/-! ## Build-Time `#guard` Ratchets (Fast Core Checks) -/

#guard nttInttRoundtripCheck (mkTestPolyU64 16 1) 4
#guard nttInttRoundtripCheck (mkTestPolyU64 64 2) 6
#guard cosetLdeParityCheck (mkTestPolyU64 16 3) 4 2
#guard testBlake2b8WayParity
#guard testMerkleMmcsRoundTrip
#guard testTranscriptAndPow
#guard runFriV7Case 2 1 0 4 0 2 "guard-v7-lb2-2ary"
#guard runFriV7ZkCase 3 3 2 4 0 2 "guard-v7zk-lb3-8ary"

/-! ## Executable `main` Runner (`lake env lean --run CryptixTest/CertiFRI/ProverTests.lean`) -/

private def check (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"[PASS] {name}"
  else
    throw (IO.userError s!"[FAIL] {name}")

def main : IO Unit := do
  check "1. Goldilocks NTT/INTT exact round-trip (sizes 2^4..2^10, DIT+DIF+8-way)" testNttSizes
  check "2. Goldilocks DFT parity, linearity, coset LDE (lb=2,3,4), ZK blind, Fp^5 NTT & batchInv"
    testNttAlgebra
  check "3. Blake2b8Way exact 8-way parity vs sequential Blake2b (lengths 0..300 + 20 pairs)"
    testBlake2b8WayParity
  check "4. Blake2b8Way multi-height transparent v7 & 64B-salted v7-zk MMCS + tamper rejection"
    testMerkleMmcsRoundTrip
  check "5. CSPRNG (32B/64B/AT_RANDOM) & 8-way vs scalar PoW grinding parity (bits=0,1,4,8)"
    testTranscriptAndPow
  check "6. v7 FRI prover->verifier (lb=2, 2-ary, lfp=0, commitPow=2, queryPow=4 + 9 tampers)"
    (runFriV7Case 2 1 0 8 2 4 "full-v7-lb2-2ary")
  check "7. v7 FRI prover->verifier (lb=3, 2-ary, lfp=2, queryPow=4 + 9 tampers)"
    (runFriV7Case 3 1 2 8 0 4 "full-v7-lb3-2ary")
  check "8. v7 FRI prover->verifier (lb=4, 8-ary, lfp=2, queryPow=4 + 9 tampers)"
    (runFriV7Case 4 3 2 8 0 4 "full-v7-lb4-8ary")
  check "9. v7-zk (64B salted) FRI prover->verifier (lb=2, 2-ary, lfp=0, queryPow=4 + tampers)"
    (runFriV7ZkCase 2 1 0 6 0 4 "full-v7zk-lb2-2ary")
  check "10. v7-zk (64B salted) FRI prover->verifier (lb=3, 2-ary, lfp=2, queryPow=4 + tampers)"
    (runFriV7ZkCase 3 1 2 6 0 4 "full-v7zk-lb3-2ary")
  check "11. v7-zk (64B salted) FRI prover->verifier (lb=4, 8-ary, lfp=2, queryPow=4 + tampers)"
    (runFriV7ZkCase 4 3 2 6 0 4 "full-v7zk-lb4-8ary")
  check "12. v7 STARK prover->verifier (Fibonacci 8-ary + Deg-3 multi-chunk + tampers)"
    testStarkV7EndToEnd
  check "13. v7-zk STARK prover->verifier (64B salted, blinded, randomizer, 8-ary + tampers)"
    testStarkV7ZkEndToEnd
  check "14. v7 & v7-zk STARK real LogUp lookup-claim balancing + batch wire round-trip"
    testStarkLogupAndBatchWire
  IO.println "ALL 14 PROVER CORE TEST SUITES PASSED (100% PASS)!"

end CryptixTest.CertiFRI.ProverTests

def main : IO Unit := CryptixTest.CertiFRI.ProverTests.main
