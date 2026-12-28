import Cryptix.CertiWHIR.Zkml.ThalerSumcheck

/-!
# Executable Pure-Lean Verifier for Jagged PCS (`ePrint 2025/917`) over `CertiWHIR`

Mathlib-free executable verifier (`Cryptix.CertiWHIR.Zkml.JaggedPcs`) matching
Rust `zkml-whir/src/jagged_pcs.rs` **bit-for-bit**:

* Stacks `T` heterogeneous unequal-height ML tensors & `254–512`-row lookup tables
  contiguously into ONE power-of-2 dense `CertiWHIR` oracle (`64 B` root `C_dense`)
  with **zero inter-table padding waste**.
* Reduces multi-table MLE evaluations `(f̃_0(z^{(0)}) = v_0, ..., f̃_{T-1}(z^{(T-1)}) = v_{T-1})`
  to ONE single dense `CertiWHIR` evaluation via a degree-2 sparse indicator sumcheck
  and our exact `O(T · log N_dense)` 4-state `(carry, le)` branching-program evaluator
  `jaggedPieceEval`!

Zero `sorry`, zero `native_decide`/`bv_decide`, zero Mathlib imports, RFC 7693 `BLAKE2b-512` only.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Zkml

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR

/-- 4-byte wire header for Jagged PCS (`ePrint 2025/917`) reduction over `CertiWHIR`. -/
def jaggedPcsHeader : ByteArray := ByteArray.mk #[0xF9, 0x0B, 0x00, 0x06]

/-- Single table MLE evaluation claim `(z_i, v_i = f̃_i(z_i))`. -/
structure JaggedEvalClaim where
  point : Array GoldilocksExt5
  value : GoldilocksExt5
  deriving DecidableEq, Inhabited

/-- Exact `O(m_dense)` 4-state `(carry, le)` branching-program evaluator computing:
`∑_{r = 0}^{height - 1} eq(zTable, r) * eq(rDense, offset + r)`
for ALL `1 <= height <= 2^rDense.size` and `offset + height <= 2^rDense.size`,
matching Rust `jagged_piece_eval` bit-for-bit! -/
def jaggedPieceEval (rDense zTable : Array GoldilocksExt5) (offset height : Nat) :
    GoldilocksExt5 :=
  if height == 0 then
    GoldilocksExt5.zero
  else
    let upper := height - 1
    Id.run do
      -- 4 states: `(c0l0, c0l1, c1l0, c1l1)` representing `(carry, le)`.
      -- At bit 0: `carry = 0`, `0 <= 0 => le = 1`, so `c0l1 = 1`.
      let mut c0l0 := GoldilocksExt5.zero
      let mut c0l1 := GoldilocksExt5.one
      let mut c1l0 := GoldilocksExt5.zero
      let mut c1l1 := GoldilocksExt5.zero
      for j in [0:rDense.size] do
        let xj := rDense[j]!
        let zj := if h : j < zTable.size then zTable[j]'h else GoldilocksExt5.zero
        let tj := (offset >>> j) &&& 1
        let uj := (upper >>> j) &&& 1
        let wz0 := GoldilocksExt5.one.sub zj
        let wz1 := zj
        let wx0 := GoldilocksExt5.one.sub xj
        let wx1 := xj
        let mut n00 := GoldilocksExt5.zero
        let mut n01 := GoldilocksExt5.zero
        let mut n10 := GoldilocksExt5.zero
        let mut n11 := GoldilocksExt5.zero
        for b in [0:2] do
          let wb := if b == 0 then wz0 else wz1
          for carry in [0:2] do
            let sum := tj + b + carry
            let kj := sum &&& 1
            let nc := sum >>> 1
            let factor := wb.mul (if kj == 0 then wx0 else wx1)
            for le in [0:2] do
              let cur :=
                if carry == 0 then (if le == 0 then c0l0 else c0l1)
                else (if le == 0 then c1l0 else c1l1)
              let nle :=
                if b < uj then 1
                else if b > uj then 0
                else le
              let contrib := cur.mul factor
              if nc == 0 then
                if nle == 0 then n00 := n00.add contrib else n01 := n01.add contrib
              else
                if nle == 0 then n10 := n10.add contrib else n11 := n11.add contrib
        c0l0 := n00
        c0l1 := n01
        c1l0 := n10
        c1l1 := n11
      return c0l1

/-- Transcript seed for Jagged PCS (`ePrint 2025/917`) matching Rust `jagged_init_seed` bit-for-bit. -/
def initJaggedChallengerWith (H : WhirHashOracle) (logDense : Nat) (heights : Array Nat)
    (rootDense : Digest64) (claims : Array JaggedEvalClaim) : V7Challenger :=
  let bs := jaggedPcsHeader
  let bs := pushU64LE bs logDense.toUInt64
  let bs := pushU64LE bs heights.size.toUInt64
  let bs := heights.foldl (fun acc h => pushU64LE acc h.toUInt64) bs
  let bs := pushDigest64 bs rootDense
  let bs := claims.foldl (fun acc c =>
    let b1 := pushU64LE acc c.point.size.toUInt64
    let b2 := c.point.foldl (fun a z => GoldilocksExt5.pushBytes a z) b1
    GoldilocksExt5.pushBytes b2 c.value) bs
  let seed := pushDigest64 ByteArray.empty (H.hashBytes .whirTranscriptInit bs)
  chInitWith H seed .whirAbsorb .whirSqueeze

/-- Verified reduction output returned by `verifyJaggedEvalWith`. -/
structure VerifiedJaggedEval where
  lambda : GoldilocksExt5
  rDense : Array GoldilocksExt5
  qEval : GoldilocksExt5
  vDense : GoldilocksExt5
  deriving DecidableEq

/-- Oracle-parameterized sublinear verifier (`O(T · log N_dense + CertiWHIR)`) for
Jagged PCS (`ePrint 2025/917`) multi-table MLE evaluation proofs (`[0xF9, 0x0B, 0x00, 0x06]`). -/
def verifyJaggedEvalWith (H : WhirHashOracle) (p : WhirParams) (heights : Array Nat)
    (rootDense : Digest64) (claims : Array JaggedEvalClaim) (proof : ByteArray) :
    Option VerifiedJaggedEval := do
  let numTables := heights.size
  if p.numCols != 1 || numTables == 0 || claims.size != numTables then
    failure
  let logDense := p.logNumRows
  let denseLen := 2 ^ logDense
  -- Compute & validate contiguous zero-padding prefix offsets fail-closed.
  let mut offsets := Array.mkEmpty numTables
  let mut total := 0
  for i in [0:numTables] do
    let h := heights[i]!
    if h == 0 then failure
    if claims[i]!.point.size != ceilLog2 h then failure
    offsets := offsets.push total
    total := total + h
  if total > denseLen then failure
  let cur0 ← ForwardCursor.init proof jaggedPcsHeader
  let ch0 := initJaggedChallengerWith H logDense heights rootDense claims
  let (ch1, lambda) ← sampleChallengeExt5With H ch0
  let lamPows := powersExt5 lambda numTables
  let mut sigma0 := GoldilocksExt5.zero
  for i in [0:numTables] do
    sigma0 := sigma0.add (lamPows[i]!.mul claims[i]!.value)
  let (cur1, _ch2, claimFin, rDense) ← runForwardSumcheckWith H cur0 ch1 sigma0 logDense
  let (cur2, vDense) ← cur1.readExt5
  -- Evaluate sparse indicator MLE `q̃(rDense)` in `O(T · logDense)` via 4-state DP!
  let mut qEval := GoldilocksExt5.zero
  for i in [0:numTables] do
    let piece := jaggedPieceEval rDense claims[i]!.point offsets[i]! heights[i]!
    qEval := qEval.add (lamPows[i]!.mul piece)
  if qEval.mul vDense != claimFin then
    failure
  let (cur3, whirLen) ← cur2.readU32
  let (cur4, whirProof) ← cur3.readBytes whirLen
  if !cur4.finish then
    failure
  if !(verifyOpenWeightMultiWith H p rootDense rDense #[vDense] whirProof) then
    failure
  some { lambda := lambda, rDense := rDense, qEval := qEval, vDense := vDense }

/-- Concrete RFC 7693 `BLAKE2b-512` verifier for Jagged PCS (`ePrint 2025/917`) over `CertiWHIR`. -/
def verifyJaggedEval (p : WhirParams) (heights : Array Nat) (rootDense : Digest64)
    (claims : Array JaggedEvalClaim) (proof : ByteArray) : Option VerifiedJaggedEval :=
  verifyJaggedEvalWith blake2bWhirOracle p heights rootDense claims proof

end Cryptix.CertiWHIR.Zkml
