import Cryptix.CertiFRI.P3.ZkConcreteChecks
import Cryptix.CertiFRI.P3.VerifyBytesZkSingle

/-!
# Runnable key conditions of the completeness of the hiding single prover

The completeness theorem of the hiding single prover
(`Proofs/CryptixProofs/CertiFRI/Exec/Zk/HidingCompleteEngine.lean`) reads, besides the circuit, only
sizes: the activation bitmap, the log trace heights, the FRI parameters, the widths of the
committed matrices and the sizes of the opened values. This file states those conditions as
`Bool` checks on a hiding system `sys`, a bitmap `active` and log trace heights `ld`.

* `OpenedB`: four groups of opened values (quotient, fixed, stage 1, stage 2); `zeroOpenedB`:
  zeros of the sizes of the columns of `n` circuits with `S` slices, `P` sums and `WR`
  randomizer columns;
* `shardB`: the shard proof with the bitmap, the heights, `nA` zero sums and the opened values;
  `shapeB`, `capB`: the shape check and the tensor cap on it; `claimShapeB`: its claim shape;
* `widthsB`, `fixedB`, `nonemptyB`, `roundWidthsB`, `paramsB`, `singleChecksB`, `wireB`, `boundsB`: the
  widths of the input batches, a matrix in each, the widths `2 ^ a_i` of the folding rounds, the
  FRI parameters, the profile's size checks, the wire bounds and the bound `N` of every length;
* `completeKeyB`: all of them; `completeKeyBytes`: on a key and a proof, with the widths and the
  opened values read off the proof.

Nothing is proved here.
-/

namespace Cryptix.CertiFRI.P3.ZkCompleteChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.ZkConcreteChecks

/-- Four groups of opened values: quotient, fixed traces, stage 1, stage 2. -/
structure OpenedB where
  q : Array (Array (Array GoldilocksExt3))
  pp : Array (Array (Array GoldilocksExt3))
  s1 : Array (Array (Array GoldilocksExt3))
  s2 : Array (Array (Array GoldilocksExt3))

/-- A row of `k` zeros. -/
def zeroRowB (k : Nat) : Array GoldilocksExt3 := Array.replicate k GoldilocksExt3.zero

/-- Zeros of the sizes of the columns of `n` circuits: `mW c` main and `sW c` lookup columns at
`ζ` and `g ζ`, the `P * 3` mask columns when `1 < n`, `qW c` slice columns per circuit and `WR`
randomizer columns at `ζ`, with the fixed traces `pp`. -/
def zeroOpenedB (n P WR : Nat) (mW sW qW : Fin n → Nat)
    (pp : Array (Array (Array GoldilocksExt3))) : OpenedB where
  q := (Array.ofFn fun c => #[zeroRowB (qW c)]) ++ #[#[zeroRowB WR]]
  pp := pp
  s1 := Array.ofFn fun c => #[zeroRowB (mW c), zeroRowB (mW c)]
  s2 := (Array.ofFn fun c => #[zeroRowB (sW c), zeroRowB (sW c)]) ++
    (if 1 < n then #[#[zeroRowB (P * 3)]] else #[])

/-- The sizes of the opened values. -/
def sizesB (o : OpenedB) : Array (Array Nat) × Array (Array Nat) × Array (Array Nat) ×
    Array (Array Nat) :=
  (o.q.map (·.map Array.size), o.pp.map (·.map Array.size), o.s1.map (·.map Array.size),
    o.s2.map (·.map Array.size))

variable (sys : System Goldilocks Digest) (active : Array Bool) (ld : Array Nat)

/-- The shard proof with the bitmap, the log trace heights, `nA` zero sums and the opened
values `o`. -/
def shardB (nA : Nat) (o : OpenedB) : ZkShardProof where
  active := active
  stage1Commit := default
  stage2Commit := default
  quotientCommit := default
  intermediateAccumulators := Array.replicate nA GoldilocksExt3.zero
  logDegrees := ld
  quotientOpened := o.q
  preprocessedOpened := o.pp
  stage1Opened := o.s1
  stage2Opened := o.s2
  openingProof := ⟨#[], #[], #[], #[], #[], 0⟩

/-- The shape check on `shardB`. -/
def shapeB (hp : HidingParams) (nA : Nat) (o : OpenedB) : Bool :=
  shapeOkZk hp sys (shardB active ld nA o)

/-- The claim shape of opened values `o`. -/
def claimShapeB (o : OpenedB) : ClaimShape :=
  claimShape (openingClaimsZk sys (shardB active ld 0 o) GoldilocksExt3.zero)

/-- The tensor cap on the claim shape of `o`. -/
def capB (o : OpenedB) : Bool :=
  tensorCapOk sys.fri (claimShapeB sys active ld o)

/-- The widths of batch `b` of the claims are `wd 0, wd 1, …`. -/
def batchWidthsB (o : OpenedB) (b : Nat) (wd : Nat → Nat) : Bool :=
  ((claimShapeB sys active ld o).getD b []).map (·.width) ==
    (List.range ((logDegs sys active ld).getD b []).length).map wd

/-- The widths of the three committed input batches. -/
def widthsB (o : OpenedB) (W1 W2 W3 : Nat → Nat) : Bool :=
  batchWidthsB sys active ld o 0 W1 && batchWidthsB sys active ld o 1 W2 &&
    batchWidthsB sys active ld o 2 W3

/-- The batch of the fixed traces has a matrix, of widths `wd 0, wd 1, …`. -/
def fixedB (o : OpenedB) (wd : Nat → Nat) : Bool :=
  batchWidthsB sys active ld o 3 wd && !((logDegs sys active ld).getD 3 []).isEmpty

/-- Each of the three committed input batches has a matrix. -/
def nonemptyB : Bool :=
  (List.range 3).all fun b => !((logDegs sys active ld).getD b []).isEmpty

/-- Folding round `i` commits rows of `2 ^ a_i` values. -/
def roundWidthsB (Wr : Nat → Nat) : Bool :=
  (List.range (sched sys active ld).length).all fun i =>
    Wr i == 2 ^ (sched sys active ld).getD i 1

/-- The FRI parameters: a query, a positive arity cap, a final polynomial no longer than any
trace, a first domain of at most `2 ^ 32` points, and `D` coefficients in the final
polynomial. -/
def paramsB (D : Nat) : Bool :=
  decide (sys.fri.numQueries ≠ 0) && decide (sys.fri.maxLogArity ≠ 0) &&
    (logDegs sys active ld).flatten.all (fun d => decide (sys.fri.logFinalPolyLen ≤ d)) &&
    decide (logMax sys active ld ≤ 32) && decide (D = sys.fri.finalPolyLen)

/-- The profile's size checks on a single proof with the bitmap `active`. -/
def singleChecksB (Pf : Profile) (claims : Array (Array Goldilocks)) : Bool :=
  decide (1 ≤ Pf.bounds.shards) && decide (claims.size ≤ Pf.bounds.claims) &&
    claims.all (fun c => decide (c.size ≤ Pf.bounds.len)) &&
    (!Pf.rejectInactivePreprocessed ||
      (List.range sys.circuits.size).all fun ci =>
        active.getD ci false || !Admissible.hasFixed sys ci)

/-- `2 ^ 64`. -/
def cap64 : Nat := 18446744073709551616

/-- The wire bounds of a key for the bound `N`. -/
def wireB (N : Nat) : Bool :=
  decide ((N + 1) * (sys.fri.numQueries + 1) < cap64) && decide (active.size < cap64) &&
    decide (ld.size < cap64) && ld.all (fun d => decide (d < 256)) &&
    decide ((sched sys active ld).length < cap64) &&
    (sched sys active ld).all (fun a => decide (a < 64))

/-- Every nested size is at most `N`. -/
def nestSizesB (N : Nat) (x : Array (Array Nat)) : Bool :=
  decide (x.size ≤ N) && x.all fun y => decide (y.size ≤ N) && y.all fun z => decide (z ≤ N)

/-- Every nested length is at most `N`. -/
def nestB (N : Nat) (x : Array (Array (Array GoldilocksExt3))) : Bool :=
  nestSizesB N (x.map (·.map Array.size))

/-- Every batch of the claim shape has at most `N` matrices, of width and log height at most
`N`. -/
def shapeBoundB (lb N : Nat) (shape : ClaimShape) : Bool :=
  shape.all fun l => decide (l.length ≤ N) &&
    l.all fun m => decide (m.width ≤ N) && decide (m.logDegree + lb ≤ N)

/-- Every length is at most `N`: the first domain, the claim shape, the `P + 1` sums, the opened
values and the `D` coefficients of the final polynomial. -/
def boundsB (N P D : Nat) (o : OpenedB) : Bool :=
  decide (logMax sys active ld ≤ N) &&
    shapeBoundB sys.fri.logBlowup N (claimShapeB sys active ld o) &&
    decide (P + 1 ≤ N) && nestB N o.q && nestB N o.pp && nestB N o.s1 && nestB N o.s2 &&
    decide (D ≤ N)

/-- **The runnable key conditions of completeness**, for the profile `Pf`, the claims, the
hiding parameters `hp`, the widths `W1, W2, W3, Wr`, `P + 1` published sums, `D` final
coefficients, the bound `N` and opened values of reference `o`. -/
def completeKeyB (Pf : Profile) (claims : Array (Array Goldilocks)) (hp : HidingParams)
    (W1 W2 W3 Wr : Nat → Nat) (P D N : Nat) (o : OpenedB) : Bool :=
  singleChecksB sys active Pf claims && wireB sys active ld N &&
    shapeB sys active ld hp (P + 1) o && capB sys active ld o &&
    widthsB sys active ld o W1 W2 W3 && nonemptyB sys active ld &&
    roundWidthsB sys active ld Wr && paramsB sys active ld D &&
    boundsB sys active ld N P D o

/-- The opened values of a proof. -/
def openedOf (p : ZkShardProof) : OpenedB :=
  ⟨p.quotientOpened, p.preprocessedOpened, p.stage1Opened, p.stage2Opened⟩

/-- The width of matrix `j` of group `x`: the size of its first row. -/
def rowWidth (x : Array (Array (Array GoldilocksExt3))) (j : Nat) : Nat :=
  ((x.getD j #[]).getD 0 #[]).size

/-- The largest length of a proof's key, heights and opened values, plus one. -/
def boundOf (sys : System Goldilocks Digest) (p : ZkShardProof) (D : Nat) : Nat :=
  let ns := [logMax sys p.active p.logDegrees, D, p.intermediateAccumulators.size] ++
    ([p.quotientOpened, p.preprocessedOpened, p.stage1Opened, p.stage2Opened].flatMap fun x =>
      x.size :: (x.toList.flatMap fun y => y.size :: y.toList.map Array.size)) ++
    ((logDegs sys p.active p.logDegrees).map List.length)
  ns.foldr max 0 + 1

/-- `completeKeyB` on a hiding key, its claims and a single proof, if all decode, at the profile
`Pf`: the widths of the input batches and the opened values of reference are those of the
proof, the rounds have widths `2 ^ a_i`, `P + 1` is the number of published sums, the final
polynomial has the length of the key's parameters and `N` is `boundOf`. -/
def completeKeyBytes (Pf : Profile) (vk claimsBytes proof : ByteArray) : Bool :=
  match decodeZkKey vk, decodeClaims claimsBytes, decodeZkSingle proof with
  | some k, some cl, some p =>
    match k.toSystem with
    | some sys =>
      let D := sys.fri.finalPolyLen
      completeKeyB sys p.active p.logDegrees Pf cl k.hidingParams (rowWidth p.stage1Opened)
        (rowWidth p.stage2Opened) (rowWidth p.quotientOpened)
        (fun i => 2 ^ (sched sys p.active p.logDegrees).getD i 1)
        (p.intermediateAccumulators.size - 1) D (boundOf sys p D) (openedOf p)
    | none => false
  | _, _, _ => false

end Cryptix.CertiFRI.P3.ZkCompleteChecks
