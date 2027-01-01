import Cryptix.CertiFRI.P3.V7Transcript

/-!
# Protocol `v7-128` / `v7-128-zk` `CDHZ25` Parameter Lock & Budget Policy

Mirrors `multi_stark::p3_adapter::domain_blake2b`, `multi_stark::p3_adapter::v7_zk`,
and `Ix.Cert.V7.Params` bit-for-bit:
* Goldilocks degree-5 (`X^5 - 3`) and degree-6 (`X^6 - 7`) extensions
* `BLAKE2b-512` 64-byte digests & 64-byte keyed ZK salts
* `CDHZ25` contractive inner `(3, 187, mla=4, lfp=8)` / `(4, 142, mla=4, lfp=8)` and EP-1 `(4, 136, mla=3, lfp=8)` (`qpow = 28`)
* `num_shards (Fp^5) <= 4,096`
* `fixed_outer_shape = true` for `v7-128-zk`
-/

namespace Cryptix.CertiFRI.P3.V7

structure Cdhz25Params where
  logBlowup : Nat
  numQueries : Nat
  commitPowBits : Nat
  queryPowBits : Nat
  maxLogArity : Nat
  logFinalPolyLen : Nat
  capHeight : Nat
  deriving DecidableEq, Repr, Inhabited

def innerLb3Params : Cdhz25Params :=
  { logBlowup := 3, numQueries := 187, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 4, logFinalPolyLen := 8, capHeight := 0 }

def innerLb4Params : Cdhz25Params :=
  { logBlowup := 4, numQueries := 142, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 4, logFinalPolyLen := 8, capHeight := 0 }

def ep1Lb4Params : Cdhz25Params :=
  { logBlowup := 4, numQueries := 136, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 3, logFinalPolyLen := 8, capHeight := 0 }

def maxBatchShardsFp5 : Nat := 4096
def zkLeafSaltBytes : Nat := 64
def zkFixedOuterShape : Bool := true

def meetsCdhz25Floor (p : Cdhz25Params) : Bool :=
  p.capHeight == 0 &&
  p.commitPowBits == 0 &&
  p.queryPowBits == 28 &&
  p.logFinalPolyLen == 8 &&
  ((p.logBlowup == 3 && (p.maxLogArity == 3 || p.maxLogArity == 4) && p.numQueries >= 187) ||
   (p.logBlowup == 4 && (p.maxLogArity == 3 || p.maxLogArity == 4) && p.numQueries >= 142) ||
   (p.logBlowup == 4 && p.maxLogArity == 3 && p.numQueries == 136))

/-- The single-shard EP1 exception uses exactly 136 queries.
Larger inner batches with blowup log four start at 142. -/
theorem ep1_query_boundary :
    meetsCdhz25Floor ep1Lb4Params = true ∧
    meetsCdhz25Floor { ep1Lb4Params with numQueries := 135 } = false ∧
    meetsCdhz25Floor { ep1Lb4Params with numQueries := 137 } = false ∧
    meetsCdhz25Floor { ep1Lb4Params with numQueries := 141 } = false ∧
    meetsCdhz25Floor { ep1Lb4Params with numQueries := 142 } = true ∧
    meetsCdhz25Floor { innerLb3Params with maxLogArity := 1, logFinalPolyLen := 0 } = false := by
  decide

theorem locked_cdhz25_ok :
    meetsCdhz25Floor innerLb3Params = true ∧
    meetsCdhz25Floor innerLb4Params = true ∧
    meetsCdhz25Floor ep1Lb4Params = true := by
  exact ⟨rfl, rfl, rfl⟩

/-- Additive `v7` `lb=2` inner Johnson preset (`q=280, qpow=28, mla=1, lfp=0, cap=0`)
for `<1.5x` inner prover cost (mechanized soundness target in `CryptixProofs.CertiWHIR`). -/
def innerLb2JohnsonParams : Cdhz25Params :=
  { logBlowup := 2, numQueries := 280, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 1, logFinalPolyLen := 0, capHeight := 0 }

/-- Additive `v7` `lb=2` inner `m=16` Johnson preset (`q=245, qpow=28, mla=1, lfp=0, cap=0`). -/
def innerLb2M16Params : Cdhz25Params :=
  { logBlowup := 2, numQueries := 245, commitPowBits := 0, queryPowBits := 28,
    maxLogArity := 1, logFinalPolyLen := 0, capHeight := 0 }

def meetsV7InnerLb2JohnsonFloor (p : Cdhz25Params) : Bool :=
  p.capHeight == 0 &&
  p.commitPowBits == 0 &&
  p.queryPowBits == 28 &&
  p.logBlowup == 2 &&
  p.maxLogArity == 1 &&
  p.logFinalPolyLen == 0 &&
  p.numQueries >= 280

def meetsV7InnerLb2M16Floor (p : Cdhz25Params) : Bool :=
  p.capHeight == 0 &&
  p.commitPowBits == 0 &&
  p.queryPowBits == 28 &&
  p.logBlowup == 2 &&
  p.maxLogArity == 1 &&
  p.logFinalPolyLen == 0 &&
  p.numQueries >= 245

theorem locked_v7_inner_lb2_ok :
    meetsV7InnerLb2JohnsonFloor innerLb2JohnsonParams = true ∧
    meetsV7InnerLb2M16Floor innerLb2M16Params = true := by
  exact ⟨rfl, rfl⟩

end Cryptix.CertiFRI.P3.V7
