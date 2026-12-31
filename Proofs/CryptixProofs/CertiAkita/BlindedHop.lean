import CryptixProofs.CertiWHIR.Qrom.WhirQrom

/-!
# WHIR parameters for the single blinded hop before CertiAkita

The 22-variable source uses the revised five-round candidate from
`scripts/CheckAkitaQrom.lean`. MSB blinding adds one variable to the
active polynomial and to the terminal. The round certificates and the
verifier context below are derived from the same executable record.
This is a separate experiment from the deployed hop.
-/

namespace Cryptix.CertiAkita.BlindedHop

open Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
  Cryptix.CertiFRI.P3

def cert : WhirParamCert where
  params :=
    { logNumRows := 22, numCols := 20, logBlowup0 := 4, foldingFactor := 3,
      domainShrink := 1, logFinalPolyLen := 7, oodSamples := 2, queryPowBits := 28,
      zkSaltBytes := 64, queries := [123, 80, 60, 48, 40], mode := .zk, capHeight := 0 }
  rounds := [
    ⟨23, 4, 86379, 274877890559, 123, 28, 259, 7, 8⟩,
    ⟨20, 6, 29289, 137438887935, 80, 28, 259, 7, 8⟩,
    ⟨17, 8, 18543, 68719214591, 60, 28, 259, 7, 8⟩,
    ⟨14, 10, 13856, 34358689775, 48, 28, 259, 7, 8⟩,
    ⟨11, 12, 9194, 17175674367, 40, 28, 259, 7, 8⟩]

def ladder := toMcaLadderCert cert

def context (point targets : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨cert.params, ladder.rounds, point, targets⟩

theorem check : cert.checkOK = true := by decide +kernel

theorem geometry :
    let p := cert.params
    p.mode = .zk ∧ p.shapeValid = true ∧ p.zkSaltBytes = 64 ∧ p.numCols = 20 ∧
    p.logNumRows = 22 ∧ p.logBlowup0 = 4 ∧ p.queryPowBits = 28 ∧
    p.queries = [123,80,60,48,40] ∧ p.queries.sum = 351 ∧
    p.activeParams.logNumRows = 23 ∧ p.activeParams.logFinalPolyLen = 8 ∧
    p.activeParams.roundDomain 0 = 27 ∧ p.activeParams.roundLeaves 0 = 24 ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor + 1 = 985 ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor + 5 * (p.oodSamples+2) = 1004 ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor = 2 * 492 ∧
    cert.rounds.map (·.slackNum) = [86379,29289,18543,13856,9194] := by
  decide +kernel

/-- The revised parameters have their own transcript, despite sharing the
WHIR ZK header with the previous profile. -/
theorem separate_header :
    cert.params.encodeSeedHeader ≠ (hop4V7JParams .zk).encodeSeedHeader := by
  decide +kernel

theorem query_budget :
    let p := cert.params.activeParams
    (∀ k ∈ p.queries, k + 60 ≤ 192) ∧
    (p.queries.zipIdx.map fun (k,i) => k * p.roundLeaves i).sum = 7920 ∧
    (p.queries.zipIdx.map fun (k,i) => k * (2*p.roundLeaves i+2)).sum = 16542 ∧
    16542 ≤ 31000 := by
  decide +kernel

/-- The proof-side checker includes the intermediate folds and the
OOD shift check, beyond the executable parameter check. -/
theorem full_ladder : ladder.FullQrom259OK := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro rc0 rest h
    injection h with h1 _
    subst h1
    decide +kernel
  · intro r hr
    simp only [ladder,toMcaLadderCert,cert,List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem profile_ok : (context #[] #[]).OK := by
  constructor <;> decide +kernel

/-- Every consistency and query bound is independent of the public
inputs. The executable verifier checks their lengths separately. -/
theorem context_ok (point targets : Array GoldilocksExt5) : (context point targets).OK := by
  have h := profile_ok
  exact {
    numCols20 := h.numCols20, foldK3 := h.foldK3, ood2 := h.ood2,
    numRoundsGe2 := h.numRoundsGe2, numRoundsLe6 := h.numRoundsLe6,
    rcsLen := h.rcsLen, shapeOk := h.shapeOk, flnPos := h.flnPos, flnLe9 := h.flnLe9,
    m0EqAct := h.m0EqAct, qEq := h.qEq, qPos := h.qPos, qBound := h.qBound,
    qpowPos := h.qpowPos, qpowLt := h.qpowLt, qpowEq := h.qpowEq, domEq := h.domEq,
    domLe32 := h.domLe32, nEq := h.nEq, dEq := h.dEq, κGe3 := h.κGe3,
    qTotalBound := h.qTotalBound, step0Ok259 := h.step0Ok259, rcQromOk := h.rcQromOk,
    sub1Ok259 := h.sub1Ok259, sub2Ok259 := h.sub2Ok259, sub3Ok259 := h.sub3Ok259,
    oodShiftOk259 := h.oodShiftOk259 }

end Cryptix.CertiAkita.BlindedHop
