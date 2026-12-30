import CryptixProofs.CertiWHIR.Theory.WhirMCA
import CryptixTest.CertiAkita.WhirCandidates

/-!
# CertiAkita research checks

Run `lake env lean -DwarningAsError=true ../scripts/CheckAkitaQrom.lean`
from Proofs after building the WHIR theory and the CertiAkita tests.
These checks cover arithmetic and hypotheses. They make no claim about
Akita knowledge soundness or the privacy of a complete proof.
-/

namespace CertiAkitaResearch

open Cryptix.CertiWHIR CryptixTest.CertiAkita.WhirCandidates

/-- If a *joint* round-by-round game and the recording bridge both apply,
reserve half the quadratic target for all other losses. Use T = 2^128,
T^4 = 2^512 and the existing sufficient flip budget 3 / (128 * T^2).
This inequality does not establish either game reduction. -/
theorem informationBudget {T N Nv ε : ℝ} (hT : 256 ≤ T)
    (hN : 1 ≤ N) (hNT : N ≤ T) (hv : Nv ≤ N) (he : ε ≤ 3 / (128 * T^2)) :
    16 * N^2 * ε + 16 * N^3 / T^4 + 2 * Nv / T^4 ≤ (N / T)^2 / 2 := by
  have tp : 0 < T := by linarith
  have np : 0 < N := by linarith
  have hsq : 256 * T ≤ T^2 := by nlinarith
  have hn2 : N ≤ N^2 := by nlinarith
  have lim : 256 * N ≤ T^2 := by linarith
  have h1 : 16 * N^2 * ε ≤ 3 / 8 * (N / T)^2 := by
    calc
      _ ≤ 16 * N^2 * (3 / (128 * T^2)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by field_simp; ring
  have h2 : 16 * N^3 / T^4 ≤ (N / T)^2 / 16 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left lim (sq_nonneg N)]
  have h3 : 2 * Nv / T^4 ≤ (N / T)^2 / 16 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left lim (sq_nonneg N),
      mul_le_mul_of_nonneg_left hN (sq_nonneg N)]
  linarith

/-- Specialize the accounting bound to a 512-bit digest space. N includes
the honest verifier's queries. The other half of the budget remains open. -/
theorem informationBudget128 {N Nv ε : ℝ} (hN : 1 ≤ N)
    (hNT : N ≤ 2^128) (hv : Nv ≤ N) (he : ε ≤ 3 / (128 * (2^128)^2)) :
    16 * N^2 * ε + 16 * N^3 / (2^128)^4 + 2 * Nv / (2^128)^4 ≤
      (N / 2^128)^2 / 2 :=
  informationBudget (by norm_num) hN hNT hv he

/-- Interpret the same slack and root brackets with the proof-side checker. -/
def liftRound (r : WhirRoundCert) : WhirMCA.WhirRoundCert :=
  ⟨⟨r.kappa, r.logInvRate, r.slackNum, r.sqrtNum⟩, r.numQueries, r.queryPowBits⟩

def ladder (c : WhirParamCert) : WhirMCA.WhirLadderCert :=
  let p := c.params.activeParams
  ⟨p.logNumRows, p.logBlowup0, p.foldingFactor, p.domainShrink, p.logFinalPolyLen,
    p.oodSamples, p.queryPowBits, c.rounds.map liftRound⟩

def checkLadder (l : WhirMCA.WhirLadderCert) : Bool :=
  match l.rounds with
  | [] => false
  | r :: _ => decide (1 ≤ l.oodSamples ∧ r.step0OK259) &&
    l.rounds.all (fun t => decide (t.qpow = l.qpow ∧ t.QromOK ∧
      t.subFoldOK259 1 ∧ t.subFoldOK259 2 ∧ t.subFoldOK259 3 ∧ t.oodShiftOK259))

theorem checkLadder_iff (l : WhirMCA.WhirLadderCert) :
    checkLadder l = true ↔ l.FullQrom259OK := by
  unfold checkLadder WhirMCA.WhirLadderCert.FullQrom259OK
  cases l.rounds <;> simp [and_assoc]

/-- Two of the additional side conditions in WhirQromGenCtx.OK. -/
def checkQueryBudget (c : WhirParamCert) : Bool :=
  let p := c.params.activeParams
  p.queries.all (fun k => k + 60 ≤ 192) &&
  decide ((p.queries.zipIdx.map fun (k, i) => k * (2*p.roundLeaves i + 2)).sum ≤ 31000)

/-- Keep the original executable grid visible. The full ladder uses
stronger inequalities than the root-package parameter check. -/
def initial := candidates28 ++ [m22b3, m22b4, m22b5, hop4V7JCert .zk]

#guard initial.map checkQueryBudget ==
  [false, true, true, false, true, true, false, true, true, true]
#guard initial.map (fun c => checkLadder (ladder c)) ==
  [true, true, true, false, false, false, false, false, false, true]

/-- Research candidates only. Retain field, geometry, square-root brackets,
and error targets. Update the dyadic slack and the exact query counts. -/
private def revise (p : WhirParamCert) (powBits : Nat) (qs slack : List Nat) : WhirParamCert :=
  { params := { p.params with queries := qs, queryPowBits := powBits }
    rounds := List.zipWith (fun r (t, e) =>
      { r with slackNum := e, numQueries := t, queryPowBits := powBits }) p.rounds (qs.zip slack) }

def revised : List WhirParamCert :=
  let s4 := [86379, 29289, 18543, 13856, 9194]
  let s5 := [82266, 27958, 17802, 13856, 9194]
  [m20b4, m20b5,
   revise m22b4 28 [123, 80, 60, 48, 40] s4,
   revise m22b5 28 [99, 69, 53, 44, 38] s5,
   revise m22b4 32 [121, 78, 59, 47, 40] s4,
   revise m22b5 32 [97, 67, 53, 43, 37] s5]

def meetsChecks (c : WhirParamCert) : Bool :=
  c.checkOK && checkQueryBudget c && checkLadder (ladder c)

theorem revised_checked : revised.length = 6 ∧ revised.all meetsChecks = true := by decide +kernel

theorem revised_full {p : WhirParamCert} (h : p ∈ revised) :
    p.checkOK = true ∧ checkQueryBudget p = true ∧ (ladder p).FullQrom259OK := by
  have ok := List.all_eq_true.mp revised_checked.2 p h
  simpa only [meetsChecks, Bool.and_eq_true, checkLadder_iff, and_assoc] using ok

/-- For a uniform unfiltered signed shell, compare the cardinality to
the integer cutoff before any floating-point rounding. -/
theorem shell_thresholds :
    (5 : ℕ)^64 < 2^256 ∧
    2^264 ≤ (256 : ℕ).choose 63 * 2^63 ∧
    (256 : ℕ).choose 63 * 2^63 < 2^265 ∧
    2^265 ≤ (512 : ℕ).choose 46 * 2^46 ∧
    2^265 ≤ (1024 : ℕ).choose 38 * 2^38 ∧
    2^265 ≤ (2048 : ℕ).choose 32 * 2^32 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- These two budgets are different even with just two branch factors. -/
theorem fork_count_example : (2 : ℕ)^12 < (1+64)^2 := by decide

/-- Classical checkpoint count (197) for two nonterminal levels of width
64 each. This counts branches, without any quantum runtime assertion. -/
theorem twoFoldCheckpoint (terminalBlocks applicationCheckpoint : ℕ) :
    2 ^ (2 + applicationCheckpoint) * (1 + terminalBlocks) * ((1 + 64) * (1 + 64)) =
      16900 * 2 ^ applicationCheckpoint * (1 + terminalBlocks) := by
  rw [Nat.pow_add]
  ring

/-- info: 'CertiAkitaResearch.informationBudget128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms informationBudget128
/-- info: 'CertiAkitaResearch.revised_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms revised_full
/-- info: 'CertiAkitaResearch.shell_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shell_thresholds
/-- info: 'CertiAkitaResearch.twoFoldCheckpoint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms twoFoldCheckpoint

end CertiAkitaResearch
