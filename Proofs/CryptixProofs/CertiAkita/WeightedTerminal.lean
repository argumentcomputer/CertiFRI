import CryptixProofs.CertiAkita.WeightedExecutionRecorded
import CryptixProofs.CertiAkita.WeightedExecutionWeight
import CryptixProofs.CertiAkita.WeightedStepsReplay

/-!
# The eight terminal WHIR sum-check draws at M22

The previous WHIR round supplies the state at absorption 31. Each
subsequent message consumes two field elements and one fresh XOF
buffer. For an already fixed input, a mark means the scan failed or a
false sum became true after folding. No list of competing polynomials
is needed here because the terminal residual is disclosed.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Terminal

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiFRI.Oracle Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.Exec.Refines

/-- The preceding rounds must reconstruct a state from the database
at the end of the last sampled opening. -/
abbrev Seed := Table → Digest64 → Option (TermScState 8)

def Correct {m : ℕ} (s : TermScState m) := s.claim = whirClaimSum s.wt s.poly

def Bad {m : ℕ} (s : TermScState (m+1)) (a b : EF) (y : WhirQromY) : Prop :=
  match xofScanExt5 (wordsOf y) 0 with
  | none => True
  | some (_,α) =>
    scStepBad ({0} : Finset Fp5Model[X]) (fun _ => s.poly) s.wt s.claim
      a.toModel b.toModel α.toModel

theorem scan_rate :
    FractionLE (fun y => xofScanExt5 (wordsOf y) 0 = none) (5/(2:ℝ)^384) := by
  have h := fractionLE_whirQromY_abs_ext5 (FractionLE.false (β := Fp5Model))
  rw [zero_add] at h
  refine h.mono_left ?_
  intro y none
  unfold wordsOf at none
  rw [none]
  trivial

theorem raw_rate {m : ℕ} (s : TermScState (m+1)) (a b : EF) :
    FractionLE (Bad s a b) (2/(Fintype.card Fp5Model : ℝ) + 5/(2:ℝ)^384) := by
  have bound := fractionLE_scStepBad (L := {0}) (Lmax := 1) (by simp) (fun _ => s.poly) s.wt
    s.claim a.toModel b.toModel
  simp only [Nat.mul_one,Nat.cast_ofNat] at bound
  unfold Bad wordsOf
  exact fractionLE_whirQromY_abs_ext5 bound

set_option exponentiation.threshold 384 in
theorem rate {m : ℕ} (s : TermScState (m+1)) (a b : EF) :
    FractionLE (Bad s a b) (1/(2:ℝ)^318) := by
  refine (raw_rate s a b).mono_right ?_
  rw [Fp5Model.card_fp5Model]
  norm_num [Goldilocks.order]

theorem step_back {m : ℕ} {s : TermScState (m+1)} {a b α : EF}
    {y : WhirQromY} {O : WhirHashOracle} {t u : V7Challenger}
    (aligned : XofStreamAligned O (wordsOf y) (chFlushWith O t) 0)
    (run : sampleChallengeExt5With O t = some (u,α)) (clean : ¬Bad s a b y) :
    (∃ n, xofScanExt5 (wordsOf y) 0 = some (n,α)) ∧
      (Correct (termScStepOpt s a b α) → Correct s) := by
  unfold Bad at clean
  cases scan : xofScanExt5 (wordsOf y) 0 with
  | none => rw [scan] at clean; exact False.elim (clean trivial)
  | some p =>
    obtain ⟨n,x⟩ := p
    have eq := (sampleChallengeExt5With_eq_of_aligned_some aligned scan run).1
    subst x
    rw [scan] at clean
    refine ⟨⟨n,rfl⟩,?_⟩
    intro next
    by_contra wrong
    exact clean ⟨0,Finset.mem_singleton_self _,wrong,next⟩

/-- An input to terminal step j, with the dependent length normalized
to one plus the remaining number of coordinates. -/
def before (j : Fin 8) (s : TermScState (8-j.val)) : TermScState (8-(j.val+1)+1) :=
  castTermScState (by omega) s

theorem before_correct (j : Fin 8) (s : TermScState (8-j.val)) :
    Correct (before j s) ↔ Correct s := by
  unfold Correct before
  rw [castTermScState_claim,whirClaimSum_castTerm]

/-- Read the previous state and previous messages only. On lookup
failure the corresponding test is absent. -/
def read (start : Seed) (D : Table) : (j : ℕ) → Digest64 → Option (TermScState (8-j))
  | 0, st => start D st
  | j+1, st =>
    if hj : j < 8 then do
      let (r,prev,bytes,y) ← dbAbsorbInfo D st
      if r != (32+j).toUInt64 then failure
      let s ← read start D j prev
      let (a,b) ← Steps.message D bytes
      let (_,α) ← xofScanExt5 (wordsOf y) 0
      return termScStepOpt (before ⟨j,hj⟩ s) a b α
    else none

def round (j : Fin 8) : UInt64 := 31 + (j.val+1).toUInt64

theorem rounds :
    (∀ j, round j = (32+j.val).toUInt64) ∧
    (∀ j, round j = 31 + j.val.toUInt64 + 1) ∧
    (∀ j, isWhirAbsSqzRoundFor 5 (round j) = true) := by
  decide +kernel

def decodeKey (x : WhirQromX) : Option (Fin 8 × Digest64 × ByteArray) := do
  let (r,s,b) ← absorbKeyInfoOfOpt (some x)
  if h : 32 ≤ r.toNat ∧ r.toNat < 40 then some (⟨r.toNat-32,by omega⟩,s,b) else none

theorem decode_key (j : Fin 8) (s d : Digest64) :
    decodeKey (absorb1Key (round j) s d) = some (j,s,digest64Bytes d) := by
  have data : absorbKeyInfoOfOpt (some (absorb1Key (round j) s d)) =
      some (round j,s,digest64Bytes d) := by
    simp only [absorb1Key,absorbKeyInfoOfOpt,beq_self_eq_true,ite_true,
      BoundedBytes.toByteArray_ofByteArray,decodeAbsorbMsg_absorbMsg]
  rw [decodeKey,data,Steps.some_do]
  fin_cases j <;> rfl

structure Target where
  j : Fin 8
  prior : TermScState (8-j.val)
  a : EF
  b : EF

def target (start : Seed) (D : Table) (x : WhirQromX) : Option Target := do
  let (j,st,bytes) ← decodeKey x
  let s ← read start D j.val st
  let (a,b) ← Steps.message D bytes
  return ⟨j,s,a,b⟩

def mark (start : Seed) : Test := fun D x y =>
  ∃ t, target start D x = some t ∧ Bad (before t.j t.prior) t.a t.b y

theorem mark_rate (start : Seed) (D : Table) (x : WhirQromX) :
    FractionLE (mark start D x) (1/(2:ℝ)^318) := by
  cases get : target start D x with
  | none =>
    refine (FractionLE.false.mono_right (by positivity : (0:ℝ) ≤ 1/2^318)).mono_left ?_
    rintro _ ⟨_,h,_⟩
    rw [get] at h
    cases h
  | some t =>
    apply (rate (before t.j t.prior) t.a t.b).mono_left
    rintro y ⟨v,h,bad⟩
    cases get.symm.trans h
    exact bad

end Cryptix.CertiAkita.BlindedHop.Weighted.Terminal
