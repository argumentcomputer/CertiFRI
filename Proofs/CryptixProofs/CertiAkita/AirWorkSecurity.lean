import CryptixProofs.CertiAkita.AirWorkRate
import CryptixProofs.CertiAkita.AirComposition
import CryptixProofs.CertiAkita.QueryFilter

/-!
# Selective work in the sequential QROM experiment

A raw answer is recorded before the work test. Only the AIR branch
applies the stricter test. The opening callback sees the exact derived
request and draws from the same raw oracle on its own tagged keys.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir.Work

open Sequence Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical
set_option exponentiation.threshold 512

variable {n : ℕ} {X W : Type}

def gate : Domain n X → Digest64 → Digest64 := Sum.elim filter (fun _ => id)
def gated (H : Tape n X) : Tape n X := fun k => gate k (H k)
def coins (H : Oracle n) : Oracle n := fun k => filter k (H k)

theorem raw_coins : coins (raw (n := n)) = challenge := rfl

variable (B : Backend X) (ref : Reference) (other : Marks X) (f : W → Frame)
  (extract : W → Tape n X → Request → Option Trace)
  (related : W → Request → Trace → Prop)

theorem program_exact (a : Frame) (H : Tape n X) :
    (reanswer gate (Sequence.program B a n)).run H =
      verifyWith (coins (H ∘ Sum.inl)) a.ctx a.cm a.pre a.opening (check B (H ∘ Sum.inr)) := by
  rw [reanswer_run,Sequence.program_run]
  rfl

theorem joint_rate (p : AirBudget n 5)
    (freq : ∀ x, FractionLE (other x) (p.openingRate / 2^268)) (k : Domain n X) :
    FractionLE (fun d => marks ref other k (gate k d)) (p.rate / 2^268) := by
  cases k with
  | inl k =>
    refine (selected_rate ref k).mono_right ?_
    have le : (5:ℝ) ≤ p.rate := by exact_mod_cast Nat.le_max_left 5 p.openingRate
    gcongr
  | inr k =>
    refine (freq k).mono_right ?_
    have le : (p.openingRate : ℝ) ≤ p.rate :=
      Nat.cast_le.mpr (Nat.le_max_right 5 p.openingRate)
    gcongr

variable [Fintype X] [DecidableEq X] [Fintype W]
  (p : AirBudget n 5)
  (cost : ∀ cm r b, (B cm r b).QueryBound p.openingQueries)
  (freq : ∀ k, FractionLE (other k) (p.openingRate / 2^268))
  (A : Qrom.Prover (Domain n X) Digest64 W) (Q : ℕ)

include cost freq

theorem recording :
    Qrom.probability A Qrom.xor Q (fun w H => Encounter B ref other f w (gated H)) ≤
      AirBudget.amount (p.information Q) := by
  have h := Qrom.trace_bound (fun w => reanswer gate (Sequence.program B (f w) n))
    (fun k d => marks ref other k (gate k d)) (joint_rate ref other p freq)
    (by positivity) A Qrom.xor (.inl (Key.blank n)) Digest64.zero Qrom.xor_blank Q p.verifier
    (fun w H => Encounter B ref other f w (gated H))
    (fun w => reanswer_cost _ _ (Sequence.program_cost B (f w) p cost))
    (by
      rintro w H ⟨k,d,mem,hit⟩
      obtain ⟨y,hy,e⟩ := reanswer_mem H gate _ mem
      exact ⟨k,y,hy,e.symm ▸ hit⟩)
  rw [AirBudget.information_eq]
  simpa only [AirBudget.count, Qrom.digest_card, Nat.cast_pow, Nat.cast_ofNat] using h

/-- The computational term has no extra branch for the stricter work
predicate. Rejected answers in the two domains are counted by replay. -/
theorem reduction :
    Qrom.probability A Qrom.xor Q (fun w H => Failed B f extract related w (gated H)) ≤
      Qrom.probability A Qrom.xor Q (fun w H =>
        Residual B ref other f extract related w (gated H)) +
      AirBudget.amount (p.information Q) := by
  exact (Qrom.probability_split A Qrom.xor Q _ _ _
    (fun w H => decompose B ref other f extract related w (gated H))).trans
    (add_le_add le_rfl (recording B ref other f p cost freq A Q))

theorem checked_bound {ticks : ℕ} (ok : p.check Q ticks = true)
    (authentication : Qrom.probability A Qrom.xor Q (fun w H =>
      Residual B ref other f extract related w (gated H)) ≤ AirBudget.amount ticks) :
    Qrom.probability A Qrom.xor Q (fun w H => Failed B f extract related w (gated H)) ≤
      p.curve Q ∧ p.curve Q ≤ 1 / 2^128 :=
  ⟨(reduction B ref other f extract related p cost freq A Q).trans
    ((add_le_add authentication le_rfl).trans (p.checked ok)), p.useful ok⟩

omit cost freq [Fintype X] [DecidableEq X] in
/-- The unextended key space suffices when the opening makes no oracle
queries, in particular when verifying a disclosed grid. -/
theorem prefix_bound (ctx : OuterGkr.Context) (cm : Commitment) (t : Trace)
    (pre : W → ByteArray) (a : Qrom.Prover (Key n) Digest64 W) (q : ℕ) :
    Qrom.probability a Qrom.xor q (fun w H => Miss n ctx cm t (pre w) (coins H)) ≤
      AirBudget.amount ((⟨0,0⟩ : AirBudget n 5).information q) := by
  have h := Qrom.trace_bound (fun w => reanswer filter (OuterAir.program n ctx cm (pre w)))
    (fun k d => mark (bindTrace n ctx cm) t k (filter k d))
    (mark_rate (bindTrace n ctx cm) t) (by positivity)
    a Qrom.xor (Key.blank n) Digest64.zero Qrom.xor_blank q (queries n)
    (fun w H => Miss n ctx cm t (pre w) (coins H))
    (fun _ => reanswer_cost _ _ (OuterAir.program_cost ..))
    (by
      intro w H miss
      obtain ⟨k,d,mem,hit⟩ := miss_mark miss
      obtain ⟨y,hy,e⟩ := reanswer_mem H filter _ mem
      exact ⟨k,y,hy,e.symm ▸ hit⟩)
  rw [AirBudget.information_eq]
  simpa only [AirBudget.count, AirBudget.verifier, AirBudget.rate,
    Nat.add_zero, Nat.max_zero, Qrom.digest_card, Nat.cast_pow, Nat.cast_ofNat] using h

end Cryptix.CertiAkita.OuterAir.Work
