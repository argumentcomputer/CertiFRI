import CryptixProofs.CertiAkita.AirSequence

/-!
# One recording bound through the opening verifier

The recovered table may depend on the final measured packet and the
entire oracle. Only the assignment used to mark queries is fixed first.
An accepted opening with no extracted trace, a different anchor assignment,
an unmet application relation or a false scalar is charged explicitly
unless the opening verifier encountered a marked answer.

This lemma accounts for verification. It does not give the extractor
quantum rewinding access or bound the work needed to implement it.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir.Sequence

open Fp128 OuterGkr Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open OracleReplay (trace)
open scoped Classical
set_option exponentiation.threshold 512

variable {X W : Type} {n : ℕ}

abbrev Marks (X : Type) := X → Digest64 → Prop

def marks (ref : Reference) (other : Marks X) : Marks (Domain n X) :=
  Sum.elim (selectedMark ref) other

theorem rate (ref : Reference) (other : Marks X) (p : AirBudget n 31)
    (rate : ∀ k, FractionLE (other k) (p.openingRate / 2^268)) (k : Domain n X) :
    FractionLE (marks ref other k) (p.rate / 2^268) := by
  cases k with
  | inl k =>
    refine (selected_rate ref k).mono_right ?_
    have h : (31 : ℝ) ≤ p.rate := by exact_mod_cast Nat.le_max_left 31 p.openingRate
    gcongr
  | inr k =>
    refine (rate k).mono_right ?_
    have h : (p.openingRate : ℝ) ≤ p.rate :=
      Nat.cast_le.mpr (Nat.le_max_right 31 p.openingRate)
    gcongr

variable (B : Backend X) (ref : Reference) (other : Marks X) (f : W → Frame)
  (extract : W → Tape n X → Request → Option Trace)
  (related : W → Request → Trace → Prop)

/-- The same output must satisfy the application relation and give the
scalar at the original derived point. -/
def Recovered (w : W) (H : Tape n X) (r : Request) (t : Trace) :=
  extract w H r = some t ∧ related w r t ∧ r.value = eval r.point (packed n t)

def Requested (w : W) (H : Tape n X) (r : Request) :=
  requestWith (H ∘ Sum.inl) (f w).ctx (f w).cm (f w).pre = some r

/-- Joint probability of acceptance without the required recovered trace. -/
def Failed (w : W) (H : Tape n X) : Prop :=
  accepts B (f w) H = true ∧
    ¬∃ r t, Requested f w H r ∧ Recovered extract related w H r t ∧
      Valid n (f w).ctx (f w).cm t (f w).pre

/-- This event refers only to authentication at the actual request.
It does not assume the gate equations or the rational identity. -/
def Residual (w : W) (H : Tape n X) : Prop :=
  ∃ r, Requested f w H r ∧
    (B (f w).cm r (f w).opening).run (H ∘ Sum.inr) = true ∧
    (∀ k d, (k,d) ∈ trace (H ∘ Sum.inr) (B (f w).cm r (f w).opening) → ¬other k d) ∧
    ¬∃ t, Recovered extract related w H r t ∧ Aligned ref n (f w).ctx (f w).cm t

def Encounter (w : W) (H : Tape n X) :=
  ∃ k d, (k,d) ∈ trace H (program B (f w) n) ∧ marks ref other k d

theorem decompose (w : W) (H : Tape n X)
    (h : Failed B f extract related w H) :
    Residual B ref other f extract related w H ∨ Encounter B ref other f w H := by
  obtain ⟨ok,failed⟩ := h
  obtain ⟨r,run,passed⟩ := (verify_iff ..).mp ok
  by_cases found : Encounter B ref other f w H
  · exact Or.inr found
  refine Or.inl ⟨r,run,passed,?_,?_⟩
  · intro k d mem bad
    apply found
    refine ⟨.inr k,d,?_,bad⟩
    rw [program_trace,run]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(k,d),mem,rfl⟩)
  · rintro ⟨t,got,fixed⟩
    have miss : Miss n (f w).ctx (f w).cm t (f w).pre (H ∘ Sum.inl) :=
      ⟨fun valid => failed ⟨r,t,run,got,valid⟩,r,run,got.2.2⟩
    obtain ⟨k,d,mem,bad⟩ := selected_hit fixed miss
    apply found
    refine ⟨.inl k,d,?_,bad⟩
    rw [program_trace]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(k,d),mem,rfl⟩)

variable [Fintype X] [Fintype W] [DecidableEq X]
  (p : AirBudget n 31)
  (cost : ∀ cm r b, (B cm r b).QueryBound p.openingQueries)
  (freq : ∀ k, FractionLE (other k) (p.openingRate / 2^268))
  (A : Qrom.Prover (Domain n X) Digest64 W) (Q : ℕ)

include cost freq

/-- One marked-query estimate, with a single final adversary unitary and
the sum of the prefix and opening verifier query budgets. -/
theorem recording :
    Qrom.probability A Qrom.xor Q (Encounter B ref other f) ≤
      AirBudget.amount (p.information Q) := by
  have h := Qrom.trace_bound (fun w => program B (f w) n) (marks ref other)
    (rate ref other p freq) (by positivity) A Qrom.xor (.inl (Key.blank n)) Digest64.zero
    Qrom.xor_blank Q p.verifier (Encounter B ref other f)
    (fun _ => program_cost B _ p cost) (fun _ _ h => h)
  rw [AirBudget.information_eq]
  simpa only [AirBudget.count, Qrom.digest_card, Nat.cast_pow, Nat.cast_ofNat] using h

theorem reduction :
    Qrom.probability A Qrom.xor Q (Failed B f extract related) ≤
      Qrom.probability A Qrom.xor Q (Residual B ref other f extract related) +
      AirBudget.amount (p.information Q) :=
  (Qrom.probability_split A Qrom.xor Q _ _ _ (decompose B ref other f extract related)).trans
    (add_le_add le_rfl (recording B ref other f p cost freq A Q))

theorem checked_bound {ticks : ℕ} (ok : p.check Q ticks = true)
    (authentication : Qrom.probability A Qrom.xor Q
      (Residual B ref other f extract related) ≤ AirBudget.amount ticks) :
    Qrom.probability A Qrom.xor Q (Failed B f extract related) ≤ p.curve Q ∧
      p.curve Q ≤ 1 / 2^128 :=
  ⟨(reduction B ref other f extract related p cost freq A Q).trans
    ((add_le_add authentication le_rfl).trans (p.checked ok)), p.useful ok⟩

end Cryptix.CertiAkita.OuterAir.Sequence
