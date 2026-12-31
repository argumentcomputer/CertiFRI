import CryptixProofs.CertiAkita.AirScope
import CryptixProofs.CertiAkita.AirSecurity

/-!
# Adaptive selection of the statement and committed grid

Assign two bus challenges and a trace to each anchor before the random
oracle is sampled. The measured prover may select the statement,
commitment, prefix and opening together. Charge both a mismatch with
that assignment and a false answer to the final opening request.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir

open OuterGkr Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical
set_option exponentiation.threshold 512

/-- The public bus itself may vary. Its entries affect the boundary, but
the committed leaf table depends only on α, β and the trace. -/
abbrev Reference := Digest64 → Fp128.Ext × Fp128.Ext × Trace

def Aligned (ref : Reference) (n : ℕ) (ctx : Context) (cm : Commitment) (t : Trace) : Prop :=
  let st := bindTrace n ctx cm
  ref st.anchor = (st.alpha,st.beta,t)

def selectedMark {n : ℕ} (ref : Reference) (k : Key n) :=
  let (a,b,t) := ref k.scope
  mark ⟨.zero,a,b,[]⟩ t k

theorem mark_uses_bus_coins {n : ℕ} (ctx : Context) (t : Trace) (k : Key n) :
    mark ⟨.zero,ctx.alpha,ctx.beta,[]⟩ t k = mark ctx t k := by
  cases k <;> rfl

theorem selected_rate {n : ℕ} (ref : Reference) (k : Key n) :
    FractionLE (selectedMark ref k) (31 / 2^268) := mark_rate ..

private theorem at_scope {n : ℕ} {ref : Reference} {st : Context} {t : Trace}
    {k : Key n} (scope : k.scope = st.anchor) (fixed : ref st.anchor = (st.alpha,st.beta,t)) :
    selectedMark ref k = mark st t k := by
  rw [selectedMark, scope, fixed]
  exact mark_uses_bus_coins st t k

theorem selected_hit {n : ℕ} {ref : Reference} {ctx : Context} {cm : Commitment}
    {t : Trace} {b : ByteArray} {H : Oracle n}
    (fixed : Aligned ref n ctx cm t) (miss : Miss n ctx cm t b H) :
    ∃ k d, (k,d) ∈ OracleReplay.trace H (program n ctx cm b) ∧ selectedMark ref k d := by
  obtain ⟨k,d,mem,m⟩ := miss_mark miss
  refine ⟨k,d,mem,?_⟩
  rw [at_scope (program_scope H ctx cm b mem) fixed]
  exact m

variable {W : Type} [Fintype W] (n : ℕ) (ref : Reference) (ctx : W → Context)
  (cm : W → Commitment) (t : W → Trace) (proof opening : W → ByteArray)
  (A : Qrom.Prover (Key n) Digest64 W) (Q : ℕ) (check : W → Oracle n → Check)

theorem adaptive_miss :
    Qrom.probability A Qrom.xor Q (fun w H =>
      Aligned ref n (ctx w) (cm w) (t w) ∧ Miss n (ctx w) (cm w) (t w) (proof w) H) ≤
      (((Q+1+queries n : ℕ) : ℝ) / 2^128)^2 / 8 := by
  have h := Qrom.trace_bound (fun w => program n (ctx w) (cm w) (proof w))
    (selectedMark ref) (selected_rate ref) (by positivity) A Qrom.xor (Key.blank n)
    Digest64.zero Qrom.xor_blank Q (queries n) (fun w H =>
      Aligned ref n (ctx w) (cm w) (t w) ∧ Miss n (ctx w) (cm w) (t w) (proof w) H)
    (fun _ => program_cost ..) (fun _ _ e => selected_hit e.1 e.2)
  simp only [Qrom.digest_card, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.trans (budget ..)

/-- Both residuals refer to the actual accepted packet. The anchor
assignment need not be computationally extractable in this theorem.
A deployment must justify that link and the opening security separately. -/
theorem adaptive_reduction :
    Qrom.probability A Qrom.xor Q (fun w H =>
      ¬Valid n (ctx w) (cm w) (t w) (proof w) ∧
      verifyWith H (ctx w) (cm w) (proof w) (opening w) (check w H) = true) ≤
    Qrom.probability A Qrom.xor Q (fun w H =>
      verifyWith H (ctx w) (cm w) (proof w) (opening w) (check w H) = true ∧
        (¬Aligned ref n (ctx w) (cm w) (t w) ∨
        FalseOpening n (ctx w) (cm w) (t w) (proof w) (opening w) H (check w H))) +
        (((Q+1+queries n : ℕ) : ℝ) / 2^128)^2 / 8 := by
  refine le_trans ?_ (add_le_add le_rfl (adaptive_miss n ref ctx cm t proof A Q))
  apply Qrom.probability_split
  rintro w H ⟨bad,pass⟩
  by_cases fixed : Aligned ref n (ctx w) (cm w) (t w)
  · obtain ⟨r,run,opened⟩ := (verify_iff ..).mp pass
    by_cases exactAt : r.value = eval r.point (packed n (t w))
    · exact Or.inr ⟨fixed,bad,r,run,exactAt⟩
    · exact Or.inl ⟨pass,Or.inr ⟨r,run,opened,exactAt⟩⟩
  · exact Or.inl ⟨pass,Or.inl fixed⟩

end Cryptix.CertiAkita.OuterAir
