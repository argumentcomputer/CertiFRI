import CryptixProofs.CertiAkita.AirWorkSecurity

/-!
# Selective work with adaptive public inputs

The reference is fixed before the oracle experiment. Once the
measured output chooses the context, commitment, trace and packet,
only a miss aligned with the reference is charged here. The replay
records the raw digest before applying the extra work predicate.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Work

open Sequence Cryptix.CertiFRI.Oracle Cryptix.CertiBlake2b
open scoped Classical

theorem adaptive_prefix_bound {n : ℕ} {W : Type} [Fintype W]
    (ref : OuterAir.Reference) (ctx : W → OuterGkr.Context) (cm : W → Commitment)
    (t : W → Trace) (pre : W → ByteArray) (a : Qrom.Prover (Key n) Digest64 W) (q : ℕ) :
    Qrom.probability a Qrom.xor q (fun w H =>
      Aligned ref n (ctx w) (cm w) (t w) ∧ Miss n (ctx w) (cm w) (t w) (pre w) (coins H)) ≤
      AirBudget.amount ((⟨0,0⟩ : AirBudget n 5).information q) := by
  have h := Qrom.trace_bound
    (fun w => reanswer filter (OuterAir.program n (ctx w) (cm w) (pre w)))
    (fun k d => selectedMark ref k (filter k d)) (Work.selected_rate ref) (by positivity)
    a Qrom.xor (Key.blank n) Digest64.zero Qrom.xor_blank q (queries n)
    (fun w H => Aligned ref n (ctx w) (cm w) (t w) ∧
      Miss n (ctx w) (cm w) (t w) (pre w) (coins H))
    (fun _ => reanswer_cost _ _ (OuterAir.program_cost ..))
    (by
      rintro _ H ⟨aligned,miss⟩
      obtain ⟨k,d,seen,bad⟩ := selected_hit aligned miss
      obtain ⟨y,raw,eq⟩ := reanswer_mem H filter _ seen
      exact ⟨k,y,raw,eq.symm ▸ bad⟩)
  rw [AirBudget.information_eq]
  simpa only [AirBudget.count,AirBudget.verifier,AirBudget.rate,Nat.add_zero,
    Nat.max_zero,Qrom.digest_card,Nat.cast_pow,Nat.cast_ofNat] using h

end Cryptix.CertiAkita.OuterAir.Work
