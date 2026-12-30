import CryptixProofs.CertiAkita.NonVacuity

/-!
# A positive witness for the lower bound itself

For the deterministic honest responder, every hybrid has mass one.
All recording costs and the incompatibility probability vanish. This
checks that the right-hand event is attainable and that the proved
lower bound can be strictly positive.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum

namespace Strategy

open scoped Classical

variable {C A : Type} [Fintype A] (V : C → A → Prop) (f : C → A)

private theorem hybrid_zero {n : ℕ} (cs : Fin n → C) (k : ℕ) :
    (deterministic f).hybrid V k cs 0 = 0 := by
  induction n generalizing k with
  | zero => simp [hybrid]
  | succ n ih =>
    cases k with
    | zero => rw [hybrid_start, coherent_zero]; simp
    | succ k => simp only [hybrid, record_zero, ih, Finset.sum_const_zero]

theorem honest_hybrid {n : ℕ} (cs : Fin n → C) (h : ∀ i, V (cs i) (f (cs i)))
    (x : State Unit) (k : ℕ) : (deterministic f).hybrid V k cs x = ‖x‖ ^ 2 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have tail := ih (fun i : Fin n => cs i.succ) (fun i => h i.succ)
    cases k with
    | zero =>
      rw [hybrid_start, List.ofFn_succ, coherent, sequential_cons,
        accept_deterministic V f _ _ (h 0)]
      simpa only [hybrid_start, coherent] using tail 0
    | succ k =>
      rw [hybrid, Finset.sum_eq_single (f (cs 0))]
      · rw [record_deterministic _ _ _ _ _ (h 0), ite_eq_left rfl]
        exact tail k
      · intro a _ hn
        rw [record_deterministic _ _ _ _ _ (h 0), ite_eq_right hn, hybrid_zero]
      · simp

theorem honest_excludes {n : ℕ} (cs : Fin n → C) (h : ∀ i, V (cs i) (f (cs i)))
    (bad : (Fin n → A) → Prop) (hn : ¬ bad (f ∘ cs)) :
    (deterministic f).event V cs initial bad = 0 := by
  let u := deterministic f
  have he : u.event V cs initial bad + u.event V cs initial (fun a => ¬ bad a) =
      u.mass V cs initial := by
    unfold event mass
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by by_cases ha : bad a <;> simp [ha]
  have hi : u.event V cs initial (fun a => ¬ bad a) = 1 :=
    honest_event V f cs h initial initial_norm _ hn
  have hl : 0 ≤ u.event V cs initial bad :=
    Finset.sum_nonneg fun a _ => by split <;> positivity
  have hu := (u.mass_le V cs initial).trans_eq initial_norm
  change u.event V cs initial bad = 0
  linarith only [he, hi, hl, hu]

end Strategy

namespace Transcript

open FoldExtract

variable {q : ℕ} [NeZero q] (p : Params q) (f : ℕ → Fin q) (r : Point q)
  (cap : ℕ) (seed : Challenge p) (half : Fin q)

theorem honest_bound (hhalf : half + half = 1) (hq : 2 < q) (hc : p.Covers)
    (hr : r.blocks.length = p.vars) (hcap : 2*p.count ≤ cap) (hterminal : q / 2 ≤ p.cap) :
    let st := statement p f r cap
    let U := Strategy.deterministic (send p f r)
    let d := probes p seed
    let V := wireTest p st
    U.tapeBase V d initial = 1 ∧ (∀ k, U.tapeGap V d initial k = 0) ∧
      incompatible p seed st U initial half = 0 := by
  let st := statement p f r cap
  let V := wireTest p st
  let d := probes p seed
  have hv (i : Fin (N p+1)) : V (d i) (send p f r (d i)) := by
    unfold V d
    rw [← check_eq_wire, check, probes, queries, parse_send p f r seed _ hc hr hterminal]
    exact submitted_accepts p f r cap seed _ hc hr hterminal
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change (Strategy.deterministic (send p f r)).tapeBase V d initial = 1
    simp only [Strategy.tapeBase, Strategy.accept_deterministic _ _ _ _ (hv _),
      initial_norm, sub_self, Finset.sum_const_zero, mul_zero, sub_zero]
  · intro k
    have h := Strategy.honest_hybrid V (send p f r) d hv initial
    rw [Strategy.tapeGap, h k, h (k+1), sub_self, abs_zero]
  · unfold incompatible
    apply Strategy.honest_excludes _ _ _ hv
    rw [issue, sent_histories p f r seed hc hr hterminal]
    have ha := fun j => submitted_aligned p f r cap seed j half hhalf hq hc hr hcap
    have same := submitted_samePaths p f r seed half hhalf hc
    exact fun e => e.elim (fun bad => bad ha) (fun bad => bad.1 same)

end Transcript
end Cryptix.CertiAkita.Quantum
