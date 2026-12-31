import CryptixProofs.CertiAkita.ReadoutBridgeIssues

/-!
# Interactive extraction from one uniform sign vector

The tape uses correlated prefix flips of a single random sign vector.
For a single probe, the root sign vector is exactly uniform and independent
of the scheduled row, scalar, Boolean vertex and terminal step. The
additional range weights are still zero. This is a bound for the
interactive experiment, with no assertion about Fiat–Shamir continuations.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum.Transcript

open FoldExtract

variable {q : ℕ} [NeZero q] (p : Params q) (st : Statement q)
  {S : Type} [Fintype S] (U : Strategy S (Coins q) (Packet p)) (x : State S)

abbrev SideProbe := Fin 9 × Scalar q × (Σ v : Vertex p, Steps p v)

/-- Uniform independent draws of the root vector and the other probe
indices. The root-step index is unnecessary here. -/
def oneShot : ℝ :=
  average p fun c =>
    (∑ z : SideProbe p, ‖U.accept (wireTest p st) (tape p c (0,z)) x‖ ^ 2) /
      Fintype.card (SideProbe p)

omit [NeZero q] in
private theorem avg_sub (f g : Challenge p → ℝ) :
    average p (fun c => f c - g c) = average p f - average p g := by
  rw [average, average, average, Finset.sum_sub_distrib, sub_div]

omit [NeZero q] in
private theorem avg_mul (r : ℝ) (f : Challenge p → ℝ) :
    average p (fun c => r * f c) = r * average p f := by
  rw [average, average, ← Finset.mul_sum, mul_div_assoc]

omit [NeZero q] in
private theorem avg_sum {ι : Type} [Fintype ι] (f : ι → Challenge p → ℝ) :
    average p (fun c => ∑ i, f i c) = ∑ i, average p (f i) := by
  simp only [average, Finset.sum_div]
  rw [Finset.sum_comm]

private theorem side_average (g : SideProbe p → ℝ) :
    (∑ i, g (schedule p i).2) / (N p + 1 : ℝ) =
      (∑ z, g z) / Fintype.card (SideProbe p) := by
  have h := Equiv.sum_comp (schedule p) (fun z => g z.2)
  rw [h, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, count_eq p]
  change (∑ z : Fin (p.count+1) × SideProbe p, g z.2) /
    (Fintype.card (Fin (p.count+1) × SideProbe p) : ℝ) = _
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  rw [mul_div_mul_left _ _ (by positivity)]

private theorem position_coins (c : Challenge p) (i : Fin (N p + 1)) :
    probes p c i = tape p (chain p c (schedule p i).1) (0,(schedule p i).2) := by
  simp only [probes, queries, tape, chain_zero]

/-- The marginal experiment does not reveal which prefix of the original
seed was flipped. This does not make different positions independent. -/
theorem uniform_probe :
    average p (fun c =>
      (∑ i, ‖U.accept (wireTest p st) (probes p c i) x‖ ^ 2) / (N p + 1 : ℝ)) =
      oneShot p st U x := by
  let g := fun (z : SideProbe p) (c : Challenge p) =>
    ‖U.accept (wireTest p st) (tape p c (0,z)) x‖ ^ 2
  have hs : oneShot p st U x =
      average p (fun c => (∑ i, g (schedule p i).2 c) / (N p + 1 : ℝ)) :=
    congrArg (average p) (funext fun c => (side_average p (fun z => g z c)).symm)
  rw [hs]
  unfold average
  simp only [position_coins, ← Finset.sum_div]
  conv => lhs; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine congrArg (fun r : ℝ => r / (N p + 1 : ℝ) / (Fintype.card (Challenge p) : ℝ)) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact chain_sum p (schedule p i).1 (g (schedule p i).2)

theorem average_baseline :
    average p (fun c => U.tapeBase (wireTest p st) (probes p c) x) =
      1 - 4 * (N p + 1 : ℝ) * (1 - oneShot p st U x) := by
  simp only [Strategy.tapeBase_uniform_position]
  rw [avg_sub, average_const, avg_mul, avg_sub, average_const, uniform_probe]

/-- Two experiments on a single initial state, averaged over one
fresh sign vector. Choose the distinguished nonfinal call uniformly
and reveal or discard its response as specified by the readout bit. -/
def randomReadout (read : Bool) :=
  average p fun c => U.oneReadout (wireTest p st) (probes p c) x read

def randomAdvantage : ℝ :=
  |randomReadout p st U x false - randomReadout p st U x true|

theorem random_bounds (read : Bool) (hx : ‖x‖ ^ 2 = 1) :
    0 ≤ randomReadout p st U x read ∧ randomReadout p st U x read ≤ 1 := by
  constructor
  · rw [← average_const p 0]
    exact average_mono p fun c =>
      (U.oneReadout_bounds (wireTest p st) (probes p c) x read hx).1
  · conv => rhs; rw [← average_const p 1]
    exact average_mono p fun c =>
      (U.oneReadout_bounds (wireTest p st) (probes p c) x read hx).2

theorem oneShot_bounds (hx : ‖x‖ ^ 2 = 1) :
    0 ≤ oneShot p st U x ∧ oneShot p st U x ≤ 1 := by
  rw [← uniform_probe]
  have hn : (0 : ℝ) < N p + 1 := by positivity
  constructor
  · rw [← average_const p 0]
    exact average_mono p fun c =>
      div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hn.le
  · conv => rhs; rw [← average_const p 1]
    apply average_mono
    intro c
    rw [div_le_iff₀ hn, one_mul]
    simpa using Finset.sum_le_card_nsmul Finset.univ
      (fun i => ‖U.accept (wireTest p st) (probes p c i) x‖ ^ 2) 1
      (fun i _ => (U.accept_le _ _ _).trans_eq hx)

variable (half third : Fin q)

theorem average_extraction_identity (hq : 2 < q)
    (hhalf : half + half = 1) (hthird : third + third + third = 1) :
    average p (fun c => ‖U.coherent (wireTest p st) (List.ofFn (probes p c)) x‖ ^ 2) =
      average p (fun c => opens p c st U x half) +
      (∑ f, average p fun c => missed p st half c U x f) +
      N p * (randomReadout p st U x false - randomReadout p st U x true) := by
  have h : ∀ c,
      ‖U.coherent (wireTest p st) (List.ofFn (probes p c)) x‖ ^ 2 =
        opens p c st U x half + (∑ f, missed p st half c U x f) +
          N p * (U.oneReadout (wireTest p st) (probes p c) x false -
                 U.oneReadout (wireTest p st) (probes p c) x true) :=
    fun c => extraction_identity p st half c U x third hq hhalf hthird
  rw [congrArg (average p) (funext h), average_add, average_add, avg_mul, avg_sub,
    avg_sum p (fun f c => missed p st half c U x f)]
  rfl

/-- The game has N+1 forward calls and N+1 inverse calls if it
finishes. Its probability counts all failures without any retries.
The losses are measured on a single uniform starting challenge. -/
theorem wire_average_extraction (hx : ‖x‖ ^ 2 = 1) (hq : 2 < q)
    (hhalf : half + half = 1) (hthird : third + third + third = 1) :
    1 - 4 * (N p + 1 : ℝ) * (1 - oneShot p st U x) - N p * randomAdvantage p st U x -
      (∑ f, average p fun c => missed p st half c U x f) ≤
      average p (fun c => opens p c st U x half) := by
  rw [← average_baseline, sub_le_iff_le_add, sub_le_iff_le_add]
  refine le_trans (average_mono p (fun c =>
    U.tapeBase_le (wireTest p st) (probes p c) x hx)) ?_
  rw [average_extraction_identity p st U x half third hq hhalf hthird]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))

namespace Reference

/-- Exact cost multipliers for the dimension-two, modulus-thirteen
reference. They describe the reference experiment alone. -/
theorem readout_cost (st : Statement 13)
    (U : Strategy S (Coins 13) (Packet params)) (hx : ‖x‖ ^ 2 = 1) :
    1 - 1824768 * (1 - oneShot params st U x) - 456191 * randomAdvantage params st U x -
      (∑ f, average params fun c => missed params st 7 c U x f) ≤
      average params (fun c => opens params c st U x 7) := by
  have h := wire_average_extraction params st U x 7 9 hx (by decide) (by decide) (by decide)
  have hn : N params = 456191 := by have := probe_count; omega
  have scale : 4 * (N params + 1 : ℝ) = 1824768 := by rw [hn]; norm_num
  have width : (N params : ℝ) = 456191 := by exact_mod_cast hn
  rw [scale, width] at h
  exact h

/-- The inputs and all measured terms use the existing honest wire
response generator. All six failure probabilities and the response
measurement advantage vanish, with one-shot and opening mass one. -/
theorem readout_honest :
    let st := statement params source point 4
    let U := Strategy.deterministic (send params source point)
    oneShot params st U initial = 1 ∧ randomAdvantage params st U initial = 0 ∧
    (∀ f, average params (fun c => missed params st 7 c U initial f) = 0) ∧
    average params (fun c => opens params c st U initial 7) = 1 := by
  let s := statement params source point 4
  let D := Strategy.deterministic (send params source point)
  have base (c : Challenge params) :
      D.tapeBase (wireTest params s) (probes params c) initial = 1 :=
    (honest_bound params source point 4 c 7 (by decide) (by decide) (by decide) rfl
      (by decide) (by decide)).1
  have no (f : Fault) (c : Challenge params) :
      missed params s 7 c D initial f = 0 :=
    ((honest_no_losses params 7 c source point 4 (by decide) (by decide) (by decide)
      rfl (by decide) (by decide)).2 f).2
  refine ⟨?_,?_,fun f => ?_,?_⟩
  · have b := average_baseline params s D initial
    rw [congrArg (average params) (funext base), average_const] at b
    have step : 4 * (N params + 1 : ℝ) * (1 - oneShot params s D initial) = 0 :=
      (sub_eq_self.mp b.symm)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp step).resolve_left (by positivity))).symm
  · change randomAdvantage params s D initial = 0
    have eq : randomReadout params s D initial false = randomReadout params s D initial true :=
      congrArg (average params) (funext fun c => D.common_basis_equal (wireTest params s)
        (probes params c) initial (fun _ _ => rfl))
    rw [randomAdvantage, eq, sub_self, abs_zero]
  · exact (congrArg (average params) (funext (no f))).trans (average_const _ _)
  · exact (congrArg (average params) (funext nonvacuous)).trans (average_const _ _)

end Reference

end Cryptix.CertiAkita.Quantum.Transcript
