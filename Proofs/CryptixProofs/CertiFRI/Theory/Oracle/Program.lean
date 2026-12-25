import CryptixProofs.CertiFRI.Theory.Oracle.Prob

/-!
# Programming a lazily sampled random oracle

Lemmas about runs that start from a log holding entries the computation did not make itself
(entries "programmed" into the oracle), and the step from honest-verifier zero knowledge in the
random oracle model to zero knowledge against a two-phase adversary that queries the oracle
before and after it sees the proof.

Throughout, `avg f` is the uniform average of `f` over a finite type, and a test is a function
with values in `[0, 1]`.

## Main results

* `abs_expect_append_sub_le` (prefix/merge): running `p` from `l₁ ++ t` and running it from `t`
  and prepending `l₁` afterwards give expectations within the probability that `p`, run from
  `t`, ends with a query of a key of `l₁`. `abs_expect_bind_sub_le` is the case of a computation
  `p.bind A2` with `t = []`.
* `absorb l₁ c` answers the queries of `c` that `l₁` holds from `l₁` and queries the oracle for
  the others. It makes at most as many queries as `c` (`queryBound_absorb`), and running it from
  a log `P` whose keys avoid those of `l₁` is running `c` from `l₁ ++ P` (`expect_absorb`).
* Hidden entries (`abs_avg_expect_hidden_sub_le`): if every fixed query is a key of the hidden
  log `H s` for at most a fraction `δ` of the salts `s`, a computation with at most `Q` queries
  and a test of its result only has, averaged over `s`, expectation from `V ++ H s` within
  `Q * δ` of the one from `V`. `abs_avg_expect_hidden_sub_avg_le`: two hidden families, loss
  `Q * (δ + δ')`.
* `nizk_of_hvzkRom`: let `A1` (at most `Q1` queries) output a statement, a witness and a state,
  let the honest prover, from the adversary's log, produce a proof that `A2 st` (at most `Q2`
  queries) then judges, and let the simulator, which never sees the witness, output a proof and
  the entries it programs, appended after the adversary's log. If the simulator is
  `εhvzk`-indistinguishable from the prover against every distinguisher with at most `Q2`
  queries when both start from the empty log (`HvzkRom`), and every fixed query is a key of the
  prover's log with average probability at most `δP` (`ProverUnpredictable`) and of the
  simulator's programmed log for at most a fraction `δS` of its randomness
  (`SimUnpredictable`), then the real and simulated games differ by at most
  `εhvzk + Q1 * (δP + δS)`.
* `hvzkRom_of_hidden`: if the honest view is within `εalg` of a public proof and log followed by
  hidden entries, and the simulator outputs the same public part followed by its own hidden
  entries, the simulator meets `HvzkRom` with `εalg + Q2 * (δ + δ')`.
-/

namespace Cryptix.CertiFRI.Oracle

namespace Program

open OracleComp

universe u v w w'

/-! ## Uniform averages -/

section Avg

variable {R : Type*} [Fintype R]

/-- The uniform average of `f` over the finite type `R`. -/
noncomputable def avg (f : R → ℝ) : ℝ := (∑ r, f r) / Fintype.card R

theorem avg_mono {f g : R → ℝ} (h : ∀ r, f r ≤ g r) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => h r) (Nat.cast_nonneg _)

theorem avg_add (f g : R → ℝ) : avg (fun r => f r + g r) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_zero : avg (fun _ : R => (0 : ℝ)) = 0 := by
  simp only [avg, Finset.sum_const_zero, zero_div]

theorem avg_const [Nonempty R] (c : ℝ) : avg (fun _ : R => c) = c := by
  have hcard : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem abs_avg_sub_le_avg (f g : R → ℝ) : |avg f - avg g| ≤ avg (fun r => |f r - g r|) := by
  unfold avg
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem abs_avg_sub_le [Nonempty R] {f g : R → ℝ} {ε : ℝ} (h : ∀ r, |f r - g r| ≤ ε) :
    |avg f - avg g| ≤ ε :=
  (abs_avg_sub_le_avg f g).trans ((avg_mono h).trans (avg_const ε).le)

/-- The average of an indicator is the fraction of the points where it holds. -/
theorem avg_indicator (p : R → Prop) [DecidablePred p] :
    avg (fun r => if p r then (1 : ℝ) else 0) =
      ((Finset.univ.filter p).card : ℝ) / Fintype.card R := by
  simp only [avg, Finset.sum_boole]

/-- The average commutes with a sum over a list. -/
theorem avg_listSum {ι : Type*} (xs : List ι) (F : ι → R → ℝ) :
    avg (fun r => (xs.map fun x => F x r).sum) = (xs.map fun x => avg (F x)).sum := by
  induction xs with
  | nil => simpa using avg_zero
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [avg_add, ih]

/-- The average over a product is the iterated average. -/
theorem avg_prod {R' : Type*} [Fintype R'] (f : R × R' → ℝ) :
    avg f = avg (fun r => avg (fun r' => f (r, r'))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, Nat.cast_mul,
    div_div, mul_comm]

end Avg

/-- A sum over a list of terms each at most `δ` is at most its length times `δ`. -/
theorem listSum_le {ι : Type*} (xs : List ι) (f : ι → ℝ) {δ : ℝ} (h : ∀ x ∈ xs, f x ≤ δ) :
    (xs.map f).sum ≤ xs.length * δ := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    linarith

/-- The indicator of an existential over a list is at most the sum of the indicators. -/
theorem ind_exists_le_sum {ι : Type*} (xs : List ι) (p : ι → Prop) [DecidablePred p] :
    (if ∃ x ∈ xs, p x then (1 : ℝ) else 0) ≤ (xs.map fun x => if p x then (1 : ℝ) else 0).sum := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hnn : 0 ≤ (xs.map fun x => if p x then (1 : ℝ) else 0).sum :=
      List.sum_nonneg fun z hz => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hz
        split <;> norm_num
    have ih' := ih
    by_cases hy : p y
    · rw [ite_eq_left hy]
      split <;> linarith
    · rw [ite_eq_right hy, zero_add]
      by_cases hex : ∃ x ∈ y :: xs, p x
      · have hex' : ∃ x ∈ xs, p x := by
          obtain ⟨x, hx, hpx⟩ := hex
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd hpx hy
          · exact ⟨x, hx, hpx⟩
        rw [ite_eq_left hex]
        rw [ite_eq_left hex'] at ih'
        exact ih'
      · rw [ite_eq_right hex]
        exact hnn

/-- Union bound for the average of an indicator of an existential over a list. -/
theorem avg_ind_exists_le {R : Type*} [Fintype R] {ι : Type*} (xs : List ι)
    (p : ι → R → Prop) [∀ x r, Decidable (p x r)] {δ : ℝ}
    (h : ∀ x ∈ xs, ((Finset.univ.filter fun r => p x r).card : ℝ) / Fintype.card R ≤ δ) :
    avg (fun r => if ∃ x ∈ xs, p x r then (1 : ℝ) else 0) ≤ xs.length * δ := by
  refine (avg_mono fun r => ind_exists_le_sum xs fun x => p x r).trans ?_
  rw [avg_listSum]
  refine listSum_le xs _ fun x hx => ?_
  rw [avg_indicator]
  exact h x hx

/-! ## Expectations of averages and comparisons -/

variable {X : Type u} {Y : X → Type v} {α : Type w} {β : Type w'}
  [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]

omit [∀ x, Nonempty (Y x)] in
theorem expect_finsetSum {ι : Type*} (s : Finset ι) (f : ι → α → Log Y → ℝ)
    (c : OracleComp Y α) (l : Log Y) :
    expect (fun a l' => ∑ i ∈ s, f i a l') c l = ∑ i ∈ s, expect (f i) c l := by
  induction c generalizing l with
  | pure a => rfl
  | queryBind x k ih =>
    cases hx : l.dlookup x with
    | some y => simp only [expect_queryBind_of_lookup hx, ih]
    | none =>
      simp only [expect_queryBind_of_fresh hx, ih, Finset.sum_div]
      rw [Finset.sum_comm]

omit [∀ x, Nonempty (Y x)] in
/-- The expectation of an average is the average of the expectations. -/
theorem expect_avg {R : Type*} [Fintype R] (F : R → α → Log Y → ℝ) (c : OracleComp Y α)
    (l : Log Y) :
    expect (fun a l' => avg (fun r => F r a l')) c l = avg (fun r => expect (F r) c l) := by
  have h : (fun a l' => avg (fun r => F r a l')) =
      fun a l' => (Fintype.card R : ℝ)⁻¹ * ∑ r, F r a l' := by
    funext a l'
    rw [avg, div_eq_inv_mul]
  rw [h, expect_const_mul, expect_finsetSum, avg, div_eq_inv_mul]

/-- Two expectations over the same run differ by at most a bound on the difference of the
functions on its outcomes. -/
theorem abs_expect_sub_le_of_outcome {f g : α → Log Y → ℝ} {c : OracleComp Y α} {l : Log Y}
    {B : ℝ} (h : ∀ a l', Outcome c l a l' → |f a l' - g a l'| ≤ B) :
    |expect f c l - expect g c l| ≤ B := by
  have hsplit : expect f c l = expect g c l + expect (fun a l' => f a l' - g a l') c l := by
    rw [← expect_add]
    exact expect_congr_of_outcome fun a l' _ => by ring
  rw [hsplit, add_sub_cancel_left, abs_le]
  exact ⟨le_expect_of_outcome fun a l' ha => (abs_le.mp (h a l' ha)).1,
    expect_le_of_outcome fun a l' ha => (abs_le.mp (h a l' ha)).2⟩

theorem expect_nonneg_of {f : α → Log Y → ℝ} (h : ∀ a l, 0 ≤ f a l) (c : OracleComp Y α)
    (l : Log Y) : 0 ≤ expect f c l :=
  le_expect_of_outcome fun a l' _ => h a l'

theorem expect_le_one_of {f : α → Log Y → ℝ} (h : ∀ a l, f a l ≤ 1) (c : OracleComp Y α)
    (l : Log Y) : expect f c l ≤ 1 :=
  expect_le_of_outcome fun a l' _ => h a l'

/-- Union bound over a list of events. -/
theorem prob_exists_mem_le {ι : Type*} (xs : List ι) (E : ι → α → Log Y → Prop)
    (c : OracleComp Y α) (l : Log Y) :
    prob (fun a l' => ∃ x ∈ xs, E x a l') c l ≤ (xs.map fun x => prob (E x) c l).sum := by
  induction xs with
  | nil => simpa using (prob_false c l).le
  | cons y xs ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (prob_le_add_of_outcome (E₁ := E y) (E₂ := fun a l' => ∃ x ∈ xs, E x a l')
      fun a l' _ h => ?_).trans (add_le_add le_rfl ih)
    obtain ⟨x, hx, hE⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl hE
    · exact Or.inr ⟨x, hx, hE⟩

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- After a fresh query of `x`, the final log holds `x`. -/
theorem mem_keys_of_outcome_fresh {x : X} {k : Y x → OracleComp Y α} {l l' : Log Y} {a : α}
    (hx : l.dlookup x = none) (h : Outcome (.queryBind x k) l a l') : x ∈ l'.keys := by
  obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh hx k a l').mp h
  obtain ⟨t, rfl⟩ := hy.prefix
  rw [List.keys_append, List.keys_append]
  simp [List.keys]

/-! ## Prefix and merge -/

/-- **Prefix/merge.** Running `p` from `l₁ ++ t` and evaluating `f`, versus running `p` from `t`
and evaluating `g`, where `g a P = f a (l₁ ++ P)` whenever the keys of `P` avoid those of `l₁`:
the expectations differ by at most the probability that the run from `t` ends with a log
sharing a key with `l₁`. -/
theorem abs_expect_append_sub_le {f g : β → Log Y → ℝ}
    (hf0 : ∀ a l, 0 ≤ f a l) (hf1 : ∀ a l, f a l ≤ 1)
    (hg0 : ∀ a l, 0 ≤ g a l) (hg1 : ∀ a l, g a l ≤ 1) (l₁ : Log Y)
    (hfg : ∀ a P, (∀ x ∈ P.keys, x ∉ l₁.keys) → g a P = f a (l₁ ++ P))
    (p : OracleComp Y β) (t : Log Y) (ht : ∀ x ∈ t.keys, x ∉ l₁.keys) :
    |expect f p (l₁ ++ t) - expect g p t| ≤
      prob (fun _ P => ∃ x ∈ P.keys, x ∈ l₁.keys) p t := by
  induction p generalizing t with
  | pure a =>
    rw [expect_pure, expect_pure, hfg a t ht, sub_self, abs_zero]
    exact prob_nonneg _ _ _
  | queryBind x k ih =>
    cases htx : t.dlookup x with
    | some y =>
      have hx1 : x ∉ l₁.keys := ht x (List.mem_keys_of_mem
        (List.of_mem_dlookup (b := y) (Option.mem_def.mpr htx)))
      have h1 : (l₁ ++ t).dlookup x = some y := by
        rw [List.dlookup_append, List.dlookup_eq_none.mpr hx1, Option.none_or, htx]
      rw [expect_queryBind_of_lookup h1, expect_queryBind_of_lookup htx,
        prob_queryBind_of_lookup htx]
      exact ih y t ht
    | none =>
      by_cases hx1 : x ∈ l₁.keys
      · rw [prob_eq_one_of_outcome fun a l' h => ⟨x, mem_keys_of_outcome_fresh htx h, hx1⟩,
          abs_le]
        have := expect_nonneg_of hf0 (.queryBind x k) (l₁ ++ t)
        have := expect_le_one_of hf1 (.queryBind x k) (l₁ ++ t)
        have := expect_nonneg_of hg0 (.queryBind x k) t
        have := expect_le_one_of hg1 (.queryBind x k) t
        constructor <;> linarith
      · have h1 : (l₁ ++ t).dlookup x = none := by
          rw [List.dlookup_append, List.dlookup_eq_none.mpr hx1, Option.none_or, htx]
        have hcard : (0 : ℝ) < Fintype.card (Y x) := Nat.cast_pos.mpr Fintype.card_pos
        rw [expect_queryBind_of_fresh h1, expect_queryBind_of_fresh htx,
          prob_queryBind_of_fresh htx, ← sub_div, abs_div, abs_of_pos hcard]
        refine div_le_div_of_nonneg_right ?_ hcard.le
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        have ht' : ∀ x' ∈ (t ++ [⟨x, y⟩] : Log Y).keys, x' ∉ l₁.keys := by
          intro x' hx'
          rw [List.keys_append, List.mem_append] at hx'
          rcases hx' with hx' | hx'
          · exact ht x' hx'
          · simp only [List.keys, List.map_cons, List.map_nil, List.mem_singleton] at hx'
            exact hx' ▸ hx1
        have := ih y (t ++ [⟨x, y⟩]) ht'
        rwa [← List.append_assoc] at this

/-- **Prefix/merge for a continuation.** Running `p` and then `A2` from `l₁`, versus running `p`
from the empty log with final log `P` and then `A2` from `l₁ ++ P`: the expectations of a test
`h` differ by at most the probability that `P` shares a key with `l₁`. -/
theorem abs_expect_bind_sub_le {γ : Type w'} {h : γ → Log Y → ℝ}
    (h0 : ∀ b l, 0 ≤ h b l) (h1 : ∀ b l, h b l ≤ 1)
    (p : OracleComp Y β) (A2 : β → OracleComp Y γ) (l₁ : Log Y) :
    |expect h (p.bind A2) l₁ - expect (fun π P => expect h (A2 π) (l₁ ++ P)) p []| ≤
      prob (fun _ P => ∃ x ∈ P.keys, x ∈ l₁.keys) p [] := by
  rw [expect_bind]
  have := abs_expect_append_sub_le (f := fun π L => expect h (A2 π) L)
    (g := fun π P => expect h (A2 π) (l₁ ++ P))
    (fun _ _ => expect_nonneg_of h0 _ _) (fun _ _ => expect_le_one_of h1 _ _)
    (fun _ _ => expect_nonneg_of h0 _ _) (fun _ _ => expect_le_one_of h1 _ _)
    l₁ (fun _ _ _ => rfl) p [] (by simp)
  rwa [List.append_nil] at this

/-! ## Absorbing a prefix of the log into the computation -/

/-- `absorb l₁ c` runs `c`, answering a query that `l₁` holds with the answer in `l₁` and
querying the oracle for the others. -/
def absorb (l₁ : Log Y) : OracleComp Y α → OracleComp Y α
  | .pure a => .pure a
  | .queryBind x k =>
    match l₁.dlookup x with
    | some y => absorb l₁ (k y)
    | none => .queryBind x fun y => absorb l₁ (k y)

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
theorem absorb_queryBind_of_lookup {l₁ : Log Y} {x : X} {y : Y x} (h : l₁.dlookup x = some y)
    (k : Y x → OracleComp Y α) : absorb l₁ (.queryBind x k) = absorb l₁ (k y) := by
  simp only [absorb, h]

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
theorem absorb_queryBind_of_fresh {l₁ : Log Y} {x : X} (h : l₁.dlookup x = none)
    (k : Y x → OracleComp Y α) :
    absorb l₁ (.queryBind x k) = .queryBind x fun y => absorb l₁ (k y) := by
  simp only [absorb, h]

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- `absorb` makes at most as many queries as the computation. -/
theorem queryBound_absorb (l₁ : Log Y) {c : OracleComp Y α} {n : ℕ} (hc : c.QueryBound n) :
    (absorb l₁ c).QueryBound n := by
  induction c generalizing n with
  | pure a => trivial
  | queryBind x k ih =>
    cases n with
    | zero => exact absurd hc (queryBound_queryBind_zero x k)
    | succ n =>
      cases hx : l₁.dlookup x with
      | some y =>
        rw [absorb_queryBind_of_lookup hx]
        exact (ih y (hc y)).mono (Nat.le_succ n)
      | none =>
        rw [absorb_queryBind_of_fresh hx]
        exact fun y => ih y (hc y)

omit [∀ x, Nonempty (Y x)] in
/-- Running `absorb l₁ c` from a log `P` whose keys avoid those of `l₁` is running `c` from
`l₁ ++ P`. -/
theorem expect_absorb (f : α → Log Y → ℝ) (l₁ : Log Y) (c : OracleComp Y α) (P : Log Y)
    (hP : ∀ x ∈ P.keys, x ∉ l₁.keys) :
    expect f c (l₁ ++ P) = expect (fun a L => f a (l₁ ++ L)) (absorb l₁ c) P := by
  induction c generalizing P with
  | pure a => rfl
  | queryBind x k ih =>
    cases h1 : l₁.dlookup x with
    | some y =>
      have h : (l₁ ++ P).dlookup x = some y := by rw [List.dlookup_append, h1, Option.some_or]
      rw [expect_queryBind_of_lookup h, absorb_queryBind_of_lookup h1]
      exact ih y P hP
    | none =>
      rw [absorb_queryBind_of_fresh h1]
      cases hPx : P.dlookup x with
      | some y =>
        have h : (l₁ ++ P).dlookup x = some y := by
          rw [List.dlookup_append, h1, Option.none_or, hPx]
        rw [expect_queryBind_of_lookup h, expect_queryBind_of_lookup hPx]
        exact ih y P hP
      | none =>
        have h : (l₁ ++ P).dlookup x = none := by
          rw [List.dlookup_append, h1, Option.none_or, hPx]
        rw [expect_queryBind_of_fresh h, expect_queryBind_of_fresh hPx]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [List.append_assoc]
        refine ih y _ fun x' hx' => ?_
        rw [List.keys_append, List.mem_append] at hx'
        rcases hx' with hx' | hx'
        · exact hP x' hx'
        · simp only [List.keys, List.map_cons, List.map_nil, List.mem_singleton] at hx'
          exact hx' ▸ List.dlookup_eq_none.mp h1

omit [∀ x, Nonempty (Y x)] in
/-- For a test of the result only, `absorb l₁ c` from `P` and `c` from `l₁ ++ P` agree when the
keys of `P` avoid those of `l₁`. -/
theorem expect_absorb_result (g : α → ℝ) (l₁ : Log Y) (c : OracleComp Y α) (P : Log Y)
    (hP : ∀ x ∈ P.keys, x ∉ l₁.keys) :
    expect (fun a _ => g a) (absorb l₁ c) P = expect (fun a _ => g a) c (l₁ ++ P) :=
  (expect_absorb (fun a _ => g a) l₁ c P hP).symm

/-! ## Hidden entries -/

/-- Runs from `V ++ (H ++ T)` and from `V ++ T` agree on a test of the result until the
computation queries a key of `H` that `V` does not hold, provided `T` holds no such key. -/
theorem abs_expect_hidden_sub_le_prob {g : α → ℝ} (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1)
    (V H : Log Y) (c : OracleComp Y α) (T : Log Y)
    (hT : ∀ x ∈ T.keys, x ∈ H.keys → x ∈ V.keys) :
    |expect (fun a _ => g a) c (V ++ H ++ T) - expect (fun a _ => g a) c (V ++ T)| ≤
      prob (fun _ L => ∃ x ∈ L.keys, x ∈ H.keys ∧ x ∉ V.keys) c (V ++ T) := by
  induction c generalizing T with
  | pure a =>
    rw [expect_pure, expect_pure, sub_self, abs_zero]
    exact prob_nonneg _ _ _
  | queryBind x k ih =>
    cases hVT : (V ++ T).dlookup x with
    | some y =>
      have h : (V ++ H ++ T).dlookup x = some y := by
        rw [List.dlookup_append] at hVT
        cases hV : V.dlookup x with
        | some y' =>
          rw [hV, Option.some_or] at hVT
          simp only [List.dlookup_append, hV, Option.some_or]
          exact hVT
        | none =>
          rw [hV, Option.none_or] at hVT
          have hxT : x ∈ T.keys := List.mem_keys_of_mem
            (List.of_mem_dlookup (b := y) (Option.mem_def.mpr hVT))
          have hxH : x ∉ H.keys := fun hH =>
            List.dlookup_eq_none.mp hV (hT x hxT hH)
          simp only [List.dlookup_append, hV, Option.none_or, List.dlookup_eq_none.mpr hxH]
          exact hVT
      rw [expect_queryBind_of_lookup h, expect_queryBind_of_lookup hVT,
        prob_queryBind_of_lookup hVT]
      exact ih y T hT
    | none =>
      have hV : V.dlookup x = none := by
        rw [List.dlookup_append] at hVT
        cases hV : V.dlookup x with
        | some _ => rw [hV, Option.some_or] at hVT; exact absurd hVT (by simp)
        | none => rfl
      have hTx : T.dlookup x = none := by
        rw [List.dlookup_append, hV, Option.none_or] at hVT
        exact hVT
      by_cases hxH : x ∈ H.keys
      · rw [prob_eq_one_of_outcome fun a l' h =>
          ⟨x, mem_keys_of_outcome_fresh hVT h, hxH, List.dlookup_eq_none.mp hV⟩, abs_le]
        have := expect_nonneg_of (f := fun a (_ : Log Y) => g a) (fun a _ => hg0 a)
          (.queryBind x k) (V ++ H ++ T)
        have := expect_le_one_of (f := fun a (_ : Log Y) => g a) (fun a _ => hg1 a)
          (.queryBind x k) (V ++ H ++ T)
        have := expect_nonneg_of (f := fun a (_ : Log Y) => g a) (fun a _ => hg0 a)
          (.queryBind x k) (V ++ T)
        have := expect_le_one_of (f := fun a (_ : Log Y) => g a) (fun a _ => hg1 a)
          (.queryBind x k) (V ++ T)
        constructor <;> linarith
      · have h : (V ++ H ++ T).dlookup x = none := by
          simp only [List.dlookup_append, hV, Option.none_or, List.dlookup_eq_none.mpr hxH,
            hTx]
        have hcard : (0 : ℝ) < Fintype.card (Y x) := Nat.cast_pos.mpr Fintype.card_pos
        rw [expect_queryBind_of_fresh h, expect_queryBind_of_fresh hVT,
          prob_queryBind_of_fresh hVT, ← sub_div, abs_div, abs_of_pos hcard]
        refine div_le_div_of_nonneg_right ?_ hcard.le
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        have hT' : ∀ x' ∈ (T ++ [⟨x, y⟩] : Log Y).keys, x' ∈ H.keys → x' ∈ V.keys := by
          intro x' hx' hH
          rw [List.keys_append, List.mem_append] at hx'
          rcases hx' with hx' | hx'
          · exact hT x' hx' hH
          · simp only [List.keys, List.map_cons, List.map_nil, List.mem_singleton] at hx'
            exact absurd (hx' ▸ hH) hxH
        have := ih y (T ++ [⟨x, y⟩]) hT'
        simp only [List.append_assoc] at this ⊢
        exact this

/-- **Hidden entries.** Let every fixed query be a key of the hidden log `H s` for at most a
fraction `δ` of the salts `s`. A computation with at most `Q` queries and a test `g` of its
result have, averaged over `s`, an expectation from `V ++ H s` within `Q * δ` of the one from
`V`. -/
theorem abs_avg_expect_hidden_sub_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {g : α → ℝ} (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1)
    (V : Log Y) (H : Ω → Log Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hH : ∀ x, ((Finset.univ.filter fun s => x ∈ (H s).keys).card : ℝ) / Fintype.card Ω ≤ δ)
    {c : OracleComp Y α} {Q : ℕ} (hc : c.QueryBound Q) :
    |avg (fun s => expect (fun a _ => g a) c (V ++ H s)) - expect (fun a _ => g a) c V| ≤
      Q * δ := by
  rw [← avg_const (R := Ω) (expect (fun a _ => g a) c V)]
  refine (abs_avg_sub_le_avg _ _).trans ?_
  have hpt : ∀ s, |expect (fun a _ => g a) c (V ++ H s) - expect (fun a _ => g a) c V| ≤
      prob (fun _ L => ∃ x ∈ L.keys, x ∈ (H s).keys ∧ x ∉ V.keys) c V := by
    intro s
    have := abs_expect_hidden_sub_le_prob hg0 hg1 V (H s) c [] (by simp)
    simpa only [List.append_nil] using this
  refine (avg_mono hpt).trans ?_
  unfold prob
  rw [← expect_avg]
  refine expect_le_of_outcome fun a L hout => ?_
  obtain ⟨T, rfl, hTlen⟩ := hout.exists_append hc
  have hkeys : T.keys.length = T.length := by simp [List.keys]
  refine (avg_mono (g := fun s => if ∃ x ∈ T.keys, x ∈ (H s).keys then (1 : ℝ) else 0)
    fun s => ?_).trans ?_
  · by_cases hE : ∃ x ∈ (V ++ T).keys, x ∈ (H s).keys ∧ x ∉ V.keys
    · obtain ⟨x, hx, hxH, hxV⟩ := hE
      have hxT : x ∈ T.keys := by
        rw [List.keys_append, List.mem_append] at hx
        exact hx.resolve_left hxV
      rw [ite_eq_left ⟨x, hx, hxH, hxV⟩, ite_eq_left ⟨x, hxT, hxH⟩]
    · rw [ite_eq_right hE]
      split <;> norm_num
  · refine (avg_ind_exists_le T.keys (fun x s => x ∈ (H s).keys) fun x _ => hH x).trans ?_
    rw [hkeys]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTlen) hδ

/-- **Hidden entries on both sides.** -/
theorem abs_avg_expect_hidden_sub_avg_le {Ω Ω' : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Ω']
    [Nonempty Ω'] {g : α → ℝ} (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1)
    (V : Log Y) (H : Ω → Log Y) (H' : Ω' → Log Y) {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hH : ∀ x, ((Finset.univ.filter fun s => x ∈ (H s).keys).card : ℝ) / Fintype.card Ω ≤ δ)
    (hH' : ∀ x, ((Finset.univ.filter fun s => x ∈ (H' s).keys).card : ℝ) / Fintype.card Ω' ≤ δ')
    {c : OracleComp Y α} {Q : ℕ} (hc : c.QueryBound Q) :
    |avg (fun s => expect (fun a _ => g a) c (V ++ H s)) -
        avg (fun s' => expect (fun a _ => g a) c (V ++ H' s'))| ≤ Q * (δ + δ') := by
  have h1 := abs_avg_expect_hidden_sub_le hg0 hg1 V H hδ hH hc
  have h2 := abs_avg_expect_hidden_sub_le hg0 hg1 V H' hδ' hH' hc
  rw [mul_add]
  calc _ ≤ |avg (fun s => expect (fun a _ => g a) c (V ++ H s)) - expect (fun a _ => g a) c V|
        + |expect (fun a _ => g a) c V - avg (fun s' => expect (fun a _ => g a) c (V ++ H' s'))| :=
        abs_sub_le _ _ _
    _ ≤ Q * δ + Q * δ' := by rw [abs_sub_comm] at h2; linarith

/-! ## Zero knowledge -/

/-- The test that accepts when the distinguisher outputs `true`. -/
def accept (b : Bool) (_ : Log Y) : ℝ := if b then 1 else 0

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
theorem accept_nonneg (b : Bool) (l : Log Y) : 0 ≤ accept b l := by
  unfold accept; split <;> norm_num

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
theorem accept_le_one (b : Bool) (l : Log Y) : accept b l ≤ 1 := by
  unfold accept; split <;> norm_num

variable {S Wt St Pf R R' : Type*} [Fintype R] [Fintype R']

/-- The real game. `A1` outputs a statement `s`, a witness `w` and a state `st`, leaving the log
`l₁`; if `w` is a witness for `s`, the honest prover runs with randomness `r` from `l₁`, and
`A2 st` judges its proof. The value is the probability that `A2` outputs `true`, and `0` when
`w` is not a witness. -/
noncomputable def realGame (Rel : S → Wt → Prop) [DecidableRel Rel]
    (A1 : OracleComp Y (S × Wt × St)) (A2 : St → Pf → OracleComp Y Bool)
    (prove : S → Wt → R → OracleComp Y Pf) : ℝ :=
  expect (fun z l₁ => if Rel z.1 z.2.1 then
      avg (fun r => expect accept ((prove z.1 z.2.1 r).bind (A2 z.2.2)) l₁) else 0) A1 []

/-- The simulated game. As `realGame`, but the proof and the entries programmed into the oracle
come from the simulator, which sees the statement and not the witness; the programmed entries
are appended after the adversary's log. -/
noncomputable def simGame (Rel : S → Wt → Prop) [DecidableRel Rel]
    (A1 : OracleComp Y (S × Wt × St)) (A2 : St → Pf → OracleComp Y Bool)
    (sim : S → R' → Pf × Log Y) : ℝ :=
  expect (fun z l₁ => if Rel z.1 z.2.1 then
      avg (fun r' => expect accept (A2 z.2.2 (sim z.1 r').1) (l₁ ++ (sim z.1 r').2)) else 0) A1 []

/-- Honest-verifier zero knowledge in the random oracle model, from the empty log: for every
statement with a witness and every distinguisher with at most `Q2` queries, the honest proof
followed by the distinguisher (from the prover's final log) and the simulated proof followed by
the distinguisher (from the simulator's programmed log) accept with probabilities within `ε`. -/
def HvzkRom (Rel : S → Wt → Prop) (prove : S → Wt → R → OracleComp Y Pf)
    (sim : S → R' → Pf × Log Y) (Q2 : ℕ) (ε : ℝ) : Prop :=
  ∀ s w, Rel s w → ∀ D : Pf → OracleComp Y Bool, (∀ π, (D π).QueryBound Q2) →
    |avg (fun r => expect (fun π P => expect accept (D π) P) (prove s w r) []) -
      avg (fun r' => expect accept (D (sim s r').1) (sim s r').2)| ≤ ε

/-- Every fixed query is a key of the honest prover's final log, run from the empty log, with
probability at most `δ` averaged over the prover's randomness. -/
def ProverUnpredictable (Rel : S → Wt → Prop) (prove : S → Wt → R → OracleComp Y Pf)
    (δ : ℝ) : Prop :=
  ∀ s w, Rel s w → ∀ x : X, avg (fun r => prob (fun _ P => x ∈ P.keys) (prove s w r) []) ≤ δ

/-- Every fixed query is a key of the simulator's programmed log for at most a fraction `δ` of
the simulator's randomness. -/
def SimUnpredictable (Rel : S → Wt → Prop) (sim : S → R' → Pf × Log Y) (δ : ℝ) : Prop :=
  ∀ s w, Rel s w → ∀ x : X,
    ((Finset.univ.filter fun r' => x ∈ (sim s r').2.keys).card : ℝ) / Fintype.card R' ≤ δ

/-- **Zero knowledge from HVZK in the random oracle model.** Against an adversary whose first
phase makes at most `Q1` queries and whose second phase makes at most `Q2`, the real and
simulated games differ by at most `εhvzk + Q1 * (δP + δS)`. -/
theorem nizk_of_hvzkRom [Nonempty R] [Nonempty R'] (Rel : S → Wt → Prop) [DecidableRel Rel]
    (A1 : OracleComp Y (S × Wt × St)) (A2 : St → Pf → OracleComp Y Bool)
    (prove : S → Wt → R → OracleComp Y Pf) (sim : S → R' → Pf × Log Y)
    {Q1 Q2 : ℕ} {εhvzk δP δS : ℝ}
    (hA1 : A1.QueryBound Q1) (hA2 : ∀ st π, (A2 st π).QueryBound Q2)
    (hzk : HvzkRom Rel prove sim Q2 εhvzk) (hP : ProverUnpredictable Rel prove δP)
    (hS : SimUnpredictable Rel sim δS)
    (hε : 0 ≤ εhvzk) (hδP : 0 ≤ δP) (hδS : 0 ≤ δS) :
    |realGame Rel A1 A2 prove - simGame Rel A1 A2 sim| ≤ εhvzk + Q1 * (δP + δS) := by
  unfold realGame simGame
  refine abs_expect_sub_le_of_outcome fun z l₁ hout => ?_
  obtain ⟨s, w, st⟩ := z
  dsimp only
  by_cases hR : Rel s w
  swap
  · rw [ite_eq_right hR, ite_eq_right hR, sub_self, abs_zero]
    have : (0 : ℝ) ≤ Q1 * (δP + δS) := by positivity
    linarith
  rw [ite_eq_left hR, ite_eq_left hR]
  have hlen : l₁.keys.length ≤ Q1 := by
    have := hout.length_le hA1
    simpa [List.keys] using this
  let D : Pf → OracleComp Y Bool := fun π => absorb l₁ (A2 st π)
  have hD : ∀ π, (D π).QueryBound Q2 := fun π => queryBound_absorb l₁ (hA2 st π)
  -- The honest side: real run versus honest view followed by `D`.
  have hreal : |avg (fun r => expect accept ((prove s w r).bind (A2 st)) l₁) -
      avg (fun r => expect (fun π P => expect accept (D π) P) (prove s w r) [])| ≤ Q1 * δP := by
    refine (abs_avg_sub_le_avg _ _).trans ?_
    have hpt : ∀ r, |expect accept ((prove s w r).bind (A2 st)) l₁ -
        expect (fun π P => expect accept (D π) P) (prove s w r) []| ≤
        (l₁.keys.map fun x => prob (fun _ P => x ∈ P.keys) (prove s w r) []).sum := by
      intro r
      rw [expect_bind]
      have h := abs_expect_append_sub_le (f := fun π L => expect accept (A2 st π) L)
        (g := fun π P => expect accept (D π) P)
        (fun _ _ => expect_nonneg_of accept_nonneg _ _)
        (fun _ _ => expect_le_one_of accept_le_one _ _)
        (fun _ _ => expect_nonneg_of accept_nonneg _ _)
        (fun _ _ => expect_le_one_of accept_le_one _ _) l₁
        (fun π P hP => (expect_absorb accept l₁ (A2 st π) P hP).symm) (prove s w r) []
        (by simp)
      rw [List.append_nil] at h
      refine h.trans ((prob_mono (fun _ P hP => ?_) _ _).trans
        (prob_exists_mem_le l₁.keys (fun x _ P => x ∈ P.keys) _ _))
      obtain ⟨x, hx, hx1⟩ := hP
      exact ⟨x, hx1, hx⟩
    refine (avg_mono hpt).trans ?_
    rw [avg_listSum]
    refine (listSum_le _ _ fun x _ => hP s w hR x).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hδP
  -- The simulated side: `D` from the programmed log versus `A2` from `l₁` and the programmed log.
  have hsim : |avg (fun r' => expect accept (D (sim s r').1) (sim s r').2) -
      avg (fun r' => expect accept (A2 st (sim s r').1) (l₁ ++ (sim s r').2))| ≤ Q1 * δS := by
    refine (abs_avg_sub_le_avg _ _).trans ?_
    have hpt : ∀ r', |expect accept (D (sim s r').1) (sim s r').2 -
        expect accept (A2 st (sim s r').1) (l₁ ++ (sim s r').2)| ≤
        if ∃ x ∈ l₁.keys, x ∈ (sim s r').2.keys then (1 : ℝ) else 0 := by
      intro r'
      by_cases hE : ∃ x ∈ l₁.keys, x ∈ (sim s r').2.keys
      · rw [ite_eq_left hE, abs_le]
        have := expect_nonneg_of accept_nonneg (D (sim s r').1) (sim s r').2
        have := expect_le_one_of accept_le_one (D (sim s r').1) (sim s r').2
        have := expect_nonneg_of accept_nonneg (A2 st (sim s r').1) (l₁ ++ (sim s r').2)
        have := expect_le_one_of accept_le_one (A2 st (sim s r').1) (l₁ ++ (sim s r').2)
        constructor <;> linarith
      · rw [ite_eq_right hE]
        have hdisj : ∀ x ∈ (sim s r').2.keys, x ∉ l₁.keys := fun x hx hx1 => hE ⟨x, hx1, hx⟩
        have h := expect_absorb accept l₁ (A2 st (sim s r').1) _ hdisj
        rw [show expect accept (A2 st (sim s r').1) (l₁ ++ (sim s r').2) =
          expect accept (D (sim s r').1) (sim s r').2 from h, sub_self, abs_zero]
    refine (avg_mono hpt).trans ((avg_ind_exists_le l₁.keys
      (fun x r' => x ∈ (sim s r').2.keys) fun x _ => hS s w hR x).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hδS))
  have hmid := hzk s w hR D hD
  calc _ ≤ |avg (fun r => expect accept ((prove s w r).bind (A2 st)) l₁) -
          avg (fun r => expect (fun π P => expect accept (D π) P) (prove s w r) [])| +
        |avg (fun r => expect (fun π P => expect accept (D π) P) (prove s w r) []) -
          avg (fun r' => expect accept (A2 st (sim s r').1) (l₁ ++ (sim s r').2))| :=
        abs_sub_le _ _ _
    _ ≤ Q1 * δP + (εhvzk + Q1 * δS) := by
        refine add_le_add hreal ((abs_sub_le _ _ _).trans (add_le_add hmid hsim))
    _ = εhvzk + Q1 * (δP + δS) := by ring

/-- **HVZK from hidden entries.** Suppose that, for a statement with a witness, the honest view
is within `εalg` (against every distinguisher with at most `Q2` queries) of the following: draw
`u` uniformly, give the public proof `(pub s u).1` and let the oracle hold the public entries
`(pub s u).2` followed by hidden entries `H s w u σ` for a uniform `σ`. The simulator draws `u`
and `σ'` and outputs the same public part followed by its own hidden entries `H' s u σ'`. If
every fixed query is a hidden key for at most a fraction `δ` (resp. `δ'`) of the hidden
randomness, the simulator meets `HvzkRom` with `εalg + Q2 * (δ + δ')`. -/
theorem hvzkRom_of_hidden {U Ω Ω' : Type*} [Fintype U] [Nonempty U] [Fintype Ω] [Nonempty Ω]
    [Fintype Ω'] [Nonempty Ω'] (Rel : S → Wt → Prop) (prove : S → Wt → R → OracleComp Y Pf)
    (pub : S → U → Pf × Log Y) (H : S → Wt → U → Ω → Log Y) (H' : S → U → Ω' → Log Y)
    {Q2 : ℕ} {εalg δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (halg : ∀ s w, Rel s w → ∀ D : Pf → OracleComp Y Bool, (∀ π, (D π).QueryBound Q2) →
      |avg (fun r => expect (fun π P => expect accept (D π) P) (prove s w r) []) -
        avg (fun u => avg (fun σ => expect accept (D (pub s u).1) ((pub s u).2 ++ H s w u σ)))|
        ≤ εalg)
    (hH : ∀ s w, Rel s w → ∀ u x,
      ((Finset.univ.filter fun σ => x ∈ (H s w u σ).keys).card : ℝ) / Fintype.card Ω ≤ δ)
    (hH' : ∀ s u x,
      ((Finset.univ.filter fun σ' => x ∈ (H' s u σ').keys).card : ℝ) / Fintype.card Ω' ≤ δ') :
    HvzkRom Rel prove
      (fun s (r' : U × Ω') => ((pub s r'.1).1, (pub s r'.1).2 ++ H' s r'.1 r'.2)) Q2
      (εalg + Q2 * (δ + δ')) := by
  intro s w hR D hD
  rw [avg_prod]
  have hacc : ∀ (c : OracleComp Y Bool) (l : Log Y),
      expect accept c l = expect (fun b _ => (if b then (1 : ℝ) else 0)) c l := fun _ _ => rfl
  have hhid_pt : ∀ u, |avg (fun σ => expect accept (D (pub s u).1) ((pub s u).2 ++ H s w u σ)) -
      avg (fun σ' => expect accept (D (pub s u).1) ((pub s u).2 ++ H' s u σ'))| ≤ Q2 * (δ + δ') := by
    intro u
    simp_rw [hacc]
    have hD_u : (D (pub s u).1).QueryBound Q2 := hD (pub s u).1
    have hH_u := hH s w hR u
    have hH'_u := hH' s u
    exact abs_avg_expect_hidden_sub_avg_le (Ω := Ω) (Ω' := Ω') (α := Bool)
      (g := fun b => if b then (1 : ℝ) else 0)
      (fun b => by cases b <;> norm_num) (fun b => by cases b <;> norm_num)
      (pub s u).2 (H s w u) (H' s u) hδ hδ' hH_u hH'_u hD_u
  have hhid := abs_avg_sub_le hhid_pt
  have := halg s w hR D hD
  calc _ ≤ _ := abs_sub_le _ (avg (fun u => avg (fun σ => expect accept (D (pub s u).1)
          ((pub s u).2 ++ H s w u σ)))) _
    _ ≤ εalg + Q2 * (δ + δ') := add_le_add this hhid

end Program

end Cryptix.CertiFRI.Oracle
