import CryptixProofs.CertiFRI.Theory.Oracle.Prob
import CryptixProofs.CertiFRI.P3.ChallengerUniformCore

/-!
# Rejection sampling against a random word stream

The challenger samples a Goldilocks element by rejection and an element of the
cubic extension as three such samples (`ChallengerState.sampleBaseWith`,
`ChallengerState.sampleExt3?`). This file states what that sampling returns
when the words are independent and uniform, in the probability vocabulary of
`Theory/Oracle/Prob.lean`: the word stream is a random oracle `WordAns` whose
query `i` is answered with word `i`.

* `rejectM n i` is rejection sampling with fuel `n` from position `i`;
  `run_rejectM` and `sampleBaseWith_eq_run` say that against a fixed stream it
  returns what `sampleBaseWith` returns from a state whose next words are
  that stream.
* `prob_rejectM_some`: from a log in which no position from `i` on has been
  read, `rejectM n i` returns a given element with probability exactly
  `acceptProb n`, the same for every element; `prob_rejectM_none`: it fails
  with probability `rejectProb n`. With `order_mul_acceptProb_add`, the
  element is uniform on the field conditional on success.
* `prob_rejectM_mem_le`: an element of a set `S` is returned with probability
  at most `|S| / p`.
* `ext3M n i` samples the three coordinates in turn;
  `prob_ext3M_some` gives each element of `GoldilocksExt3` the probability
  `acceptProb n ^ 3`, and `prob_ext3M_mem_le` bounds the probability of
  landing in `S` by `|S| / p ^ 3`.

So a bad event that is a set `S` of challenges has probability at most
`|S| / |K|` under the executable sampling, as under the uniform challenges of
the ideal challenger: the additive error of the sampling is zero. Failure
returns `none`, and the verifier then rejects.

Not covered: that the bytes the challenger samples are independent and
uniform. They are the bytes of digests of the transcript, and that they behave
as a fresh uniform stream is the content of the link between the byte-level
and the field-level oracle (`P3/ByteLink.lean`).
-/

namespace Cryptix.CertiFRI.P3.ChallengerUniform

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp

/-- The answers of the word-stream oracle: query `i` is answered with word `i`
of the stream. -/
abbrev WordAns : ℕ → Type := fun _ => UInt64

/-- Rejection sampling with fuel `n` reading the stream from position `i`: the
first canonical word among words `i` to `i + n - 1`, with the position after
it, or `none`. -/
def rejectM : ℕ → ℕ → OracleComp WordAns (Option (Goldilocks × ℕ))
  | 0, _ => .pure none
  | n + 1, i => .queryBind i fun w =>
      match Goldilocks.ofCanonical? w with
      | some a => .pure (some (a, i + 1))
      | none => rejectM n (i + 1)

/-- Sampling a cubic-extension element: three rejection samples, the
coordinates `c0`, `c1`, `c2` in turn, each with fuel `n`. -/
def ext3M (n i : ℕ) : OracleComp WordAns (Option (GoldilocksExt3 × ℕ)) :=
  (rejectM n i).bind fun r₀ =>
    match r₀ with
    | none => .pure none
    | some (c0, i₁) => (rejectM n i₁).bind fun r₁ =>
      match r₁ with
      | none => .pure none
      | some (c1, i₂) => (rejectM n i₂).bind fun r₂ =>
        match r₂ with
        | none => .pure none
        | some (c2, i₃) => .pure (some (⟨c0, c1, c2⟩, i₃))

/-! ## Against a fixed stream -/

theorem run_rejectM (W : ∀ j, WordAns j) :
    ∀ (n i : ℕ), ((rejectM n i).run W).map Prod.fst =
      firstCanonical ((List.range n).map fun k => W (i + k))
  | 0, _ => rfl
  | n + 1, i => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show ((match Goldilocks.ofCanonical? (W i) with
      | some a => OracleComp.pure (some (a, i + 1))
      | none => rejectM n (i + 1)).run W).map Prod.fst = _
    have hfun : ((fun k => W (i + k)) ∘ Nat.succ) = fun k => W (i + 1 + k) := by
      funext k
      simp only [Function.comp_apply]
      congr 1
      omega
    rw [hfun, Nat.add_zero]
    simp only [firstCanonical]
    cases Goldilocks.ofCanonical? (W i) with
    | some a => rfl
    | none => exact run_rejectM W n (i + 1)

/-- When the next `n` words of the challenger are words `i` to `i + n - 1` of
the stream `W`, `sampleBaseWith` returns what `rejectM n i` returns against
`W`. -/
theorem sampleBaseWith_eq_run (hash : ByteArray → ByteArray) (n : ℕ) {s : ChallengerState}
    (hs : s.exhausted = false) (W : ∀ j, WordAns j) (i : ℕ)
    (hW : wordStream hash n s = (List.range n).map fun k => W (i + k)) :
    (ChallengerState.sampleBaseWith hash n s).map Prod.fst =
      ((rejectM n i).run W).map Prod.fst := by
  rw [sampleBaseWith_fst hash n hs, run_rejectM, hW]

/-! ## Fresh positions -/

/-- No position from `i` on has been read in the log `l`. -/
def FreshFrom (i : ℕ) (l : Log WordAns) : Prop := ∀ j, i ≤ j → l.dlookup j = none

theorem FreshFrom.append {i : ℕ} {l : Log WordAns} (h : FreshFrom i l) (w : UInt64) :
    FreshFrom (i + 1) (l ++ [⟨i, w⟩]) := by
  intro j hj
  rw [List.dlookup_append, h j (by omega), Option.none_or]
  exact List.dlookup_cons_ne [] (⟨i, w⟩ : Sigma WordAns) (show j ≠ i by omega)

/-- After a run of `rejectM n i` from a log fresh from `i`, the log is fresh
from the position the sampler returns. -/
theorem freshFrom_of_outcome_rejectM :
    ∀ {n i : ℕ} {l l' : Log WordAns} {b : Goldilocks} {j : ℕ},
      FreshFrom i l → Outcome (rejectM n i) l (some (b, j)) l' → FreshFrom j l'
  | 0, _, _, _, _, _, _, h => by
    obtain ⟨hr, _⟩ := outcome_pure.mp h
    cases hr
  | n + 1, i, l, l', b, j, hl, h => by
    obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh (hl i le_rfl) _ _ _).mp h
    cases hc : Goldilocks.ofCanonical? y with
    | some a =>
      simp only [hc] at hy
      obtain ⟨hr, rfl⟩ := outcome_pure.mp hy
      cases hr
      exact hl.append y
    | none =>
      simp only [hc] at hy
      exact freshFrom_of_outcome_rejectM (hl.append y) hy

/-! ## Probabilities -/

-- The audited signatures quantify over every finite enumeration of UInt64.
-- Keep that binder on these declarations, including where a default exists.
set_option linter.concreteInstances false in
theorem card_wordAns [Fintype UInt64] (i : ℕ) : (Fintype.card (WordAns i) : ℝ) = 2 ^ 64 := by
  show (Fintype.card UInt64 : ℝ) = 2 ^ 64
  rw [card_uint64]
  norm_num

set_option linter.concreteInstances false in
theorem card_noncanonical_real [Fintype UInt64] :
    ((Finset.univ.filter fun w : UInt64 => Goldilocks.order ≤ w.toNat).card : ℝ) = 2 ^ 32 - 1 := by
  have h : (Finset.univ.filter fun w : UInt64 => Goldilocks.order ≤ w.toNat).card = 2 ^ 32 - 1 :=
    card_noncanonical
  rw [h]
  norm_num

set_option linter.concreteInstances false in
/-- From a log fresh from `i`, rejection sampling returns a given element with
probability exactly `acceptProb n`. -/
theorem prob_rejectM_some [Fintype UInt64] (a : Goldilocks) :
    ∀ (n i : ℕ) (l : Log WordAns), FreshFrom i l →
      prob (fun r _ => r.map Prod.fst = some a) (rejectM n i) l = acceptProb n
  | 0, i, l, _ => by
    show prob _ (OracleComp.pure none) l = _
    rw [prob_pure]
    simp [acceptProb]
  | n + 1, i, l, hl => by
    show prob _ (OracleComp.queryBind i _) l = _
    rw [prob_queryBind_of_fresh (hl i le_rfl)]
    have hy : ∀ y : UInt64,
        prob (fun r _ => r.map Prod.fst = some a)
            (match Goldilocks.ofCanonical? y with
              | some a => OracleComp.pure (some (a, i + 1))
              | none => rejectM n (i + 1)) (l ++ [⟨i, y⟩]) =
          (if y = a.val then 1 else 0) +
            (if Goldilocks.order ≤ y.toNat then acceptProb n else 0) := by
      intro y
      cases hc : Goldilocks.ofCanonical? y with
      | some b =>
        have hyb : y = b.val := (Goldilocks.ofCanonical?_eq_some_iff.mp hc).symm
        have hlt : ¬ Goldilocks.order ≤ y.toNat := by
          rw [hyb]
          exact Nat.not_le.mpr (Goldilocks.toNat_lt_order b)
        simp only [hlt, ite_false, add_zero]
        rw [prob_pure]
        by_cases hba : b = a
        · subst hba
          simp [hyb]
        · have hne : y ≠ a.val := fun h => hba (Goldilocks.ext (hyb ▸ h))
          simp [hba, hne]
      | none =>
        have hge : Goldilocks.order ≤ y.toNat := Goldilocks.ofCanonical?_eq_none_iff.mp hc
        have hne : y ≠ a.val := by
          intro h
          rw [h] at hge
          exact Nat.not_le.mpr (Goldilocks.toNat_lt_order a) hge
        simp only [hge, hne, ite_true, ite_false, zero_add]
        exact prob_rejectM_some a n (i + 1) _ (hl.append y)
    simp only [hy, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_noncanonical_real, card_wordAns, acceptProb]

set_option linter.concreteInstances false in
/-- From a log fresh from `i`, rejection sampling fails with probability
`rejectProb n`. -/
theorem prob_rejectM_none [Fintype UInt64] :
    ∀ (n i : ℕ) (l : Log WordAns), FreshFrom i l →
      prob (fun r _ => r = none) (rejectM n i) l = rejectProb n
  | 0, i, l, _ => by
    show prob _ (OracleComp.pure none) l = _
    rw [prob_pure]
    simp [rejectProb]
  | n + 1, i, l, hl => by
    show prob _ (OracleComp.queryBind i _) l = _
    rw [prob_queryBind_of_fresh (hl i le_rfl)]
    have hy : ∀ y : UInt64,
        prob (fun r _ => r = none)
            (match Goldilocks.ofCanonical? y with
              | some a => OracleComp.pure (some (a, i + 1))
              | none => rejectM n (i + 1)) (l ++ [⟨i, y⟩]) =
          (if Goldilocks.order ≤ y.toNat then rejectProb n else 0) := by
      intro y
      cases hc : Goldilocks.ofCanonical? y with
      | some b =>
        have hyb : y = b.val := (Goldilocks.ofCanonical?_eq_some_iff.mp hc).symm
        have hlt : ¬ Goldilocks.order ≤ y.toNat := by
          rw [hyb]
          exact Nat.not_le.mpr (Goldilocks.toNat_lt_order b)
        simp only [hlt, ite_false]
        rw [prob_pure]
        simp
      | none =>
        have hge : Goldilocks.order ≤ y.toNat := Goldilocks.ofCanonical?_eq_none_iff.mp hc
        simp only [hge, ite_true]
        exact prob_rejectM_none n (i + 1) _ (hl.append y)
    simp only [hy, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, card_noncanonical_real, card_wordAns, rejectProb]

set_option linter.concreteInstances false in
/-- The union bound over a finite set of elements. -/
theorem prob_exists_mem_le {α β : Type} [DecidableEq β] [Fintype UInt64]
    (c : OracleComp WordAns α) (l : Log WordAns) (P : β → α → Prop) (S : Finset β) :
    prob (fun r _ => ∃ b ∈ S, P b r) c l ≤ ∑ b ∈ S, prob (fun r _ => P b r) c l := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    exact (prob_eq_zero_of_outcome fun _ _ _ h => h).le
  | insert b S hb ih =>
    rw [Finset.sum_insert hb]
    refine (prob_mono (fun r _ h => ?_) c l).trans
      ((prob_or_le (fun r _ => P b r) (fun r _ => ∃ b ∈ S, P b r) c l).trans
        (add_le_add le_rfl ih))
    obtain ⟨b', hb', hP⟩ := h
    rcases Finset.mem_insert.mp hb' with rfl | hS
    · exact Or.inl hP
    · exact Or.inr ⟨b', hS, hP⟩

set_option linter.concreteInstances false in
/-- From a log fresh from `i`, rejection sampling returns an element of `S`
with probability at most `|S| / p`. -/
theorem prob_rejectM_mem_le [Fintype UInt64] (S : Finset Goldilocks) (n i : ℕ)
    (l : Log WordAns) (hl : FreshFrom i l) :
    prob (fun r _ => ∃ a ∈ S, r.map Prod.fst = some a) (rejectM n i) l ≤
      S.card / Goldilocks.order := by
  refine (prob_exists_mem_le (rejectM n i) l (fun a r => r.map Prod.fst = some a) S).trans ?_
  simp only [prob_rejectM_some _ n i l hl, Finset.sum_const, nsmul_eq_mul]
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (acceptProb_le n) (Nat.cast_nonneg _)

set_option linter.concreteInstances false in
/-- The probability of an event after rejection sampling, when every accepted
element other than `c` leads to probability zero and `c` to probability `H`
from any log fresh from the returned position. -/
theorem prob_bind_rejectM [Fintype UInt64] {β : Type} (E : β → Log WordAns → Prop)
    (k : Option (Goldilocks × ℕ) → OracleComp WordAns β) (c : Goldilocks) (H : ℝ)
    (hnone : ∀ l', prob E (k none) l' = 0)
    (hsome : ∀ b j l', FreshFrom j l' → prob E (k (some (b, j))) l' = if b = c then H else 0)
    (n i : ℕ) (l : Log WordAns) (hl : FreshFrom i l) :
    prob E ((rejectM n i).bind k) l = acceptProb n * H := by
  rw [prob_bind]
  have hcongr : expect (fun r l' => prob E (k r) l') (rejectM n i) l =
      expect (fun r l' => H * (if r.map Prod.fst = some c then 1 else 0)) (rejectM n i) l := by
    refine expect_congr_of_outcome fun r l' hout => ?_
    cases r with
    | none => simp [hnone]
    | some p =>
      obtain ⟨b, j⟩ := p
      rw [hsome b j l' (freshFrom_of_outcome_rejectM hl hout)]
      by_cases hb : b = c <;> simp [hb]
  rw [hcongr, expect_const_mul, ← prob_rejectM_some c n i l hl, mul_comm]
  congr 1
  unfold prob
  refine expect_congr_of_outcome fun r l' _ => ?_
  by_cases h : r.map Prod.fst = some c <;> simp [h]

set_option linter.concreteInstances false in
/-- From a log fresh from `i`, sampling a cubic-extension element returns a
given element with probability `acceptProb n ^ 3`. -/
theorem prob_ext3M_some [Fintype UInt64] (e : GoldilocksExt3) (n i : ℕ) (l : Log WordAns)
    (hl : FreshFrom i l) :
    prob (fun r _ => r.map Prod.fst = some e) (ext3M n i) l = acceptProb n ^ 3 := by
  unfold ext3M
  rw [prob_bind_rejectM _ _ e.c0 (acceptProb n ^ 2) (fun _ => by rw [prob_pure]; simp) _ n i l hl]
  · ring
  intro b₀ j₀ l₀ hl₀
  simp only
  rw [prob_bind_rejectM _ _ e.c1 (if b₀ = e.c0 then acceptProb n else 0)
    (fun _ => by rw [prob_pure]; simp) _ n j₀ l₀ hl₀]
  · by_cases h₀ : b₀ = e.c0 <;> simp [h₀, pow_two]
  intro b₁ j₁ l₁ hl₁
  simp only
  rw [prob_bind_rejectM _ _ e.c2 (if b₀ = e.c0 ∧ b₁ = e.c1 then 1 else 0)
    (fun _ => by rw [prob_pure]; simp) _ n j₁ l₁ hl₁]
  · by_cases h₀ : b₀ = e.c0 <;> by_cases h₁ : b₁ = e.c1 <;> simp [h₀, h₁]
  intro b₂ j₂ l₂ _
  simp only
  rw [prob_pure]
  obtain ⟨e₀, e₁, e₂⟩ := e
  by_cases h₀ : b₀ = e₀ <;> by_cases h₁ : b₁ = e₁ <;> by_cases h₂ : b₂ = e₂ <;> simp [h₀, h₁, h₂]

set_option linter.concreteInstances false in
/-- From a log fresh from `i`, sampling a cubic-extension element lands in `S`
with probability at most `|S| / p ^ 3`. -/
theorem prob_ext3M_mem_le [Fintype UInt64] (S : Finset GoldilocksExt3) (n i : ℕ)
    (l : Log WordAns) (hl : FreshFrom i l) :
    prob (fun r _ => ∃ e ∈ S, r.map Prod.fst = some e) (ext3M n i) l ≤
      S.card / (Goldilocks.order : ℝ) ^ 3 := by
  refine (prob_exists_mem_le (ext3M n i) l (fun e r => r.map Prod.fst = some e) S).trans ?_
  simp only [prob_ext3M_some _ n i l hl, Finset.sum_const, nsmul_eq_mul]
  have hle : acceptProb n ^ 3 ≤ 1 / (Goldilocks.order : ℝ) ^ 3 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (acceptProb_nonneg n) (acceptProb_le n) 3
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)

end Cryptix.CertiFRI.P3.ChallengerUniform
