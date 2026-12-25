import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixed

/-!
# Every pinned key is covered by one of the two pinned soundness theorems

The pinned byte-level soundness theorems are stated for two kinds of keys:

* `verifyBytesPinned_soundness_v6_569_keyed_checked` (`P3/VerifyBytesPinnedKeyedChecked.lean`)
  for the keys `keyWith k₀ d`, whose commitment to the fixed traces is the single root `d`;
* `verifyBytesPinned_soundness_v6_569_noFixed` (`P3/VerifyBytesPinnedNoFixed.lean`) for the keys
  whose pinned system has no preprocessed index.

`Key.pinned_cases`: a key that passes its checks and describes a pinned system is of one of the
two kinds. A system is built only for cap height `0` and a commitment of at most one root
(`Key.buildSystem`). With a root `d` the key is `keyWith k d`, and every key `keyWith k d'` has
the system with commitment `d'`, so the keyed theorem applies with `k₀ = k`. Without a
commitment, the trailer check (`Key.trailerOk`) admits no preprocessed index: it counts the
circuits with an index, and asks for a count of zero when there is no commitment.

## Contents

* `trailerBody`, `trailerBody_spec`, `forIn_count`: the loop of `Key.trailerOk` and what each
  step does to the count of indexed circuits.
* `Key.trailerOk_none`: without a commitment, the trailer check admits no preprocessed index.
* `Key.trailerOk_of_check`, `Key.pinned_cases`.
-/

namespace Cryptix.CertiFRI.P3.PinnedKeyCoverage

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
  Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed

/-! ## The loop of the trailer check -/

/-- A loop over a list in `Id` whose steps either stop with the result `some false`, or go on
with no result and a count that does not decrease, positive after every index satisfying `P`:
if the loop ends with no result, its final count is positive after every index of the list
satisfying `P`. -/
theorem forIn_count {β : Type} (P : ℕ → Prop) (cnt : β → ℕ) (res : β → Option Bool)
    (f : ℕ → β → Id (ForInStep β))
    (hf : ∀ ci s, (∃ s', f ci s = .done s' ∧ res s' = some false) ∨
      (∃ s', f ci s = .yield s' ∧ res s' = none ∧ cnt s ≤ cnt s' ∧ (P ci → 0 < cnt s'))) :
    ∀ (L : List ℕ) (s : β), res s = none →
      (res (forIn L s f).run = none ∨ res (forIn L s f).run = some false) ∧
      (res (forIn L s f).run = none →
        cnt s ≤ cnt (forIn L s f).run ∧ ∀ ci ∈ L, P ci → 0 < cnt (forIn L s f).run)
  | [], s, hs => ⟨Or.inl hs, fun _ => ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
  | a :: as, s, hs => by
    rw [List.forIn_cons]
    rcases hf a s with ⟨s', h, hr⟩ | ⟨s', h, hr, hle, hp⟩
    · rw [h]
      exact ⟨Or.inr hr, fun h' => absurd (hr.symm.trans h') (by simp)⟩
    · rw [h]
      obtain ⟨ih1, ih2⟩ := forIn_count P cnt res f hf as s' hr
      refine ⟨ih1, fun hn => ?_⟩
      obtain ⟨hle', hall⟩ := ih2 hn
      refine ⟨hle.trans hle', fun ci hci hP => ?_⟩
      rcases List.mem_cons.mp hci with rfl | hci
      · exact lt_of_lt_of_le (hp hP) hle'
      · exact hall ci hci hP

/-- The body of the loop of `Key.trailerOk`, on the state (result, count of indexed circuits,
largest log height of a fixed trace). -/
def trailerBody (k : Key) (ci : ℕ) (s : Option Bool × ℕ × ℕ) :
    Id (ForInStep (Option Bool × ℕ × ℕ)) :=
  match k.preprocessedIndices.getD ci none with
  | none =>
    if ((k.circuits.getD ci default).preprocessedHeight != 0) = true then
      pure (ForInStep.done (some false, s.2.1, s.2.2))
    else pure (ForInStep.yield (none, s.2.1, s.2.2))
  | some v =>
    if (!(k.circuits.getD ci default).preprocessedHeight != 0 || v != s.2.1) = true then
      pure (ForInStep.done (some false, s.2.1, s.2.2))
    else
      pure (ForInStep.yield
        (none, s.2.1 + 1, max s.2.2 (k.circuits.getD ci default).preprocessedHeight.log2))

/-- A step of the trailer loop stops with `some false`, or goes on with a count that does not
decrease, positive after an indexed circuit. -/
theorem trailerBody_spec (k : Key) (ci : ℕ) (s : Option Bool × ℕ × ℕ) :
    (∃ s', trailerBody k ci s = .done s' ∧ s'.1 = some false) ∨
      (∃ s', trailerBody k ci s = .yield s' ∧ s'.1 = none ∧ s.2.1 ≤ s'.2.1 ∧
        ((k.preprocessedIndices.getD ci none).isSome = true → 0 < s'.2.1)) := by
  unfold trailerBody
  split
  · rename_i hn
    split
    · exact Or.inl ⟨_, rfl, rfl⟩
    · exact Or.inr ⟨_, rfl, rfl, le_rfl, fun h => by simp [hn] at h⟩
  · split
    · exact Or.inl ⟨_, rfl, rfl⟩
    · exact Or.inr ⟨_, rfl, rfl, Nat.le_succ _, fun _ => Nat.succ_pos _⟩

/-- **Without a commitment, the trailer check admits no preprocessed index.** -/
theorem Key.trailerOk_none {k : Key} (h : k.trailerOk = true) (hc : k.preprocessedCommit = none) :
    k.preprocessedIndices.all Option.isNone = true := by
  simp only [Key.trailerOk] at h
  split at h
  · exact absurd h (by decide)
  rename_i hsz
  have hsize : [:k.circuits.size].size = k.circuits.size := by simp [Std.Legacy.Range.size]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hsize] at h
  generalize hR : (forIn (m := Id) (List.range' _ _ _) ((none : Option Bool), (0 : ℕ), (0 : ℕ))
    _ : Id (Option Bool × ℕ × ℕ)) = R at h
  have hR' : forIn (m := Id) (List.range' 0 k.circuits.size 1)
      ((none : Option Bool), (0 : ℕ), (0 : ℕ)) (trailerBody k) = R := hR
  obtain ⟨hres, hcnt⟩ := forIn_count (fun ci => (k.preprocessedIndices.getD ci none).isSome = true)
    (fun s => s.2.1) (fun s => s.1) (trailerBody k) (trailerBody_spec k)
    (List.range' 0 k.circuits.size 1) (none, 0, 0) rfl
  rw [hR'] at hres hcnt
  rw [Id.run_bind] at h
  rcases hres with hn | hf
  · rw [hn] at h
    simp only [hc, Id.run_pure, beq_iff_eq] at h
    have hall := (hcnt hn).2
    rw [h] at hall
    have hsz' : k.preprocessedIndices.size = k.circuits.size := by simpa using hsz
    rw [Array.all_eq_true_iff_forall_mem]
    intro o ho
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ho
    by_contra hs
    have hget : k.preprocessedIndices.getD i none = k.preprocessedIndices[i] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact absurd (hall i (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩)
      (by rw [hget]; exact Option.isSome_iff_ne_none.mpr (by simpa using hs))) (lt_irrefl 0)
  · rw [hf] at h
    simp at h

/-! ## The two kinds of pinned keys -/

theorem Key.trailerOk_of_check {k : Key} (h : k.check = true) : k.trailerOk = true := by
  simp only [Key.check, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · exact absurd h (by decide)
  · simp only [Bool.and_eq_true] at h
    exact h.2

/-- **Every pinned key is covered by one of the two pinned soundness theorems.** A key that
passes its checks and describes a pinned system `sys` either has no preprocessed index in `sys`
(the hypothesis `hnf` of `verifyBytesPinned_soundness_v6_569_noFixed`), or commits to its fixed
traces by a single root `d`, is `keyWith k d`, and every key `keyWith k d'` describes
`sys.withFixedCommit d'` (so `(keyWith k default).check` and
`(keyWith k default).toPinnedSystem = some (sys.withFixedCommit default)`, the hypotheses of
`verifyBytesPinned_soundness_v6_569_keyed_checked` at `k₀ = k`, hold). -/
theorem Key.pinned_cases {k : Key} {sys : System Goldilocks Digest} (hck : k.check = true)
    (hks : k.toPinnedSystem = some sys) :
    sys.preprocessedIndices.all Option.isNone = true ∨
      ∃ d, k.preprocessedCommit = some #[d] ∧ keyWith k d = k ∧
        (keyWith k default).check = true ∧
        ∀ d', (keyWith k d').toPinnedSystem = some (sys.withFixedCommit d') := by
  obtain ⟨hi, -⟩ := toPinnedSystem_indices hks
  cases hc : k.preprocessedCommit with
  | none => exact Or.inl (hi ▸ Key.trailerOk_none (Key.trailerOk_of_check hck) hc)
  | some cap =>
    right
    unfold Key.toPinnedSystem Key.buildSystem at hks
    split_ifs at hks with h₁ h₂
    rw [hc] at hks
    simp only at hks
    split at hks
    · rename_i d hd
      have hcap : cap = #[d] := by
        cases cap; simp_all
      subst hcap
      have hkd : keyWith k d = k := by
        cases k; simp_all [keyWith]
      refine ⟨d, rfl, hkd, ?_, fun d' => ?_⟩
      · rw [VerifyBytesPinnedKeyed.keyWith_check k default d, hkd]
        exact hck
      · unfold Key.toPinnedSystem Key.buildSystem
        simp only [keyWith, h₁, h₂, ↓reduceIte] at hks ⊢
        cases hks
        rfl
    · simp at hks

end Cryptix.CertiFRI.P3.PinnedKeyCoverage
