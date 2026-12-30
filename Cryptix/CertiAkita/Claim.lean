import Cryptix.CertiAkita.Protocol

/-!
# Evaluation consistency for fixed interactive messages

For one commitment, point, message sequence and verifier tape, the accepted
evaluation is unique if the public scalar weight and the Stage 2 challenges
are nonzero in the field. This is a deterministic check of how the input
claim propagates. It says nothing about two different proofs or two
different challenge tapes.
-/

namespace Cryptix.CertiAkita

open Sumcheck

variable {q : Nat} [NeZero q]

private theorem cancel (field : ∀ a b : Fin q, a*b = 0 → a = 0 ∨ b = 0)
    {r a b : Fin q} (hr : r ≠ 0) (h : r*a = r*b) : a = b := by
  have hz : r*(a-b) = 0 := by grind only
  have := (field _ _ hz).resolve_left hr
  grind only

/-- With the messages fixed, the final check determines the initial
cubic sum-check claim by reversing the rounds. -/
theorem Sumcheck.fixed_target (field : ∀ a b : Fin q, a*b = 0 → a = 0 ∨ b = 0)
    (rs : List (Fin q)) (msgs : List (FusedMsg q)) (x y w m a : Fin q)
    (hr : ∀ r ∈ rs, r ≠ 0) (hx : checkFused rs msgs x w m a = true)
    (hy : checkFused rs msgs y w m a = true) : x = y := by
  induction rs generalizing msgs x y with
  | nil =>
    cases msgs <;> simp [checkFused] at hx hy
    exact hx.trans hy.symm
  | cons r rs ih =>
    cases msgs with
    | nil => contradiction
    | cons msg msgs =>
      rw [checkFused] at hx hy
      have h := ih msgs _ _ (fun i hi => hr i (by simp [hi])) hx hy
      apply cancel field (hr r (by simp))
      unfold FusedMsg.next at h
      grind only

private theorem scalar_weight (cm op : R q) (v α : Fin q) (ts : List (Fin q)) :
    mle ts (Params.target cm op v α) =
      v * weight ts 8 + mle ts (Params.target cm op 0 α) := by
  have l : Linear (mle ts) := linear_mle ts (fun i x => x i) (fun _ _ _ _ => rfl)
  have e : Linear (fun x : Nat → Fin q => x 8) := fun _ _ _ => rfl
  have h : Params.target cm op v α =
      fun i => v * basis i 8 + Params.target cm op 0 α i := by
    funext i
    unfold Params.target basis
    split <;> split <;> grind
  rw [h, l, e.eval_columns]

namespace Params

variable (p : Params q)

/-- Every point coordinate in the last sum-check and the scalar row's
batching weight must be nonzero for this fixed-tape statement. -/
def Regular (d : Coins q) : Prop :=
  weight d.tau1 8 ≠ 0 ∧ ∀ x ∈ d.finalPoint.coords, x ≠ 0

theorem value_unique (field : ∀ a b : Fin q, a*b = 0 → a = 0 ∨ b = 0)
    (cm : R q) (r : Point q) (v v' : Fin q) (d : Coins q) (π : Proof q) (hd : Regular d)
    (h : p.verify cm r v d π = true) (h' : p.verify cm r v' d π = true) :
    v = v' := by
  simp only [verify, Bool.and_eq_true] at h h'
  have hv := h.1.2
  have hv' := h'.1.2
  unfold verifyFused at hv hv'
  have he := Sumcheck.fixed_target field _ _ _ _ _ _ _ hd.2 hv hv'
  rw [scalar_weight, scalar_weight cm π.opening v'] at he
  apply cancel field hd.1
  grind only

/-- An honest transcript under regular coins verifies exactly the correct
evaluation when dimensions and the final bound check pass. -/
theorem verify_value_iff (field : ∀ a b : Fin q, a*b = 0 → a = 0 ∨ b = 0)
    (f : Nat → Fin q) (r : Point q) (v : Fin q) (d : Coins q) (hd : Regular d)
    (hf : p.Fits r d) (hb : Terminal.inBound p.cap (p.prove f r d).terminal = true) :
    p.verify (p.commit f) r v d (p.prove f r d) = true ↔ v = value f r := by
  have ht := (p.verify_prove_iff f r d).mpr ⟨hf, hb⟩
  exact ⟨fun hv => p.value_unique field _ _ _ _ _ _ hd hv ht, by rintro rfl; exact ht⟩

end Params
end Cryptix.CertiAkita
