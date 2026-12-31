import Cryptix.CertiAkita.RootChallenge
import Cryptix.CertiAkita.RootPairs
import CryptixProofs.CertiAkita.ChallengeChain
import CryptixProofs.CertiAkita.TaggedImagesRate
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced

/-!
# Coverage of the root sign-flip pairs

Fix a coordinate. Flipping its sign partitions the challenge alphabet
into disjoint pairs. A sample missing a pair at that coordinate visits
at most one endpoint of every pair. Choose an orientation extending the
visited endpoints. Each fixed orientation occupies half the alphabet,
and all independent draws must lie in that half.
-/

noncomputable section

namespace Cryptix.CertiAkita.RootBatch

open Cryptix.CertiFRI.Oracle FoldExtract
open scoped Classical

variable {q : ℕ} (p : Params q)

/-- The actual 512-bit decoder is uniform on every admitted prefix.
The unused sign coordinates remain unrestricted. -/
theorem challenge_balanced (width : p.count ≤ 256) : Balanced (challenge p) := by
  let inc := fun i : Fin p.count => i.castLE width
  have inj : Function.Injective inc := by
    intro i j eq
    exact Fin.ext (congrArg (@Fin.val 256) eq)
  have all := Balanced.of_bijective OracleReplay.Tagged.sign_bijective
  have keep := Balanced.precomp_injective (α := Fin 4) inj
  have signs := Balanced.postcomp (ι := Fin p.count)
    (Balanced.of_equiv Quantum.signEquiv.symm)
  exact signs.comp (keep.comp all)

private def positive : Sign → Bool
  | .one | .x => true
  | .negOne | .negX => false

private theorem positive_flip (s : Sign) : positive s.flip = !positive s := by cases s <;> rfl

variable (i : Fin p.count)

private abbrev Rep := {c : Challenge p // positive (c i) = true}

private def representative (c : Challenge p) : Rep p i :=
  ⟨if positive (c i) then c else change p c i, by
    split
    · assumption
    · next h => simp [positive_flip, h]⟩

/-- The positive endpoint identifies the pair. The bit identifies the
actual endpoint, including when the monomial is `X`. -/
private def splitPair : Challenge p ≃ Rep p i × Bool where
  toFun c := (representative p i c, positive (c i))
  invFun b := if b.2 then b.1.val else change p b.1.val i
  left_inv c := by
    by_cases h : positive (c i) = true <;> simp [representative, h]
  right_inv b := by
    obtain ⟨⟨c,h⟩,bit⟩ := b
    cases bit <;> simp [representative, positive_flip, h]

private abbrev Orientation := Rep p i → Bool

private theorem orientation_card :
    Fintype.card (Orientation p i) = 2^(4^p.count / 2) := by
  have h := Quantum.challenge_card p
  rw [Fintype.card_congr (splitPair p i), Fintype.card_prod, Fintype.card_bool] at h
  have rep : Fintype.card (Rep p i) = 4^p.count / 2 := by omega
  rw [Fintype.card_fun, rep, Fintype.card_bool]

private def selected (side : Orientation p i) (c : Challenge p) : Prop :=
  positive (c i) = side (representative p i c)

private theorem selected_rate (side : Orientation p i) :
    FractionLE (selected p i side) (1/2) := by
  let pick := fun r : Rep p i => (splitPair p i).symm (r, side r)
  refine ⟨Finset.univ.image pick, ?_, ?_⟩
  · have count : (Finset.univ.image pick).card ≤ Fintype.card (Rep p i) :=
      Finset.card_image_le.trans_eq (Finset.card_univ)
    refine (Nat.cast_le.mpr count).trans_eq ?_
    rw [Fintype.card_congr (splitPair p i), Fintype.card_prod, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  · intro c hc
    refine Finset.mem_image.mpr ⟨representative p i c, Finset.mem_univ _, ?_⟩
    unfold selected at hc
    unfold pick
    rw [← hc]
    exact (splitPair p i).symm_apply_apply c

private theorem orient {k : ℕ} (cs : Fin k → Challenge p)
    (miss : ¬ ∃ a b : Fin k, cs b = change p (cs a) i) :
    ∃ side : Orientation p i, ∀ j, selected p i side (cs j) := by
  let side := fun r : Rep p i => decide (∃ a, cs a = r.val)
  refine ⟨side, fun j => ?_⟩
  by_cases h : positive (cs j i) = true
  · simp only [selected, h, side, representative, ↓reduceIte, true_eq_decide_iff]
    exact ⟨j, rfl⟩
  · have absent : ¬ ∃ a, cs a = change p (cs j) i := fun h' => miss ⟨j, h'⟩
    simp [selected, side, representative, h, absent]

theorem all_rate {A : Type} [Fintype A] (P : A → Prop) (h : FractionLE P (1/2))
    (k : ℕ) : FractionLE (fun ys : Fin k → A => ∀ j, P (ys j)) (1 / 2^k) := by
  obtain ⟨s, hs, mem⟩ := h
  refine ⟨Fintype.piFinset (fun _ : Fin k => s), ?_, fun ys hy =>
    Fintype.mem_piFinset.mpr fun j => mem _ (hy j)⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
  simpa only [mul_pow, div_pow, one_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hs k

private theorem union_rate {I A : Type} [Fintype I] [Fintype A] (P : I → A → Prop)
    {ε : ℝ} (h : ∀ j, FractionLE (P j) ε) :
    FractionLE (fun u => ∃ j, P j u) (Fintype.card I * ε) := by
  have all := FractionLE.exists_mem_list (Finset.univ : Finset I).toList (fun j _ => h j)
  simpa only [Finset.length_toList, Finset.card_univ, Finset.mem_toList, Finset.mem_univ,
    true_and] using all

private theorem miss_rate (width : p.count ≤ 256) (k : ℕ) :
    FractionLE (fun ys : Fin k → TerminalBatch.Word =>
      ¬ ∃ a b : Fin k, challenge p (ys b) = change p (challenge p (ys a)) i)
      (2^((4^p.count : ℕ)/2) * (1 / 2^k)) := by
  let event := fun side : Orientation p i => fun ys : Fin k → TerminalBatch.Word =>
    ∀ j, selected p i side (challenge p (ys j))
  have each : ∀ side, FractionLE (event side) (1 / 2^k) := fun side =>
    all_rate _ ((selected_rate p i side).comap (challenge_balanced p width)) k
  have bound := union_rate event each
  rw [orientation_card, Nat.cast_pow, Nat.cast_ofNat] at bound
  exact bound.mono_left fun ys h => orient p i (fun j => challenge p (ys j)) h

/-- Failure to obtain a usable sibling pair at any coordinate, over
independent words. Different coordinates may use different pairs. -/
theorem coverage_rate {q : ℕ} [NeZero q] (p : Params q) (width : p.count ≤ 256) (k : ℕ) :
    FractionLE (fun answers : Fin k → TerminalBatch.Word =>
      ¬ Covered p (fun j => challenge p (answers j)))
      ((p.count : ℝ) * 2^((4^p.count : ℕ)/2) / 2^k) := by
  let miss := fun i : Fin p.count => fun ys : Fin k → TerminalBatch.Word =>
    ¬ ∃ a b : Fin k, challenge p (ys b) = change p (challenge p (ys a)) i
  have bound := union_rate miss (fun j => miss_rate p j width k)
  rw [Fintype.card_fin, ← mul_assoc, mul_one_div] at bound
  exact bound.mono_left fun _ h => not_forall.mp h

end Cryptix.CertiAkita.RootBatch
