import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model
import CryptixProofs.CertiWHIR.Theory.Multilinear
import CryptixProofs.CertiWHIR.Theory.Sumcheck
import CryptixProofs.CertiWHIR.Theory.WhirZk
import Mathlib.Tactic

/-!
# Soundness & Zero-Knowledge Proofs for Offline Non-Depleting `CertiWHIR` Weight Commitments

Machine-checked Lean 4 theorems (zero `sorry`, zero `native_decide`/`bv_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) for Track C Deliverable 1:

1. **MSB Blinding Evaluation Preservation (`weight_msb_eval_preservation`):**
   For any weight matrix `w` and randomizer `r`, `W_ext = W + Z_H · R` (`msbBlindVec w r`)
   satisfies `mleEval (msbBlindVec w r) (Fin.snoc z 0) = mleEval w z` identically for all `z`.
2. **Multi-Query Round-0 Coset Hiding (`weight_msb_coset_tvDist_zero`):**
   Any `k ≤ N_W` distinct non-zero Round-0 coset evaluations of `W_ext` (including antipodal
   pairs) have exact `tvDist = 0` between ANY two secret weight matrices `w₁, w₂`.
3. **Non-Depleting Infinite-Query Private-Weight `ZOOK` Evaluation Hiding
   (`weight_private_zook_multi_query_hvzk`, `weight_private_zook_multi_query_tvDist_zero`):**
   Across ANY number `Q : ℕ` of evaluation queries `(z_0, ..., z_{Q-1})` — EVEN `Q ≫ |W|` —
   using a fresh uniform mask `m_q` and nonzero challenge `ρ_q ≠ 0` per query, the entire
   sequence of revealed blinded evaluations `(mleEval w (z_q) + ρ_q * mleEval m_q (z_q))_{q < Q}`
   is **perfectly uniform** (`IsUniformPushforward`, hence **`tvDist = 0`** between ANY two
   secret weight matrices `w₁, w₂`)! Linear-algebra / Gaussian-elimination recovery of `W`
   from evaluation openings is information-theoretically impossible across ∞ queries.
4. **Multilinear Schwartz–Zippel & `B2M16 ↔ CertiWHIR` Binding Soundness
   (`mle_schwartz_zippel`, `b2m16_whir_binding_sound_fp5`):**
   If two Boolean-hypercube weight vectors `w_blob ≠ w_whir` differ in even a single weight
   entry, then over a uniform Fiat-Shamir binding point `z_bind ∈ F^{m_W}`:
   `FractionLE (fun z => mleEval w_blob z = mleEval w_whir z) (m_W / |F|)`
   (instantiated over `Fp5Model`: `≤ m_W / p^5 < 2^{-314}` for `m_W ≤ 32`).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Zkml.WeightCommitSound

open Polynomial Finset Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk
  Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.WhirZk
open scoped BigOperators

/-! ## 1. Offline `ZOOK` MSB-Blinded Weight MLE Preservation & Round-0 Coset Hiding -/

section MsbWeight

variable {F : Type*} [Field F]

/-- Offline MSB-blinded weight table `W_ext(b, 0) = W(b)`, `W_ext(b, 1) = R(b)`
preserves every multilinear evaluation at `extPoint = Fin.snoc z 0`. -/
theorem weight_msb_eval_preservation {m : ℕ} (w r : (Fin m → Bool) → F) (z : Fin m → F) :
    mleEval (msbBlindVec w r) (Fin.snoc z 0) = mleEval w z :=
  msbBlindVec_mle_extPoint w r z

/-- Exact zero TV distance on any `k ≤ N` distinct non-zero Round-0 coset evaluations
between ANY two secret weight polynomials `w₁, w₂`. -/
theorem weight_msb_coset_tvDist_zero [Fintype F] [DecidableEq F] {N k : ℕ}
    (w₁ w₂ : F[X]) (hkN : k ≤ N) {xs : Fin k → F}
    (hxs : Function.Injective xs) (hnz : ∀ i : Fin k, xs i ≠ 0) :
    tvDist
      (fun r : Fin N → F => fun i : Fin k => (msbBlindPoly N w₁ r).eval (xs i))
      (fun r : Fin N → F => fun i : Fin k => (msbBlindPoly N w₂ r).eval (xs i)) = 0 :=
  msb_eval_vec_tvDist_zero w₁ w₂ hkN hxs hnz

end MsbWeight

/-! ## 2. Infinite-Query Private-Weight Blinded `ZOOK` Evaluation Hiding (`tvDist = 0`) -/

section PrivateWeightZook

variable {F : Type*} [Field F]

/-- Linear evaluation functional `m ↦ mleEval m z` on hypercube tables `(Fin m → Bool) → F`. -/
def mleEvalLin {m : ℕ} (z : Fin m → F) : ((Fin m → Bool) → F) →ₗ[F] F where
  toFun f := mleEval f z
  map_add' f g := mleEval_add f g z
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact mleEval_smul c f z

/-- For EVERY evaluation point `z : Fin m → F`, `mleEvalLin z` is surjective onto `F`
(since `∑_b eqPoly (bitF ∘ b) z = 1 ≠ 0`, at least one hypercube basis vector has non-zero
weight at `z`). -/
theorem mleEvalLin_surjective [DecidableEq F] {m : ℕ} (z : Fin m → F) :
    Function.Surjective (mleEvalLin z) := by
  have hsum : ∑ b : Fin m → Bool, eqPoly (fun i => bitF (b i)) z = 1 := sum_eqPoly_bool z
  have hex : ∃ b₀ : Fin m → Bool, eqPoly (fun i => bitF (b₀ i)) z ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ b : Fin m → Bool, eqPoly (fun i => bitF (b i)) z = 0 :=
      Finset.sum_eq_zero fun b _ => hall b
    exact one_ne_zero (hsum.symm.trans hzero)
  obtain ⟨b₀, hb₀⟩ := hex
  intro y
  let f : (Fin m → Bool) → F := fun b => if b = b₀ then y * (eqPoly (fun i => bitF (b₀ i)) z)⁻¹ else 0
  refine ⟨f, ?_⟩
  change mleEval f z = y
  unfold mleEval
  rw [Finset.sum_eq_single b₀]
  · simp only [f, ↓reduceIte, mul_assoc, inv_mul_cancel₀ hb₀, mul_one]
  · intro b _ hne
    simp [f, hne]
  · intro h
    exact absurd (Finset.mem_univ b₀) h

/-- Single-query blinded evaluation map `m ↦ mleEval w z + ρ * mleEval m z`. -/
def blindedWeightEval {m : ℕ} (w : (Fin m → Bool) → F) (z : Fin m → F) (ρ : F)
    (mask : (Fin m → Bool) → F) : F :=
  mleEval w z + ρ * mleEval mask z

/-- **Single-query private-weight `ZOOK` hiding:** for ANY secret weight `w`, ANY evaluation
point `z`, and ANY nonzero challenge `ρ ≠ 0`, the revealed blinded evaluation
`u = mleEval w z + ρ * mleEval mask z` is **perfectly uniform** over `F`. -/
theorem weight_private_zook_single_hvzk [Fintype F] [DecidableEq F] {m : ℕ}
    (w : (Fin m → Bool) → F) (z : Fin m → F) {ρ : F} (hρ : ρ ≠ 0) :
    IsUniformPushforward (blindedWeightEval w z ρ) := by
  let L : ((Fin m → Bool) → F) →ₗ[F] F := ρ • mleEvalLin z
  have hsurj : Function.Surjective L := by
    intro y
    obtain ⟨f, hf⟩ := mleEvalLin_surjective z (ρ⁻¹ * y)
    refine ⟨f, ?_⟩
    show ρ * mleEvalLin z f = y
    rw [hf, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
  have heq : blindedWeightEval w z ρ = fun mask => mleEval w z + L mask := rfl
  rw [heq]
  exact isUniformPushforward_of_linear_surj L hsurj (mleEval w z)

/-- **Non-Depleting Multi-Query Private-Weight `ZOOK` Hiding (`Q` arbitrary queries, even `Q ≫ 2^m`):**
for ANY secret weight `w`, ANY `Q` query points `zs : Fin Q → Fin m → F` (possibly repeated or
adaptively chosen!), and ANY nonzero challenges `ρs : Fin Q → F`, using an independent uniform
mask `masks q` per query yields a **jointly uniform** tuple of `Q` blinded evaluations! -/
theorem weight_private_zook_multi_query_hvzk [Fintype F] [DecidableEq F] {m Q : ℕ}
    (w : (Fin m → Bool) → F) (zs : Fin Q → Fin m → F) {ρs : Fin Q → F}
    (hρ : ∀ q : Fin Q, ρs q ≠ 0) :
    IsUniformPushforward
      (fun masks : Fin Q → (Fin m → Bool) → F =>
        fun q : Fin Q => blindedWeightEval w (zs q) (ρs q) (masks q)) :=
  isUniformPushforward_pi (fun q => blindedWeightEval w (zs q) (ρs q))
    (fun q => weight_private_zook_single_hvzk w (zs q) (hρ q))

/-- **Exact Zero TV Distance Across `Q` Queries (Defeats Linear-Algebra Recovery of `W`):**
for ANY two distinct secret weight matrices `w₁, w₂` and ANY `Q : ℕ` evaluation queries
(including `Q > 2^m`!), the joint distributions of blinded `ZOOK` evaluations are
**information-theoretically identical (`tvDist = 0`)**. -/
theorem weight_private_zook_multi_query_tvDist_zero [Fintype F] [DecidableEq F] {m Q : ℕ}
    (w₁ w₂ : (Fin m → Bool) → F) (zs : Fin Q → Fin m → F) {ρs : Fin Q → F}
    (hρ : ∀ q : Fin Q, ρs q ≠ 0) :
    tvDist
      (fun masks : Fin Q → (Fin m → Bool) → F =>
        fun q : Fin Q => blindedWeightEval w₁ (zs q) (ρs q) (masks q))
      (fun masks : Fin Q → (Fin m → Bool) → F =>
        fun q : Fin Q => blindedWeightEval w₂ (zs q) (ρs q) (masks q)) = 0 :=
  tvDist_eq_zero_of_isUniformPushforward
    (weight_private_zook_multi_query_hvzk w₁ zs hρ)
    (weight_private_zook_multi_query_hvzk w₂ zs hρ)

/-- **Private-weight `ZOOK` batching soundness (`≤ 1 / |F|`):** if the claimed witness evaluation
differs from the committed `mleEval w z`, at most `1` challenge `ρ ∈ F` can make the blinded
claim match `mleEval w z + ρ * mleEval m z`. -/
theorem weight_private_zook_batch_sound [Fintype F] [DecidableEq F] {m : ℕ}
    (w mask : (Fin m → Bool) → F) (z : Fin m → F) {vW_claim vM_claim : F}
    (hviol : vW_claim ≠ mleEval w z) :
    FractionLE
      (fun ρ : F => vW_claim + ρ * vM_claim = blindedWeightEval w z ρ mask)
      ((1 : ℝ) / Fintype.card F) :=
  zook_sumcheck_batch_sound (σf := vW_claim) (σg := vM_claim)
    (Sf := mleEval w z) (Sg := mleEval mask z) hviol

end PrivateWeightZook

/-! ## 3. Multilinear Schwartz–Zippel & `B2M16 ↔ CertiWHIR` Binding Soundness -/

section MleSchwartzZippel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Counting version of multilinear Schwartz–Zippel: if two Boolean-hypercube functions
`f ≠ g : (Fin m → Bool) → F` differ at even one point, their multilinear extensions agree on
at most `m * |F|^(m - 1)` points (equivalently `card * |F| ≤ m * |F|^m`). -/
theorem card_mleEval_eq_le :
    ∀ {m : ℕ} {f g : (Fin m → Bool) → F}, f ≠ g →
      (Finset.univ.filter fun z : Fin m → F => mleEval f z = mleEval g z).card * Fintype.card F ≤
        m * (Fintype.card F) ^ m
  | 0, f, g, hne => by
    have hval : f Fin.elim0 ≠ g Fin.elim0 := fun h =>
      hne (funext fun b => by
        have hb : b = Fin.elim0 := funext fun i => i.elim0
        rw [hb]; exact h)
    have hempty : (Finset.univ.filter fun z : Fin 0 → F => mleEval f z = mleEval g z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z _
      have hz : z = fun i => bitF (Fin.elim0 i) := funext fun i => i.elim0
      rw [hz, mleEval_bool, mleEval_bool]
      exact hval
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  | m + 1, f, g, hne => by
    -- Pick a witness Boolean point `b₀` where `f b₀ ≠ g b₀`, splitting off its first bit.
    have hex : ∃ b₀ : Fin (m + 1) → Bool, f b₀ ≠ g b₀ := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨b₀, hb₀⟩ := hex
    let b' : Fin m → Bool := fun i => b₀ i.succ
    have hdiff : f (Fin.cons false b') ≠ g (Fin.cons false b') ∨
        f (Fin.cons true b') ≠ g (Fin.cons true b') := by
      cases hb0 : b₀ 0 with
      | false =>
        left
        have hcons : Fin.cons false b' = b₀ := by
          ext i; refine Fin.cases ?_ (fun j => rfl) i; simp [hb0]
        rwa [hcons]
      | true =>
        right
        have hcons : Fin.cons true b' = b₀ := by
          ext i; refine Fin.cases ?_ (fun j => rfl) i; simp [hb0]
        rwa [hcons]
    -- Degree-1 polynomial in `α` giving `foldFirst α f b' - foldFirst α g b'`.
    let d0 : F := f (Fin.cons false b') - g (Fin.cons false b')
    let d1 : F := f (Fin.cons true b') - g (Fin.cons true b')
    let P : F[X] := (1 - X) * C d0 + X * C d1
    have hP_deg : P.natDegree ≤ 1 := by
      have h1 : ((1 - (X : F[X])) * C d0).natDegree ≤ 1 :=
        natDegree_mul_le.trans (by
          have : (1 - (X : F[X])).natDegree ≤ 1 :=
            (natDegree_sub_le 1 X).trans (max_le (by simp) natDegree_X_le)
          simp only [natDegree_C, add_zero]; exact this)
      have h2 : ((X : F[X]) * C d1).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
      exact (natDegree_add_le _ _).trans (max_le h1 h2)
    have hP_ne : P ≠ 0 := by
      intro h0
      rcases hdiff with h0ne | h1ne
      · have hev := congrArg (fun p : F[X] => p.eval 0) h0
        simp [P, d0] at hev
        exact h0ne (sub_eq_zero.mp hev)
      · have hev := congrArg (fun p : F[X] => p.eval 1) h0
        simp [P, d1] at hev
        exact h1ne (sub_eq_zero.mp hev)
    let badAlpha : Finset F := Finset.univ.filter fun α : F => foldFirst α f = foldFirst α g
    have hbadAlpha_card : badAlpha.card ≤ 1 := by
      have hsub : badAlpha ⊆ Finset.univ.filter fun α : F => P.eval α = (0 : F[X]).eval α := by
        intro α hα
        rw [Finset.mem_filter] at hα ⊢
        refine ⟨Finset.mem_univ α, ?_⟩
        have hfb := congrFun hα.2 b'
        simp only [P, d0, d1, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, eval_zero]
        have hfb' : (1 - α) * f (Fin.cons false b') + α * f (Fin.cons true b') =
            (1 - α) * g (Fin.cons false b') + α * g (Fin.cons true b') := hfb
        linear_combination hfb'
      exact (Finset.card_le_card hsub).trans
        (card_poly_agree_le hP_deg (by simp) hP_ne)
    -- Re-index `Fin (m + 1) → F` via `Fin.consEquiv` into `F × (Fin m → F)`.
    let e : F × (Fin m → F) ≃ (Fin (m + 1) → F) := Fin.consEquiv (fun _ => F)
    have hcard_eq :
        (Finset.univ.filter fun z : Fin (m + 1) → F => mleEval f z = mleEval g z).card =
        ∑ α : F, (Finset.univ.filter fun z' : Fin m → F =>
          mleEval (foldFirst α f) z' = mleEval (foldFirst α g) z').card := by
      have h1 : (Finset.univ.filter fun z : Fin (m + 1) → F => mleEval f z = mleEval g z).card =
          (Finset.univ.filter fun p : F × (Fin m → F) =>
            mleEval f (e p) = mleEval g (e p)).card := by
        refine Finset.card_bij (fun z _ => e.symm z) ?_ ?_ ?_
        · intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨Finset.mem_univ _, by simpa using hz.2⟩
        · intro z₁ _ z₂ _ h; exact e.symm.injective h
        · intro p hp
          rw [Finset.mem_filter] at hp
          exact ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, e.symm_apply_apply p⟩
      rw [h1]
      have h2 : (Finset.univ.filter fun p : F × (Fin m → F) =>
            mleEval f (e p) = mleEval g (e p)).card =
          ∑ α : F, (Finset.univ.filter fun z' : Fin m → F =>
            mleEval f (Fin.cons α z') = mleEval g (Fin.cons α z')).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.card_filter]
        rfl
      rw [h2]
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1; ext z'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mleEval_foldFirst]
    rw [hcard_eq, Finset.sum_mul]
    -- Split sum into `α ∈ badAlpha` (bounded by `|F|^m * |F|`) and `α ∉ badAlpha` (by IH!).
    have hsplit :
        ∑ α : F, (Finset.univ.filter fun z' : Fin m → F =>
          mleEval (foldFirst α f) z' = mleEval (foldFirst α g) z').card * Fintype.card F ≤
        ∑ α : F, if α ∈ badAlpha then (Fintype.card F) ^ (m + 1) else m * (Fintype.card F) ^ m := by
      refine Finset.sum_le_sum fun α _ => ?_
      by_cases hα : α ∈ badAlpha
      · simp only [hα, ↓reduceIte]
        have hle : (Finset.univ.filter fun z' : Fin m → F =>
            mleEval (foldFirst α f) z' = mleEval (foldFirst α g) z').card ≤
            Fintype.card (Fin m → F) := Finset.card_filter_le _ _
        rw [Fintype.card_fun, Fintype.card_fin] at hle
        calc _ ≤ (Fintype.card F) ^ m * Fintype.card F := Nat.mul_le_mul_right _ hle
          _ = (Fintype.card F) ^ (m + 1) := by rw [pow_succ]
      · simp only [hα, ↓reduceIte]
        have hne_fold : foldFirst α f ≠ foldFirst α g := fun heq =>
          hα (Finset.mem_filter.mpr ⟨Finset.mem_univ α, heq⟩)
        exact card_mleEval_eq_le hne_fold
    calc _ ≤ ∑ α : F, if α ∈ badAlpha then (Fintype.card F) ^ (m + 1)
              else m * (Fintype.card F) ^ m := hsplit
      _ ≤ (badAlpha.card * (Fintype.card F) ^ (m + 1)) +
            (Fintype.card F * (m * (Fintype.card F) ^ m)) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
          have h1 : (Finset.univ.filter (· ∈ badAlpha)).card = badAlpha.card := by
            simp
          have h2 : (Finset.univ.filter (· ∉ badAlpha)).card ≤ Fintype.card F :=
            Finset.card_filter_le _ _
          rw [h1]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h2) _
      _ ≤ 1 * (Fintype.card F) ^ (m + 1) + m * (Fintype.card F) ^ (m + 1) := by
          have hpow : Fintype.card F * (m * (Fintype.card F) ^ m) =
              m * (Fintype.card F) ^ (m + 1) := by
            rw [pow_succ]; ring
          rw [hpow]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hbadAlpha_card) _
      _ = (m + 1) * (Fintype.card F) ^ (m + 1) := by ring

/-- **Multilinear Schwartz–Zippel Lemma (`FractionLE` form):**
for ANY two distinct Boolean-hypercube vectors `f ≠ g : (Fin m → Bool) → F`,
the fraction of evaluation points `z ∈ F^m` where `mleEval f z = mleEval g z` is `≤ m / |F|`. -/
theorem mle_schwartz_zippel {m : ℕ} {f g : (Fin m → Bool) → F} (hne : f ≠ g) :
    FractionLE (fun z : Fin m → F => mleEval f z = mleEval g z)
      ((m : ℝ) / Fintype.card F) := by
  refine ⟨Finset.univ.filter fun z : Fin m → F => mleEval f z = mleEval g z, ?_,
    fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
  have hpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact_mod_cast card_mleEval_eq_le hne

/-- **`B2M16 ↔ CertiWHIR` Offline Binding Soundness over `Fp5Model` (`p^5 ≈ 2^320`):**
if the weight polynomial committed in `CertiWHIR` (`w_whir`) differs from the decoded
`TensorBlobV1` (`0xE9 14`) vector (`w_blob`) at even ONE entry, then over a uniform
Fiat-Shamir binding point `z_bind : Fin mW → Fp5Model`, the probability that
`mleEval w_blob z_bind = mleEval w_whir z_bind` is `≤ mW / p^5`. -/
theorem b2m16_whir_binding_sound_fp5 {mW : ℕ} {w_blob w_whir : (Fin mW → Bool) → Fp5Model}
    (hne : w_blob ≠ w_whir) :
    FractionLE (fun z_bind : Fin mW → Fp5Model => mleEval w_blob z_bind = mleEval w_whir z_bind)
      ((mW : ℝ) / ((Goldilocks.order : ℝ) ^ 5)) := by
  have h := mle_schwartz_zippel (F := Fp5Model) hne
  rwa [Fp5Model.card_fp5Model, Nat.cast_pow] at h

end MleSchwartzZippel

end Cryptix.CertiWHIR.Zkml.WeightCommitSound
