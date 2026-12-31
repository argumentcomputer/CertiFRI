import CryptixProofs.CertiAkita.TaggedRate

/-!
# The tagged image-binding draw

The draw used after binding images supplies a scalar, a vector of
`n` range coordinates and four row coordinates. Every accepted block
of `q^(n+5)` consecutive integers contributes at most one copy of each
tuple for each link. Rejected words contribute no hits.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

open Cryptix.CertiFRI.Oracle

abbrev ImageCoins (q n : ℕ) := Fin q × (Fin n → Fin q) × (Fin 4 → Fin q)

def imageCoins (q n : ℕ) [NeZero q] (w : Word) : ImageCoins q n :=
  (digit q w 0, fun i => digit q w (1+i.val), fun i => digit q w (n+1+i.val))

theorem image_card (q n : ℕ) : Fintype.card (ImageCoins q n) = q^(n+5) := by
  simp only [ImageCoins, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← Nat.pow_add, ← Nat.pow_succ']

private theorem unpack_digits {q a b n : ℕ} [NeZero q] (high : a / q^n = b / q^n)
    (same : ∀ i < n, Fin.ofNat q (a / q^i) = Fin.ofNat q (b / q^i)) : a = b := by
  induction n with
  | zero => simpa using high
  | succ n ih =>
    apply ih _ (fun i hi => same i (Nat.lt_succ_of_lt hi))
    have rem : a / q^n % q = b / q^n % q := congrArg Fin.val (same n (Nat.lt_succ_self n))
    have quot : a / q^n / q = b / q^n / q := by
      simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ] using high
    calc
      _ = a / q^n % q + q * (a / q^n / q) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [rem, quot, Nat.mod_add_div]

private theorem agree {q n : ℕ} [NeZero q] {w v : Word}
    (same : imageCoins q n w = imageCoins q n v) (i : ℕ) (hi : i < n+5) :
    digit q w i = digit q v i := by
  obtain ⟨a, rs, rows⟩ := (Prod.mk.inj same).imp_right Prod.mk.inj
  by_cases hz : i = 0
  · exact hz.symm ▸ a
  by_cases hn : i < n+1
  · let j : Fin n := ⟨i-1, by omega⟩
    rw [show i = 1+j.val by dsimp [j]; omega]
    exact congrFun rs j
  · let j : Fin 4 := ⟨i-(n+1), by omega⟩
    rw [show i = n+1+j.val by dsimp [j]; omega]
    exact congrFun rows j

/-- Uniform counting for a decoder that is injective within each
accepted block when the link is fixed. -/
private theorem block_rate (width : ℕ) {A : Type} [Fintype A] [Nonempty A]
    (decode : Fin width × Fin width → A)
    (inj : ∀ w v, w.1 = v.1 → w.2.val / Fintype.card A = v.2.val / Fintype.card A →
      decode w = decode v → w = v)
    {P : A → Prop} {ε : ℝ} (h : FractionLE P ε) :
    FractionLE (fun w : Fin width × Fin width =>
      w.2.val < width / Fintype.card A * Fintype.card A ∧ P (decode w)) ε := by
  classical
  have hε := h.nonneg
  obtain ⟨s, bound, cover⟩ := h
  let m := Fintype.card A
  let hits := Finset.univ.filter fun w : Fin width × Fin width =>
    w.2.val < width / m * m ∧ P (decode w)
  let target := (Finset.univ : Finset (Fin width)) ×ˢ (Finset.range (width / m) ×ˢ s)
  have count : hits.card ≤ target.card := by
    refine Finset.card_le_card_of_injOn (fun w => (w.1, w.2.val / m, decode w)) ?_ ?_
    · intro w hw
      simp only [hits, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [target, Finset.mem_coe, Finset.mem_product, Finset.mem_range,
        Finset.mem_univ, true_and]
      exact ⟨(Nat.div_lt_iff_lt_mul Fintype.card_pos).mpr hw.1, cover _ hw.2⟩
    · intro w _ v _ he
      obtain ⟨link, high, low⟩ := (Prod.mk.inj he).imp_right Prod.mk.inj
      exact inj w v link high low
  refine ⟨hits, (Nat.cast_le.mpr count).trans ?_, ?_⟩
  · simp only [target, Finset.card_product, Finset.card_univ, Finset.card_range,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc
      _ ≤ (width : ℝ) * ((↑(width / m) : ℝ) * (ε * m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      _ = ε * (width * (↑(width / m * m) : ℝ)) := by rw [Nat.cast_mul]; ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_mul_le_self _ _))
          (Nat.cast_nonneg _)) hε
  · intro w hw
    simpa only [hits, m, Finset.mem_filter, Finset.mem_univ, true_and] using hw

/-- The tagged draw preserves every upper bound on the fraction of
image challenges satisfying a fixed predicate, including when the
accepted interval is empty. -/
theorem image_rate {q n : ℕ} [NeZero q] (P : ImageCoins q n → Prop)
    {ε : ℝ} (h : FractionLE P ε) :
    FractionLE (fun w : Word => fitsDraw q (n+5) w.2 = true ∧ P (imageCoins q n w)) ε := by
  have inj (w v : Word) (link : w.1 = v.1)
      (high : w.2.val / Fintype.card (ImageCoins q n) = v.2.val / Fintype.card (ImageCoins q n))
      (same : imageCoins q n w = imageCoins q n v) : w = v := by
    rw [image_card] at high
    exact Prod.ext link (Fin.ext (unpack_digits high (agree same)))
  simpa only [fitsDraw, decide_eq_true_eq, image_card] using
    block_rate (2^256) (imageCoins q n) inj h

/-- The terminal draw consumes at most 256 base-four digits. When the
full width is used, every vector of sign indices occurs exactly once. -/
def signVector (w : Word) (i : Fin 256) := signIndex w i.val

private theorem half_inj {w u : Word} (h : ∀ i < 128, digit 4 w i = digit 4 u i) :
    w.2 = u.2 := by
  apply Fin.ext
  apply unpack_digits (q := 4) (n := 128) _ h
  rw [show (4:ℕ)^128 = 2^256 by decide, Nat.div_eq_of_lt w.2.isLt, Nat.div_eq_of_lt u.2.isLt]

theorem sign_bijective : Function.Bijective signVector := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro w u eq
    have agree (i : ℕ) (hi : i < 256) : signIndex w i = signIndex u i :=
      congrFun eq ⟨i,hi⟩
    apply Prod.ext
    · apply half_inj (w := (w.2,w.1)) (u := (u.2,u.1))
      intro i hi
      have h := agree (128+i) (by omega)
      simpa only [signIndex, show ¬128+i < 128 by omega, ↓reduceIte, Nat.add_sub_cancel_left] using h
    · apply half_inj
      intro i hi
      simpa only [signIndex,hi,↓reduceIte] using agree i (by omega)
  · rw [word_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      show (4:ℕ) = 2^2 by decide, ← pow_mul]

end Cryptix.CertiAkita.OracleReplay.Tagged
