import CryptixProofs.CertiFRI.Exec.Stark.JohnsonBall
import CryptixProofs.CertiFRI.Exec.Stark.Preamble
import CryptixProofs.CertiFRI.Exec.Stark.Meaning

/-!
# Shard-Wide Pullback Johnson Balls for Single-Shard (`S = 1`) STARKs & LogUp Balance

Extends the per-circuit Johnson balls of `Exec/Stark/JohnsonBall.lean` to a **shard-wide
interleaved pullback ball** (`InShardBall`) covering ALL active circuits and ALL trace heights of
one shard on a SINGLE common dense subset `A ⊆ M.subgroup H` (`H = logMaxHeight lb shape`,
`|A| ≥ θ · 2 ^ H`).

## Key mathematical insight (`S = 1` pullback property)
For every active circuit `p = (ci, pos)` of log-degree `k_p` and coset height `h_p = k_p + lb ≤ H`,
let `gap_p = H - h_p`. Pulling every column `f : M.coset h_p → K` back to the top subgroup
`D₀ = M.subgroup H` along `a ↦ M.shift * a ^ 2 ^ gap_p` maps polynomials `P(X)` of degree
`≤ 2 ^ k_p` **injectively** to polynomials `P(M.shift * X ^ 2 ^ gap_p)` of degree
`≤ 2 ^ k_p * 2 ^ gap_p = 2 ^ (H - lb)` — the **exact same rate `ρ = 2 ^ (-lb)` on `D₀`**!

By the width-independent interleaved Johnson bound (`card_correlatedTuples_le_johnson`), the
entire shard-wide ball (across ANY number of active circuits, widths, and distinct heights!) lies
in a single finset of cardinality **`≤ L`** (`L = 5` for `v6`, `L = 8` for `EP1 compact400KBBalanced`,
`L = 10` for `EP1 ultraCompact400KBZk`) — with **zero** `L ^ (#circuits)` or `L ^ (#heights)` blowup.

## Main results
* `exists_shardBallFinset`: the shard-wide pullback Johnson list bound (`S.card ≤ L`).
* `fractionLE_shardBalPoly_beta`, `fractionLE_shardBalPoly_gamma`: the LogUp Schwartz–Zippel
  `(β, γ)` bad-event union bounds over the `pre + main` shard Johnson ball (`InShardBall ... w01`,
  fixed at Round 0 before `β` and `γ`!), multiplying the UD LogUp error by only `L`.
* `ShardCFailJ`, `ShardAFailJ`, `ShardZFailJ`, `fractionLE_shardAlphaFailJ`,
  `fractionLE_shardZetaFailJ`: shard-wide constraint & out-of-domain failure bounds with factor `L`.
* `toModel_residual_of_shardTuple`: any `w12` shard tuple satisfying every active circuit's
  constraints has its verifier residual equal to the LogUp sum of its `w01` projection's lookup
  items (`headerTupleItems`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-! ## 1. Polynomial pullback helpers -/

section PolyPullback

/-- Composition with `C s * X ^ m` (`s ≠ 0, 1 ≤ m`) is injective on polynomials. -/
theorem comp_C_mul_X_pow_injective {s : K} (hs : s ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fun P : K[X] => P.comp (C s * X ^ m)) := by
  intro P Q hPQ
  dsimp only at hPQ
  have hq_nat : (C s * X ^ m : K[X]).natDegree = m := by
    rw [natDegree_C_mul hs, natDegree_X_pow]
  have hsub : (P - Q).comp (C s * X ^ m) = 0 := by rw [sub_comp, hPQ, sub_self]
  by_contra hne
  have hne0 : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hq_ne : (C s * X ^ m : K[X]) ≠ 0 := mul_ne_zero (C_ne_zero.mpr hs) (pow_ne_zero m X_ne_zero)
  have hlc : ((P - Q).comp (C s * X ^ m)).leadingCoeff =
      (P - Q).leadingCoeff * (C s * X ^ m : K[X]).leadingCoeff ^ (P - Q).natDegree := by
    rcases Nat.eq_zero_or_pos (P - Q).natDegree with hd0 | hdpos
    · rw [hd0, pow_zero, mul_one, eq_C_of_natDegree_eq_zero hd0, C_comp]
    · exact leadingCoeff_comp (by omega)
  have hlc_ne : ((P - Q).comp (C s * X ^ m)).leadingCoeff ≠ 0 := by
    rw [hlc]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hne0)
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq_ne))
  exact hlc_ne (by rw [hsub, leadingCoeff_zero])

/-- Pulling back a polynomial of degree `≤ 2 ^ k` along `C s * X ^ 2 ^ gap` yields degree
`≤ 2 ^ (k + gap)`. -/
theorem degree_comp_C_mul_X_pow_lt {s : K} {P : K[X]} {k gap : ℕ}
    (hP : P.degree < (2 ^ k + 1 : ℕ)) :
    (P.comp (C s * X ^ 2 ^ gap)).degree < (2 ^ (k + gap) + 1 : ℕ) := by
  by_cases hP0 : P = 0
  · rw [hP0, zero_comp, degree_zero]
    exact WithBot.bot_lt_coe _
  · have hnatP : P.natDegree ≤ 2 ^ k :=
      natDegree_le_iff_degree_le.mpr (Order.le_of_lt_succ (by exact_mod_cast hP))
    have hnatq : (C s * X ^ 2 ^ gap : K[X]).natDegree ≤ 2 ^ gap := by
      by_cases hs : s = 0
      · simp [hs]
      · rw [natDegree_C_mul hs, natDegree_X_pow]
    have hnat : (P.comp (C s * X ^ 2 ^ gap)).natDegree ≤ 2 ^ (k + gap) := by
      calc (P.comp (C s * X ^ 2 ^ gap)).natDegree
          ≤ P.natDegree * (C s * X ^ 2 ^ gap : K[X]).natDegree := natDegree_comp_le
        _ ≤ 2 ^ k * 2 ^ gap := Nat.mul_le_mul hnatP hnatq
        _ = 2 ^ (k + gap) := (pow_add 2 k gap).symm
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hnat)

end PolyPullback

/-! ## 2. Shard-wide tuples and the pullback Johnson ball -/

section ShardBall

variable (M : StarkModel F EF K) (sys : System F D)

/-- The top two-adic subgroup of order `2 ^ h` in the model field. -/
def StarkModel.subgroup (h : ℕ) : Finset K :=
  twoAdicDomain (M.gen h) h 0

/-- The number of `pre` and `main` columns of a circuit (everything read by plain lookups). -/
def w01 (c : Circuit F) : ℕ := c.preprocessedWidth + c.mainWidth

/-- A shard-wide tuple assigning `W c` polynomials to each active circuit `i`. -/
abbrev ShardTuple [Inhabited D] (active : Array Bool) (W : Circuit F → ℕ) (K : Type) [Semiring K] :=
  ∀ i : Fin (activeIndices active).length,
    Fin (W (sys.circuits.getD (activeIndices active)[i] default)) → K[X]

/-- Project a wider shard tuple to a narrower width function `W₁ ≤ W₂`. -/
def projShardLE [Inhabited D] {active : Array Bool} {W₁ W₂ : Circuit F → ℕ}
    (hW : ∀ c, W₁ c ≤ W₂ c) (V : ShardTuple sys active W₂ K) :
    ShardTuple sys active W₁ K :=
  fun i j => V i (Fin.castLE (hW _) j)

/-- Project a `w12` shard tuple to its `pre + main` (`w01`) columns. -/
def projShard01 [Inhabited D] {active : Array Bool} (V : ShardTuple sys active w12 K) :
    ShardTuple sys active w01 K :=
  projShardLE sys (fun c => Nat.le_add_right (w01 c) c.stage2Width) V

/-- Project a `w12 + qw` shard tuple to its `w12` (`pre + main + stage2`) columns. -/
def projShard12 [Inhabited D] {active : Array Bool}
    (W : ShardTuple sys active (fun c => w12 c + qwOf M c) K) :
    ShardTuple sys active w12 K :=
  projShardLE sys (fun c => Nat.le_add_right (w12 c) (qwOf M c)) W

/-- **The shard-wide pullback Johnson ball**: tuples `U` of polynomials (of degree `≤ 2 ^ k_i` for
each active circuit `i`) agreeing jointly with all committed words of all active circuits on the
pulled-back images `M.shift * a ^ 2 ^ (H - (k_i + lb))` of ONE common dense set `A ⊆ M.subgroup H`
with `θ * |M.subgroup H| ≤ |A|`. -/
def InShardBall [Inhabited D] (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (θ : ℝ) (W : Circuit F → ℕ)
    (U : ShardTuple sys active W K) : Prop :=
  let H := logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d active logDegrees)
  (∀ i j, (U i j).degree < (2 ^ logDegrees.getD i.val 0 + 1 : ℕ)) ∧
    ∃ A ⊆ M.subgroup H,
      θ * (M.subgroup H).card ≤ A.card ∧
      ∀ a ∈ A, ∀ (i : Fin (activeIndices active).length)
        (j : Fin (W (sys.circuits.getD (activeIndices active)[i] default))),
        let gap := H - (logDegrees.getD i.val 0 + sys.fri.logBlowup)
        circWord M sys com active logDegrees stage1 stage2 quot
          ((activeIndices active)[i], i.val) j.val (M.shift * a ^ 2 ^ gap) =
          (U i j).eval (M.shift * a ^ 2 ^ gap)

variable {M sys}

theorem StarkModel.card_subgroup (M : StarkModel F EF K) {h : ℕ}
    (hh : h ≤ TwoAdicOps.twoAdicity (F := F)) :
    (M.subgroup h).card = 2 ^ h := by
  simpa [StarkModel.subgroup, StarkModel.gen] using card_twoAdicDomain (M.generator h hh) (Nat.zero_le h)

/-- Projection preserves `InShardBall`. -/
theorem inShardBall_projShardLE [Inhabited D] {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ}
    {W₁ W₂ : Circuit F → ℕ} (hW : ∀ c, W₁ c ≤ W₂ c) {V : ShardTuple sys active W₂ K}
    (h : InShardBall M sys com active logDegrees stage1 stage2 quot θ W₂ V) :
    InShardBall M sys com active logDegrees stage1 stage2 quot θ W₁ (projShardLE sys hW V) := by
  obtain ⟨hdeg, A, hA, hcard, hagree⟩ := h
  exact ⟨fun i j => hdeg i _, A, hA, hcard, fun a ha i j =>
    hagree a ha i (Fin.castLE (hW _) j)⟩

/-- The `w01` (`pre + main`) shard ball does not read `stage2` or `quot` commitments. -/
theorem inShardBall01_congr [Inhabited D] {com com' : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 stage2' quot quot' : D} {θ : ℝ}
    (h1 : com stage1 = com' stage1)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root)
    {U : ShardTuple sys active w01 K} :
    InShardBall M sys com active logDegrees stage1 stage2 quot θ w01 U ↔
      InShardBall M sys com' active logDegrees stage1 stage2' quot' θ w01 U := by
  have hw : ∀ (i : Fin (activeIndices active).length)
      (j : Fin (w01 (sys.circuits.getD (activeIndices active)[i] default))),
      circWord M sys com active logDegrees stage1 stage2 quot ((activeIndices active)[i], i.val) j.val =
        circWord M sys com' active logDegrees stage1 stage2' quot' ((activeIndices active)[i], i.val) j.val := by
    intro i j
    have hj : j.val < (sys.circuits.getD (activeIndices active)[i] default).preprocessedWidth +
        (sys.circuits.getD (activeIndices active)[i] default).mainWidth := j.isLt
    unfold circWord
    split_ifs with ha
    · cases hpc : sys.preprocessedCommit with
      | none => rfl
      | some root => simp only; unfold StarkModel.colWord; rw [h3 root hpc]
    · unfold StarkModel.colWord; rw [h1]
  unfold InShardBall
  simp only [hw]

/-- The `w12` (`pre + main + stage2`) shard ball does not read `quot` commitments. -/
theorem inShardBall12_congr [Inhabited D] {com com' : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot quot' : D} {θ : ℝ}
    (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root)
    {V : ShardTuple sys active w12 K} :
    InShardBall M sys com active logDegrees stage1 stage2 quot θ w12 V ↔
      InShardBall M sys com' active logDegrees stage1 stage2 quot' θ w12 V := by
  have hw : ∀ (i : Fin (activeIndices active).length)
      (j : Fin (w12 (sys.circuits.getD (activeIndices active)[i] default))),
      circWord M sys com active logDegrees stage1 stage2 quot ((activeIndices active)[i], i.val) j.val =
        circWord M sys com' active logDegrees stage1 stage2 quot' ((activeIndices active)[i], i.val) j.val := by
    intro i j
    have hj : j.val < w12 (sys.circuits.getD (activeIndices active)[i] default) := j.isLt
    unfold circWord
    split_ifs with ha hb
    · cases hpc : sys.preprocessedCommit with
      | none => rfl
      | some root => simp only; unfold StarkModel.colWord; rw [h3 root hpc]
    · unfold StarkModel.colWord; rw [h1]
    · unfold StarkModel.colWord; rw [h2]
  unfold InShardBall
  simp only [hw]

/-- Membership of `((activeIndices active)[i], i.val)` in `(activeIndices active).zipIdx`. -/
theorem getElem_mem_zipIdx {α : Type} (l : List α) (i : Fin l.length) :
    (l[i], i.val) ∈ l.zipIdx := by
  rw [List.mem_zipIdx_iff_getElem?]
  simp

/-- **Pullback Interleaved Johnson List Bound for a Whole Shard (`S = 1`).**
In the Johnson regime `2 ^ (-lb) < θ ^ 2`, the ENTIRE shard-wide ball `InShardBall` across ALL
active circuits, ALL column widths, and ALL distinct heights lies in a single finset of cardinality
at most `L` whenever `(θ - 2 ^ (-lb)) / (θ ^ 2 - 2 ^ (-lb)) < L + 1`! -/
theorem exists_shardBallFinset [Inhabited D] (com : Compiled.Committed K D)
    (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D) {θ : ℝ}
    (W : Circuit F → ℕ) {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F)) :
    ∃ S : Finset (ShardTuple sys active W K), S.card ≤ L ∧
      ∀ U : ShardTuple sys active W K,
        InShardBall M sys com active logDegrees stage1 stage2 quot θ W U → U ∈ S := by
  classical
  set lb := sys.fri.logBlowup
  set ρ : ℝ := (1 / 2 : ℝ) ^ lb
  -- First, `1 ≤ L` follows automatically from `0 < θ ≤ 1` and `ρ < θ ^ 2`.
  have hLpos : 1 ≤ L := by
    have hden : 0 < θ ^ 2 - ρ := sub_pos.mpr hgap
    have hge1 : (1 : ℝ) ≤ (θ - ρ) / (θ ^ 2 - ρ) := by
      rw [le_div_iff₀ hden, one_mul]
      nlinarith
    have hlt : (1 : ℝ) < (L : ℝ) + 1 := lt_of_le_of_lt hge1 hL
    have : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
    omega
  -- Empty active list: `ShardTuple` is a subsingleton (card 1 ≤ L).
  rcases Nat.eq_zero_or_pos (activeIndices active).length with h0 | hpos
  · let U₀ : ShardTuple sys active W K := fun i => absurd (by omega : i.val < 0) (Nat.not_lt_zero _)
    refine ⟨{U₀}, by simpa using hLpos, fun U _ => Finset.mem_singleton.mpr ?_⟩
    funext i
    exact absurd (by omega : i.val < 0) (Nat.not_lt_zero _)
  -- Nonempty active list: every active circuit has `k_i + lb ≤ H`, so `lb ≤ H`.
  set H := logMaxHeight lb (starkShape sys M.extData.d active logDegrees)
  have hki_le : ∀ i : Fin (activeIndices active).length,
      logDegrees.getD i.val 0 + lb ≤ H := fun i =>
    height_le_logMaxHeight_of_mem (d := M.extData.d) (getElem_mem_zipIdx (activeIndices active) i)
  have hlb_le : lb ≤ H := (Nat.le_add_left _ _).trans (hki_le ⟨0, hpos⟩)
  set D₀ := M.subgroup H
  have hcard : D₀.card = 2 ^ H := M.card_subgroup htwo
  set A : ℕ := ⌈θ * (D₀.card : ℝ)⌉₊
  have hρn : ρ * (D₀.card : ℝ) = (2 : ℝ) ^ (H - lb) := by
    have hH : H = (H - lb) + lb := (Nat.sub_add_cancel hlb_le).symm
    rw [hcard]
    conv_lhs => rw [hH]
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, ← mul_assoc, mul_comm ρ, mul_assoc]
    dsimp only [ρ]
    rw [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
  have hθA : θ * (D₀.card : ℝ) ≤ A := Nat.le_ceil _
  -- Index all columns of all active circuits via `Fintype.equivFin`.
  let Idx := Σ i : Fin (activeIndices active).length,
    Fin (W (sys.circuits.getD (activeIndices active)[i] default))
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let pullback : ShardTuple sys active W K → (Fin (Fintype.card Idx) → K[X]) := fun U k =>
    let ij := e.symm k
    let gap := H - (logDegrees.getD ij.1.val 0 + lb)
    (U ij.1 ij.2).comp (C M.shift * X ^ 2 ^ gap)
  let u : Fin (Fintype.card Idx) → K → K := fun k a =>
    let ij := e.symm k
    let gap := H - (logDegrees.getD ij.1.val 0 + lb)
    circWord M sys com active logDegrees stage1 stage2 quot
      ((activeIndices active)[ij.1], ij.1.val) ij.2.val (M.shift * a ^ 2 ^ gap)
  have hinj : Function.Injective pullback := by
    intro U₁ U₂ h12
    funext i j
    have hk_aux : ∀ x : Idx, x = ⟨i, j⟩ →
        (U₁ x.1 x.2).comp (C M.shift * X ^ 2 ^ (H - (logDegrees.getD x.1.val 0 + lb))) =
        (U₂ x.1 x.2).comp (C M.shift * X ^ 2 ^ (H - (logDegrees.getD x.1.val 0 + lb))) →
        (U₁ i j).comp (C M.shift * X ^ 2 ^ (H - (logDegrees.getD i.val 0 + lb))) =
        (U₂ i j).comp (C M.shift * X ^ 2 ^ (H - (logDegrees.getD i.val 0 + lb))) := by
      rintro _ rfl h; exact h
    have hk := hk_aux (e.symm (e ⟨i, j⟩)) (Equiv.symm_apply_apply e ⟨i, j⟩) (congrFun h12 (e ⟨i, j⟩))
    exact comp_C_mul_X_pow_injective M.shift_ne Nat.one_le_two_pow hk
  -- Any finite subfamily of the shard ball has cardinality at most `L`.
  have hsub : ∀ t : Finset (ShardTuple sys active W K),
      (∀ U ∈ t, InShardBall M sys com active logDegrees stage1 stage2 quot θ W U) →
      t.card ≤ L := by
    intro t ht
    have hJ : D₀.card * ((2 ^ (H - lb) + 1) - 1) < A ^ 2 := by
      have hA0 : (0 : ℝ) ≤ θ * D₀.card := by positivity
      have hDpos : (0 : ℝ) < D₀.card := by rw [hcard]; positivity
      have hlt : (D₀.card : ℝ) * (2 : ℝ) ^ (H - lb) < (A : ℝ) ^ 2 := by
        have h1 : (D₀.card : ℝ) * (2 : ℝ) ^ (H - lb) = ρ * (D₀.card : ℝ) ^ 2 := by
          rw [← hρn]; ring
        have h2 : ρ * (D₀.card : ℝ) ^ 2 < θ ^ 2 * (D₀.card : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right hgap (by positivity)
        have h3 : θ ^ 2 * (D₀.card : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hA0 hθA 2
        linarith
      rw [Nat.add_sub_cancel]
      exact_mod_cast hlt
    have hj := card_correlatedTuples_le_johnson (D := D₀) (d := 2 ^ (H - lb) + 1) (A := A)
      (u := u) hJ (L := t.image pullback)
      (fun v hv k => by
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hv
        have hki := hki_le (e.symm k).1
        have hdeg := degree_comp_C_mul_X_pow_lt (s := M.shift)
          (gap := H - (logDegrees.getD (e.symm k).1.val 0 + lb)) ((ht U hU).1 (e.symm k).1 (e.symm k).2)
        have hsum : logDegrees.getD (e.symm k).1.val 0 +
            (H - (logDegrees.getD (e.symm k).1.val 0 + lb)) = H - lb := by omega
        rwa [hsum] at hdeg)
      (fun v hv => by
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨-, B, hBD, hB, hagree⟩ := ht U hU
        have hBsub : B ⊆ tupleAgreeSet D₀ u (pullback U) := fun a ha => by
          refine Finset.mem_filter.mpr ⟨hBD ha, fun k => ?_⟩
          have h1 := hagree a ha (e.symm k).1 (e.symm k).2
          simpa [u, pullback, eval_comp, eval_mul, eval_C, eval_pow, eval_X] using h1
        exact (Nat.ceil_le.mpr hB).trans (Finset.card_le_card hBsub))
    rw [Finset.card_image_of_injective t hinj] at hj
    have hrel := johnsonListBound_le_rel' (n := D₀.card) (d := 2 ^ (H - lb) + 1) (A := A)
      (ρ := ρ) (θ := θ) (by rw [hcard]; positivity) hθ0 hθ1
      (by rw [Nat.add_sub_cancel, hρn]; push_cast; rfl) hgap hθA
    have hlt : (t.card : ℝ) < L + 1 := lt_of_le_of_lt ((Nat.cast_le.mpr hj).trans hrel) hL
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  have hfin : {U : ShardTuple sys active W K |
      InShardBall M sys com active logDegrees stage1 stage2 quot θ W U}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (L + 1)
    have := hsub t fun U hU => ht hU
    omega
  exact ⟨hfin.toFinset, hsub _ fun U hU => (Set.Finite.mem_toFinset hfin).mp hU,
    fun U hU => (Set.Finite.mem_toFinset hfin).mpr hU⟩

end ShardBall

/-! ## 3. Lookup messages of a shard tuple and `(β, γ)` Schwartz–Zippel union bounds -/

section ShardLookupItems

variable [Inhabited D] (M : StarkModel F EF K) (sys : System F D)

/-- Plain row `r` of active circuit `i` read off a `w01` polynomial tuple `u`. -/
noncomputable def tuplePlainRow (logDegrees : Array ℕ) (ci pos : ℕ)
    (u : Fin (w01 (sys.circuits.getD ci default)) → K[X]) (r : ℕ) : RowValues K :=
  pointRow (sys.circuits.getD ci default) (2 ^ logDegrees.getD pos 0)
    (M.gen (logDegrees.getD pos 0))
    (colsOfTuple (sys.circuits.getD ci default) 0 u) #[] (M.gen (logDegrees.getD pos 0) ^ r)

/-- The lookup messages emitted by all active circuits of a shard on all rows of their traces,
read off a shard-wide `w01` (`pre + main`) tuple `U`. -/
noncomputable def shardTupleLookupItems (active : Array Bool) (logDegrees : Array ℕ)
    (U : ShardTuple sys active w01 K) : List (K × List K) :=
  (List.finRange (activeIndices active).length).flatMap fun i =>
    circuitItems M.base.toModel (sys.circuits.getD (activeIndices active)[i] default)
      (tuplePlainRow M sys logDegrees (activeIndices active)[i] i.val (U i))
      (2 ^ logDegrees.getD i.val 0)

/-- The lookup messages of one shard (public claims with multiplicity 1, plus circuit lookups
read off `U`). -/
noncomputable def headerTupleItems (h : ShardHeader F D)
    (U : ShardTuple sys h.active w01 K) : List (K × List K) :=
  (h.claims.toList.map fun c => ((1 : K), c.toList.map M.base.toModel)) ++
    shardTupleLookupItems M sys h.active h.logDegrees U

/-- All lookup messages of a single-shard preamble (`headerTupleItems` plus `pre.messages`). -/
noncomputable def allTupleItems (pre : BatchPreamble F D) (h : ShardHeader F D)
    (U : ShardTuple sys h.active w01 K) : List (K × List K) :=
  headerTupleItems M sys h U ++
    pre.messages.toList.map fun m =>
      (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)

variable {M sys}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] in
private theorem length_circuitItemsJ (ι : F → K) (c : Circuit F) (rows : ℕ → RowValues K)
    (n : ℕ) : (circuitItems ι c rows n).length = n * c.graph.lookups.size := by
  simp [circuitItems, List.length_flatMap]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] in
private theorem toList_circuitsJ :
    sys.circuits.toList =
      (List.range sys.circuits.size).map fun ci => sys.circuits.getD ci default := by
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp at h₁
  simp [h₁]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] in
private theorem sum_activeIndices_leJ {active : Array Bool}
    (hsize : active.size = sys.circuits.size) (f : Circuit F → ℕ) :
    ((activeIndices active).map fun ci => f (sys.circuits.getD ci default)).sum ≤
      (sys.circuits.toList.map f).sum := by
  rw [toList_circuitsJ, List.map_map, ← hsize]
  exact List.Sublist.sum_le_sum (List.Sublist.map _ List.filter_sublist) fun _ _ => Nat.zero_le _

omit [DecidableEq K] in
/-- A single-shard preamble within `PreOk sys B pre` has at most `itemBound sys B` tuple items. -/
theorem length_allTupleItems_le {B : Bounds} {pre : BatchPreamble F D} (hpre : PreOk sys B pre)
    {h : ShardHeader F D} (hh : h ∈ pre.headers) (U : ShardTuple sys h.active w01 K) :
    (allTupleItems M sys pre h U).length ≤ itemBound sys B := by
  have hok := hpre.header h hh
  have h1sh : 1 ≤ B.shards := by
    have hpos : 0 < pre.headers.size := by
      rcases Array.mem_iff_getElem.mp hh with ⟨i, hi, _⟩; omega
    exact le_trans hpos hpre.shards
  rw [allTupleItems, headerTupleItems, shardTupleLookupItems, List.length_append,
    List.length_append, List.length_flatMap, List.length_map, List.length_map,
    Array.length_toList (xs := h.claims), Array.length_toList (xs := pre.messages), itemBound]
  have hsum : ((List.finRange (activeIndices h.active).length).map fun i =>
        (circuitItems M.base.toModel (sys.circuits.getD (activeIndices h.active)[i] default)
          (tuplePlainRow M sys h.logDegrees (activeIndices h.active)[i] i.val (U i))
          (2 ^ h.logDegrees.getD i.val 0)).length).sum ≤
      (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size).sum := by
    calc _ ≤ ((List.finRange (activeIndices h.active).length).map fun i =>
            2 ^ sys.maxLogDegree *
              (sys.circuits.getD (activeIndices h.active)[i] default).graph.lookups.size).sum :=
          List.sum_le_sum fun i _ => by
            rw [length_circuitItemsJ]
            exact Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by norm_num) (hok.logDegree_le _))
      _ = ((activeIndices h.active).map fun ci =>
            2 ^ sys.maxLogDegree * (sys.circuits.getD ci default).graph.lookups.size).sum := by
          congr 1
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          simp at hi ⊢
      _ ≤ _ := sum_activeIndices_leJ hok.active
          (fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size)
  have hmul := Nat.mul_le_mul_right
    (B.claims + (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size).sum)
    h1sh
  rw [one_mul] at hmul
  have hclaims := hok.claims
  have hmsgs := hpre.messages
  omega

private theorem le_foldr_maxJ' {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

omit [DecidableEq K] in
/-- Every item in `allTupleItems` has argument length at most `lenBound sys B`. -/
theorem length_args_allTupleItems_le {B : Bounds} {pre : BatchPreamble F D}
    (hpre : PreOk sys B pre) {h : ShardHeader F D} (hh : h ∈ pre.headers)
    (U : ShardTuple sys h.active w01 K) :
    ∀ it ∈ allTupleItems M sys pre h U, it.2.length ≤ lenBound sys B := by
  have hok := hpre.header h hh
  intro it hit
  rw [allTupleItems, List.mem_append] at hit
  rcases hit with hit | hit
  · rw [headerTupleItems, List.mem_append] at hit
    rcases hit with hit | hit
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
      rw [List.length_map, Array.length_toList]
      exact (hok.claim_len c (Array.mem_toList_iff.mp hc)).trans (le_max_left _ _)
    · rw [shardTupleLookupItems] at hit
      obtain ⟨i, -, hit⟩ := List.mem_flatMap.mp hit
      rw [circuitItems] at hit
      obtain ⟨r, -, hit⟩ := List.mem_flatMap.mp hit
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hit
      rw [List.length_map, Array.length_toList]
      have hcirc : sys.circuits.getD (activeIndices h.active)[i] default ∈ sys.circuits.toList :=
        getD_mem_circuitsJ hok.active.le (getElem_mem_zipIdx (activeIndices h.active) i)
      exact le_trans
        (le_trans (le_foldr_maxJ' (List.mem_map_of_mem (f := fun l => l.args.size) hl))
          (le_foldr_maxJ' (List.mem_map_of_mem
            (f := fun c : Circuit F =>
              (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0) hcirc)))
        (le_max_right _ _)
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
    rw [List.length_map, Array.length_toList]
    exact (hpre.message_len m (Array.mem_toList_iff.mp hm)).trans (le_max_left _ _)

omit [DecidableEq K] [Inhabited D] in
/-- **Height bound from `HeaderOk` + `sys.HeightOk`**: every matrix in `starkShape` has height at
most `sys.maxLogDegree + sys.fri.logBlowup`. -/
theorem logMaxHeight_le_of_headerOk [DecidableEq D] (hheightOk : sys.HeightOk) {B : Bounds}
    {h : ShardHeader F D} (hh : HeaderOk sys B h) :
    logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d h.active h.logDegrees) ≤
      sys.maxLogDegree + sys.fri.logBlowup := by
  unfold logMaxHeight
  have hmem_le : ∀ m ∈ (starkShape sys M.extData.d h.active h.logDegrees).flatten,
      m.logDegree + sys.fri.logBlowup ≤ sys.maxLogDegree + sys.fri.logBlowup := by
    intro m hm
    unfold starkShape at hm
    rw [List.flatten_append] at hm
    rcases List.mem_append.mp hm with hm | hm
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
        traceShapes] at hm
      rcases hm with hm | hm | hm <;>
      · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hm
        exact Nat.add_le_add_right (hh.logDegree_le p.2) _
    · cases hpc : sys.preprocessedCommit with
      | none => simp [hpc] at hm
      | some _ =>
        simp only [hpc, List.flatten_cons, List.flatten_nil, List.append_nil, fixedShapes,
          List.mem_filterMap] at hm
        obtain ⟨ci, -, hopt⟩ := hm
        split at hopt
        · cases hopt
        · cases hidx : (activeIndices h.active).idxOf? ci with
          | some pos =>
            rw [hidx] at hopt
            cases hopt
            exact Nat.add_le_add_right (hh.logDegree_le pos) _
          | none =>
            rw [hidx] at hopt
            cases hopt
            exact Nat.add_le_add_right (hheightOk ci) _
  have hfold : ∀ (l : List MatrixShape),
      (∀ m ∈ l, m.logDegree + sys.fri.logBlowup ≤ sys.maxLogDegree + sys.fri.logBlowup) →
      (l.map fun m => m.logDegree + sys.fri.logBlowup).foldr max 0 ≤
        sys.maxLogDegree + sys.fri.logBlowup := by
    intro l
    induction l with
    | nil => intro _; exact Nat.zero_le _
    | cons m ms ih =>
      intro hms
      rw [List.map_cons, List.foldr_cons]
      exact max_le (hms m List.mem_cons_self) (ih fun m' hm' => hms m' (List.mem_cons_of_mem _ hm'))
  exact hfold _ hmem_le

/-- **Round 0 (`β` challenge) in the Johnson regime for a single shard (`S = 1`).**
At most a fraction `L * (2 * itemBound sys B / |K|)` of `β : K` make `balPoly` vanish identically
for SOME unbalanced `w01` tuple in the shard's pullback Johnson ball. -/
theorem fractionLE_shardBalPoly_beta [Fintype K] [DecidableEq D] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {θ : ℝ} {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {B : Bounds} {com : Compiled.Committed K D} {pre : BatchPreamble F D} (hpre : PreOk sys B pre)
    {h : ShardHeader F D} (hh : h ∈ pre.headers) :
    FractionLE
      (fun β : K =>
        ∃ U : ShardTuple sys h.active w01 K,
          InShardBall M sys com h.active h.logDegrees h.stage1Commit default default θ w01 U ∧
            ¬ Balanced (allTupleItems M sys pre h U) ∧
            (balPoly (allTupleItems M sys pre h U)).eval (C β) = 0)
      (L * ((2 * itemBound sys B : ℕ) / Fintype.card K)) := by
  have hH : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d h.active h.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk hheightOk (hpre.header h hh)).trans htwo
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallFinset (M := M) (sys := sys) com h.active h.logDegrees
    h.stage1Commit default default w01 hθ0 hθ1 hgap hL hH
  have hone : ∀ U ∈ S, FractionLE (fun β : K =>
      InShardBall M sys com h.active h.logDegrees h.stage1Commit default default θ w01 U ∧
        ¬ Balanced (allTupleItems M sys pre h U) ∧
        (balPoly (allTupleItems M sys pre h U)).eval (C β) = 0)
      ((2 * itemBound sys B : ℕ) / Fintype.card K) := by
    intro U _
    by_cases hnb : ¬ Balanced (allTupleItems M sys pre h U)
    · have hle : ((2 * (allTupleItems M sys pre h U).length : ℕ) : ℝ) / Fintype.card K ≤
          ((2 * itemBound sys B : ℕ) : ℝ) / Fintype.card K :=
        div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (length_allTupleItems_le hpre hh U)))
          (Nat.cast_nonneg _)
      exact ((fractionLE_balPoly_beta hnb).mono_left fun β hβ => hβ.2.2).mono_right hle
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun β hβ => hnb hβ.2.1
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun β hβ => ?_
  obtain ⟨U, hU, hnb, h0⟩ := hβ
  exact ⟨U, hmemS U hU, hU, hnb, h0⟩

/-- **Round 1 (`γ` challenge) in the Johnson regime for a single shard (`S = 1`).**
Given that `(balPoly ...).eval (C β) ≠ 0` for every unbalanced `w01` tuple in the shard's pullback
Johnson ball, at most a fraction `L * (2 * itemBound sys B * lenBound sys B / |K|)` of `γ : K`
make `((balPoly ...).eval (C β)).eval γ = 0` for SOME unbalanced `w01` tuple in the ball. -/
theorem fractionLE_shardBalPoly_gamma [Fintype K] [DecidableEq D] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {θ : ℝ} {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {B : Bounds} {com : Compiled.Committed K D} {pre : BatchPreamble F D} (hpre : PreOk sys B pre)
    {h : ShardHeader F D} (hh : h ∈ pre.headers) {β : K}
    (hβ : ∀ U : ShardTuple sys h.active w01 K,
      InShardBall M sys com h.active h.logDegrees h.stage1Commit default default θ w01 U →
      ¬ Balanced (allTupleItems M sys pre h U) →
      (balPoly (allTupleItems M sys pre h U)).eval (C β) ≠ 0) :
    FractionLE
      (fun γ : K =>
        ∃ U : ShardTuple sys h.active w01 K,
          InShardBall M sys com h.active h.logDegrees h.stage1Commit default default θ w01 U ∧
            ¬ Balanced (allTupleItems M sys pre h U) ∧
            ((balPoly (allTupleItems M sys pre h U)).eval (C β)).eval γ = 0)
      (L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)) := by
  have hH : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d h.active h.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk hheightOk (hpre.header h hh)).trans htwo
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallFinset (M := M) (sys := sys) com h.active h.logDegrees
    h.stage1Commit default default w01 hθ0 hθ1 hgap hL hH
  have hone : ∀ U ∈ S, FractionLE (fun γ : K =>
      InShardBall M sys com h.active h.logDegrees h.stage1Commit default default θ w01 U ∧
        ¬ Balanced (allTupleItems M sys pre h U) ∧
        ((balPoly (allTupleItems M sys pre h U)).eval (C β)).eval γ = 0)
      ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K) := by
    intro U _
    by_cases hcond :
        InShardBall M sys com h.active h.logDegrees h.stage1Commit default default θ w01 U ∧
          ¬ Balanced (allTupleItems M sys pre h U)
    · have hle : ((2 * (allTupleItems M sys pre h U).length * lenBound sys B : ℕ) : ℝ) /
            Fintype.card K ≤
          ((2 * itemBound sys B * lenBound sys B : ℕ) : ℝ) / Fintype.card K :=
        div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left 2 (length_allTupleItems_le hpre hh U))))
          (Nat.cast_nonneg _)
      exact ((fractionLE_balPoly_gamma (length_args_allTupleItems_le hpre hh U)
        (hβ U hcond.1 hcond.2)).mono_left fun γ hγ => hγ.2.2).mono_right hle
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun γ hγ =>
        hcond ⟨hγ.1, hγ.2.1⟩
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun γ hγ => ?_
  obtain ⟨U, hU, hnb, h0⟩ := hγ
  exact ⟨U, hmemS U hU, hU, hnb, h0⟩

end ShardLookupItems

/-! ## 4. Shard-wide constraint, `α`, and `ζ` failure events (`ShardCFailJ`, `ShardAFailJ`, `ShardZFailJ`) -/

section ShardConstraintEvents

variable [Inhabited D] (M : StarkModel F EF K) (sys : System F D)

/-- **Shard-wide constraint failure (Johnson pullback).** For *every* shard-wide `w12` tuple `V`
in the pullback Johnson ball `InShardBall`, SOME active circuit fails some constraint on some row.
Equivalently, `¬ ShardCFailJ` asserts ONE single shard-wide `V ∈ InShardBall` satisfying EVERY
constraint of EVERY active circuit! -/
def ShardCFailJ (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K) : Prop :=
  ∀ V : ShardTuple sys active w12 K,
    InShardBall M sys com active logDegrees stage1 stage2 quot θ w12 V →
    ∃ i : Fin (activeIndices active).length,
      CircCFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
          (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i))

/-- **Shard-wide `α` failure (Johnson pullback).** For every `V` in the `w12` shard ball, some
active circuit has a non-zero `α`-folded constraint on some row. -/
def ShardAFailJ (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K)
    (α : K) : Prop :=
  ∀ V : ShardTuple sys active w12 K,
    InShardBall M sys com active logDegrees stage1 stage2 quot θ w12 V →
    ∃ i : Fin (activeIndices active).length,
      CircAFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
          (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i)) α

/-- **Shard-wide `ζ` failure (Johnson pullback).** For every `W` in the `w12 + qw` shard ball,
some active circuit fails the out-of-domain identity at `ζ`. -/
def ShardZFailJ (θ : ℝ) (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (β γ acc0 : K) (accs : Array K)
    (α ζ : K) : Prop :=
  ∀ W : ShardTuple sys active (fun c => w12 c + qwOf M c) K,
    InShardBall M sys com active logDegrees stage1 stage2 quot θ (fun c => w12 c + qwOf M c) W →
    ∃ i : Fin (activeIndices active).length,
      CircZFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
          (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (W i)) α ζ

variable {M sys}

/-- `ShardCFailJ` reads only `stage1`, `stage2`, and `preprocessedCommit`. -/
theorem shardCFailJ_congr {θ : ℝ} {com com' : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot quot' : D} {β γ acc0 : K} {accs : Array K}
    (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    ShardCFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs ↔
      ShardCFailJ M sys θ com' active logDegrees stage1 stage2 quot' β γ acc0 accs :=
  forall_congr' fun _ => imp_congr_left (inShardBall12_congr h1 h2 h3)

/-- `ShardAFailJ` reads only `stage1`, `stage2`, and `preprocessedCommit`. -/
theorem shardAFailJ_congr {θ : ℝ} {com com' : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot quot' : D} {β γ acc0 : K} {accs : Array K}
    {α : K} (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    ShardAFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs α ↔
      ShardAFailJ M sys θ com' active logDegrees stage1 stage2 quot' β γ acc0 accs α :=
  forall_congr' fun _ => imp_congr_left (inShardBall12_congr h1 h2 h3)

/-- **Round 2 (`α` challenge) for the shard-wide pullback Johnson ball.** -/
theorem fractionLE_shardAlphaFailJ [Fintype K] {θ : ℝ} {L : ℕ} {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K}
    {accs : Array K} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size)
    (h : ShardCFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs) :
    FractionLE
      (fun α : K => ¬ ShardAFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs α)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallFinset (M := M) (sys := sys) com active logDegrees
    stage1 stage2 quot w12 hθ0 hθ1 hgap hL htwo
  have hone : ∀ V ∈ S, FractionLE (fun α : K =>
      InShardBall M sys com active logDegrees stage1 stage2 quot θ w12 V ∧
        ∀ i : Fin (activeIndices active).length,
          ¬ CircAFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i)) α)
      ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K) := by
    intro V _
    by_cases hV : InShardBall M sys com active logDegrees stage1 stage2 quot θ w12 V
    · obtain ⟨i, r, hr, idx, hne⟩ := h V hV
      have hp : ((activeIndices active)[i], i.val) ∈ (activeIndices active).zipIdx :=
        getElem_mem_zipIdx (activeIndices active) i
      have hsize : (circRowVals M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i))
          (M.gen (logDegrees.getD i.val 0) ^ r)).size ≤ constraintBound sys M.extData.d := by
        rw [circRowVals, size_constraintVals]
        exact le_foldr_maxJ' (List.mem_map_of_mem
          (f := fun c : Circuit F =>
            c.graph.zeros.size + lookupGroups c.graph.lookups.size c.lookupGroupSize * M.extData.d)
          (getD_mem_circuitsJ hact hp))
      have hle : (((circRowVals M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i))
          (M.gen (logDegrees.getD i.val 0) ^ r)).size - 1 : ℕ) : ℝ) / Fintype.card K ≤
          ((constraintBound sys M.extData.d - 1 : ℕ) : ℝ) / Fintype.card K :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hsize 1))
          (Nat.cast_nonneg _)
      refine ((fractionLE_foldAlpha _ ⟨idx, hne⟩).mono_left fun α hα' => ?_).mono_right hle
      by_contra hfold
      exact hα'.2 i ⟨r, hr, hfold⟩
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun α h => hV h.1
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun α hα => ?_
  by_contra hno
  refine hα fun V hV => ?_
  by_contra hfail
  push Not at hfail
  exact hno ⟨V, hmemS V hV, hV, hfail⟩

/-- **Round 3 (`ζ` challenge) for the shard-wide pullback Johnson ball.** -/
theorem fractionLE_shardZetaFailJ [Fintype K] {θ : ℝ} {L : ℕ} {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K}
    {accs : Array K} {α : K} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwoS : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, logDegrees.getD pos 0 ≤ sys.maxLogDegree)
    (h : ShardAFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs α) :
    FractionLE
      (fun ζ : K =>
        ¬ ShardZFailJ M sys θ com active logDegrees stage1 stage2 quot β γ acc0 accs α ζ)
      (L * (zetaBound sys / Fintype.card K)) := by
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallFinset (M := M) (sys := sys) com active logDegrees
    stage1 stage2 quot (fun c => w12 c + qwOf M c) hθ0 hθ1 hgap hL htwoS
  have hone : ∀ W ∈ S, FractionLE (fun ζ : K =>
      InShardBall M sys com active logDegrees stage1 stage2 quot θ (fun c => w12 c + qwOf M c) W ∧
        ∀ i : Fin (activeIndices active).length,
          ¬ CircZFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (W i)) α ζ)
      (zetaBound sys / Fintype.card K) := by
    intro W _
    by_cases hW : InShardBall M sys com active logDegrees stage1 stage2 quot θ
        (fun c => w12 c + qwOf M c) W
    · obtain ⟨i, hAi⟩ := h (projShard12 M sys W) (inShardBall_projShardLE _ hW)
      set c := sys.circuits.getD (activeIndices active)[i] default
      set k := logDegrees.getD i.val 0
      have hp : ((activeIndices active)[i], i.val) ∈ (activeIndices active).zipIdx :=
        getElem_mem_zipIdx (activeIndices active) i
      have hh : k + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) :=
        (height_le_logMaxHeight_of_mem hp).trans htwoS
      have hprim : IsPrimitiveRoot (M.gen k) (2 ^ k) :=
        M.generator _ ((Nat.le_add_right _ _).trans hh)
      have hbound : (c.zetaDegree (2 ^ k) (2 ^ k) : ℝ) / Fintype.card K ≤
          zetaBound sys / Fintype.card K := by
        refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
        exact (le_foldr_maxJ' (List.mem_map_of_mem
          (f := fun k => c.zetaDegree (2 ^ k) (2 ^ k))
          (List.mem_range.mpr (Nat.lt_succ_of_le (hdeg i.val))))).trans
          (le_foldr_maxJ' (List.mem_map_of_mem
            (f := fun c : Circuit F =>
              ((List.range (sys.maxLogDegree + 1)).map fun k =>
                c.zetaDegree (2 ^ k) (2 ^ k)).foldr max 0)
            (getD_mem_circuitsJ hact hp)))
      obtain ⟨hpre, hmain, hs2⟩ := colsOfTuple_projTuple c (qwOf M c) (W i)
      obtain ⟨r, -, hne⟩ := (circAFail_congr hpre hmain hs2).mp hAi
      refine ((fractionLE_zeta (n := 2 ^ k) M.base.toModel M.extData.basis M.extData.d
        M.extData.table c (M.gen k) (degLE_colsOfTuple c (qwOf M c) (hW.1 i))
        (shardPublics M β γ acc0 accs i.val)
        (deltaScaled M.extData.d (2 ^ k) (M.gen k) (shardPublics M β γ acc0 accs i.val)) α
        ⟨M.gen k ^ r, ?_, ?_⟩).mono_left fun ζ hζ' => ?_).mono_right hbound
      · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
      · rw [eval_compPoly]; exact hne
      · by_contra hfail; exact hζ'.2 i hfail
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun ζ h => hW h.1
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun ζ hζ => ?_
  by_contra hno
  refine hζ fun W hW => ?_
  by_contra hfail
  push Not at hfail
  exact hno ⟨W, hmemS W hW, hW, hfail⟩

end ShardConstraintEvents

/-! ## 5. Telescoping LogUp residual for a constraint-satisfying `ShardTuple` -/

section ShardTupleResidual

variable [Inhabited D] {M : StarkModel F EF K} {sys : System F D}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] in
private theorem colsOfTuple_proj01 (c : Circuit F) (qw : ℕ) (v : Fin (w12 c) → K[X]) :
    (colsOfTuple c 0 (fun j : Fin (w01 c) =>
        v (Fin.castLE (Nat.le_add_right (w01 c) c.stage2Width) j))).pre =
        (colsOfTuple c qw v).pre ∧
      (colsOfTuple c 0 (fun j : Fin (w01 c) =>
        v (Fin.castLE (Nat.le_add_right (w01 c) c.stage2Width) j))).main =
        (colsOfTuple c qw v).main := by
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · simp only [colsOfTuple]
    split_ifs with hj
    · unfold tupleAt
      rw [dite_eq_left (show j < w01 c by unfold w01; omega),
        dite_eq_left (show j < w12 c by unfold w12; omega)]
      rfl
    · rfl
  · simp only [colsOfTuple]
    split_ifs with hj
    · unfold tupleAt
      rw [dite_eq_left (show c.preprocessedWidth + j < w01 c by unfold w01; omega),
        dite_eq_left (show c.preprocessedWidth + j < w12 c by unfold w12; omega)]
      rfl
    · rfl

omit [DecidableEq K] [Inhabited D] in
private theorem rowAgree_tuplePlainRow (logDegrees : Array ℕ) (ci pos : ℕ)
    (v : Fin (w12 (sys.circuits.getD ci default)) → K[X]) (publics : Array K) (r : ℕ) :
    RowAgree
      (pointRow (sys.circuits.getD ci default) (2 ^ logDegrees.getD pos 0)
        (M.gen (logDegrees.getD pos 0))
        (colsOfTuple (sys.circuits.getD ci default) (qwOf M (sys.circuits.getD ci default)) v)
        publics (M.gen (logDegrees.getD pos 0) ^ r))
      (tuplePlainRow M sys logDegrees ci pos
        (fun j : Fin (w01 (sys.circuits.getD ci default)) =>
          v (Fin.castLE (Nat.le_add_right (w01 _) _) j)) r) := by
  obtain ⟨hpre, hmain⟩ := colsOfTuple_proj01 (sys.circuits.getD ci default)
    (qwOf M (sys.circuits.getD ci default)) v
  unfold tuplePlainRow pointRow
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [hpre]
  · simp only [hpre]
  · simp only [hmain]
  · simp only [hmain]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] in
private theorem circuitItems_congr_of_plainJ (ι : F → K) {c : Circuit F}
    (hplain : c.LookupsPlain) {rows rows' : ℕ → RowValues K}
    (h : ∀ r, RowAgree (rows r) (rows' r)) (n : ℕ) :
    circuitItems ι c rows n = circuitItems ι c rows' n := by
  obtain ⟨k, hnodes, hlookups⟩ := hplain
  rw [circuitItems, circuitItems]
  refine List.flatMap_congr fun r _ => List.map_congr_left fun l hl => ?_
  obtain ⟨hm, hargs⟩ := hlookups l (Array.mem_toList_iff.mp hl)
  rw [getD_sweep_congr_of_plain ι _ k hnodes (h r) hm]
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  exact getD_sweep_congr_of_plain ι _ k hnodes (h r) (hargs a (Array.mem_toList_iff.mp ha))

omit [DecidableEq K] in
private theorem lookupSum_flatMap_finRange (β γ : K) (a : ℕ → K)
    {n : ℕ} (f : Fin n → List (K × List K))
    (h : ∀ i : Fin n, a (i.val + 1) - a i.val = lookupSum β γ (f i)) :
    a n - a 0 = lookupSum β γ ((List.finRange n).flatMap f) := by
  induction n generalizing a with
  | zero => simp [lookupSum]
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, lookupSum_append]
    have h0 := h (0 : Fin (n + 1))
    simp only [Fin.val_zero, zero_add] at h0
    have hrest := ih (fun k => a (k + 1)) (fun i => f i.succ) (fun i => h i.succ)
    rw [← h0, ← hrest]
    ring

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] in
private theorem accIn_succJ (acc0 : K) (accs : Array K) (pos : ℕ) :
    accIn acc0 accs (pos + 1) = accOut accs pos := by
  rw [accIn, ite_eq_right (Nat.succ_ne_zero pos), Nat.add_sub_cancel, accOut]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] in
private theorem accIn_sizeJ (acc0 : K) (accs : Array K) :
    accIn acc0 accs accs.size = accs.back?.getD acc0 := by
  rw [accIn, Array.back?_eq_getElem?]
  split
  · next h0 => rw [Array.getElem?_eq_none (by omega)]; rfl
  · next h0 => rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl

/-- `toModel_residual_of_shardTuple`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem toModel_residual_of_shardTupleWith {qlog : Stark.Circuit F → ℕ} [DecidableEq D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    {InputProof CommitProof : Type} {proof : Proof F EF D InputProof CommitProof}
    {hdr : ShardHeader F D} (hshape : Stark.shapeOkWith qlog sys proof = true)
    (hactive : hdr.active = proof.active) (hlogs : hdr.logDegrees = proof.logDegrees)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    {β γ : EF} (hclaims : (claimsAccumulator β γ hdr.claims).1 = true)
    (V : ShardTuple sys proof.active w12 K)
    (hok : ∀ i : Fin (activeIndices proof.active).length,
      ¬ CircCFail M sys proof.logDegrees (M.ext.toModel β) (M.ext.toModel γ)
          (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel)
          ((activeIndices proof.active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices proof.active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default)) (V i)))
    (hne : ∀ it ∈ headerTupleItems M sys hdr (hactive ▸ projShard01 sys V),
      M.ext.toModel β + (fpPoly it.2).eval (M.ext.toModel γ) ≠ 0) :
    M.ext.toModel (Stark.residual proof) =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ)
        (headerTupleItems M sys hdr (hactive ▸ projShard01 sys V)) := by
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hlogs hclaims hok hne
  subst hactive hlogs
  have hsh := hshape
  simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hsh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hsize⟩, hactNe⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, haccs⟩, -⟩, -⟩ := hsh
  have hactPos : 0 < (activeIndices proof.active).length :=
    List.length_pos_iff.mpr fun hnil => by rw [hnil] at hactNe; cases hactNe
  -- The public claims.
  obtain ⟨-, hcl⟩ := messagesAccumulator_model M β γ _ hclaims
  have hmap : ((claims.toList.map fun claim => (claim, (1 : F))).map fun msg =>
      (M.base.toModel msg.2, msg.1.toList.map M.base.toModel)) =
      claims.toList.map fun c => ((1 : K), c.toList.map M.base.toModel) := by
    rw [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    show (M.base.toModel 1, _) = _
    rw [M.base.map_one]
  rw [hmap] at hcl
  -- Each active circuit telescopes its accumulator by its lookup items.
  set βK := M.ext.toModel β
  set γK := M.ext.toModel γ
  set acc0K := M.ext.toModel (claimsAccumulator β γ claims).2
  set accsK := proof.intermediateAccumulators.map M.ext.toModel
  have hstep : ∀ i : Fin (activeIndices proof.active).length,
      accIn acc0K accsK (i.val + 1) - accIn acc0K accsK i.val =
        lookupSum βK γK
          (circuitItems M.base.toModel (sys.circuits.getD (activeIndices proof.active)[i] default)
            (tuplePlainRow M sys proof.logDegrees (activeIndices proof.active)[i] i.val
              (projShard01 sys V i))
            (2 ^ proof.logDegrees.getD i.val 0)) := by
    intro i
    have hp : ((activeIndices proof.active)[i], i.val) ∈ (activeIndices proof.active).zipIdx :=
      getElem_mem_zipIdx (activeIndices proof.active) i
    have hcircMem : sys.circuits.getD (activeIndices proof.active)[i] default ∈ sys.circuits :=
      Array.mem_toList_iff.mp (getD_mem_circuitsJ hsize.le hp)
    have hpl : (sys.circuits.getD (activeIndices proof.active)[i] default).LookupsPlain :=
      hplain _ hcircMem
    have hdeg_le : proof.logDegrees.getD i.val 0 ≤ TwoAdicOps.twoAdicity (F := F) :=
      ((logDegree_le_of_shapeOkWith (qlog := qlog)) hshape hp).trans htwo
    have hg : IsPrimitiveRoot (M.gen (proof.logDegrees.getD i.val 0))
        (2 ^ proof.logDegrees.getD i.val 0) := M.generator _ hdeg_le
    have hn : ((2 ^ proof.logDegrees.getD i.val 0 : ℕ) : K) ≠ 0 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_ne_zero _ h2
    have hcirc := logup_circuit_eq M.extData.isTable M.extData.basis_zero M.extData.d_pos
      M.base.toModel (sys.circuits.getD (activeIndices proof.active)[i] default) hg hn
      (colsOfTuple (sys.circuits.getD (activeIndices proof.active)[i] default)
        (qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default)) (V i))
      (shardPublics M βK γK acc0K accsK i.val)
    rw [show asm M.extData.basis M.extData.d
          ((shardPublics M βK γK acc0K accsK i.val).extract 0 M.extData.d) = βK from
        M.extData.asm_publics_beta _ _ _ _,
      show asm M.extData.basis M.extData.d
          ((shardPublics M βK γK acc0K accsK i.val).extract M.extData.d (2 * M.extData.d)) = γK from
        M.extData.asm_publics_gamma _ _ _ _,
      show asm M.extData.basis M.extData.d
          ((shardPublics M βK γK acc0K accsK i.val).extract (2 * M.extData.d) (3 * M.extData.d)) =
          accIn acc0K accsK i.val from M.extData.asm_publics_acc _ _ _ _,
      show asm M.extData.basis M.extData.d
          ((shardPublics M βK γK acc0K accsK i.val).extract (3 * M.extData.d) (4 * M.extData.d)) =
          accOut accsK i.val from M.extData.asm_publics_next _ _ _ _,
      circuitItems_congr_of_plainJ M.base.toModel hpl
        (fun r => rowAgree_tuplePlainRow proof.logDegrees _ i.val (V i) _ r)] at hcirc
    rw [accIn_succJ]
    refine hcirc (fun r hr idx => ?_) fun it hit => hne it ?_
    · by_contra hval
      refine hok i ⟨r, hr, (sys.circuits.getD (activeIndices proof.active)[i] default).graph.zeros.size + idx, ?_⟩
      rw [circRowVals, getD_constraintVals_logup]
      exact hval
    · rw [headerTupleItems]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hit⟩)
  have htel := lookupSum_flatMap_finRange βK γK (accIn acc0K accsK) _ hstep
  have haccs_sz : accsK.size = (activeIndices proof.active).length := by
    rw [Array.size_map]; exact haccs
  have haccEnd : accIn acc0K accsK (activeIndices proof.active).length = accsK.back?.getD acc0K := by
    rw [← haccs_sz, accIn_sizeJ]
  rw [haccEnd, show accIn acc0K accsK 0 = acc0K from ite_eq_left rfl] at htel
  have hlast : accsK.back?.getD acc0K = M.ext.toModel (Stark.residual proof) := by
    rw [Stark.residual, Array.back?_eq_getElem?, Array.back?_eq_getElem?, Array.size_map,
      Array.getElem?_map, Array.getElem?_eq_getElem (by omega)]
    rfl
  rw [headerTupleItems, lookupSum_append, ← hcl]
  show M.ext.toModel (Stark.residual proof) = acc0K + lookupSum βK γK _
  rw [← hlast]
  exact eq_add_of_sub_eq' htel

/-- **Residual identity for any constraint-satisfying `w12` shard tuple.**
If `V : ShardTuple sys proof.active w12 K` satisfies every active circuit's constraints, every
circuit has `LookupsPlain`, `(2 : K) ≠ 0`, and no item in `headerTupleItems` for `projShard01 V`
has zero denominator at `(β, γ)`, then `M.ext.toModel (Stark.residual proof)` equals
`lookupSum (M.ext.toModel β) (M.ext.toModel γ) (headerTupleItems M sys hdr (projShard01 V))`! -/
theorem toModel_residual_of_shardTuple [DecidableEq D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    {InputProof CommitProof : Type} {proof : Proof F EF D InputProof CommitProof}
    {hdr : ShardHeader F D} (hshape : Stark.shapeOk sys proof = true)
    (hactive : hdr.active = proof.active) (hlogs : hdr.logDegrees = proof.logDegrees)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    {β γ : EF} (hclaims : (claimsAccumulator β γ hdr.claims).1 = true)
    (V : ShardTuple sys proof.active w12 K)
    (hok : ∀ i : Fin (activeIndices proof.active).length,
      ¬ CircCFail M sys proof.logDegrees (M.ext.toModel β) (M.ext.toModel γ)
          (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel)
          ((activeIndices proof.active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices proof.active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default)) (V i)))
    (hne : ∀ it ∈ headerTupleItems M sys hdr (hactive ▸ projShard01 sys V),
      M.ext.toModel β + (fpPoly it.2).eval (M.ext.toModel γ) ≠ 0) :
    M.ext.toModel (Stark.residual proof) =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ)
        (headerTupleItems M sys hdr (hactive ▸ projShard01 sys V)) :=
  toModel_residual_of_shardTupleWith (qlog := Stark.quotientLog) (hplain := hplain) (h2 := h2) (hshape := hshape) (hactive := hactive) (hlogs := hlogs) (htwo := htwo) (hclaims := hclaims) (V := V) (hok := hok) (hne := hne)

end ShardTupleResidual

end Cryptix.CertiFRI.Exec.Stark
