import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoPerRecordAgree

/-!
# The hidden keys are rarely hit: the counting half

`HiddenUnhit` bounds the probability that the distinguisher, run on the layout bytes from the
middle log `M`, queries a hidden key of the real or of the layout run. The argument has two
halves.

* **Structural** (`SaltIdealP`): at every randomness `r` and stream `ω` there is a set `K` of at
  most `U` salt coordinates, fixed before the salts are drawn, such that for any two salt tables
  `σ` and `mixOn K σ τ` (`σ` with its coordinates in `K` taken from `τ`) on which the runs are
  good, the layout bytes and the middle log are the same, and every hidden key at `σ` is a leaf
  input carrying the salt of `σ` at a coordinate of `K` (`Leaf x k a`, the salt `a` determined by
  the key `x` and the coordinate `k`).
* **Counting** (`hiddenUnhit_of_saltIdeal`): resampling the coordinates of `K` is a measure-
  preserving involution of pairs of tables (`avg_mixOn`). After it, the bytes and the middle log
  are those of a table independent of the salts at `K`, and a fixed key carries a uniform salt at
  one of the coordinates of `K` with probability at most `|K| / |Salt|`
  (`avg_ind_exists_salt_le`); `avg_prob_hidden_le` then bounds each side by
  `(Q2 + Mlog) · U / |Salt|`. The tables on which the resampled run is not good cost the
  probability of a bad run, once per side.

`hiddenUnhit_agree_of_saltIdeal`: for the middle log `agreeLogP`, the hidden keys `hidP₁`,
`hidP₂` and the good event `GoodP` (all three stream runs fresh), the loss is
`hiddenLoss Q2 Mlog U + 2 · (εr + εd + εl)` with the freshness losses of the real, the dummy and
the layout run, `Mlog` the query bound of the real code.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.P3.ByteZk (progRun)
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

theorem ind_eq_one {p : Prop} (h : p) : DecodeZk.ind p = 1 := by
  unfold DecodeZk.ind
  simp [h]

/-! ## Resampling salt coordinates -/

section Resample

variable {nF H L : ℕ}

/-- The coordinates of a salt table: a tape, a log height, a row. -/
abbrev SaltCoord (nF H L : ℕ) : Type := Fin (nF + 3) × Fin H × Fin L

/-- The salt of the table `σ` at the coordinate `k`. -/
def saltAt (σ : SaltRnd nF H L) (k : SaltCoord nF H L) : Wire.Salt := σ k.1 k.2.1 k.2.2

/-- The table `σ` with its salts at the coordinates of `K` taken from `τ`. -/
def mixOn (K : Finset (SaltCoord nF H L)) (σ τ : SaltRnd nF H L) : SaltRnd nF H L :=
  fun t h j => if (t, h, j) ∈ K then τ t h j else σ t h j

theorem saltAt_mixOn_mem {K : Finset (SaltCoord nF H L)} {k : SaltCoord nF H L} (hk : k ∈ K)
    (σ τ : SaltRnd nF H L) : saltAt (mixOn K σ τ) k = saltAt τ k := by
  obtain ⟨t, h, j⟩ := k
  simp only [saltAt, mixOn, hk, ↓reduceIte]

theorem mixOn_mixOn (K : Finset (SaltCoord nF H L)) (σ τ : SaltRnd nF H L) :
    mixOn K (mixOn K σ τ) (mixOn K τ σ) = σ := by
  funext t h j
  unfold mixOn
  split_ifs <;> rfl

/-- Exchanging the salts of two tables at the coordinates of `K`, an involution. -/
def mixEquiv (K : Finset (SaltCoord nF H L)) :
    SaltRnd nF H L × SaltRnd nF H L ≃ SaltRnd nF H L × SaltRnd nF H L where
  toFun p := (mixOn K p.1 p.2, mixOn K p.2 p.1)
  invFun p := (mixOn K p.1 p.2, mixOn K p.2 p.1)
  left_inv p := Prod.ext (mixOn_mixOn K p.1 p.2) (mixOn_mixOn K p.2 p.1)
  right_inv p := Prod.ext (mixOn_mixOn K p.1 p.2) (mixOn_mixOn K p.2 p.1)

/-- **Exchanging the salts at `K` preserves the uniform law of two independent tables.** -/
theorem avg_mixOn (K : Finset (SaltCoord nF H L)) (g : SaltRnd nF H L → SaltRnd nF H L → ℝ) :
    avg (fun σ => avg (fun τ => g (mixOn K σ τ) (mixOn K τ σ))) =
      avg (fun σ => avg (fun τ => g σ τ)) := by
  have h1 := avg_prod (fun p : SaltRnd nF H L × SaltRnd nF H L =>
    g (mixOn K p.1 p.2) (mixOn K p.2 p.1))
  have h2 := avg_prod (fun p : SaltRnd nF H L × SaltRnd nF H L => g p.1 p.2)
  dsimp only at h1 h2
  rw [← h1, ← h2]
  exact avg_equiv (mixEquiv K) (fun p => g p.1 p.2)

/-- A salt table as a function of its coordinates. -/
def saltPi : SaltRnd nF H L ≃ (SaltCoord nF H L → Wire.Salt) where
  toFun σ k := saltAt σ k
  invFun f t h j := f (t, h, j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The salt at a fixed coordinate of a uniform table is uniform. -/
theorem avg_saltAt_eq (k : SaltCoord nF H L) (a : Wire.Salt) :
    avg (fun τ : SaltRnd nF H L => DecodeZk.ind (saltAt τ k = a)) =
      1 / (Fintype.card Wire.Salt : ℝ) := by
  classical
  let e := (saltPi (nF := nF) (H := H) (L := L)).trans
    (Equiv.piSplitAt k (fun _ => Wire.Salt))
  have he : ∀ τ : SaltRnd nF H L, (e τ).1 = saltAt τ k := fun _ => rfl
  have h1 : avg (fun τ : SaltRnd nF H L => DecodeZk.ind (saltAt τ k = a)) =
      avg (fun τ : SaltRnd nF H L =>
        (fun p : Wire.Salt × ({j // j ≠ k} → Wire.Salt) => DecodeZk.ind (p.1 = a)) (e τ)) := by
    simp only [he]
  rw [h1, avg_equiv e (fun p : Wire.Salt × ({j // j ≠ k} → Wire.Salt) => DecodeZk.ind (p.1 = a)),
    DecodeZk.avg_fst (fun b : Wire.Salt => DecodeZk.ind (b = a)), DecodeZk.avg_ind]
  rw [Finset.filter_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a), Finset.card_singleton,
    Nat.cast_one]

/-- **A fixed key carries the salt of a uniform table at one of the coordinates of `K`** with
probability at most `|K| / |Salt|`, when the key and the coordinate determine the salt. -/
theorem avg_ind_exists_salt_le (K : Finset (SaltCoord nF H L))
    (Pk : SaltCoord nF H L → Wire.Salt → Prop) (huniq : ∀ k a b, Pk k a → Pk k b → a = b) :
    avg (fun τ : SaltRnd nF H L => DecodeZk.ind (∃ k ∈ K, Pk k (saltAt τ k))) ≤
      (K.card : ℝ) / Fintype.card Wire.Salt := by
  classical
  have hsum : ∀ τ : SaltRnd nF H L, DecodeZk.ind (∃ k ∈ K, Pk k (saltAt τ k)) ≤
      ∑ k ∈ K, DecodeZk.ind (Pk k (saltAt τ k)) := by
    intro τ
    by_cases h : ∃ k ∈ K, Pk k (saltAt τ k)
    · obtain ⟨k, hk, hp⟩ := h
      rw [ind_eq_one ⟨k, hk, hp⟩]
      exact (ind_eq_one hp).symm.le.trans
        (Finset.single_le_sum (f := fun k => DecodeZk.ind (Pk k (saltAt τ k)))
          (fun _ _ => DecodeZk.ind_nonneg _) hk)
    · rw [DecodeZk.ind_of_not h]
      exact Finset.sum_nonneg fun _ _ => DecodeZk.ind_nonneg _
  have hone : ∀ k, avg (fun τ : SaltRnd nF H L => DecodeZk.ind (Pk k (saltAt τ k))) ≤
      1 / (Fintype.card Wire.Salt : ℝ) := by
    intro k
    by_cases hex : ∃ a, Pk k a
    · obtain ⟨a, ha⟩ := hex
      rw [← avg_saltAt_eq k a]
      refine avg_mono fun τ => ?_
      by_cases hp : Pk k (saltAt τ k)
      · rw [ind_eq_one hp, ind_eq_one (huniq k _ _ hp ha)]
      · rw [DecodeZk.ind_of_not hp]
        exact DecodeZk.ind_nonneg _
    · have h0 : (fun τ : SaltRnd nF H L => DecodeZk.ind (Pk k (saltAt τ k))) = fun _ => 0 :=
        funext fun τ => DecodeZk.ind_of_not fun hp => hex ⟨_, hp⟩
      rw [h0, avg_zero]
      positivity
  refine (avg_mono hsum).trans ?_
  have hcomm : avg (fun τ : SaltRnd nF H L => ∑ k ∈ K, DecodeZk.ind (Pk k (saltAt τ k))) =
      ∑ k ∈ K, avg (fun τ : SaltRnd nF H L => DecodeZk.ind (Pk k (saltAt τ k))) := by
    simp only [avg, Finset.sum_div]
    exact Finset.sum_comm
  rw [hcomm]
  refine (Finset.sum_le_sum fun k _ => hone k).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

end Resample

/-! ## Averages -/

section Avg

theorem avg_const_le {R : Type*} [Fintype R] {c : ℝ} (hc : 0 ≤ c) :
    avg (fun _ : R => c) ≤ c := by
  rcases isEmpty_or_nonempty R with hR | hR
  · simp [avg, Finset.univ_eq_empty, hc]
  · exact (avg_const c).le

/-- The order of the averages over the salts, the stream and the prover's randomness. -/
theorem avg_salts_inner {A Bt C : Type*} [Fintype A] [Fintype Bt] [Fintype C]
    (Φ : A → Bt → C → ℝ) :
    avg (fun p : A × Bt => avg (fun r : C => Φ p.1 p.2 r)) =
      avg (fun b : Bt => avg (fun r : C => avg (fun a : A => Φ a b r))) := by
  rw [avg_prod]
  dsimp only
  rw [avg_comm]
  refine congrArg avg (funext fun b => ?_)
  exact avg_comm (fun a r => Φ a b r)

theorem ind_not_and3_le (p q t : Prop) :
    DecodeZk.ind (¬ (p ∧ q ∧ t)) ≤
      DecodeZk.ind (¬ p) + DecodeZk.ind (¬ q) + DecodeZk.ind (¬ t) := by
  have h : ¬ (p ∧ q ∧ t) → ¬ p ∨ (¬ q ∨ ¬ t) := fun h => by tauto
  have h1 := DecodeZk.ind_mono h
  have h2 := DecodeZk.ind_or_le (¬ p) (¬ q ∨ ¬ t)
  have h3 := DecodeZk.ind_or_le (¬ q) (¬ t)
  linarith

/-- The hidden-leaf term: the `U` unopened salted leaves are hidden keys of the log for the `Q2`
queries of the distinguisher and the `Mlog` entries of the log, on the real and the layout
side. -/
noncomputable def hiddenLoss (Q2 Mlog U : ℕ) : ℝ :=
  2 * (((Q2 : ℝ) + Mlog) * ((U : ℝ) / Fintype.card Wire.Salt))

theorem hiddenLoss_nonneg (Q2 Mlog U : ℕ) : 0 ≤ hiddenLoss Q2 Mlog U := by
  unfold hiddenLoss; positivity

end Avg

/-! ## The structural half, named, and the counting half -/

section Count

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}
variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

/-- **The structural half of `HiddenUnhit`.** At every randomness and stream there is a set `K`
of at most `U` salt coordinates such that, on two tables `σ` and `mixOn K σ τ` both good, the
layout bytes and the middle log agree, and every hidden key at `σ` carries the salt of `σ` at a
coordinate of `K`. -/
def SaltIdealP (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (Good : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Prop)
    (U : ℕ) (Leaf : DomainSep.KeyedInput → SaltCoord nF H L → Wire.Salt → Prop) : Prop :=
  ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ r ω, ∃ K : Finset (SaltCoord nF H L), K.card ≤ U ∧ ∀ σ τ,
      Good s wt r σ ω → Good s wt r (mixOn K σ τ) ω →
        (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1 =
            (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r (mixOn K σ τ) ω).1 ∧
          M s wt r σ ω = M s wt r (mixOn K σ τ) ω ∧
          ∀ x, H₁ s wt r σ ω x ∨ H₂ s wt r σ ω x → ∃ k ∈ K, Leaf x k (saltAt σ k)

/-- **One side at fixed randomness and stream.** For bytes `π` and a middle log `M` that do not
change from `σ` to `mixOn K σ τ` on the good event, the probability of hitting a key that is
hidden only on the good event and then carries a salt of `σ` at `K` is at most the probability of
a bad table plus `(Q2 + Mlog) · |K| / |Salt|`. -/
theorem avg_prob_side_le {Q2 Mlog : ℕ} (K : Finset (SaltCoord nF H L))
    (Leaf : DomainSep.KeyedInput → SaltCoord nF H L → Wire.Salt → Prop)
    (huniq : ∀ x k a b, Leaf x k a → Leaf x k b → a = b)
    (Good : SaltRnd nF H L → Prop) (π : SaltRnd nF H L → ByteArray)
    (Ml : SaltRnd nF H L → Log ByteAns) (Hd : SaltRnd nF H L → DomainSep.KeyedInput → Prop)
    (D : ByteArray → OracleComp ByteAns Bool) (hD : ∀ π, (D π).QueryBound Q2)
    (hMl : ∀ σ, (Ml σ).length ≤ Mlog) (hG : ∀ σ x, Hd σ x → Good σ)
    (hid : ∀ σ τ, Good σ → Good (mixOn K σ τ) →
      π σ = π (mixOn K σ τ) ∧ Ml σ = Ml (mixOn K σ τ) ∧
        ∀ x, Hd σ x → ∃ k ∈ K, Leaf x k (saltAt σ k)) :
    avg (fun σ => prob (fun _ L' => ∃ x ∈ L'.keys, Hd σ x) (D (π σ)) (Ml σ)) ≤
      avg (fun σ => DecodeZk.ind (¬ Good σ)) +
        ((Q2 : ℝ) + Mlog) * ((K.card : ℝ) / Fintype.card Wire.Salt) := by
  set δ : ℝ := (K.card : ℝ) / Fintype.card Wire.Salt with hδ
  have hδ0 : 0 ≤ δ := by positivity
  let g : SaltRnd nF H L → SaltRnd nF H L → ℝ := fun σ' τ' =>
    DecodeZk.ind (¬ Good σ') +
      prob (fun _ L' => ∃ x ∈ L'.keys, ∃ k ∈ K, Leaf x k (saltAt τ' k)) (D (π σ')) (Ml σ')
  -- pointwise, through the resampled table
  have hpt : ∀ σ τ, prob (fun _ L' => ∃ x ∈ L'.keys, Hd σ x) (D (π σ)) (Ml σ) ≤
      g (mixOn K σ τ) (mixOn K τ σ) := by
    intro σ τ
    have hp0 := prob_nonneg (fun _ L' => ∃ x ∈ L'.keys, ∃ k ∈ K,
      Leaf x k (saltAt (mixOn K τ σ) k)) (D (π (mixOn K σ τ))) (Ml (mixOn K σ τ))
    by_cases hg : Good σ
    · by_cases hg' : Good (mixOn K σ τ)
      · obtain ⟨hπ, hM, hk⟩ := hid σ τ hg hg'
        simp only [g, DecodeZk.ind_of_not (not_not.mpr hg'), zero_add]
        rw [hπ, hM]
        refine prob_mono (fun _ L' ⟨x, hx, hH⟩ => ?_) _ _
        obtain ⟨k, hkK, hl⟩ := hk x hH
        exact ⟨x, hx, k, hkK, by rwa [saltAt_mixOn_mem hkK]⟩
      · simp only [g, ind_eq_one hg']
        linarith [prob_le_one (fun _ L' => ∃ x ∈ L'.keys, Hd σ x) (D (π σ)) (Ml σ)]
    · have h0 : prob (fun _ L' => ∃ x ∈ L'.keys, Hd σ x) (D (π σ)) (Ml σ) = 0 :=
        prob_eq_zero_of_outcome fun _ _ _ ⟨x, _, hH⟩ => hg (hG σ x hH)
      rw [h0]
      exact add_nonneg (DecodeZk.ind_nonneg _) hp0
  -- the inner average over the resampled salts
  have hin : ∀ σ, avg (fun τ => prob (fun _ L' => ∃ x ∈ L'.keys, ∃ k ∈ K,
      Leaf x k (saltAt τ k)) (D (π σ)) (Ml σ)) ≤ ((Q2 : ℝ) + Mlog) * δ := by
    intro σ
    have key := avg_prob_hidden_le (X := DomainSep.KeyedInput) (Y := ByteAns)
      (Ω := SaltRnd nF H L) (fun τ x => ∃ k ∈ K, Leaf x k (saltAt τ k)) hδ0
      (fun x => by
        rw [← DecodeZk.avg_ind]
        exact avg_ind_exists_salt_le K (Leaf x) (huniq x)) (hD (π σ)) (Ml σ)
    refine key.trans ?_
    have := hMl σ
    have hle : ((Q2 : ℝ) + (Ml σ).length) ≤ Q2 + Mlog := by
      have : ((Ml σ).length : ℝ) ≤ Mlog := by exact_mod_cast this
      linarith
    exact mul_le_mul_of_nonneg_right hle hδ0
  calc avg (fun σ => prob (fun _ L' => ∃ x ∈ L'.keys, Hd σ x) (D (π σ)) (Ml σ))
      ≤ avg (fun σ => avg (fun τ => g (mixOn K σ τ) (mixOn K τ σ))) := by
        refine avg_mono fun σ => ?_
        rcases isEmpty_or_nonempty (SaltRnd nF H L) with he | _
        · exact (he.false σ).elim
        rw [← avg_const (R := SaltRnd nF H L)
          (prob (fun _ L' => ∃ x ∈ L'.keys, Hd σ x) (D (π σ)) (Ml σ))]
        exact avg_mono fun τ => hpt σ τ
    _ = avg (fun σ => avg (fun τ => g σ τ)) := avg_mixOn K g
    _ = avg (fun σ => DecodeZk.ind (¬ Good σ) + avg (fun τ => prob (fun _ L' => ∃ x ∈ L'.keys,
          ∃ k ∈ K, Leaf x k (saltAt τ k)) (D (π σ)) (Ml σ))) := by
        refine congrArg avg (funext fun σ => ?_)
        simp only [g]
        rw [avg_add]
        rcases isEmpty_or_nonempty (SaltRnd nF H L) with he | _
        · exact (he.false σ).elim
        rw [avg_const]
    _ ≤ avg (fun σ => DecodeZk.ind (¬ Good σ) + ((Q2 : ℝ) + Mlog) * δ) :=
        avg_mono fun σ => add_le_add le_rfl (hin σ)
    _ ≤ avg (fun σ => DecodeZk.ind (¬ Good σ)) + ((Q2 : ℝ) + Mlog) * δ := by
        rw [avg_add]
        exact add_le_add le_rfl (avg_const_le (R := SaltRnd nF H L) (by positivity))

/-- **`HiddenUnhit` from its structural half**: the loss is `hiddenLoss Q2 Mlog U` plus twice
the probability `εG` of a bad run. -/
theorem hiddenUnhit_of_saltIdeal (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (Good : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Prop)
    {U Q2 Mlog : ℕ} {εG : ℝ} (Leaf : DomainSep.KeyedInput → SaltCoord nF H L → Wire.Salt → Prop)
    (huniq : ∀ x k a b, Leaf x k a → Leaf x k b → a = b)
    (hideal : SaltIdealP C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub M H₁ H₂ Good U Leaf)
    (hG₁ : ∀ s wt r σ ω x, H₁ s wt r σ ω x → Good s wt r σ ω)
    (hG₂ : ∀ s wt r σ ω x, H₂ s wt r σ ω x → Good s wt r σ ω)
    (hMl : ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
      ∀ r σ ω, (M s wt r σ ω).length ≤ Mlog)
    (hgood : ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
        DecodeZk.ind (¬ Good s wt r σω.1 σω.2))) ≤ εG) :
    HiddenUnhit C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub M H₁ H₂ Q2
      (hiddenLoss Q2 Mlog U + 2 * εG) := by
  intro s wt hprem D hD
  set δ : ℝ := (U : ℝ) / Fintype.card Wire.Salt with hδ
  have hpt : ∀ (ω : Fin B → Digest) (r : Rand C₀ WR),
      avg (fun σ : SaltRnd nF H L =>
        prob (fun _ L' => ∃ x ∈ L'.keys, H₁ s wt r σ ω x)
            (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1) (M s wt r σ ω) +
          prob (fun _ L' => ∃ x ∈ L'.keys, H₂ s wt r σ ω x)
            (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1) (M s wt r σ ω)) ≤
        avg (fun σ : SaltRnd nF H L => 2 * DecodeZk.ind (¬ Good s wt r σ ω) +
          hiddenLoss Q2 Mlog U) := by
    intro ω r
    obtain ⟨K, hK, hid⟩ := hideal s wt hprem r ω
    have hKδ : ((Q2 : ℝ) + Mlog) * ((K.card : ℝ) / Fintype.card Wire.Salt) ≤
        ((Q2 : ℝ) + Mlog) * δ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hK) (Nat.cast_nonneg _)
    have side := fun (Hd : SaltRnd nF H L → DomainSep.KeyedInput → Prop)
        (hGd : ∀ σ x, Hd σ x → Good s wt r σ ω)
        (hHd : ∀ σ x, Hd σ x → H₁ s wt r σ ω x ∨ H₂ s wt r σ ω x) =>
      avg_prob_side_le K Leaf huniq (fun σ => Good s wt r σ ω)
        (fun σ => (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1)
        (fun σ => M s wt r σ ω) Hd D hD (fun σ => hMl s wt hprem r σ ω) hGd
        (fun σ τ hg hg' => by
          obtain ⟨h1, h2, h3⟩ := hid σ τ hg hg'
          exact ⟨h1, h2, fun x hx => h3 x (hHd σ x hx)⟩)
    have s₁ := side (fun σ x => H₁ s wt r σ ω x) (fun σ x h => hG₁ s wt r σ ω x h)
      (fun _ _ h => Or.inl h)
    have s₂ := side (fun σ x => H₂ s wt r σ ω x) (fun σ x h => hG₂ s wt r σ ω x h)
      (fun _ _ h => Or.inr h)
    rw [avg_add, avg_add, ByteZk.avg_const_mul' 2 (fun σ => DecodeZk.ind (¬ Good s wt r σ ω))]
    have hc : avg (fun _ : SaltRnd nF H L => hiddenLoss Q2 Mlog U) = hiddenLoss Q2 Mlog U := by
      rcases isEmpty_or_nonempty (SaltRnd nF H L) with he | _
      · exact absurd (he.false (fun _ _ _ => default)) id
      exact avg_const _
    rw [hc]
    unfold hiddenLoss
    linarith
  calc avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
        prob (fun _ L' => ∃ x ∈ L'.keys, H₁ s wt r σω.1 σω.2 x)
            (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (M s wt r σω.1 σω.2) +
          prob (fun _ L' => ∃ x ∈ L'.keys, H₂ s wt r σω.1 σω.2 x)
            (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (M s wt r σω.1 σω.2)))
      = avg (fun ω : Fin B → Digest => avg (fun r : Rand C₀ WR => avg (fun σ : SaltRnd nF H L =>
          prob (fun _ L' => ∃ x ∈ L'.keys, H₁ s wt r σ ω x)
              (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1) (M s wt r σ ω) +
            prob (fun _ L' => ∃ x ∈ L'.keys, H₂ s wt r σ ω x)
              (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1)
              (M s wt r σ ω)))) :=
        avg_salts_inner (fun σ ω r =>
          prob (fun _ L' => ∃ x ∈ L'.keys, H₁ s wt r σ ω x)
              (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1) (M s wt r σ ω) +
            prob (fun _ L' => ∃ x ∈ L'.keys, H₂ s wt r σ ω x)
              (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1) (M s wt r σ ω))
    _ ≤ avg (fun ω : Fin B → Digest => avg (fun r : Rand C₀ WR => avg (fun σ : SaltRnd nF H L =>
          2 * DecodeZk.ind (¬ Good s wt r σ ω) + hiddenLoss Q2 Mlog U))) :=
        avg_mono fun ω => avg_mono fun r => hpt ω r
    _ = avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
          2 * DecodeZk.ind (¬ Good s wt r σω.1 σω.2) + hiddenLoss Q2 Mlog U)) :=
        (avg_salts_inner (fun σ ω r =>
          2 * DecodeZk.ind (¬ Good s wt r σ ω) + hiddenLoss Q2 Mlog U)).symm
    _ ≤ hiddenLoss Q2 Mlog U + 2 * εG := by
        have h0 := hiddenLoss_nonneg Q2 Mlog U
        have e1 : ∀ σω : SaltRnd nF H L × (Fin B → Digest),
            avg (fun r : Rand C₀ WR => 2 * DecodeZk.ind (¬ Good s wt r σω.1 σω.2) +
              hiddenLoss Q2 Mlog U) ≤
            2 * avg (fun r : Rand C₀ WR => DecodeZk.ind (¬ Good s wt r σω.1 σω.2)) +
              hiddenLoss Q2 Mlog U := by
          intro σω
          rw [avg_add, ByteZk.avg_const_mul']
          exact add_le_add le_rfl (avg_const_le (R := Rand C₀ WR) h0)
        refine (avg_mono e1).trans ?_
        rw [avg_add, ByteZk.avg_const_mul']
        have := hgood s wt hprem
        have := avg_const_le (R := SaltRnd nF H L × (Fin B → Digest)) h0
        linarith

end Count

/-! ## The middle log of agreeing entries -/

section Agree

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}
variable (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

/-- **All three stream runs are fresh** except with the sum of their freshness losses. -/
theorem avg_not_goodP_le (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {εr εd εl : ℝ}
    (hr : RealFresh Rel C₀ pk fuel algOf nF H L B εr)
    (hd : DummyFresh Rel pk fuel dummy nF H L B εd)
    (hl : LayoutFresh C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B εl)
    (s : KStmt) (wt : WitBG n w P)
    (hprem : CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt) :
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
      DecodeZk.ind (¬ GoodP C₀ NumOf pk fuel algOf dummy toC dec V lay s wt r σω.1 σω.2))) ≤
      εr + εd + εl := by
  have h1 := hr s wt hprem.1
  have h2 := hd s wt hprem.1
  have h3 := hl s wt hprem
  have hdd : avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun _ : Rand C₀ WR =>
      DecodeZk.ind (¬ ProgFresh (codeK pk fuel s dummy (saltsOf σω.1)) [] (List.ofFn σω.2)))) ≤
      εd :=
    (avg_mono fun _ => avg_const_le (DecodeZk.ind_nonneg _)).trans h2
  refine (avg_mono fun σω => avg_mono fun r => ind_not_and3_le _ _ _).trans ?_
  simp only [avg_add]
  linarith

/-- **`HiddenUnhit` at the middle log `agreeLogP` and the hidden keys `hidP₁`, `hidP₂`**, from
the structural half at the good event `GoodP`, with the loss
`hiddenLoss Q2 Mlog U + 2 · (εr + εd + εl)`, `Mlog` a query bound of the real code. -/
theorem hiddenUnhit_agree_of_saltIdeal (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {U Q2 Mlog : ℕ} {εr εd εl : ℝ}
    (Leaf : DomainSep.KeyedInput → SaltCoord nF H L → Wire.Salt → Prop)
    (huniq : ∀ x k a b, Leaf x k a → Leaf x k b → a = b)
    (hideal : SaltIdealP C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub
      (agreeLogP (B := B) C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₁ C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₂ C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (GoodP C₀ NumOf pk fuel algOf dummy toC dec V lay) U Leaf)
    (hq : ∀ s wt r (σ : SaltRnd nF H L),
      (codeK pk fuel s (algOf wt r) (saltsOf σ)).QueryBound Mlog)
    (hr : RealFresh Rel C₀ pk fuel algOf nF H L B εr)
    (hd : DummyFresh Rel pk fuel dummy nF H L B εd)
    (hl : LayoutFresh C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B εl) :
    HiddenUnhit (nF := nF) (H := H) (L := L) (B := B) C₀ NumOf Rel pk fuel algOf dummy toC dec
      V lay pub (agreeLogP C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₁ C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₂ C₀ NumOf pk fuel algOf dummy toC dec V lay) Q2
      (hiddenLoss Q2 Mlog U + 2 * (εr + εd + εl)) := by
  refine hiddenUnhit_of_saltIdeal C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub _ _ _
    (GoodP C₀ NumOf pk fuel algOf dummy toC dec V lay) Leaf huniq hideal
    (fun _ _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.1) ?_
    (fun s wt hprem => avg_not_goodP_le C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub
      hr hd hl s wt hprem)
  intro s wt _ r σ ω
  have h1 := (agreeLog_sublist_left (realRun C₀ pk fuel algOf s wt r σ ω).2
    (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).2).length_le
  have h2 := progRun_length_le (hq s wt r σ) [] (List.ofFn ω)
  simp only [List.length_nil, zero_add] at h2
  exact h1.trans h2

end Agree

end Cryptix.CertiFRI.Zk.WholeProof
