import CryptixProofs.CertiFRI.Theory.PcsRbrTensor
import CryptixProofs.CertiFRI.Theory.MultiArity.PcsRbrTensor

/-!
# Joint-Agreement Round-by-Round Soundness of Tensor-Batched FRI (Binary & Multi-Arity)

Strengthens `Theory/PcsRbrTensor.lean` and `Theory/MultiArity/PcsRbrTensor.lean` from per-level
independent agreement (`ClaimsFail`, `ClaimsFailMulti`) to **single-set joint agreement** pulled
back to the top domain `S.domain 0` (`ClaimsFailJoint`, `ClaimsFailJointMulti`):

* Binary (`LdtInstance`): `ClaimsHoldJointOff S s θ claims` asserts ONE dense subset
  `A ⊆ S.domain 0` (`θ * |S.domain 0| ≤ |A|`) such that at EVERY level `j ≤ S.rounds`, every
  claim `k` agrees off its opening point with a low-degree polynomial on `(A.image (· ^ 2^j)).image (s * ·)`.
* Multi-arity (`MultiLdtInstance`): `ClaimsHoldJointOffMulti S s θ claims` is the exact same
  statement with `a ^ 2 ^ S.cumLog j`.

## Why this costs almost nothing
By `Soundness.agree_on_image` (binary) and `MultiLdtInstance.agree_on_image` (multi-arity), the
query phase ALREADY produces the common agreement set `A := (S.domain 0).filter (QueryAccepts ...)`
whose image in every level `j` agrees with a low-degree polynomial on `ro j`. Requiring the tensor-batching challenge `r` to be good (`GoodTensorBatching`) simultaneously
across all `j ≤ S.rounds` replaces the Round-0 error `ε₀` by the per-level sum
`∑ j ∈ Finset.range (S.rounds + 1), εα j` (a geometric sum `≤ 2 * ε₀` because level `j`'s domain
shrinks by at least `2 ^ (-j)`!) while keeping every folding round error `εβ i` and the query
error `θ ^ q` completely unchanged!
-/

namespace Cryptix.CertiFRI.PcsRbr

open Polynomial Oracle

universe u

/-! ## 1. Per-level good tensor batching -/

section GoodTensorBatching

variable {F : Type u} [Field F]

/-- The tensor batching challenge `r : TensorChal F W M` is good for `claims` on `(D, d, θ)`:
for *any* dense subset `B ⊆ D` (`θ * |D| ≤ |B|`) on which `reducedOpeningTensor coord r claims`
agrees with a polynomial of degree `< d`, every individual claim `k` agrees on `B \ {z_k}` with
some polynomial of degree `≤ d` taking the claimed value `y_k` at `z_k`. -/
def GoodTensorBatching [DecidableEq F] {W M m : ℕ} (D : Finset F) (d : ℕ) (θ : ℝ)
    (coord : Fin m → Fin M × Fin W) (claims : Fin m → Claim F) (r : TensorChal F W M) : Prop :=
  ∀ p : F[X], p.degree < d → ∀ B ⊆ D, θ * D.card ≤ B.card →
    (∀ x ∈ B, reducedOpeningTensor coord r claims x = p.eval x) →
    ∀ k : Fin m, ∃ P : F[X], P.degree < (d + 1 : ℕ) ∧ P.eval (claims k).z = (claims k).y ∧
      ∀ x ∈ B, x ≠ (claims k).z → (claims k).f x = P.eval x

/-- Single-level bad fraction of `GoodTensorBatching` from `Tensor2DMCA`. -/
theorem fractionLE_goodTensorBatching [Fintype F] [DecidableEq F]
    {D : Finset F} {d W M m : ℕ} {θ ε : ℝ}
    (hmca : Tensor2DMCA D d W M θ ε)
    {coord : Fin m → Fin M × Fin W} (hinj : Function.Injective coord)
    (claims : Fin m → Claim F) :
    FractionLE (fun r : TensorChal F W M => ¬ GoodTensorBatching D d θ coord claims r) ε := by
  classical
  let u : Fin M → Fin W → F → F := fun o c x =>
    if h : ∃ k : Fin m, coord k = (o, c) then
      quotientAt (claims h.choose).f (claims h.choose).z (claims h.choose).y x
    else 0
  have hu_at : ∀ (k : Fin m) (x : F),
      u (coord k).1 (coord k).2 x =
        quotientAt (claims k).f (claims k).z (claims k).y x := by
    intro k x
    have hex : ∃ k' : Fin m, coord k' = ((coord k).1, (coord k).2) := ⟨k, rfl⟩
    simp only [u, dite_eq_left hex]
    have hk : hex.choose = k := hinj hex.choose_spec
    rw [hk]
  have hsum_eq : ∀ (r : TensorChal F W M) (x : F),
      (∑ o : Fin M,
        tensorWeight r.2 ⟨o.val, lt_two_pow_tensorNumChallenges o.isLt⟩ *
          ∑ c : Fin W,
            tensorWeight r.1 ⟨c.val, lt_two_pow_tensorNumChallenges c.isLt⟩ * u o c x) =
      reducedOpeningTensor coord r claims x := by
    intro r x
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    have hsub : (∑ p : Fin M × Fin W,
          tensorWeight r.2 ⟨p.1.val, lt_two_pow_tensorNumChallenges p.1.isLt⟩ *
            (tensorWeight r.1 ⟨p.2.val, lt_two_pow_tensorNumChallenges p.2.isLt⟩ *
              u p.1 p.2 x)) =
        ∑ p ∈ (Finset.univ : Finset (Fin m)).image coord,
          tensorWeight r.2 ⟨p.1.val, lt_two_pow_tensorNumChallenges p.1.isLt⟩ *
            (tensorWeight r.1 ⟨p.2.val, lt_two_pow_tensorNumChallenges p.2.isLt⟩ *
              u p.1 p.2 x) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
      have hnot : ¬ ∃ k : Fin m, coord k = (p.1, p.2) := by
        rintro ⟨k, hk⟩
        exact hp (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      simp [u, hnot]
    rw [hsub, Finset.sum_image (fun a _ b _ hab => hinj hab)]
    unfold reducedOpeningTensor tensorCoordWeight
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hu_at k x, mul_assoc]
  obtain ⟨bad, hbad, h⟩ := hmca u
  refine ⟨bad, hbad, fun r hr => ?_⟩
  by_contra hnot
  refine hr fun p hp B hBD hB hagree k => ?_
  have hagree' : ∀ x ∈ B,
      (∑ o : Fin M,
        tensorWeight r.2 ⟨o.val, lt_two_pow_tensorNumChallenges o.isLt⟩ *
          ∑ c : Fin W,
            tensorWeight r.1 ⟨c.val, lt_two_pow_tensorNumChallenges c.isLt⟩ * u o c x) =
      p.eval x := by
    intro x hx; rw [hsum_eq r x]; exact hagree x hx
  obtain ⟨v, hv, hu⟩ := h r hnot p hp B hBD hB hagree'
  obtain ⟨P, hP, hPz, hPB⟩ := exists_poly_of_quotient (B := B.erase (claims k).z)
    (hv (coord k).1 (coord k).2) (Finset.notMem_erase _ _) fun x hx => by
      have hux := hu (coord k).1 (coord k).2 x (Finset.mem_of_mem_erase hx)
      rwa [hu_at k x] at hux
  exact ⟨P, hP, hPz, fun x hx hne => hPB x (Finset.mem_erase.mpr ⟨hne, hx⟩)⟩

/-- Per-level sum union bound of `GoodTensorBatching` over all levels `0 .. R`:
tighter than `(R + 1) * ε₀` because level `j`'s domain has size `≤ 2 ^ (-j) · |D₀|`,
giving a geometric sum `≤ 2 · ε₀` instead of `(R + 1) · ε₀`. -/
theorem fractionLE_goodTensorBatching_sum [Fintype F] [DecidableEq F]
    {R W M : ℕ} {D : ℕ → Finset F} {d m : ℕ → ℕ} {θ : ℝ}
    {coord : ∀ j, Fin (m j) → Fin M × Fin W} (hinj : ∀ j ≤ R, Function.Injective (coord j))
    {εα : ℕ → ℝ} (hmca : ∀ j ≤ R, Tensor2DMCA (D j) (d j) W M θ (εα j))
    (claims : ∀ j, Fin (m j) → Claim F) :
    FractionLE (fun r : TensorChal F W M =>
        ¬ ∀ j ≤ R, GoodTensorBatching (D j) (d j) θ (coord j) (claims j) r)
      (∑ j ∈ Finset.range (R + 1), εα j) := by
  induction R with
  | zero =>
    rw [Finset.sum_range_one]
    refine (fractionLE_goodTensorBatching (hmca 0 le_rfl) (hinj 0 le_rfl) (claims 0)).mono_left
      fun r hr => ?_
    intro h0
    exact hr fun j hj => by obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; exact h0
  | succ R ih =>
    rw [Finset.sum_range_succ]
    have hprev := ih (fun j hj => hinj j (Nat.le_succ_of_le hj))
      (fun j hj => hmca j (Nat.le_succ_of_le hj))
    have hlast := fractionLE_goodTensorBatching (hmca (R + 1) le_rfl) (hinj (R + 1) le_rfl)
      (claims (R + 1))
    refine (hprev.or hlast).mono_left fun r hr => ?_
    by_contra hno
    push Not at hno
    refine hr fun j hj => ?_
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact hno.1 j (Nat.lt_succ_iff.mp hlt)
    · exact hno.2

/-- Uniform union bound of `GoodTensorBatching` over all levels `0 .. R`. -/
theorem fractionLE_goodTensorBatching_all [Fintype F] [DecidableEq F]
    {R W M : ℕ} {D : ℕ → Finset F} {d m : ℕ → ℕ} {θ ε₀ : ℝ}
    {coord : ∀ j, Fin (m j) → Fin M × Fin W} (hinj : ∀ j ≤ R, Function.Injective (coord j))
    {εα : ℕ → ℝ} (hmca : ∀ j ≤ R, Tensor2DMCA (D j) (d j) W M θ (εα j))
    (hε : ∀ j ≤ R, εα j ≤ ε₀) (claims : ∀ j, Fin (m j) → Claim F) :
    FractionLE (fun r : TensorChal F W M =>
        ¬ ∀ j ≤ R, GoodTensorBatching (D j) (d j) θ (coord j) (claims j) r)
      (((R + 1 : ℕ) : ℝ) * ε₀) := by
  refine (fractionLE_goodTensorBatching_sum hinj hmca claims).mono_right ?_
  calc ∑ j ∈ Finset.range (R + 1), εα j
      ≤ ∑ _j ∈ Finset.range (R + 1), ε₀ :=
        Finset.sum_le_sum fun j hj => hε j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = ((R + 1 : ℕ) : ℝ) * ε₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end GoodTensorBatching

/-! ## 2. Binary-arity joint-agreement tensor FRI (`doomedTensorJoint`) -/

section BinaryJoint

variable {F : Type u} [Field F] [DecidableEq F] {W M : ℕ} {m : ℕ → ℕ}

/-- All claims across all levels `j ≤ S.rounds` hold simultaneously on the images
`(A.image (· ^ 2 ^ j)).image (s * ·)` of ONE common dense set `A ⊆ S.domain 0`. -/
def ClaimsHoldJointOff (S : LdtInstance F) (s : F) (θ : ℝ)
    (claims : ∀ j, Fin (m j) → Claim F) : Prop :=
  ∃ A ⊆ S.domain 0, θ * (S.domain 0).card ≤ A.card ∧
    ∀ j ≤ S.rounds, ∀ k : Fin (m j),
      ∃ P : F[X], P.degree < (S.degree j + 1 : ℕ) ∧ P.eval (claims j k).z = (claims j k).y ∧
        ∀ a ∈ A, s * a ^ 2 ^ j ≠ (claims j k).z →
          (claims j k).f (s * a ^ 2 ^ j) = P.eval (s * a ^ 2 ^ j)

/-- Joint-agreement claims failure: no single dense subset `A ⊆ S.domain 0` simultaneously
explains all claims across all levels. -/
def ClaimsFailJoint (S : LdtInstance F) (s : F) (θ : ℝ)
    (claims : ∀ j, Fin (m j) → Claim F) : Prop :=
  ¬ ClaimsHoldJointOff S s θ claims

/-- Joint doomed state of the LDT after `k` folding rounds: the tensor challenge `r` is good at
every level `j ≤ S.rounds`, and the first `k` folding challenges are good. -/
def LdtDoomedJoint (S : LdtInstance F) (s : F) (θ : ℝ)
    (coord : ∀ j, Fin (m j) → Fin M × Fin W) (claims : ∀ j, Fin (m j) → Claim F)
    (r : TensorChal F W M) (c : ℕ → F → F) (β : ℕ → F) (k : ℕ) : Prop :=
  (∀ j ≤ S.rounds, GoodTensorBatching ((S.domain j).image (s * ·)) (S.degree j) θ
      (coord j) (claims j) r) ∧
    ∀ i < k, GoodChallenge (S.domain i) (S.domain (i + 1)) (S.degree (i + 1)) θ
      (pcsInputTensor s coord claims r (i + 1)) (c i) (β i)

theorem ldtDoomedJoint_succ_iff {S : LdtInstance F} {s : F} {θ : ℝ}
    {coord : ∀ j, Fin (m j) → Fin M × Fin W} {claims : ∀ j, Fin (m j) → Claim F}
    {r : TensorChal F W M} {c : ℕ → F → F} {β : ℕ → F} {k : ℕ} :
    LdtDoomedJoint S s θ coord claims r c β (k + 1) ↔
      LdtDoomedJoint S s θ coord claims r c β k ∧
        GoodChallenge (S.domain k) (S.domain (k + 1)) (S.degree (k + 1)) θ
          (pcsInputTensor s coord claims r (k + 1)) (c k) (β k) := by
  refine ⟨fun h => ⟨⟨h.1, fun i hi => h.2 i (Nat.lt_succ_of_lt hi)⟩, h.2 k (Nat.lt_succ_self k)⟩,
    fun h => ⟨h.1.1, fun i hi => ?_⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · exact h.1.2 i hlt
  · exact h.2

theorem LdtDoomedJoint.congr {S : LdtInstance F} {s : F} {θ : ℝ}
    {coord : ∀ j, Fin (m j) → Fin M × Fin W} {claims : ∀ j, Fin (m j) → Claim F}
    {r : TensorChal F W M} {c c' : ℕ → F → F} {β β' : ℕ → F} {k : ℕ}
    (h : LdtDoomedJoint S s θ coord claims r c β k)
    (hc : ∀ i < k, c' i = c i) (hβ : ∀ i < k, β' i = β i) :
    LdtDoomedJoint S s θ coord claims r c' β' k :=
  ⟨h.1, fun i hi => by rw [hc i hi, hβ i hi]; exact h.2 i hi⟩

/-- **Query-phase soundness for joint claims (binary).** If `ClaimsFailJoint` holds, `r` is good
at every level, every folding challenge is good, and the final message is a codeword, then fewer
than a fraction `θ` of query points accept. -/
theorem card_accepting_lt_of_ldtDoomedJoint {S : LdtInstance F} {s : F} (hs : s ≠ 0) {θ : ℝ}
    {coord : ∀ j, Fin (m j) → Fin M × Fin W} {claims : ∀ j, Fin (m j) → Claim F}
    {r : TensorChal F W M} {c : ℕ → F → F} {β : ℕ → F}
    [DecidablePred fun x => QueryAccepts S.rounds (pcsInputTensor s coord claims r) c β x]
    (hfail : ClaimsFailJoint S s θ claims)
    (hdoom : LdtDoomedJoint S s θ coord claims r c β S.rounds)
    (hfinal : IsCodeword (S.domain S.rounds) (S.degree S.rounds) (c S.rounds)) :
    (((S.domain 0).filter fun x =>
        QueryAccepts S.rounds (pcsInputTensor s coord claims r) c β x).card : ℝ) <
      θ * (S.domain 0).card := by
  by_contra hlt
  have hdense : θ * (S.domain 0).card ≤
      ((S.domain 0).filter fun x =>
        QueryAccepts S.rounds (pcsInputTensor s coord claims r) c β x).card := not_lt.mp hlt
  set A := (S.domain 0).filter fun x =>
    QueryAccepts S.rounds (pcsInputTensor s coord claims r) c β x
  have hA : A ⊆ S.domain 0 := Finset.filter_subset _ _
  have hacc : ∀ x ∈ A, QueryAccepts S.rounds (pcsInputTensor s coord claims r) c β x :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hagree := Cryptix.CertiFRI.Soundness.agree_on_image S (pcsInputTensor s coord claims r) c β
    hfinal hdoom.2 A hA hacc hdense
  have hinj : Function.Injective (s * · : F → F) := mul_right_injective₀ hs
  refine hfail ⟨A, hA, hdense, fun j hj k => ?_⟩
  obtain ⟨p, hp, hpa⟩ := hagree j hj
  set Aj := A.image fun a => a ^ 2 ^ j
  set Bj := Aj.image (s * ·)
  have hAj_sub : Aj ⊆ S.domain j := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact Cryptix.CertiFRI.Soundness.pow_mem S (hA ha) hj
  have hBj_sub : Bj ⊆ (S.domain j).image (s * ·) := Finset.image_subset_image hAj_sub
  have hBj_card : θ * ((S.domain j).image (s * ·)).card ≤ Bj.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
    exact Cryptix.CertiFRI.Soundness.dense_image S hA hdense hj
  have hred : ∀ x ∈ Bj,
      reducedOpeningTensor (coord j) r (claims j) x = (p.comp (C s⁻¹ * X)).eval x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have h1 := hpa a ha
    dsimp only [pcsInputTensor] at h1
    rw [h1, eval_comp, eval_mul, eval_C, eval_X, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  obtain ⟨P, hP, hPz, hPB⟩ := hdoom.1 j hj (p.comp (C s⁻¹ * X))
    (Domain.degree_comp_C_mul_X_lt hp s⁻¹) Bj hBj_sub hBj_card hred k
  refine ⟨P, hP, hPz, fun a ha hne => hPB (s * a ^ 2 ^ j) ?_ hne⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)

/-- Round-by-round state function for joint-agreement tensor-batched FRI. -/
def doomedTensorJoint (S : LdtInstance F) (s : F)
    (coord : ∀ j, Fin (m j) → Fin M × Fin W) (θ : ℝ) (q : ℕ) :
    ∀ i, Transcript (Msg F m) (ChalTensor S W M q) i → Prop
  | 0, _ => True
  | i + 1, t =>
    ClaimsFailJoint S s θ (claimsOf t) →
      if i ≤ S.rounds then
        LdtDoomedJoint S s θ coord (claimsOf t) (tensorOf t) (wordsOf t) (betasOfTensor t) i
      else
        LdtDoomedJoint S s θ coord (claimsOf t) (tensorOf t) (wordsOf t) (betasOfTensor t) S.rounds ∧
          ¬ AcceptsTensor S s coord t

theorem doomedTensorJoint_zero (S : LdtInstance F) (s : F)
    (coord : ∀ j, Fin (m j) → Fin M × Fin W) (θ : ℝ) (q : ℕ)
    (t : Transcript (Msg F m) (ChalTensor S W M q) 0) :
    doomedTensorJoint S s coord θ q 0 t :=
  trivial

variable {S : LdtInstance F} {s : F} {coord : ∀ j, Fin (m j) → Fin M × Fin W}
  {θ : ℝ} {q : ℕ}

theorem doomedTensorJoint_of_not_claimsFailJoint {i : ℕ}
    {t : Transcript (Msg F m) (ChalTensor S W M q) i}
    (h : ¬ ClaimsFailJoint S s θ (claimsOf t)) : doomedTensorJoint S s coord θ q i t := by
  cases i with
  | zero => trivial
  | succ i => exact fun hf => absurd hf h

theorem doomedTensorJoint_succ_iff {k : ℕ} (hk : k ≤ S.rounds)
    (t : Transcript (Msg F m) (ChalTensor S W M q) (k + 1)) :
    doomedTensorJoint S s coord θ q (k + 1) t ↔
      (ClaimsFailJoint S s θ (claimsOf t) →
        LdtDoomedJoint S s θ coord (claimsOf t) (tensorOf t) (wordsOf t) (betasOfTensor t) k) := by
  simp only [doomedTensorJoint, ite_eq_left hk]

theorem doomedTensorJoint_succ_iff_of_lt {k : ℕ} (hk : S.rounds < k)
    (t : Transcript (Msg F m) (ChalTensor S W M q) (k + 1)) :
    doomedTensorJoint S s coord θ q (k + 1) t ↔
      (ClaimsFailJoint S s θ (claimsOf t) →
        LdtDoomedJoint S s θ coord (claimsOf t) (tensorOf t) (wordsOf t) (betasOfTensor t) S.rounds ∧
          ¬ AcceptsTensor S s coord t) := by
  simp only [doomedTensorJoint, ite_eq_right (Nat.not_le.mpr hk)]

theorem not_doomedTensorJoint_of_accepts
    (t : Transcript (Msg F m) (ChalTensor S W M q) (S.rounds + 2))
    (hfail : ClaimsFailJoint S s θ (claimsOf t)) (hacc : AcceptsTensor S s coord t) :
    ¬ doomedTensorJoint S s coord θ q (S.rounds + 2) t := fun hd =>
  ((doomedTensorJoint_succ_iff_of_lt (Nat.lt_succ_self _) t).mp hd hfail).2 hacc

theorem not_grindDoomedTensorJoint_of_accepts {bits : ℕ → ℕ}
    (t : Transcript (Msg F m) (GrindChal bits (ChalTensor S W M q)) (S.rounds + 2))
    (hpow : PowPasses t) (hfail : ClaimsFailJoint S s θ (claimsOf (ungrind t)))
    (hacc : AcceptsTensor S s coord (ungrind t)) :
    ¬ grindDoomed bits (doomedTensorJoint S s coord θ q) (S.rounds + 2) t :=
  not_grindDoomed hpow (not_doomedTensorJoint_of_accepts (ungrind t) hfail hacc)

theorem grindDoomedTensorJoint_nil (bits : ℕ → ℕ) :
    grindDoomed bits (doomedTensorJoint S s coord θ q) 0 .nil :=
  grindDoomed_nil (doomedTensorJoint_zero S s coord θ q .nil)

section BinaryJointRounds

variable [Fintype F]

theorem fractionLE_tensorJoint (hinj : ∀ j ≤ S.rounds, Function.Injective (coord j))
    {εα : ℕ → ℝ}
    (hmca : ∀ j ≤ S.rounds, Tensor2DMCA ((S.domain j).image (s * ·)) (S.degree j) W M θ (εα j))
    (t : Transcript (Msg F m) (ChalTensor S W M q) 0) (msg : Msg F m) :
    FractionLE (fun ch : ChalTensor S W M q 0 =>
        ¬ doomedTensorJoint S s coord θ q 1 (t.snoc msg ch))
      (∑ j ∈ Finset.range (S.rounds + 1), εα j) := by
  have h0 : (0 : ℕ) ≤ S.rounds := Nat.zero_le _
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range (S.rounds + 1), εα j :=
    Finset.sum_nonneg fun j hj =>
      nonneg_of_tensor2DMCA (hmca j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  by_cases hf : ClaimsFailJoint S s θ msg.claims
  · refine fractionLE_of_equiv (chalTensor0 rfl)
      (fractionLE_goodTensorBatching_sum hinj hmca msg.claims) fun ch hch hgood => ?_
    refine hch ((doomedTensorJoint_succ_iff h0 _).mpr fun _ => ⟨?_, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
    rwa [claimsOf_snoc_zero, tensorOf_snoc_zero, ChalTensor.tensor_of_zero rfl]
  · exact (FractionLE.false.mono_right hnonneg).mono_left fun ch hch =>
      hch (doomedTensorJoint_of_not_claimsFailJoint hf)

theorem fractionLE_fold_tensorJoint {k : ℕ} (hk : k < S.rounds) {ε : ℝ}
    (hstep : StepMCA (S.domain k) (S.domain (k + 1)) (S.degree (k + 1)) θ ε)
    (t : Transcript (Msg F m) (ChalTensor S W M q) (k + 1)) (msg : Msg F m)
    (hd : doomedTensorJoint S s coord θ q (k + 1) t) :
    FractionLE (fun ch : ChalTensor S W M q (k + 1) =>
      ¬ doomedTensorJoint S s coord θ q (k + 2) (t.snoc msg ch)) ε := by
  classical
  have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have hk1 : k + 1 ≤ S.rounds := hk
  by_cases hf : ClaimsFailJoint S s θ (claimsOf t)
  · have hdk := ((doomedTensorJoint_succ_iff hk.le t).mp hd hf).congr
      (c' := Function.update (wordsOf t) k msg.word) (β' := betasOfTensor t)
      (fun j hj => Function.update_of_ne hj.ne _ _) (fun _ _ => rfl)
    have hbad := (hstep (pcsInputTensor s coord (claimsOf t) (tensorOf t) (k + 1))).card_bad_le
      msg.word
    refine fractionLE_of_equiv (chalTensorField hk0 hk1)
      (fractionLE_iff_card_filter.mpr hbad) fun ch hch hgood => hch ?_
    rw [doomedTensorJoint_succ_iff hk1]
    intro _
    rw [claimsOf_snoc_succ, tensorOf_snoc_succ, wordsOf_snoc_succ, betasOfTensor_snoc_succ,
      ChalTensor.field_of_pos_le hk0 hk1, ldtDoomedJoint_succ_iff]
    refine ⟨hdk.congr (fun _ _ => rfl) fun j hj => Function.update_of_ne hj.ne _ _, ?_⟩
    rwa [Function.update_self, Function.update_self]
  · exact (FractionLE.false.mono_right (Compose.nonneg_of_stepMCA hstep)).mono_left fun ch hch =>
      hch (doomedTensorJoint_of_not_claimsFailJoint hf)

theorem fractionLE_query_tensorJoint (hs : s ≠ 0) (hθ : 0 ≤ θ)
    (t : Transcript (Msg F m) (ChalTensor S W M q) (S.rounds + 1)) (msg : Msg F m)
    (hd : doomedTensorJoint S s coord θ q (S.rounds + 1) t) :
    FractionLE (fun ch : ChalTensor S W M q (S.rounds + 1) =>
      ¬ doomedTensorJoint S s coord θ q (S.rounds + 2) (t.snoc msg ch)) (θ ^ q) := by
  classical
  have hR : ¬ S.rounds + 1 ≤ S.rounds := Nat.not_succ_le_self _
  have hθq : 0 ≤ θ ^ q := pow_nonneg hθ q
  have hsnoc : ∀ ch : ChalTensor S W M q (S.rounds + 1),
      doomedTensorJoint S s coord θ q (S.rounds + 2) (t.snoc msg ch) ↔
        (ClaimsFailJoint S s θ (claimsOf t) →
          LdtDoomedJoint S s θ coord (claimsOf t) (tensorOf t)
              (Function.update (wordsOf t) S.rounds msg.word)
              (Function.update (betasOfTensor t) S.rounds 0) S.rounds ∧
            ¬ (IsCodeword (S.domain S.rounds) (S.degree S.rounds) msg.word ∧
              ∀ j, QueryAccepts S.rounds (pcsInputTensor s coord (claimsOf t) (tensorOf t))
                (Function.update (wordsOf t) S.rounds msg.word)
                (Function.update (betasOfTensor t) S.rounds 0) (chalTensorQuery hR ch j))) := by
    intro ch
    rw [doomedTensorJoint_succ_iff_of_lt (Nat.lt_succ_self _)]
    simp only [AcceptsTensor, claimsOf_snoc_succ, tensorOf_snoc_succ, wordsOf_snoc_succ,
      betasOfTensor_snoc_succ, queriesOfTensor_snoc, ChalTensor.field_of_not_le hR,
      ChalTensor.points_of_not_le hR, Function.update_self]
  by_cases hf : ClaimsFailJoint S s θ (claimsOf t)
  · have hdR := ((doomedTensorJoint_succ_iff le_rfl t).mp hd hf).congr
      (c' := Function.update (wordsOf t) S.rounds msg.word)
      (β' := Function.update (betasOfTensor t) S.rounds 0)
      (fun j hj => Function.update_of_ne hj.ne _ _) (fun j hj => Function.update_of_ne hj.ne _ _)
    by_cases hfinal : IsCodeword (S.domain S.rounds) (S.degree S.rounds) msg.word
    · have hlt := card_accepting_lt_of_ldtDoomedJoint hs hf hdR (by rwa [Function.update_self])
      have hcount : ((Finset.univ.filter fun xs : Fin q → ↥(S.domain 0) =>
          ∀ j, QueryAccepts S.rounds (pcsInputTensor s coord (claimsOf t) (tensorOf t))
            (Function.update (wordsOf t) S.rounds msg.word)
            (Function.update (betasOfTensor t) S.rounds 0) (xs j)).card : ℝ) ≤
          (θ * (S.domain 0).card) ^ q := by
        rw [Cryptix.CertiFRI.Soundness.card_filter_forall (D := S.domain 0)
          (Q := fun x => QueryAccepts S.rounds (pcsInputTensor s coord (claimsOf t) (tensorOf t))
            (Function.update (wordsOf t) S.rounds msg.word)
            (Function.update (betasOfTensor t) S.rounds 0) x) q, Nat.cast_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le q
      refine fractionLE_of_equiv (chalTensorQuery hR) (fractionLE_iff_card_filter.mpr
        (hcount.trans_eq ?_)) fun ch hch => ?_
      · rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow, mul_pow]
      · by_contra hrej
        exact hch ((hsnoc ch).mpr fun _ => ⟨hdR, fun hacc => hrej hacc.2⟩)
    · exact (FractionLE.false.mono_right hθq).mono_left fun ch hch =>
        hch ((hsnoc ch).mpr fun _ => ⟨hdR, fun hacc => hfinal hacc.1⟩)
  · exact (FractionLE.false.mono_right hθq).mono_left fun ch hch =>
      hch (doomedTensorJoint_of_not_claimsFailJoint hf)

/-- **Round-by-round soundness of joint-agreement tensor-batched FRI (binary).** -/
theorem rbrSound_tensorJoint (S : LdtInstance F) {s : F} (hs : s ≠ 0)
    (coord : ∀ j, Fin (m j) → Fin M × Fin W)
    (hinj : ∀ j ≤ S.rounds, Function.Injective (coord j))
    {θ : ℝ} (hθ : 0 ≤ θ) (q : ℕ) {εα εβ : ℕ → ℝ}
    (hmca : ∀ j ≤ S.rounds, Tensor2DMCA ((S.domain j).image (s * ·)) (S.degree j) W M θ (εα j))
    (hstep : ∀ i < S.rounds,
      StepMCA (S.domain i) (S.domain (i + 1)) (S.degree (i + 1)) θ (εβ i)) :
    RbrSound (S.rounds + 2) (doomedTensorJoint S s coord θ q)
      (roundErrorTensor S.rounds (∑ j ∈ Finset.range (S.rounds + 1), εα j) εβ θ q) := by
  intro i hi t msg hd
  rcases i with _ | k
  · exact fractionLE_tensorJoint hinj hmca t msg
  · rcases Nat.lt_or_ge k S.rounds with hk | hk
    · rw [roundErrorTensor_succ_of_lt hk]
      exact fractionLE_fold_tensorJoint hk (hstep k hk) t msg hd
    · obtain rfl : k = S.rounds := by omega
      rw [roundErrorTensor_last]
      exact fractionLE_query_tensorJoint hs hθ t msg hd

/-- **Round-by-round soundness of joint-agreement tensor-batched FRI with PoW grinding (binary).** -/
theorem rbrSound_grind_tensorJoint (S : LdtInstance F) {s : F} (hs : s ≠ 0)
    (coord : ∀ j, Fin (m j) → Fin M × Fin W)
    (hinj : ∀ j ≤ S.rounds, Function.Injective (coord j))
    {θ : ℝ} (hθ : 0 ≤ θ) (q : ℕ) (bits : ℕ → ℕ) {εα εβ : ℕ → ℝ}
    (hmca : ∀ j ≤ S.rounds, Tensor2DMCA ((S.domain j).image (s * ·)) (S.degree j) W M θ (εα j))
    (hstep : ∀ i < S.rounds,
      StepMCA (S.domain i) (S.domain (i + 1)) (S.degree (i + 1)) θ (εβ i)) :
    RbrSound (S.rounds + 2) (grindDoomed bits (doomedTensorJoint S s coord θ q))
      (fun i => roundErrorTensor S.rounds (∑ j ∈ Finset.range (S.rounds + 1), εα j) εβ θ q i /
        2 ^ bits i) :=
  rbrSound_grindDoomed (rbrSound_tensorJoint S hs coord hinj hθ q hmca hstep)
    (fun i _ => by
      rcases i with _ | k
      · exact Finset.sum_nonneg fun j hj =>
          nonneg_of_tensor2DMCA (hmca j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      · by_cases hk : k < S.rounds
        · rw [roundErrorTensor_succ_of_lt hk]; exact Compose.nonneg_of_stepMCA (hstep k hk)
        · rw [roundErrorTensor_succ_of_not_lt hk]; exact pow_nonneg hθ q) bits

end BinaryJointRounds

end BinaryJoint

/-! ## 3. Multi-arity joint-agreement tensor FRI (`doomedTensorMultiJoint`) -/

section MultiJoint

variable {F : Type u} [Field F] [DecidableEq F] {W M : ℕ} {m : ℕ → ℕ}

/-- All claims across all multi-arity round-levels `j ≤ S.rounds` hold simultaneously on the
images `(A.image (· ^ 2 ^ S.cumLog j)).image (s * ·)` of ONE common dense set `A ⊆ S.domain 0`. -/
def ClaimsHoldJointOffMulti (S : MultiLdtInstance F) (s : F) (θ : ℝ)
    (claims : ∀ j, Fin (m j) → Claim F) : Prop :=
  ∃ A ⊆ S.domain 0, θ * (S.domain 0).card ≤ A.card ∧
    ∀ j ≤ S.rounds, ∀ k : Fin (m j),
      ∃ P : F[X], P.degree < (S.degree j + 1 : ℕ) ∧ P.eval (claims j k).z = (claims j k).y ∧
        ∀ a ∈ A, s * a ^ 2 ^ S.cumLog j ≠ (claims j k).z →
          (claims j k).f (s * a ^ 2 ^ S.cumLog j) = P.eval (s * a ^ 2 ^ S.cumLog j)

/-- Multi-arity joint-agreement claims failure. -/
def ClaimsFailJointMulti (S : MultiLdtInstance F) (s : F) (θ : ℝ)
    (claims : ∀ j, Fin (m j) → Claim F) : Prop :=
  ¬ ClaimsHoldJointOffMulti S s θ claims

/-- Joint doomed state of the multi-arity LDT after `k` folding rounds. -/
def MultiLdtDoomedJoint (S : MultiLdtInstance F) (s : F) (θ : ℝ)
    (coord : ∀ j, Fin (m j) → Fin M × Fin W) (claims : ∀ j, Fin (m j) → Claim F)
    (r : TensorChal F W M) (c : ℕ → F → F) (β : ℕ → F) (k : ℕ) : Prop :=
  (∀ j ≤ S.rounds, GoodTensorBatching ((S.domain j).image (s * ·)) (S.degree j) θ
      (coord j) (claims j) r) ∧
    ∀ i < k, GoodChallengeArity (2 ^ S.logArity i) (S.zeta i) (S.domain i) (S.domain (i + 1))
      (S.degree (i + 1)) θ (pcsInputTensor s coord claims r (i + 1)) (c i) (β i)

theorem multiLdtDoomedJoint_succ_iff {S : MultiLdtInstance F} {s : F} {θ : ℝ}
    {coord : ∀ j, Fin (m j) → Fin M × Fin W} {claims : ∀ j, Fin (m j) → Claim F}
    {r : TensorChal F W M} {c : ℕ → F → F} {β : ℕ → F} {k : ℕ} :
    MultiLdtDoomedJoint S s θ coord claims r c β (k + 1) ↔
      MultiLdtDoomedJoint S s θ coord claims r c β k ∧
        GoodChallengeArity (2 ^ S.logArity k) (S.zeta k) (S.domain k) (S.domain (k + 1))
          (S.degree (k + 1)) θ (pcsInputTensor s coord claims r (k + 1)) (c k) (β k) := by
  refine ⟨fun h => ⟨⟨h.1, fun i hi => h.2 i (Nat.lt_succ_of_lt hi)⟩, h.2 k (Nat.lt_succ_self k)⟩,
    fun h => ⟨h.1.1, fun i hi => ?_⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · exact h.1.2 i hlt
  · exact h.2

theorem MultiLdtDoomedJoint.congr {S : MultiLdtInstance F} {s : F} {θ : ℝ}
    {coord : ∀ j, Fin (m j) → Fin M × Fin W} {claims : ∀ j, Fin (m j) → Claim F}
    {r : TensorChal F W M} {c c' : ℕ → F → F} {β β' : ℕ → F} {k : ℕ}
    (h : MultiLdtDoomedJoint S s θ coord claims r c β k)
    (hc : ∀ i < k, c' i = c i) (hβ : ∀ i < k, β' i = β i) :
    MultiLdtDoomedJoint S s θ coord claims r c' β' k :=
  ⟨h.1, fun i hi => by rw [hc i hi, hβ i hi]; exact h.2 i hi⟩

/-- **Query-phase soundness for joint claims (multi-arity).** -/
theorem card_accepting_lt_of_multiLdtDoomedJoint {S : MultiLdtInstance F} {s : F} (hs : s ≠ 0)
    {θ : ℝ} {coord : ∀ j, Fin (m j) → Fin M × Fin W} {claims : ∀ j, Fin (m j) → Claim F}
    {r : TensorChal F W M} {c : ℕ → F → F} {β : ℕ → F}
    [DecidablePred fun x => QueryAcceptsMulti S (pcsInputTensor s coord claims r) c β x]
    (hfail : ClaimsFailJointMulti S s θ claims)
    (hdoom : MultiLdtDoomedJoint S s θ coord claims r c β S.rounds)
    (hfinal : IsCodeword (S.domain S.rounds) (S.degree S.rounds) (c S.rounds)) :
    (((S.domain 0).filter fun x =>
        QueryAcceptsMulti S (pcsInputTensor s coord claims r) c β x).card : ℝ) <
      θ * (S.domain 0).card := by
  by_contra hlt
  have hdense : θ * (S.domain 0).card ≤
      ((S.domain 0).filter fun x =>
        QueryAcceptsMulti S (pcsInputTensor s coord claims r) c β x).card := not_lt.mp hlt
  set A := (S.domain 0).filter fun x =>
    QueryAcceptsMulti S (pcsInputTensor s coord claims r) c β x
  have hA : A ⊆ S.domain 0 := Finset.filter_subset _ _
  have hacc : ∀ x ∈ A, QueryAcceptsMulti S (pcsInputTensor s coord claims r) c β x :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hagree := S.agree_on_image (pcsInputTensor s coord claims r) c β hfinal hdoom.2 A hA hacc
    hdense
  have hinj : Function.Injective (s * · : F → F) := mul_right_injective₀ hs
  refine hfail ⟨A, hA, hdense, fun j hj k => ?_⟩
  obtain ⟨p, hp, hpa⟩ := hagree j hj
  set Aj := A.image fun a => a ^ 2 ^ S.cumLog j
  set Bj := Aj.image (s * ·)
  have hAj_sub : Aj ⊆ S.domain j := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact S.pow_mem (hA ha) hj
  have hBj_sub : Bj ⊆ (S.domain j).image (s * ·) := Finset.image_subset_image hAj_sub
  have hBj_card : θ * ((S.domain j).image (s * ·)).card ≤ Bj.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
    exact S.dense_image hA hdense hj
  have hred : ∀ x ∈ Bj,
      reducedOpeningTensor (coord j) r (claims j) x = (p.comp (C s⁻¹ * X)).eval x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have h1 := hpa a ha
    dsimp only [pcsInputTensor] at h1
    rw [h1, eval_comp, eval_mul, eval_C, eval_X, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  obtain ⟨P, hP, hPz, hPB⟩ := hdoom.1 j hj (p.comp (C s⁻¹ * X))
    (Domain.degree_comp_C_mul_X_lt hp s⁻¹) Bj hBj_sub hBj_card hred k
  refine ⟨P, hP, hPz, fun a ha hne => hPB (s * a ^ 2 ^ S.cumLog j) ?_ hne⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)

/-- Round-by-round state function for multi-arity joint-agreement tensor-batched FRI. -/
def doomedTensorMultiJoint (S : MultiLdtInstance F) (s : F)
    (coord : ∀ j, Fin (m j) → Fin M × Fin W) (θ : ℝ) (q : ℕ) :
    ∀ i, Transcript (Msg F m) (ChalTensorMulti S W M q) i → Prop
  | 0, _ => True
  | i + 1, t =>
    ClaimsFailJointMulti S s θ (claimsOf t) →
      if i ≤ S.rounds then
        MultiLdtDoomedJoint S s θ coord (claimsOf t) (tensorOfMulti t) (wordsOf t)
          (betasOfTensorMulti t) i
      else
        MultiLdtDoomedJoint S s θ coord (claimsOf t) (tensorOfMulti t) (wordsOf t)
            (betasOfTensorMulti t) S.rounds ∧
          ¬ AcceptsTensorMulti S s coord t

theorem doomedTensorMultiJoint_zero (S : MultiLdtInstance F) (s : F)
    (coord : ∀ j, Fin (m j) → Fin M × Fin W) (θ : ℝ) (q : ℕ)
    (t : Transcript (Msg F m) (ChalTensorMulti S W M q) 0) :
    doomedTensorMultiJoint S s coord θ q 0 t :=
  trivial

variable {S : MultiLdtInstance F} {s : F} {coord : ∀ j, Fin (m j) → Fin M × Fin W}
  {θ : ℝ} {q : ℕ}

theorem doomedTensorMultiJoint_of_not_claimsFailJoint {i : ℕ}
    {t : Transcript (Msg F m) (ChalTensorMulti S W M q) i}
    (h : ¬ ClaimsFailJointMulti S s θ (claimsOf t)) :
    doomedTensorMultiJoint S s coord θ q i t := by
  cases i with
  | zero => trivial
  | succ i => exact fun hf => absurd hf h

theorem doomedTensorMultiJoint_succ_iff {k : ℕ} (hk : k ≤ S.rounds)
    (t : Transcript (Msg F m) (ChalTensorMulti S W M q) (k + 1)) :
    doomedTensorMultiJoint S s coord θ q (k + 1) t ↔
      (ClaimsFailJointMulti S s θ (claimsOf t) →
        MultiLdtDoomedJoint S s θ coord (claimsOf t) (tensorOfMulti t) (wordsOf t)
          (betasOfTensorMulti t) k) := by
  simp only [doomedTensorMultiJoint, ite_eq_left hk]

theorem doomedTensorMultiJoint_succ_iff_of_lt {k : ℕ} (hk : S.rounds < k)
    (t : Transcript (Msg F m) (ChalTensorMulti S W M q) (k + 1)) :
    doomedTensorMultiJoint S s coord θ q (k + 1) t ↔
      (ClaimsFailJointMulti S s θ (claimsOf t) →
        MultiLdtDoomedJoint S s θ coord (claimsOf t) (tensorOfMulti t) (wordsOf t)
            (betasOfTensorMulti t) S.rounds ∧
          ¬ AcceptsTensorMulti S s coord t) := by
  simp only [doomedTensorMultiJoint, ite_eq_right (Nat.not_le.mpr hk)]

theorem not_doomedTensorMultiJoint_of_accepts
    (t : Transcript (Msg F m) (ChalTensorMulti S W M q) (S.rounds + 2))
    (hfail : ClaimsFailJointMulti S s θ (claimsOf t)) (hacc : AcceptsTensorMulti S s coord t) :
    ¬ doomedTensorMultiJoint S s coord θ q (S.rounds + 2) t := fun hd =>
  ((doomedTensorMultiJoint_succ_iff_of_lt (Nat.lt_succ_self _) t).mp hd hfail).2 hacc

theorem not_grindDoomedTensorMultiJoint_of_accepts {bits : ℕ → ℕ}
    (t : Transcript (Msg F m) (GrindChal bits (ChalTensorMulti S W M q)) (S.rounds + 2))
    (hpow : PowPasses t) (hfail : ClaimsFailJointMulti S s θ (claimsOf (ungrind t)))
    (hacc : AcceptsTensorMulti S s coord (ungrind t)) :
    ¬ grindDoomed bits (doomedTensorMultiJoint S s coord θ q) (S.rounds + 2) t :=
  not_grindDoomed hpow (not_doomedTensorMultiJoint_of_accepts (ungrind t) hfail hacc)

theorem grindDoomedTensorMultiJoint_nil (bits : ℕ → ℕ) :
    grindDoomed bits (doomedTensorMultiJoint S s coord θ q) 0 .nil :=
  grindDoomed_nil (doomedTensorMultiJoint_zero S s coord θ q .nil)

section MultiJointRounds

variable [Fintype F]

theorem fractionLE_tensorMultiJoint (hinj : ∀ j ≤ S.rounds, Function.Injective (coord j))
    {εα : ℕ → ℝ}
    (hmca : ∀ j ≤ S.rounds, Tensor2DMCA ((S.domain j).image (s * ·)) (S.degree j) W M θ (εα j))
    (t : Transcript (Msg F m) (ChalTensorMulti S W M q) 0) (msg : Msg F m) :
    FractionLE (fun ch : ChalTensorMulti S W M q 0 =>
        ¬ doomedTensorMultiJoint S s coord θ q 1 (t.snoc msg ch))
      (∑ j ∈ Finset.range (S.rounds + 1), εα j) := by
  have h0 : (0 : ℕ) ≤ S.rounds := Nat.zero_le _
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range (S.rounds + 1), εα j :=
    Finset.sum_nonneg fun j hj =>
      nonneg_of_tensor2DMCA (hmca j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  by_cases hf : ClaimsFailJointMulti S s θ msg.claims
  · refine fractionLE_of_equiv (chalTensorMulti0 rfl)
      (fractionLE_goodTensorBatching_sum hinj hmca msg.claims) fun ch hch hgood => ?_
    refine hch ((doomedTensorMultiJoint_succ_iff h0 _).mpr fun _ =>
      ⟨?_, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
    rwa [claimsOf_snoc_zero, tensorOfMulti_snoc_zero, ChalTensorMulti.tensor_of_zero rfl]
  · exact (FractionLE.false.mono_right hnonneg).mono_left fun ch hch =>
      hch (doomedTensorMultiJoint_of_not_claimsFailJoint hf)

theorem fractionLE_fold_tensorMultiJoint {k : ℕ} (hk : k < S.rounds) {ε : ℝ}
    (hstep : StepMCAArity (2 ^ S.logArity k) (S.zeta k) (S.domain k) (S.domain (k + 1))
      (S.degree (k + 1)) θ ε)
    (t : Transcript (Msg F m) (ChalTensorMulti S W M q) (k + 1)) (msg : Msg F m)
    (hd : doomedTensorMultiJoint S s coord θ q (k + 1) t) :
    FractionLE (fun ch : ChalTensorMulti S W M q (k + 1) =>
      ¬ doomedTensorMultiJoint S s coord θ q (k + 2) (t.snoc msg ch)) ε := by
  classical
  have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have hk1 : k + 1 ≤ S.rounds := hk
  by_cases hf : ClaimsFailJointMulti S s θ (claimsOf t)
  · have hdk := ((doomedTensorMultiJoint_succ_iff hk.le t).mp hd hf).congr
      (c' := Function.update (wordsOf t) k msg.word) (β' := betasOfTensorMulti t)
      (fun j hj => Function.update_of_ne hj.ne _ _) (fun _ _ => rfl)
    have hbad := MultiLdtInstance.StepMCAArityFor.card_bad_le
      (hstep (pcsInputTensor s coord (claimsOf t) (tensorOfMulti t) (k + 1))) msg.word
    refine fractionLE_of_equiv (chalTensorMultiField hk0 hk1)
      (fractionLE_iff_card_filter.mpr hbad) fun ch hch hgood => hch ?_
    rw [doomedTensorMultiJoint_succ_iff hk1]
    intro _
    rw [claimsOf_snoc_succ, tensorOfMulti_snoc_succ, wordsOf_snoc_succ,
      betasOfTensorMulti_snoc_succ, ChalTensorMulti.field_of_pos_le hk0 hk1,
      multiLdtDoomedJoint_succ_iff]
    refine ⟨hdk.congr (fun _ _ => rfl) fun j hj => Function.update_of_ne hj.ne _ _, ?_⟩
    rwa [Function.update_self, Function.update_self]
  · exact (FractionLE.false.mono_right (nonneg_of_stepMCAArity hstep)).mono_left fun ch hch =>
      hch (doomedTensorMultiJoint_of_not_claimsFailJoint hf)

theorem fractionLE_query_tensorMultiJoint (hs : s ≠ 0) (hθ : 0 ≤ θ)
    (t : Transcript (Msg F m) (ChalTensorMulti S W M q) (S.rounds + 1)) (msg : Msg F m)
    (hd : doomedTensorMultiJoint S s coord θ q (S.rounds + 1) t) :
    FractionLE (fun ch : ChalTensorMulti S W M q (S.rounds + 1) =>
      ¬ doomedTensorMultiJoint S s coord θ q (S.rounds + 2) (t.snoc msg ch)) (θ ^ q) := by
  classical
  have hR : ¬ S.rounds + 1 ≤ S.rounds := Nat.not_succ_le_self _
  have hθq : 0 ≤ θ ^ q := pow_nonneg hθ q
  have hsnoc : ∀ ch : ChalTensorMulti S W M q (S.rounds + 1),
      doomedTensorMultiJoint S s coord θ q (S.rounds + 2) (t.snoc msg ch) ↔
        (ClaimsFailJointMulti S s θ (claimsOf t) →
          MultiLdtDoomedJoint S s θ coord (claimsOf t) (tensorOfMulti t)
              (Function.update (wordsOf t) S.rounds msg.word)
              (Function.update (betasOfTensorMulti t) S.rounds 0) S.rounds ∧
            ¬ (IsCodeword (S.domain S.rounds) (S.degree S.rounds) msg.word ∧
              ∀ j, QueryAcceptsMulti S (pcsInputTensor s coord (claimsOf t) (tensorOfMulti t))
                (Function.update (wordsOf t) S.rounds msg.word)
                (Function.update (betasOfTensorMulti t) S.rounds 0)
                (chalTensorMultiQuery hR ch j))) := by
    intro ch
    rw [doomedTensorMultiJoint_succ_iff_of_lt (Nat.lt_succ_self _)]
    simp only [AcceptsTensorMulti, claimsOf_snoc_succ, tensorOfMulti_snoc_succ, wordsOf_snoc_succ,
      betasOfTensorMulti_snoc_succ, queriesOfTensorMulti_snoc,
      ChalTensorMulti.field_of_not_le hR, ChalTensorMulti.points_of_not_le hR,
      Function.update_self]
  by_cases hf : ClaimsFailJointMulti S s θ (claimsOf t)
  · have hdR := ((doomedTensorMultiJoint_succ_iff le_rfl t).mp hd hf).congr
      (c' := Function.update (wordsOf t) S.rounds msg.word)
      (β' := Function.update (betasOfTensorMulti t) S.rounds 0)
      (fun j hj => Function.update_of_ne hj.ne _ _) (fun j hj => Function.update_of_ne hj.ne _ _)
    by_cases hfinal : IsCodeword (S.domain S.rounds) (S.degree S.rounds) msg.word
    · have hlt := card_accepting_lt_of_multiLdtDoomedJoint hs hf hdR (by rwa [Function.update_self])
      have hcount : ((Finset.univ.filter fun xs : Fin q → ↥(S.domain 0) =>
          ∀ j, QueryAcceptsMulti S (pcsInputTensor s coord (claimsOf t) (tensorOfMulti t))
            (Function.update (wordsOf t) S.rounds msg.word)
            (Function.update (betasOfTensorMulti t) S.rounds 0) (xs j)).card : ℝ) ≤
          (θ * (S.domain 0).card) ^ q := by
        rw [Cryptix.CertiFRI.Soundness.card_filter_forall (D := S.domain 0)
          (Q := fun x => QueryAcceptsMulti S (pcsInputTensor s coord (claimsOf t) (tensorOfMulti t))
            (Function.update (wordsOf t) S.rounds msg.word)
            (Function.update (betasOfTensorMulti t) S.rounds 0) x) q, Nat.cast_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le q
      refine fractionLE_of_equiv (chalTensorMultiQuery hR) (fractionLE_iff_card_filter.mpr
        (hcount.trans_eq ?_)) fun ch hch => ?_
      · rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow, mul_pow]
      · by_contra hrej
        exact hch ((hsnoc ch).mpr fun _ => ⟨hdR, fun hacc => hrej hacc.2⟩)
    · exact (FractionLE.false.mono_right hθq).mono_left fun ch hch =>
        hch ((hsnoc ch).mpr fun _ => ⟨hdR, fun hacc => hfinal hacc.1⟩)
  · exact (FractionLE.false.mono_right hθq).mono_left fun ch hch =>
      hch (doomedTensorMultiJoint_of_not_claimsFailJoint hf)

/-- **Round-by-round soundness of multi-arity joint-agreement tensor-batched FRI.** -/
theorem rbrSound_tensorMultiJoint (S : MultiLdtInstance F) {s : F} (hs : s ≠ 0)
    (coord : ∀ j, Fin (m j) → Fin M × Fin W)
    (hinj : ∀ j ≤ S.rounds, Function.Injective (coord j))
    {θ : ℝ} (hθ : 0 ≤ θ) (q : ℕ) {εα εβ : ℕ → ℝ}
    (hmca : ∀ j ≤ S.rounds, Tensor2DMCA ((S.domain j).image (s * ·)) (S.degree j) W M θ (εα j))
    (hstep : ∀ i < S.rounds,
      StepMCAArity (2 ^ S.logArity i) (S.zeta i) (S.domain i) (S.domain (i + 1))
        (S.degree (i + 1)) θ (εβ i)) :
    RbrSound (S.rounds + 2) (doomedTensorMultiJoint S s coord θ q)
      (roundErrorTensor S.rounds (∑ j ∈ Finset.range (S.rounds + 1), εα j) εβ θ q) := by
  intro i hi t msg hd
  rcases i with _ | k
  · exact fractionLE_tensorMultiJoint hinj hmca t msg
  · rcases Nat.lt_or_ge k S.rounds with hk | hk
    · rw [roundErrorTensor_succ_of_lt hk]
      exact fractionLE_fold_tensorMultiJoint hk (hstep k hk) t msg hd
    · obtain rfl : k = S.rounds := by omega
      rw [roundErrorTensor_last]
      exact fractionLE_query_tensorMultiJoint hs hθ t msg hd

/-- **Round-by-round soundness of multi-arity joint-agreement tensor-batched FRI with PoW.** -/
theorem rbrSound_grind_tensorMultiJoint (S : MultiLdtInstance F) {s : F} (hs : s ≠ 0)
    (coord : ∀ j, Fin (m j) → Fin M × Fin W)
    (hinj : ∀ j ≤ S.rounds, Function.Injective (coord j))
    {θ : ℝ} (hθ : 0 ≤ θ) (q : ℕ) (bits : ℕ → ℕ) {εα εβ : ℕ → ℝ}
    (hmca : ∀ j ≤ S.rounds, Tensor2DMCA ((S.domain j).image (s * ·)) (S.degree j) W M θ (εα j))
    (hstep : ∀ i < S.rounds,
      StepMCAArity (2 ^ S.logArity i) (S.zeta i) (S.domain i) (S.domain (i + 1))
        (S.degree (i + 1)) θ (εβ i)) :
    RbrSound (S.rounds + 2) (grindDoomed bits (doomedTensorMultiJoint S s coord θ q))
      (fun i => roundErrorTensor S.rounds (∑ j ∈ Finset.range (S.rounds + 1), εα j) εβ θ q i /
        2 ^ bits i) :=
  rbrSound_grindDoomed (rbrSound_tensorMultiJoint S hs coord hinj hθ q hmca hstep)
    (fun i _ => by
      rcases i with _ | k
      · exact Finset.sum_nonneg fun j hj =>
          nonneg_of_tensor2DMCA (hmca j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      · by_cases hk : k < S.rounds
        · rw [roundErrorTensor_succ_of_lt hk]; exact nonneg_of_stepMCAArity (hstep k hk)
        · rw [roundErrorTensor_succ_of_not_lt hk]; exact pow_nonneg hθ q) bits

end MultiJointRounds

end MultiJoint

end Cryptix.CertiFRI.PcsRbr
