import CertiFriProofs.Exec.Zk.WholeProofFreshFriPhase
import CertiFriProofs.P3.ByteZkStreamFresh

/-!
# Guarded freshness of the STARK and FRI parts

A transcript sample is fresh only when its state is anchored in the log (or exhausted): over all
outcomes of the run before it, the sample's first query can already be in the log. The bounds
here take the freshness of each transcript sample only under an invariant `InvS state log` of
the state it starts from (`AE` of `P3/ByteZkStreamFresh.lean`), and cut the run right after
every transcript draw (the lookup challenges, `α`, `ζ`, the tensor schedule, every proof of work
and every folding challenge), paying the probability that the draw ends outside the invariant.
A commitment queries no transcript input and absorbing observations keeps the invariant
(`InvCarries`: `AE.of_commit`, `AE.obs3`), so a commitment is paid by its own bound only.

* `nfP_bind_le_inv`: `nfP (c.bind g) l ≤ nfP c l + Pr[¬ Inv] + ε` when `g` is fresh at `ε` after
  every outcome of `c` in the invariant.
* `avg_expect_nfP_inv_le`, `avg_nfP_bind_mix_inv_le`: the same over the salt table, the two parts
  reading disjoint coordinates.
* `nfIP`: the probability that a run repeats a query or ends outside an invariant; along `bind`
  (`nfIP_bind_le`, `avg_nfIP_bind_mix_le`) the invariant of each step is paid once.
* `starkPhaseFresh_of'`: `StarkPhaseFresh` at
  `3 · (LS · M / 2 ^ 128 + NN · M / 2 ^ 256) + εβγ + βL + (εα + βα) + εζ`;
  `prob_not_inv_starkRunMO_le`: the STARK part ends outside the invariant with probability at
  most `βL + βα + βζ`.
* `avg_nfIP_friRunMO_le`: the folding rounds, each at
  `LS · M / 2 ^ 128 + NN · M / 2 ^ 256 + ((εpow + βp) + (εβ + ββ))`, ending in the invariant.
* `friPhaseFresh_of'`: `FriPhaseFresh` at `βS + (εS + (βsch + (nR · X + (εP + (βi + εI)))))`,
  `X` the bound of one round; the query indices need the stronger invariant `InvI` (`Hs`), paid
  once after the final proof of work.
-/

namespace CertiFri.Zk.WholeProof

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 400000

open CertiFri CertiFri.Stark CertiFri.Fri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Oracle.Program
open CertiFri.P3.ByteOracle CertiFri.P3.ByteZk
open CertiFri.Zk.HidingProver CertiFri.Zk.HidingProverKeyed
open CertiFri.Merkle (Matrix dimsOf)

/-! ## Cuts paying for an invariant -/

section Cut

theorem nfP_le_one {α : Type} (c : OracleComp ByteAns α) (l : Log ByteAns) : nfP c l ≤ 1 :=
  prob_le_one _ _ _

/-- The expectation of the freshness of the continuation is at most the probability that the
first part ends outside the invariant, plus the expectation of the continuation's freshness in
it. -/
theorem expect_nfP_le_inv {α β : Type} (c : OracleComp ByteAns α)
    (g : α → OracleComp ByteAns β) (l : Log ByteAns) (Inv : α → Log ByteAns → Prop) :
    expect (fun p l₁ => nfP (g p.1) l₁) (withCount c) l ≤
      prob (fun p l' => ¬ Inv p.1 l') (withCount c) l +
        expect (fun p l₁ => by
          classical
          exact if Inv p.1 l₁ then nfP (g p.1) l₁ else 0) (withCount c) l := by
  classical
  have e : prob (fun p l' => ¬ Inv p.1 l') (withCount c) l =
      expect (fun p l₁ => prob (fun p' l' => ¬ Inv p'.1 l') (OracleComp.pure p) l₁)
        (withCount c) l := by
    rw [← prob_bind, OracleComp.bind_pure]
  rw [e, ← expect_add]
  refine expect_mono_of_outcome fun p l₁ _ => ?_
  by_cases hI : Inv p.1 l₁
  · have := prob_nonneg (fun p' l' => ¬ Inv p'.1 l') (OracleComp.pure p) l₁
    simp only [hI, ↓reduceIte]
    linarith
  · have h1 : prob (fun p' l' => ¬ Inv p'.1 l') (OracleComp.pure p) l₁ = 1 :=
      prob_eq_one_of_outcome fun _ _ h => by
        obtain ⟨rfl, rfl⟩ := h
        exact hI
    simp only [hI, ↓reduceIte, h1, add_zero]
    exact nfP_le_one _ _

/-- **A cut paying for an invariant.** -/
theorem nfP_bind_le_inv {α β : Type} (c : OracleComp ByteAns α) (g : α → OracleComp ByteAns β)
    (l : Log ByteAns) (Inv : α → Log ByteAns → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ p l₁, Outcome (withCount c) l p l₁ → Inv p.1 l₁ → nfP (g p.1) l₁ ≤ ε) :
    nfP (c.bind g) l ≤ nfP c l + prob (fun p l' => ¬ Inv p.1 l') (withCount c) l + ε := by
  classical
  refine (nfP_bind_le c g l).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((expect_nfP_le_inv c g l Inv).trans (add_le_add le_rfl ?_))
  refine expect_le_of_outcome fun p l₁ hp => ?_
  by_cases hI : Inv p.1 l₁
  · simp only [hI, ↓reduceIte]
    exact h p l₁ hp hI
  · simp only [hI, ↓reduceIte]
    exact hε

variable {nF H L : ℕ}

/-- **The continuation after a cut paying for an invariant, over the salt table.** -/
theorem avg_expect_nfP_inv_le {A B : Type} (P : Fin (nF + 3) → Fin H → Fin L → Bool)
    (c : SaltRnd nF H L → OracleComp ByteAns A) (g : SaltRnd nF H L → A → OracleComp ByteAns B)
    (l : Log ByteAns) (Inv : A → Log ByteAns → Prop) {β ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ σ σ', (∀ k h j, P k h j = false → σ k h j = σ' k h j) → c σ = c σ')
    (hg : ∀ σ σ', (∀ k h j, P k h j = true → σ k h j = σ' k h j) → g σ = g σ')
    (hinv : avg (fun σ => prob (fun p l' => ¬ Inv p.1 l') (withCount (c σ)) l) ≤ β)
    (h2 : ∀ σ0 p l₁, Outcome (withCount (c σ0)) l p l₁ → Inv p.1 l₁ →
      avg (fun σ => nfP (g σ p.1) l₁) ≤ ε) :
    avg (fun σ => expect (fun p l₁ => nfP (g σ p.1) l₁) (withCount (c σ)) l) ≤ β + ε := by
  classical
  refine (avg_mono fun σ => expect_nfP_le_inv (c σ) (g σ) l Inv).trans ?_
  rw [avg_add]
  refine add_le_add hinv ?_
  refine avg_expect_mixRnd_le P (fun σ => withCount (c σ))
    (fun σ p l₁ => if Inv p.1 l₁ then nfP (g σ p.1) l₁ else 0) l
    (fun σ σ' h => by rw [hc σ σ' h]) (fun σ σ' h => by simp only [hg σ σ' h]) ?_
  intro σ0 p l₁ hp
  by_cases hI : Inv p.1 l₁
  · simp only [hI, ↓reduceIte]
    exact h2 σ0 p l₁ hp hI
  · simp only [hI, ↓reduceIte, avg_const]
    exact hε

/-- **A run cut in two over the salt table, paying for an invariant.** -/
theorem avg_nfP_bind_mix_inv_le {A B : Type} (P : Fin (nF + 3) → Fin H → Fin L → Bool)
    (c : SaltRnd nF H L → OracleComp ByteAns A) (g : SaltRnd nF H L → A → OracleComp ByteAns B)
    (l : Log ByteAns) (Inv : A → Log ByteAns → Prop) {ε₁ β ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hc : ∀ σ σ', (∀ k h j, P k h j = false → σ k h j = σ' k h j) → c σ = c σ')
    (hg : ∀ σ σ', (∀ k h j, P k h j = true → σ k h j = σ' k h j) → g σ = g σ')
    (h1 : avg (fun σ => nfP (c σ) l) ≤ ε₁)
    (hinv : avg (fun σ => prob (fun p l' => ¬ Inv p.1 l') (withCount (c σ)) l) ≤ β)
    (h2 : ∀ σ0 p l₁, Outcome (withCount (c σ0)) l p l₁ → Inv p.1 l₁ →
      avg (fun σ => nfP (g σ p.1) l₁) ≤ ε₂) :
    avg (fun σ => nfP ((c σ).bind (g σ)) l) ≤ ε₁ + (β + ε₂) := by
  refine (avg_mono fun σ => nfP_bind_le (c σ) (g σ) l).trans ?_
  rw [avg_add]
  exact add_le_add h1 (avg_expect_nfP_inv_le P c g l Inv hε₂ hc hg hinv h2)

end Cut

/-! ## Runs ending in an invariant -/

section Inv

/-- An invariant of the challenger state kept by a run that queries no transcript input (a
commitment) and by absorbing observations: for `AE`, `AE.of_commit` and `AE.obs3`. -/
structure InvCarries (Inv : ChallengerState → Log ByteAns → Prop) : Prop where
  commit : ∀ {α : Type} {c : OracleComp ByteAns α} {l l' : Log ByteAns} {a : α × ℕ}
    {s : ChallengerState}, Inv s l → OnlyKeys (NonT .v6ZkSingle) c →
      Outcome (withCount c) l a l' → Inv s l'
  obs : ∀ (os : List (Observation Goldilocks Ext Digest)) {s : ChallengerState}
    {l : Log ByteAns}, Inv s l → Inv (obs3 s os) l

theorem InvCarries.observe3 {Inv : ChallengerState → Log ByteAns → Prop} (hK : InvCarries Inv)
    {s : ChallengerState} {l : Log ByteAns} (h : Inv s l)
    (o : Observation Goldilocks Ext Digest) : Inv (s.observe3 o) l :=
  hK.obs [o] h

theorem InvCarries.commitTO {Inv : ChallengerState → Log ByteAns → Prop} (hK : InvCarries Inv)
    {T : Type} {enc : Array (T ⊕ Wire.Salt) → ByteArray} {ms : List (Matrix T)}
    {salt : SaltTape} {s : ChallengerState} {l l' : Log ByteAns} {a : (Digest × NodeTable) × ℕ}
    (h : Inv s l) (ho : Outcome (withCount (saltedCommitTO .v6ZkSingle enc ms salt)) l a l') :
    Inv s l' :=
  hK.commit h (onlyKeys_saltedCommitTO .v6ZkSingle enc ms salt) ho

/-- **The end state of a run cut in two**: outside `Inv₂` only if the first part ends outside
`Inv₁`, or the second part ends outside `Inv₂` from an outcome in `Inv₁`. -/
theorem prob_not_bind_le_inv {α β : Type} (c : OracleComp ByteAns α)
    (g : α → OracleComp ByteAns β) (l : Log ByteAns) (Inv₁ : α → Log ByteAns → Prop)
    (Inv₂ : β → Log ByteAns → Prop) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ p l₁, Outcome (withCount c) l p l₁ → Inv₁ p.1 l₁ →
      prob (fun q l' => ¬ Inv₂ q.1 l') (withCount (g p.1)) l₁ ≤ b) :
    prob (fun q l' => ¬ Inv₂ q.1 l') (withCount (c.bind g)) l ≤
      prob (fun p l' => ¬ Inv₁ p.1 l') (withCount c) l + b := by
  rw [withCount_bind, prob_bind]
  have hc : prob (fun p l' => ¬ Inv₁ p.1 l') (withCount c) l =
      expect (fun p l₁ => prob (fun p' l' => ¬ Inv₁ p'.1 l') (OracleComp.pure p) l₁)
        (withCount c) l := by
    rw [← prob_bind, OracleComp.bind_pure]
  rw [hc]
  refine (expect_mono_of_outcome (g := fun p l₁ =>
    prob (fun p' l' => ¬ Inv₁ p'.1 l') (OracleComp.pure p) l₁ + b) fun p l₁ hp => ?_).trans
    (le_of_eq (by rw [expect_add, expect_const]))
  rw [prob_bind_pure]
  by_cases hI : Inv₁ p.1 l₁
  · have h0 : prob (fun p' l' => ¬ Inv₁ p'.1 l') (OracleComp.pure p) l₁ = 0 :=
      prob_eq_zero_of_outcome fun _ _ ho hE => by
        obtain ⟨rfl, rfl⟩ := ho
        exact hE hI
    rw [h0, zero_add]
    exact h p l₁ hp hI
  · have h1 : prob (fun p' l' => ¬ Inv₁ p'.1 l') (OracleComp.pure p) l₁ = 1 :=
      prob_eq_one_of_outcome fun _ _ ho => by
        obtain ⟨rfl, rfl⟩ := ho
        exact hI
    rw [h1]
    exact (prob_le_one _ _ _).trans (by linarith)

/-- The end state of a run cut in two, the first part with no invariant. -/
theorem prob_not_bind_le {α β : Type} (c : OracleComp ByteAns α)
    (g : α → OracleComp ByteAns β) (l : Log ByteAns) (Inv₂ : β → Log ByteAns → Prop) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ p l₁, Outcome (withCount c) l p l₁ →
      prob (fun q l' => ¬ Inv₂ q.1 l') (withCount (g p.1)) l₁ ≤ b) :
    prob (fun q l' => ¬ Inv₂ q.1 l') (withCount (c.bind g)) l ≤ b := by
  refine (prob_not_bind_le_inv c g l (fun _ _ => True) Inv₂ hb fun p l₁ hp _ => h p l₁ hp).trans
    (le_of_eq ?_)
  rw [prob_eq_zero_of_outcome fun _ _ _ hn => hn trivial, zero_add]

/-- The probability that the run `c` from the log `l` repeats a query or ends outside `Inv`. -/
noncomputable def nfIP {α : Type} (c : OracleComp ByteAns α) (l : Log ByteAns)
    (Inv : α → Log ByteAns → Prop) : ℝ :=
  prob (fun r l' => l'.length ≠ l.length + r.2 ∨ ¬ Inv r.1 l') (withCount c) l

theorem nfIP_nonneg {α : Type} (c : OracleComp ByteAns α) (l : Log ByteAns)
    (Inv : α → Log ByteAns → Prop) : 0 ≤ nfIP c l Inv :=
  prob_nonneg _ _ _

theorem nfP_eq_nfIP_true {α : Type} (c : OracleComp ByteAns α) (l : Log ByteAns) :
    nfP c l = nfIP c l (fun _ _ => True) := by
  unfold nfP nfIP
  exact prob_congr_of_outcome fun _ _ _ => by simp

theorem nfIP_le_add {α : Type} (c : OracleComp ByteAns α) (l : Log ByteAns)
    (Inv : α → Log ByteAns → Prop) :
    nfIP c l Inv ≤ nfP c l + prob (fun p l' => ¬ Inv p.1 l') (withCount c) l := by
  unfold nfIP nfP
  exact prob_or_le _ _ _ _

/-- A run ending in `Inv` on every outcome pays only its freshness. -/
theorem nfIP_le_of_inv {α : Type} {c : OracleComp ByteAns α} {l : Log ByteAns}
    {Inv : α → Log ByteAns → Prop} (h : ∀ p l', Outcome (withCount c) l p l' → Inv p.1 l') :
    nfIP c l Inv ≤ nfP c l := by
  unfold nfIP nfP
  exact prob_mono_of_outcome fun p l' hp hE => hE.resolve_right fun hn => hn (h p l' hp)

theorem nfIP_pure {α : Type} (a : α) (l : Log ByteAns) (Inv : α → Log ByteAns → Prop)
    (h : Inv a l) : nfIP (OracleComp.pure a) l Inv = 0 :=
  prob_eq_zero_of_outcome fun _ l' ho hE => by
    obtain ⟨rfl, rfl⟩ := ho
    exact hE.elim (fun hn => hn rfl) (fun hn => hn h)

/-- **`nfIP` along `bind`**: the second part counts only after outcomes of the first in
`Inv₁`. -/
theorem nfIP_bind_le {α β : Type} (c : OracleComp ByteAns α) (g : α → OracleComp ByteAns β)
    (l : Log ByteAns) (Inv₁ : α → Log ByteAns → Prop) (Inv₂ : β → Log ByteAns → Prop) :
    nfIP (c.bind g) l Inv₂ ≤ nfIP c l Inv₁ +
      expect (fun p l₁ => by
        classical
        exact if Inv₁ p.1 l₁ then nfIP (g p.1) l₁ Inv₂ else 0) (withCount c) l := by
  classical
  unfold nfIP
  rw [withCount_bind, prob_bind]
  have hc : prob (fun r l' => l'.length ≠ l.length + r.2 ∨ ¬ Inv₁ r.1 l') (withCount c) l =
      expect (fun p l₁ => prob (fun r l' => l'.length ≠ l.length + r.2 ∨ ¬ Inv₁ r.1 l')
        (OracleComp.pure p) l₁) (withCount c) l := by
    rw [← prob_bind, OracleComp.bind_pure]
  rw [hc, ← expect_add]
  refine expect_mono_of_outcome fun p l₁ _ => ?_
  rw [prob_bind_pure]
  by_cases hg : l₁.length = l.length + p.2 ∧ Inv₁ p.1 l₁
  · have h0 : prob (fun r l' => l'.length ≠ l.length + r.2 ∨ ¬ Inv₁ r.1 l')
        (OracleComp.pure p) l₁ = 0 :=
      prob_eq_zero_of_outcome fun _ _ ho hE => by
        obtain ⟨rfl, rfl⟩ := ho
        exact hE.elim (fun hn => hn hg.1) (fun hn => hn hg.2)
    simp only [h0, zero_add, hg.2, ↓reduceIte]
    have e := hg.1
    refine prob_mono (fun q l₂ hq => ?_) _ _
    rcases hq with hq | hq
    · left
      omega
    · exact Or.inr hq
  · have h1 : prob (fun r l' => l'.length ≠ l.length + r.2 ∨ ¬ Inv₁ r.1 l')
        (OracleComp.pure p) l₁ = 1 :=
      prob_eq_one_of_outcome fun _ _ ho => by
        obtain ⟨rfl, rfl⟩ := ho
        exact not_and_or.mp hg
    rw [h1]
    refine (prob_le_one _ _ _).trans (le_add_of_nonneg_right ?_)
    split
    · exact prob_nonneg _ _ _
    · exact le_rfl

theorem nfIP_bind_pure_le {α β : Type} (c : OracleComp ByteAns α) (f : α → β)
    (l : Log ByteAns) (Inv : β → Log ByteAns → Prop) :
    nfIP (c.bind fun a => OracleComp.pure (f a)) l Inv ≤ nfIP c l (fun a l' => Inv (f a) l') := by
  classical
  refine (nfIP_bind_le c _ l (fun a l' => Inv (f a) l') Inv).trans ?_
  refine le_of_le_of_eq (add_le_add le_rfl ?_) (add_zero _)
  refine expect_le_of_outcome fun p l₁ _ => ?_
  split
  · next hI => exact (nfIP_pure _ _ _ hI).le
  · exact le_rfl

variable {nF H L : ℕ}

/-- **`nfIP` along `bind` over the salt table**, the two parts reading disjoint coordinates. -/
theorem avg_nfIP_bind_mix_le {A B : Type} (P : Fin (nF + 3) → Fin H → Fin L → Bool)
    (c : SaltRnd nF H L → OracleComp ByteAns A) (g : SaltRnd nF H L → A → OracleComp ByteAns B)
    (l : Log ByteAns) (Inv₁ : A → Log ByteAns → Prop) (Inv₂ : B → Log ByteAns → Prop)
    {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hc : ∀ σ σ', (∀ k h j, P k h j = false → σ k h j = σ' k h j) → c σ = c σ')
    (hg : ∀ σ σ', (∀ k h j, P k h j = true → σ k h j = σ' k h j) → g σ = g σ')
    (h1 : avg (fun σ => nfIP (c σ) l Inv₁) ≤ ε₁)
    (h2 : ∀ σ0 p l₁, Outcome (withCount (c σ0)) l p l₁ → Inv₁ p.1 l₁ →
      avg (fun σ => nfIP (g σ p.1) l₁ Inv₂) ≤ ε₂) :
    avg (fun σ => nfIP ((c σ).bind (g σ)) l Inv₂) ≤ ε₁ + ε₂ := by
  classical
  refine (avg_mono fun σ => nfIP_bind_le (c σ) (g σ) l Inv₁ Inv₂).trans ?_
  rw [avg_add]
  refine add_le_add h1 ?_
  refine avg_expect_mixRnd_le P (fun σ => withCount (c σ))
    (fun σ p l₁ => if Inv₁ p.1 l₁ then nfIP (g σ p.1) l₁ Inv₂ else 0) l
    (fun σ σ' h => by rw [hc σ σ' h]) (fun σ σ' h => by simp only [hg σ σ' h]) ?_
  intro σ0 p l₁ hp
  by_cases hI : Inv₁ p.1 l₁
  · simp only [hI, ↓reduceIte]
    exact h2 σ0 p l₁ hp hI
  · simp only [hI, ↓reduceIte, avg_const]
    exact hε₂

/-- A run cut in two over the salt table, the first part paying for the invariant its end state
must satisfy for the second. -/
theorem avg_nfP_bind_mix_nfIP_le {A B : Type} (P : Fin (nF + 3) → Fin H → Fin L → Bool)
    (c : SaltRnd nF H L → OracleComp ByteAns A) (g : SaltRnd nF H L → A → OracleComp ByteAns B)
    (l : Log ByteAns) (Inv : A → Log ByteAns → Prop) {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hc : ∀ σ σ', (∀ k h j, P k h j = false → σ k h j = σ' k h j) → c σ = c σ')
    (hg : ∀ σ σ', (∀ k h j, P k h j = true → σ k h j = σ' k h j) → g σ = g σ')
    (h1 : avg (fun σ => nfIP (c σ) l Inv) ≤ ε₁)
    (h2 : ∀ σ0 p l₁, Outcome (withCount (c σ0)) l p l₁ → Inv p.1 l₁ →
      avg (fun σ => nfP (g σ p.1) l₁) ≤ ε₂) :
    avg (fun σ => nfP ((c σ).bind (g σ)) l) ≤ ε₁ + ε₂ := by
  simp only [nfP_eq_nfIP_true] at h2 ⊢
  exact avg_nfIP_bind_mix_le P c g l Inv _ hε₂ hc hg h1 h2

end Inv

/-! ## The STARK part, guarded -/

section Stark

variable {nF H L : ℕ}

set_option maxHeartbeats 800000 in
/-- **`StarkPhaseFresh` with the samples `α`, `ζ` fresh under an invariant of their states**, the
run cut after the lookup challenges and after `α`, each ending outside the invariant with
probability at most `βL`, `βα`. -/
theorem starkPhaseFresh_of' (pk : ProvingKey) (alg : HidingAlg) (claims : Claims)
    (l₀ : Log ByteAns) (InvS : ChallengerState → Log ByteAns → Prop)
    {h LS NN : ℕ} {εβγ εα εζ βL βα : ℝ} (hH : 0 < H) (hL : 0 < L)
    (hT : StarkTreesOk alg H L h LS NN) (hK : InvCarries InvS)
    (hεα : 0 ≤ εα) (hεζ : 0 ≤ εζ) (hβα : 0 ≤ βα)
    (hβγ : ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      nfP (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims))) l₁ ≤ εβγ)
    (hinvL : ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      prob (fun q l' => ¬ InvS q.1.2.2 l') (withCount (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims)))) l₁ ≤ βL)
    (hα : ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      ∀ q l₂, Outcome (withCount (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims)))) l₁ q l₂ →
      ∀ (σ1 : SaltRnd nF H L) r l₃,
        Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes
          (alg.stage2 q.1.1 q.1.2.1) (saltsOf σ1).stage2)) l₂ r l₃ →
      InvS (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext)) l₃ →
      nfP (sampleExt3O .v6ZkSingle
        (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext))) l₃ ≤ εα)
    (hinvα : ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      ∀ q l₂, Outcome (withCount (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims)))) l₁ q l₂ →
      ∀ (σ1 : SaltRnd nF H L) r l₃,
        Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes
          (alg.stage2 q.1.1 q.1.2.1) (saltsOf σ1).stage2)) l₂ r l₃ →
      InvS (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext)) l₃ →
      prob (fun a l' => ¬ InvS a.1.2 l') (withCount (sampleExt3O .v6ZkSingle
        (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext)))) l₃ ≤ βα)
    (hζ : ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      ∀ q l₂, Outcome (withCount (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims)))) l₁ q l₂ →
      ∀ (σ1 : SaltRnd nF H L) r l₃,
        Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes
          (alg.stage2 q.1.1 q.1.2.1) (saltsOf σ1).stage2)) l₂ r l₃ →
      ∀ a l₄, Outcome (withCount (sampleExt3O .v6ZkSingle
        (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext)))) l₃ a l₄ →
      ∀ (σ2 : SaltRnd nF H L) s l₅,
        Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes
          (alg.quotient q.1.1 q.1.2.1 a.1.1) (saltsOf σ2).quotient)) l₄ s l₅ →
      InvS (a.1.2.observe3 (.digest s.1.1)) l₅ →
      nfP (sampleExt3O .v6ZkSingle (a.1.2.observe3 (.digest s.1.1))) l₅ ≤ εζ) :
    StarkPhaseFresh (nF := nF) (H := H) (L := L) pk alg claims l₀
      (3 * ((LS : ℝ) * (((l₀.length + (3 * treeQ h + 4 * extQ) : ℕ) : ℝ) /
          Fintype.card Wire.Salt) +
        (NN : ℝ) * (((l₀.length + (3 * treeQ h + 4 * extQ) : ℕ) : ℝ) / Fintype.card Digest)) +
        εβγ + βL + (εα + βα) + εζ) := by
  set M : ℕ := l₀.length + (3 * treeQ h + 4 * extQ) with hM
  set T : ℝ := (LS : ℝ) * ((M : ℝ) / Fintype.card Wire.Salt) +
    (NN : ℝ) * ((M : ℝ) / Fintype.card Digest) with hTdef
  have hT0 : 0 ≤ T := by
    have hS : (0 : ℝ) ≤ (M : ℝ) / Fintype.card Wire.Salt :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hD : (0 : ℝ) ≤ (M : ℝ) / Fintype.card Digest :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) LS) hS
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) NN) hD
    rw [hTdef]
    linarith
  unfold StarkPhaseFresh starkRunMO
  -- the stage-1 commitment
  refine le_trans (avg_nfP_bind_mix_le (fun k _ _ => k.val != 0) _ _ l₀
    (ε₁ := T) (ε₂ := εβγ + (βL + (T + (εα + (βα + (T + εζ)))))) ?_ ?_ ?_ ?_)
    (le_of_eq (by rw [hTdef]; ring))
  · intro σ σ' hag
    simp only [saltsOf_stage1_eq fun a b => hag ⟨0, by omega⟩ a b rfl]
  · intro σ σ' hag
    funext c1
    simp only [saltsOf_stage2_eq fun a b => hag ⟨1, by omega⟩ a b rfl,
      saltsOf_quotient_eq fun a b => hag ⟨2, by omega⟩ a b rfl]
  · exact avg_nfP_tree_le hT.stage1 ⟨0, by omega⟩ hH hL M l₀ (by omega)
  intro σ0 p l₁ hp
  have hl₁ := length_le_of_outcome_withCount
    (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1 (saltsOf σ0).stage1
      hT.stage1.height) hp
  -- β, γ, cut on their end state
  refine avg_nfP_bind_mix_inv_le (fun _ _ _ => true) _ _ l₁
    (fun (q : GoldilocksExt3 × GoldilocksExt3 × ChallengerState) (l' : Log ByteAns) =>
      InvS q.2.2 l')
    (ε₁ := εβγ) (β := βL) (ε₂ := T + (εα + (βα + (T + εζ)))) (by linarith)
    (fun _ _ _ => rfl) ?_ (avg_le_of_le fun _ => hβγ σ0 p l₁ hp)
    (avg_le_of_le fun _ => hinvL σ0 p l₁ hp) ?_
  · intro σ σ' hag
    rw [eq_of_agree_all hag]
  intro σq q l₂ hq hIq
  have hl₂ := length_le_of_outcome_withCount (qb_lookupChallengesO .v6ZkSingle _) hq
  -- the stage-2 commitment, keeping the invariant
  refine avg_nfP_bind_mix_le (fun k _ _ => k.val != 1) _ _ l₂
    (ε₁ := T) (ε₂ := εα + (βα + (T + εζ))) ?_ ?_ ?_ ?_
  · intro σ σ' hag
    simp only [saltsOf_stage2_eq fun a b => hag ⟨1, by omega⟩ a b rfl]
  · intro σ σ' hag
    funext c2
    simp only [saltsOf_quotient_eq fun a b => hag ⟨2, by omega⟩ a b rfl]
  · exact avg_nfP_tree_le (hT.stage2 _ _) ⟨1, by omega⟩ hH hL M l₂ (by omega)
  intro σ1 r l₃ hr
  have hl₃ := length_le_of_outcome_withCount
    (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ (saltsOf σ1).stage2
      (hT.stage2 q.1.1 q.1.2.1).height) hr
  have hI₃ : InvS (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext))
      l₃ := hK.obs _ (hK.commitTO hIq hr)
  -- α, cut on its end state
  refine avg_nfP_bind_mix_inv_le (fun _ _ _ => true) _ _ l₃
    (fun (a : GoldilocksExt3 × ChallengerState) (l' : Log ByteAns) => InvS a.2 l')
    (ε₁ := εα) (β := βα) (ε₂ := T + εζ) (by linarith) (fun _ _ _ => rfl) ?_
    (avg_le_of_le fun _ => hα σ0 p l₁ hp q l₂ hq σ1 r l₃ hr hI₃)
    (avg_le_of_le fun _ => hinvα σ0 p l₁ hp q l₂ hq σ1 r l₃ hr hI₃) ?_
  · intro σ σ' hag
    rw [eq_of_agree_all hag]
  intro σa a l₄ ha hIa
  have hl₄ := length_le_of_outcome_withCount (qb_sampleExt3O .v6ZkSingle _) ha
  -- the quotient commitment, keeping the invariant
  refine avg_nfP_bind_mix_le (fun k _ _ => k.val != 2) _ _ l₄ (ε₁ := T) (ε₂ := εζ) ?_
    (fun _ _ _ => rfl) ?_ ?_
  · intro σ σ' hag
    simp only [saltsOf_quotient_eq fun a b => hag ⟨2, by omega⟩ a b rfl]
  · exact avg_nfP_tree_le (hT.quotient _ _ _) ⟨2, by omega⟩ hH hL M l₄ (by omega)
  intro σ2 s l₅ hs
  have hI₅ : InvS (a.1.2.observe3 (.digest s.1.1)) l₅ := hK.observe3 (hK.commitTO hIa hs) _
  -- ζ
  refine avg_le_of_le fun _ => (nfP_bind_pure_le _ _ l₅).trans ?_
  exact hζ σ0 p l₁ hp q l₂ hq σ1 r l₃ hr a l₄ ha σ2 s l₅ hs hI₅

set_option maxHeartbeats 800000 in
/-- **The STARK part ends in the invariant**, except with probability `βL + βα + βζ`: the
lookup challenges, `α` and `ζ` each end outside it with probability at most `βL`, `βα`, `βζ`
from a state in it, and the commitments and observations between them keep it. -/
theorem prob_not_inv_starkRunMO_le (pk : ProvingKey) (alg : HidingAlg) (claims : Claims)
    (l₀ : Log ByteAns) (InvS : ChallengerState → Log ByteAns → Prop) {βL βα βζ : ℝ}
    (hK : InvCarries InvS) (hβL : 0 ≤ βL) (hβα : 0 ≤ βα) (hβζ : 0 ≤ βζ)
    (hinvL : ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      prob (fun q l' => ¬ InvS q.1.2.2 l') (withCount (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims)))) l₁ ≤ βL)
    (hinvα : ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      ∀ q l₂, Outcome (withCount (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims)))) l₁ q l₂ →
      ∀ (σ1 : SaltRnd nF H L) r l₃,
        Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes
          (alg.stage2 q.1.1 q.1.2.1) (saltsOf σ1).stage2)) l₂ r l₃ →
      InvS (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext)) l₃ →
      prob (fun a l' => ¬ InvS a.1.2 l') (withCount (sampleExt3O .v6ZkSingle
        (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext)))) l₃ ≤ βα)
    (hinvζ : ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      ∀ q l₂, Outcome (withCount (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims)))) l₁ q l₂ →
      ∀ (σ1 : SaltRnd nF H L) r l₃,
        Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes
          (alg.stage2 q.1.1 q.1.2.1) (saltsOf σ1).stage2)) l₂ r l₃ →
      ∀ a l₄, Outcome (withCount (sampleExt3O .v6ZkSingle
        (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext)))) l₃ a l₄ →
      ∀ (σ2 : SaltRnd nF H L) s l₅,
        Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes
          (alg.quotient q.1.1 q.1.2.1 a.1.1) (saltsOf σ2).quotient)) l₄ s l₅ →
      InvS (a.1.2.observe3 (.digest s.1.1)) l₅ →
      prob (fun z l' => ¬ InvS z.1.2 l')
        (withCount (sampleExt3O .v6ZkSingle (a.1.2.observe3 (.digest s.1.1)))) l₅ ≤ βζ)
    (σ : SaltRnd nF H L) :
    prob (fun a l' => ¬ InvS a.1.1.state l')
      (withCount (starkRunMO pk alg (saltsOf σ) claims)) l₀ ≤ βL + βα + βζ := by
  unfold starkRunMO
  -- the stage-1 commitment
  refine prob_not_bind_le _ _ l₀
    (fun (st : StarkRun × NodeTable × NodeTable × NodeTable) (l' : Log ByteAns) =>
      InvS st.1.state l') (by linarith) ?_
  intro p l₁ hp
  -- β, γ
  refine ((prob_not_bind_le_inv _ _ l₁
    (fun (q : GoldilocksExt3 × GoldilocksExt3 × ChallengerState) (l' : Log ByteAns) =>
      InvS q.2.2 l')
    (fun (st : StarkRun × NodeTable × NodeTable × NodeTable) (l' : Log ByteAns) =>
      InvS st.1.state l') (b := βα + βζ) (by linarith) ?_).trans
    (add_le_add (hinvL σ p l₁ hp) le_rfl)).trans (le_of_eq (by ring))
  intro q l₂ hq hIq
  -- the stage-2 commitment
  refine prob_not_bind_le _ _ l₂
    (fun (st : StarkRun × NodeTable × NodeTable × NodeTable) (l' : Log ByteAns) =>
      InvS st.1.state l') (by linarith) ?_
  intro r l₃ hr
  have hI₃ : InvS (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext))
      l₃ := hK.obs _ (hK.commitTO hIq hr)
  -- α
  refine (prob_not_bind_le_inv _ _ l₃
    (fun (a : GoldilocksExt3 × ChallengerState) (l' : Log ByteAns) => InvS a.2 l')
    (fun (st : StarkRun × NodeTable × NodeTable × NodeTable) (l' : Log ByteAns) =>
      InvS st.1.state l') (b := βζ) hβζ ?_).trans
    (add_le_add (hinvα σ p l₁ hp q l₂ hq σ r l₃ hr hI₃) le_rfl)
  intro a l₄ ha hIa
  -- the quotient commitment
  refine prob_not_bind_le _ _ l₄
    (fun (st : StarkRun × NodeTable × NodeTable × NodeTable) (l' : Log ByteAns) =>
      InvS st.1.state l') hβζ ?_
  intro s l₅ hs
  have hI₅ : InvS (a.1.2.observe3 (.digest s.1.1)) l₅ := hK.observe3 (hK.commitTO hIa hs) _
  -- ζ
  refine ((prob_not_bind_le_inv _ _ l₅
    (fun (z : GoldilocksExt3 × ChallengerState) (l' : Log ByteAns) => InvS z.2 l')
    (fun (st : StarkRun × NodeTable × NodeTable × NodeTable) (l' : Log ByteAns) =>
      InvS st.1.state l') (b := 0) le_rfl ?_).trans
    (add_le_add (hinvζ σ p l₁ hp q l₂ hq σ r l₃ hr a l₄ ha σ s l₅ hs hI₅) le_rfl)).trans
    (le_of_eq (add_zero _))
  intro z l₆ _ hIz
  exact (prob_eq_zero_of_outcome fun _ _ ho hn => by
    obtain ⟨rfl, rfl⟩ := ho
    exact hn hIz).le

end Stark

/-! ## The folding rounds, guarded -/

section Rounds

variable {nF H L : ℕ}

/-- The transcript draws of the first `n` folding rounds from the state `s` and the log `l`: in
round `i`, from a state in `InvS` after its commitment, the proof of work is fresh at `εpow` and
ends outside `InvS` with probability at most `βp`; from its end state in `InvS`, the folding
challenge is fresh at `εβ` and ends outside `InvS` with probability at most `ββ`. -/
def RoundsGuarded (alg : HidingAlg) (ch : StarkChal) (sched : TensorSchedule Ext)
    (bits fuel : ℕ) (s : ChallengerState) (l : Log ByteAns) (n : ℕ)
    (InvS : ChallengerState → Log ByteAns → Prop) (εpow βp εβ ββ : ℝ) : Prop :=
  ∀ i < n, ∀ (σ0 : SaltRnd nF H L) r l₁,
    Outcome (withCount (friRunMO alg (saltsOf σ0) ch sched bits fuel s i)) l r l₁ →
    ∀ (σ1 : SaltRnd nF H L) c l₂,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedExt3EntriesBytes
        [alg.friRound ch sched r.1.1.betas i] ((saltsOf σ1).fri i))) l₁ c l₂ →
    InvS (r.1.1.state.observe3 (.digest c.1.1)) l₂ →
    nfP (powCheckMO .v6ZkSingle bits fuel (r.1.1.state.observe3 (.digest c.1.1))) l₂ ≤ εpow ∧
    prob (fun w l' => ¬ InvS w.1.2.2 l') (withCount (powCheckMO .v6ZkSingle bits fuel
      (r.1.1.state.observe3 (.digest c.1.1)))) l₂ ≤ βp ∧
    ∀ w l₃, Outcome (withCount (powCheckMO .v6ZkSingle bits fuel
        (r.1.1.state.observe3 (.digest c.1.1)))) l₂ w l₃ →
      InvS w.1.2.2 l₃ →
      nfP (sampleExt3O .v6ZkSingle w.1.2.2) l₃ ≤ εβ ∧
      prob (fun b l' => ¬ InvS b.1.2 l') (withCount (sampleExt3O .v6ZkSingle w.1.2.2)) l₃ ≤ ββ

/-- **The folding rounds are fresh and end in the invariant**, averaged over the salts, from a
state in it: each round pays its commitment, and its proof of work and folding challenge with
the probabilities that they end outside the invariant. -/
theorem avg_nfIP_friRunMO_le (alg : HidingAlg) (ch : StarkChal) (sched : TensorSchedule Ext)
    (bits fuel : ℕ) (s : ChallengerState) (l : Log ByteAns)
    (InvS : ChallengerState → Log ByteAns → Prop) {h LS NN n M : ℕ} {εpow βp εβ ββ : ℝ}
    (hH : 0 < H) (hL : 0 < L) (hn : n ≤ nF) (hT : FriTreesOk alg H L h LS NN)
    (hM : l.length + n * stepQ h fuel ≤ M) (hK : InvCarries InvS) (hs : InvS s l)
    (hεpow : 0 ≤ εpow) (hβp : 0 ≤ βp) (hεβ : 0 ≤ εβ) (hββ : 0 ≤ ββ)
    (hR : RoundsGuarded (nF := nF) (H := H) (L := L) alg ch sched bits fuel s l n InvS
      εpow βp εβ ββ) :
    ∀ i ≤ n, avg (fun σ : SaltRnd nF H L =>
      nfIP (friRunMO alg (saltsOf σ) ch sched bits fuel s i) l
        (fun r l' => InvS r.1.state l')) ≤
        i * ((LS : ℝ) * ((M : ℝ) / Fintype.card Wire.Salt) +
          (NN : ℝ) * ((M : ℝ) / Fintype.card Digest) + ((εpow + βp) + (εβ + ββ)))
  | 0, _ => by
    simp only [Nat.cast_zero, zero_mul]
    refine avg_le_of_le fun σ => le_of_eq ?_
    exact nfIP_pure _ l _ hs
  | i + 1, hi => by
    have IH := avg_nfIP_friRunMO_le alg ch sched bits fuel s l InvS hH hL hn hT hM hK hs
      hεpow hβp hεβ hββ hR i (by omega)
    have hfri : ∀ ch sched betas j,
        Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas j]).toList ≤ h :=
      fun ch sched betas j => (hT ch sched betas j).height
    have hS : (0 : ℝ) ≤ (M : ℝ) / Fintype.card Wire.Salt :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hD : (0 : ℝ) ≤ (M : ℝ) / Fintype.card Digest :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hT0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) LS) hS
    have hN0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) NN) hD
    simp only [friRunMO]
    refine le_trans (avg_nfIP_bind_mix_le (tapeP (nF := nF) (H := H) (L := L) i) _ _ l
      (fun (rl : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest ×
          List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable))
        (l' : Log ByteAns) => InvS rl.1.state l')
      (fun (rl : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest ×
          List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable))
        (l' : Log ByteAns) => InvS rl.1.state l')
      (ε₁ := i * ((LS : ℝ) * ((M : ℝ) / Fintype.card Wire.Salt) +
          (NN : ℝ) * ((M : ℝ) / Fintype.card Digest) + ((εpow + βp) + (εβ + ββ))))
      (ε₂ := (LS : ℝ) * ((M : ℝ) / Fintype.card Wire.Salt) +
          (NN : ℝ) * ((M : ℝ) / Fintype.card Digest) + ((εpow + βp) + (εβ + ββ)))
      (by linarith) ?_ ?_ IH ?_)
      (le_of_eq (by push_cast; ring))
    · intro σ σ' hag
      refine friRunMO_congr alg ch sched bits fuel s i fun j hj => saltsOf_fri_eq fun hjn a b =>
        hag ⟨j + 3, by omega⟩ a b ?_
      simp only [tapeP, beq_eq_false_iff_ne, ne_eq]
      omega
    · intro σ σ' hag
      funext rl
      simp only [friStepMO, saltsOf_fri_eq (i := i) fun hin a b =>
        hag ⟨i + 3, by omega⟩ a b (by simp [tapeP])]
    intro σ0 p l₁ hp hIp
    have hl₁ := length_le_of_outcome_withCount
      (qb_friRunMO hfri (saltsOf σ0) ch sched bits fuel s i) hp
    refine le_trans (avg_mono fun σ => nfIP_bind_pure_le _ _ l₁ _) ?_
    have hin : i < nF := by omega
    -- the commitment of round `i`, keeping the invariant
    refine (avg_nfIP_bind_mix_le (fun k _ _ => k.val != i + 3) _ _ l₁
      (fun (c : Digest × NodeTable) (l' : Log ByteAns) =>
        InvS (p.1.1.state.observe3 (.digest c.1)) l') _
      (ε₁ := (LS : ℝ) * ((M : ℝ) / Fintype.card Wire.Salt) +
        (NN : ℝ) * ((M : ℝ) / Fintype.card Digest)) (ε₂ := (εpow + βp) + (εβ + ββ))
      (by linarith) ?_ (fun _ _ _ => rfl) ?_ ?_)
    · intro σ σ' hag
      simp only [saltsOf_fri_eq (i := i) fun hin a b => hag ⟨i + 3, by omega⟩ a b (by simp)]
    · refine le_trans (avg_mono fun σ =>
        nfIP_le_of_inv fun c l' hc => hK.observe3 (hK.commitTO hIp hc) _) ?_
      simp only [saltsOf_fri_of_lt _ hin]
      refine avg_nfP_tree_gen_le .v6ZkSingle saltedExt3EntriesBytes saltedExt3EntriesBytes_snoc
        (hT _ _ _ _) ⟨i + 3, by omega⟩ hH hL M l₁ ?_
      have h1 : i * stepQ h fuel + stepQ h fuel ≤ n * stepQ h fuel := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul hi le_rfl
      have h2 : treeQ h ≤ stepQ h fuel := by
        unfold stepQ
        omega
      omega
    intro σ1 c l₂ hc hIc
    obtain ⟨hP, hPi, hB⟩ := hR i (by omega) σ0 p l₁ hp σ1 c l₂ hc hIc
    -- the proof of work, cut on its end state
    refine avg_nfIP_bind_mix_le (fun _ _ _ => true) _ _ l₂
      (fun (w : Goldilocks × Bool × ChallengerState) (l' : Log ByteAns) => InvS w.2.2 l') _
      (ε₁ := εpow + βp) (ε₂ := εβ + ββ) (by linarith) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (avg_le_of_le fun _ => (nfIP_le_add _ _ _).trans (add_le_add hP hPi)) ?_
    intro σw w l₃ hw hIw
    obtain ⟨hB1, hB2⟩ := hB w l₃ hw hIw
    -- the folding challenge, cut on its end state
    exact avg_le_of_le fun _ => (nfIP_bind_pure_le _ _ l₃ _).trans
      ((nfIP_le_add _ _ _).trans (add_le_add hB1 hB2))

end Rounds

/-! ## The FRI part, guarded -/

section Phase

variable {nF H L : ℕ}

/-- The state the tensor schedule is sampled from, after the STARK part `st`. -/
def friSchedState (pk : ProvingKey) (alg : HidingAlg) (st : StarkRun) : ChallengerState :=
  obs3 st.state ((claimValues (friClaims pk alg st)).toList.map .ext)

/-- The state the final proof of work starts from, after the folding rounds `rr`. -/
def friFinalState (pk : ProvingKey) (alg : HidingAlg) (st : StarkRun) (sched : TensorSchedule Ext)
    (rr : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) : ChallengerState :=
  obs3 rr.state (finalMessageMulti
    (scheduleOfShape pk.pub.sys.fri (claimShape (friClaims pk alg st)))
    (alg.finalPoly st.ch sched rr.betas))

set_option maxHeartbeats 800000 in
/-- **`FriPhaseFresh` with every transcript sample fresh under an invariant of its state.** The
STARK part ends outside `InvS` with probability at most `βS`, the tensor schedule at most
`βsch`, each round as in `RoundsGuarded`; the query indices need `InvI`, which the final proof
of work misses with probability at most `βi`. -/
theorem friPhaseFresh_of' (pk : ProvingKey) (alg : HidingAlg) (claims : Claims) (fuel : ℕ)
    (l₀ : Log ByteAns) (InvS InvI : ChallengerState → Log ByteAns → Prop)
    {h LS NN hF LSF NNF nR TS : ℕ} {εS εpow εβ εP εI βS βsch βp ββ βi : ℝ}
    (hH : 0 < H) (hL : 0 < L) (hT : StarkTreesOk alg H L h LS NN)
    (hTF : FriTreesOk alg H L hF LSF NNF) (hnR : nR ≤ nF)
    (hshape : ∀ st : StarkRun, friRounds pk alg st ≤ nR ∧
      tensorNumChallenges (maxWidth (claimShape (friClaims pk alg st))) +
        tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
          (claimShape (friClaims pk alg st))) ≤ TS)
    (hK : InvCarries InvS)
    (hεS : 0 ≤ εS) (hεpow : 0 ≤ εpow) (hεβ : 0 ≤ εβ) (hεP : 0 ≤ εP) (hεI : 0 ≤ εI)
    (hβsch : 0 ≤ βsch) (hβp : 0 ≤ βp) (hββ : 0 ≤ ββ) (hβi : 0 ≤ βi)
    (hS : ∀ σ : SaltRnd nF H L, prob (fun a l' => ¬ InvS a.1.1.state l')
      (withCount (starkRunMO pk alg (saltsOf σ) claims)) l₀ ≤ βS)
    (hsched : ∀ (σ0 : SaltRnd nF H L) a l₁,
      Outcome (withCount (starkRunMO pk alg (saltsOf σ0) claims)) l₀ a l₁ →
      InvS (friSchedState pk alg a.1.1) l₁ →
      nfP (friSchedO pk alg a.1.1) l₁ ≤ εS ∧
      prob (fun sch l' => ¬ InvS sch.1.2 l') (withCount (friSchedO pk alg a.1.1)) l₁ ≤ βsch)
    (hrounds : ∀ (σ0 : SaltRnd nF H L) a l₁,
      Outcome (withCount (starkRunMO pk alg (saltsOf σ0) claims)) l₀ a l₁ →
      InvS (friSchedState pk alg a.1.1) l₁ →
      ∀ sch l₂, Outcome (withCount (friSchedO pk alg a.1.1)) l₁ sch l₂ →
      InvS sch.1.2 l₂ →
      RoundsGuarded (nF := nF) (H := H) (L := L) alg a.1.1.ch sch.1.1
        pk.pub.sys.fri.commitPowBits fuel sch.1.2 l₂ (friRounds pk alg a.1.1) InvS
        εpow βp εβ ββ)
    (hpowF : ∀ (σ0 : SaltRnd nF H L) a l₁,
      Outcome (withCount (starkRunMO pk alg (saltsOf σ0) claims)) l₀ a l₁ →
      InvS (friSchedState pk alg a.1.1) l₁ →
      ∀ sch l₂, Outcome (withCount (friSchedO pk alg a.1.1)) l₁ sch l₂ →
      ∀ (σr : SaltRnd nF H L) rr l₃,
        Outcome (withCount (friRunMO alg (saltsOf σr) a.1.1.ch sch.1.1
          pk.pub.sys.fri.commitPowBits fuel sch.1.2 (friRounds pk alg a.1.1))) l₂ rr l₃ →
      InvS (friFinalState pk alg a.1.1 sch.1.1 rr.1.1) l₃ →
      nfP (powCheckMO .v6ZkSingle pk.pub.sys.fri.queryPowBits fuel
        (friFinalState pk alg a.1.1 sch.1.1 rr.1.1)) l₃ ≤ εP ∧
      prob (fun pq l' => ¬ InvI pq.1.2.2 l') (withCount (powCheckMO .v6ZkSingle
        pk.pub.sys.fri.queryPowBits fuel (friFinalState pk alg a.1.1 sch.1.1 rr.1.1))) l₃ ≤ βi ∧
      ∀ pq l₄, Outcome (withCount (powCheckMO .v6ZkSingle pk.pub.sys.fri.queryPowBits fuel
          (friFinalState pk alg a.1.1 sch.1.1 rr.1.1))) l₃ pq l₄ →
        InvI pq.1.2.2 l₄ →
        nfP (sampleIndicesO .v6ZkSingle
          (logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (friClaims pk alg a.1.1)))
          pk.pub.sys.fri.numQueries pq.1.2.2) l₄ ≤ εI) :
    FriPhaseFresh (nF := nF) (H := H) (L := L) pk alg claims fuel l₀
      (βS + (εS + (βsch + (nR * ((LSF : ℝ) * (((l₀.length + (3 * treeQ h + 4 * extQ) +
          TS * extQ + nR * stepQ hF fuel : ℕ) : ℝ) / Fintype.card Wire.Salt) +
        (NNF : ℝ) * (((l₀.length + (3 * treeQ h + 4 * extQ) + TS * extQ +
          nR * stepQ hF fuel : ℕ) : ℝ) / Fintype.card Digest) +
        ((εpow + βp) + (εβ + ββ))) + (εP + (βi + εI)))))) := by
  set M : ℕ := l₀.length + (3 * treeQ h + 4 * extQ) + TS * extQ + nR * stepQ hF fuel with hM
  set X : ℝ := (LSF : ℝ) * ((M : ℝ) / Fintype.card Wire.Salt) +
    (NNF : ℝ) * ((M : ℝ) / Fintype.card Digest) + ((εpow + βp) + (εβ + ββ)) with hX
  have hX0 : 0 ≤ X := by
    have hS : (0 : ℝ) ≤ (M : ℝ) / Fintype.card Wire.Salt :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hD : (0 : ℝ) ≤ (M : ℝ) / Fintype.card Digest :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) LSF) hS
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) NNF) hD
    rw [hX]
    linarith
  have hnX : 0 ≤ (nR : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX0
  unfold FriPhaseFresh
  refine avg_expect_nfP_inv_le (fun k _ _ => decide (3 ≤ k.val))
    (fun σ => starkRunMO pk alg (saltsOf σ) claims)
    (fun σ st => phaseFri pk alg (saltsOf σ) fuel st) l₀
    (fun (st : StarkRun × NodeTable × NodeTable × NodeTable) (l' : Log ByteAns) =>
      InvS (friSchedState pk alg st.1) l')
    (by linarith) ?_ ?_ ?_ ?_
  · intro σ σ' hag
    exact starkRunMO_congr pk alg claims
      (saltsOf_stage1_eq fun a b => hag ⟨0, by omega⟩ a b rfl)
      (saltsOf_stage2_eq fun a b => hag ⟨1, by omega⟩ a b rfl)
      (saltsOf_quotient_eq fun a b => hag ⟨2, by omega⟩ a b rfl)
  · intro σ σ' hag
    funext st
    have key : ∀ ch sched bits s n, friRunMO alg (saltsOf σ) ch sched bits fuel s n =
        friRunMO alg (saltsOf σ') ch sched bits fuel s n :=
      fun ch sched bits s n => friRunMO_congr alg ch sched bits fuel s n fun j _ =>
        saltsOf_fri_eq fun hj a b => hag ⟨j + 3, by omega⟩ a b (by simp)
    simp only [phaseFri, friOutMO, key]
  · -- the STARK part ends in the invariant, which the observed claim values keep
    refine avg_le_of_le fun σ => le_trans (prob_mono
      (E' := fun a l' => ¬ InvS a.1.1.state l') (fun a l' hn hI => hn (hK.obs _ hI)) _ _) (hS σ)
  intro σ0 a l₁ ha hIa
  have hl₁ := length_le_of_outcome_withCount (qb_starkRunMO' hT (saltsOf σ0) claims) ha
  obtain ⟨hn, hts⟩ := hshape a.1.1
  obtain ⟨hS1, hS2⟩ := hsched σ0 a l₁ ha hIa
  simp only [phaseFri, friOutMO]
  -- the tensor schedule, cut on its end state
  refine avg_nfP_bind_mix_inv_le (fun _ _ _ => true) _ _ l₁
    (fun (sch : TensorSchedule Ext × ChallengerState) (l' : Log ByteAns) => InvS sch.2 l')
    (ε₁ := εS) (β := βsch) (ε₂ := nR * X + (εP + (βi + εI))) (by linarith) (fun _ _ _ => rfl)
    (fun σ σ' hag => by rw [eq_of_agree_all hag]) (avg_le_of_le fun _ => hS1)
    (avg_le_of_le fun _ => hS2) ?_
  intro σs sch l₂ hsch hIsch
  have hl₂ := length_le_of_outcome_withCount (qb_scheduleO .v6ZkSingle _ _ _) hsch
  have hR := hrounds σ0 a l₁ ha hIa sch l₂ hsch hIsch
  -- the folding rounds, ending in the invariant
  refine avg_nfP_bind_mix_nfIP_le (fun _ _ _ => false) _ _ l₂
    (fun (rr : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest ×
        List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable))
      (l' : Log ByteAns) => InvS rr.1.state l')
    (ε₁ := nR * X) (ε₂ := εP + (βi + εI)) (by linarith)
    (fun σ σ' hag => by rw [eq_of_agree_none hag]) (fun _ _ _ => rfl) ?_ ?_
  · refine (avg_nfIP_friRunMO_le alg a.1.1.ch sch.1.1 pk.pub.sys.fri.commitPowBits fuel sch.1.2
      l₂ InvS (M := M) hH hL (hn.trans hnR) hTF ?_ hK hIsch hεpow hβp hεβ hββ hR
      _ le_rfl).trans ?_
    · have e1 : friRounds pk alg a.1.1 * stepQ hF fuel ≤ nR * stepQ hF fuel :=
        Nat.mul_le_mul hn le_rfl
      have e2 : (tensorNumChallenges (maxWidth (claimShape (friClaims pk alg a.1.1))) +
          tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
            (claimShape (friClaims pk alg a.1.1)))) * extQ ≤ TS * extQ :=
        Nat.mul_le_mul hts le_rfl
      simp only [friRounds, friClaims] at e1 e2 hl₂ ⊢
      omega
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hX0
  intro σr rr l₃ hrr hIr
  have hIf : InvS (friFinalState pk alg a.1.1 sch.1.1 rr.1.1) l₃ := hK.obs _ hIr
  obtain ⟨hP, hiv, hI⟩ := hpowF σ0 a l₁ ha hIa sch l₂ hsch σr rr l₃ hrr hIf
  -- the final proof of work, cut on the invariant of the query indices
  refine avg_nfP_bind_mix_inv_le (fun _ _ _ => true) _ _ l₃
    (fun (pq : Goldilocks × Bool × ChallengerState) (l' : Log ByteAns) => InvI pq.2.2 l')
    (ε₁ := εP) (β := βi) (ε₂ := εI) hεI (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (avg_le_of_le fun _ => hP) (avg_le_of_le fun _ => hiv) ?_
  intro σp pq l₄ hpq hIq
  exact avg_le_of_le fun _ => (nfP_bind_pure_le _ _ l₄).trans (hI pq l₄ hpq hIq)

end Phase

end CertiFri.Zk.WholeProof
