import CertiFriProofs.Exec.Zk.WholeProofFreshTreeAvg

/-!
# Counted freshness of the STARK part

`starkPhaseFresh_of`: **`StarkPhaseFresh` at the loss**
`3 · (LS · (M / 2 ^ 128) + NN · (M / 2 ^ 256)) + εβγ + εα + εζ`,
`M = |l₀| + 3 · treeQ h + 4 · extQ`, for an algebraic part whose three committed groups fit the
salt table, have height at most `h` and at most `LS` salted inputs and `NN` compressions
(`StarkTreesOk`), and transcript samples fresh at `εβγ`, `εα`, `εζ` after the runs that reach
them (hypotheses `hβγ`, `hα`, `hζ`, in the form `nfP (sample) l ≤ ε` at every outcome).

The run is cut at every step (`avg_nfP_bind_mix_le`): the first step's freshness averaged over the
salts, plus the rest's averaged freshness after every outcome of the first step, the two steps
reading disjoint coordinates of the salt table (`avg_expect_mixRnd_le`). A commitment reads its own
tape (`saltsOf_stage1_eq`, `saltsOf_stage2_eq`, `saltsOf_quotient_eq`) and is bounded by
`avg_nfP_saltedCommitTO_le`; a transcript sample reads no salt.
-/

namespace CertiFri.Zk.WholeProof

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 400000

open CertiFri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Oracle.Program
open CertiFri.P3.ByteOracle CertiFri.P3.ByteZk
open CertiFri.Zk.HidingProver
open CertiFri.Stark (saltGroups)
open CertiFri.Merkle (Matrix dimsOf)

/-! ## Cutting a run over the salt table -/

section Cut

variable {nF H L : ℕ}

theorem length_le_of_outcome_withCount {α : Type} {c : OracleComp ByteAns α} {N : ℕ}
    (hc : c.QueryBound N) {l l' : Log ByteAns} {p : α × ℕ} (h : Outcome (withCount c) l p l') :
    l'.length ≤ l.length + N :=
  h.length_le (queryBound_withCount c hc)

/-- **A run cut in two over the salt table**: the first part reads the coordinates outside `P`,
the second those in `P`. -/
theorem avg_nfP_bind_mix_le {A B : Type} (P : Fin (nF + 3) → Fin H → Fin L → Bool)
    (c : SaltRnd nF H L → OracleComp ByteAns A) (g : SaltRnd nF H L → A → OracleComp ByteAns B)
    (l : Log ByteAns) {ε₁ ε₂ : ℝ}
    (hc : ∀ σ σ', (∀ k h j, P k h j = false → σ k h j = σ' k h j) → c σ = c σ')
    (hg : ∀ σ σ', (∀ k h j, P k h j = true → σ k h j = σ' k h j) → g σ = g σ')
    (h1 : avg (fun σ => nfP (c σ) l) ≤ ε₁)
    (h2 : ∀ σ0 p l₁, Outcome (withCount (c σ0)) l p l₁ →
      avg (fun σ => nfP (g σ p.1) l₁) ≤ ε₂) :
    avg (fun σ => nfP ((c σ).bind (g σ)) l) ≤ ε₁ + ε₂ := by
  refine (avg_mono fun σ => nfP_bind_le (c σ) (g σ) l).trans ?_
  rw [avg_add]
  refine add_le_add h1 ?_
  exact avg_expect_mixRnd_le P (fun σ => withCount (c σ)) (fun σ p l₁ => nfP (g σ p.1) l₁) l
    (fun σ σ' h => by rw [hc σ σ' h]) (fun σ σ' h => by rw [hg σ σ' h]) h2

theorem saltsOf_stage1_eq {σ σ' : SaltRnd nF H L}
    (h : ∀ a b, σ ⟨0, by omega⟩ a b = σ' ⟨0, by omega⟩ a b) :
    (saltsOf σ).stage1 = (saltsOf σ').stage1 := by
  show tapeOf (σ ⟨0, _⟩) = tapeOf (σ' ⟨0, _⟩)
  rw [show σ ⟨0, by omega⟩ = σ' ⟨0, by omega⟩ from funext fun a => funext fun b => h a b]

theorem saltsOf_stage2_eq {σ σ' : SaltRnd nF H L}
    (h : ∀ a b, σ ⟨1, by omega⟩ a b = σ' ⟨1, by omega⟩ a b) :
    (saltsOf σ).stage2 = (saltsOf σ').stage2 := by
  show tapeOf (σ ⟨1, _⟩) = tapeOf (σ' ⟨1, _⟩)
  rw [show σ ⟨1, by omega⟩ = σ' ⟨1, by omega⟩ from funext fun a => funext fun b => h a b]

theorem saltsOf_quotient_eq {σ σ' : SaltRnd nF H L}
    (h : ∀ a b, σ ⟨2, by omega⟩ a b = σ' ⟨2, by omega⟩ a b) :
    (saltsOf σ).quotient = (saltsOf σ').quotient := by
  show tapeOf (σ ⟨2, _⟩) = tapeOf (σ' ⟨2, _⟩)
  rw [show σ ⟨2, by omega⟩ = σ' ⟨2, by omega⟩ from funext fun a => funext fun b => h a b]

theorem eq_of_agree_all {σ σ' : SaltRnd nF H L}
    (h : ∀ (k : Fin (nF + 3)) (a : Fin H) (b : Fin L),
      (fun _ _ _ => true : Fin (nF + 3) → Fin H → Fin L → Bool) k a b = true →
        σ k a b = σ' k a b) : σ = σ' :=
  funext fun k => funext fun a => funext fun b => h k a b rfl

end Cut

/-! ## The trees of the STARK part -/

section Trees

/-- The salted inputs and compressions of a commitment to `ms` are at most `LS` and `NN`, its
height at most `h`, its height groups fit the salt table, and it is not empty. -/
structure TreeOk (ms : List (Matrix Goldilocks)) (H L h LS NN : ℕ) : Prop where
  ne : ms ≠ []
  fit : DimsFit H L (saltGroups (dimsOf ms).toList)
  height : Merkle.maxLogHeight (dimsOf ms).toList ≤ h
  ls : mmcsLs (Merkle.hasHeight (dimsOf ms).toList) (Merkle.maxLogHeight (dimsOf ms).toList) 0 ≤
    LS
  nn : mmcsNn (Merkle.hasHeight (dimsOf ms).toList) (Merkle.maxLogHeight (dimsOf ms).toList) 0 ≤
    NN

/-- The three committed groups of the STARK part, at every challenge. -/
structure StarkTreesOk (alg : HidingAlg) (H L h LS NN : ℕ) : Prop where
  stage1 : TreeOk alg.stage1 H L h LS NN
  stage2 : ∀ x y, TreeOk (alg.stage2 x y) H L h LS NN
  quotient : ∀ x y z, TreeOk (alg.quotient x y z) H L h LS NN

theorem qb_nodeFromTO (sep : DomainSep) {R : Type} (enc : Array R → ByteArray)
    (ms : List (Matrix R)) : ∀ (dist h j : ℕ),
    (nodeFromTO sep enc ms dist h j).QueryBound (nodeQ dist)
  | 0, _, _ => by
    simp only [nodeFromTO]
    exact qb_bind_le (qb_hashRowsO sep enc _) (fun _ => queryBound_pure _ 0) (by simp [nodeQ])
  | dist + 1, h, j => by
    simp only [nodeFromTO]
    refine qb_bind_le (qb_nodeFromTO sep enc ms dist (h + 1) (2 * j)) (m := nodeQ dist + 3)
      (fun a => ?_) (by simp only [nodeQ]; omega)
    refine qb_bind_le (qb_nodeFromTO sep enc ms dist (h + 1) (2 * j + 1)) (m := 3)
      (fun b => ?_) le_rfl
    refine qb_bind_le (qb_compressO sep a.1 b.1) (m := 2) (fun c => ?_) (by omega)
    exact qb_bind_le (qb_injectAtO sep enc ms h j c) (fun _ => queryBound_pure _ 0) (by omega)

theorem qb_saltedCommitTO (sep : DomainSep) {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (ms : List (Matrix T)) (salt : SaltTape) {t : ℕ}
    (ht : Merkle.maxLogHeight (dimsOf ms).toList ≤ t) :
    (saltedCommitTO sep enc ms salt).QueryBound (treeQ t) := by
  unfold saltedCommitTO
  exact (qb_nodeFromTO sep enc _ _ 0 0).mono
    (nodeQ_le_treeQ (by rw [maxLogHeight_saltedMats]; exact ht))

theorem mmcsQ_le_nodeQ (has : ℕ → Bool) : ∀ d h, mmcsQ has d h ≤ nodeQ d
  | 0, _ => le_rfl
  | d + 1, h => by
    have := mmcsQ_le_nodeQ has d (h + 1)
    simp only [mmcsQ, nodeQ]
    split <;> omega

/-- The averaged freshness of one commitment of the STARK part, at the common budget. -/
theorem avg_nfP_tree_le {nF H L : ℕ} {ms : List (Matrix Goldilocks)} {h LS NN : ℕ}
    (hT : TreeOk ms H L h LS NN) (t : Fin (nF + 3)) (hH : 0 < H) (hL : 0 < L) (M : ℕ)
    (l : Log ByteAns) (hl : l.length + treeQ h ≤ M) :
    avg (fun σ : SaltRnd nF H L =>
      nfP (saltedCommitTO .v6ZkSingle saltedEntriesBytes ms (tapeOf (σ t))) l) ≤
      (LS : ℝ) * ((M : ℝ) / Fintype.card Wire.Salt) +
        (NN : ℝ) * ((M : ℝ) / Fintype.card Digest) := by
  have hq : mmcsQ (Merkle.hasHeight (dimsOf ms).toList) (Merkle.maxLogHeight (dimsOf ms).toList)
      0 ≤ treeQ h :=
    (mmcsQ_le_nodeQ _ _ 0).trans (nodeQ_le_treeQ hT.height)
  refine (avg_nfP_saltedCommitTO_le .v6ZkSingle ms hT.ne t hH hL hT.fit M l (by omega)).trans ?_
  have hS : (0 : ℝ) ≤ (M : ℝ) / Fintype.card Wire.Salt :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hD : (0 : ℝ) ≤ (M : ℝ) / Fintype.card Digest :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have e1 : (mmcsLs (Merkle.hasHeight (dimsOf ms).toList)
      (Merkle.maxLogHeight (dimsOf ms).toList) 0 : ℝ) ≤ LS := by exact_mod_cast hT.ls
  have e2 : (mmcsNn (Merkle.hasHeight (dimsOf ms).toList)
      (Merkle.maxLogHeight (dimsOf ms).toList) 0 : ℝ) ≤ NN := by exact_mod_cast hT.nn
  exact add_le_add (mul_le_mul_of_nonneg_right e1 hS) (mul_le_mul_of_nonneg_right e2 hD)

end Trees

/-! ## The STARK part -/

section Stark

variable {nF H L : ℕ}

/-- **`StarkPhaseFresh` from the trees and the transcript samples.** -/
theorem starkPhaseFresh_of (pk : ProvingKey) (alg : HidingAlg) (claims : Claims)
    (l₀ : Log ByteAns) {h LS NN : ℕ} {εβγ εα εζ : ℝ} (hH : 0 < H) (hL : 0 < L)
    (hT : StarkTreesOk alg H L h LS NN)
    (hβγ : ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      nfP (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims))) l₁ ≤ εβγ)
    (hα : ∀ (σ0 : SaltRnd nF H L) p l₁,
      Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes alg.stage1
        (saltsOf σ0).stage1)) l₀ p l₁ →
      ∀ q l₂, Outcome (withCount (lookupChallengesO .v6ZkSingle
        (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub p.1.1 claims)))) l₁ q l₂ →
      ∀ (σ1 : SaltRnd nF H L) r l₃,
        Outcome (withCount (saltedCommitTO .v6ZkSingle saltedEntriesBytes
          (alg.stage2 q.1.1 q.1.2.1) (saltsOf σ1).stage2)) l₂ r l₃ →
      nfP (sampleExt3O .v6ZkSingle
        (obs3 q.1.2.2 (.digest r.1.1 :: (alg.accs q.1.1 q.1.2.1).toList.map .ext))) l₃ ≤ εα)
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
      nfP (sampleExt3O .v6ZkSingle (a.1.2.observe3 (.digest s.1.1))) l₅ ≤ εζ) :
    StarkPhaseFresh (nF := nF) (H := H) (L := L) pk alg claims l₀
      (3 * ((LS : ℝ) * (((l₀.length + (3 * treeQ h + 4 * extQ) : ℕ) : ℝ) /
          Fintype.card Wire.Salt) +
        (NN : ℝ) * (((l₀.length + (3 * treeQ h + 4 * extQ) : ℕ) : ℝ) / Fintype.card Digest)) +
        εβγ + εα + εζ) := by
  set M : ℕ := l₀.length + (3 * treeQ h + 4 * extQ) with hM
  set T : ℝ := (LS : ℝ) * ((M : ℝ) / Fintype.card Wire.Salt) +
    (NN : ℝ) * ((M : ℝ) / Fintype.card Digest) with hTdef
  unfold StarkPhaseFresh starkRunMO
  -- the stage-1 commitment
  refine le_trans (avg_nfP_bind_mix_le (fun k _ _ => k.val != 0) _ _ l₀
    (ε₁ := T) (ε₂ := εβγ + (T + (εα + (T + εζ)))) ?_ ?_ ?_ ?_) (le_of_eq (by rw [hTdef]; ring))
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
  -- β, γ
  refine avg_nfP_bind_mix_le (fun _ _ _ => true) _ _ l₁ (ε₁ := εβγ)
    (ε₂ := T + (εα + (T + εζ))) (fun _ _ _ => rfl) ?_ ?_ ?_
  · intro σ σ' hag
    rw [eq_of_agree_all hag]
  · exact avg_le_of_le fun _ => hβγ σ0 p l₁ hp
  intro σq q l₂ hq
  have hl₂ := length_le_of_outcome_withCount (qb_lookupChallengesO .v6ZkSingle _) hq
  -- the stage-2 commitment
  refine avg_nfP_bind_mix_le (fun k _ _ => k.val != 1) _ _ l₂ (ε₁ := T)
    (ε₂ := εα + (T + εζ)) ?_ ?_ ?_ ?_
  · intro σ σ' hag
    simp only [saltsOf_stage2_eq fun a b => hag ⟨1, by omega⟩ a b rfl]
  · intro σ σ' hag
    funext c2
    simp only [saltsOf_quotient_eq fun a b => hag ⟨2, by omega⟩ a b rfl]
  · exact avg_nfP_tree_le (hT.stage2 _ _) ⟨1, by omega⟩ hH hL M l₂ (by
      have : treeQ h ≤ treeQ h := le_rfl
      omega)
  intro σ1 r l₃ hr
  have hl₃ := length_le_of_outcome_withCount
    (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ (saltsOf σ1).stage2
      (hT.stage2 q.1.1 q.1.2.1).height) hr
  -- α
  refine avg_nfP_bind_mix_le (fun _ _ _ => true) _ _ l₃ (ε₁ := εα) (ε₂ := T + εζ)
    (fun _ _ _ => rfl) ?_ ?_ ?_
  · intro σ σ' hag
    rw [eq_of_agree_all hag]
  · exact avg_le_of_le fun _ => hα σ0 p l₁ hp q l₂ hq σ1 r l₃ hr
  intro σa a l₄ ha
  have hl₄ := length_le_of_outcome_withCount (qb_sampleExt3O .v6ZkSingle _) ha
  -- the quotient commitment
  refine avg_nfP_bind_mix_le (fun k _ _ => k.val != 2) _ _ l₄ (ε₁ := T) (ε₂ := εζ)
    ?_ (fun _ _ _ => rfl) ?_ ?_
  · intro σ σ' hag
    simp only [saltsOf_quotient_eq fun a b => hag ⟨2, by omega⟩ a b rfl]
  · exact avg_nfP_tree_le (hT.quotient _ _ _) ⟨2, by omega⟩ hH hL M l₄ (by omega)
  intro σ2 s l₅ hs
  -- ζ
  refine avg_le_of_le fun _ => (nfP_bind_pure_le _ _ l₅).trans ?_
  exact hζ σ0 p l₁ hp q l₂ hq σ1 r l₃ hr a l₄ ha σ2 s l₅ hs

end Stark

end CertiFri.Zk.WholeProof
