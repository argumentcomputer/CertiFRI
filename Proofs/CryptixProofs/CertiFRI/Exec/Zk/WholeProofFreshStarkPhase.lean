import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshTreeAvg

/-!
# Tools for the counted freshness of the STARK part

* `avg_nfP_bind_mix_le`: a run cut in two over the salt table, the two parts reading disjoint
  coordinates (`avg_expect_mixRnd_le`).
* `saltsOf_stage1_eq`, `saltsOf_stage2_eq`, `saltsOf_quotient_eq`: a commitment of the STARK part
  reads its own tape.
* `TreeOk`, `StarkTreesOk`, `avg_nfP_tree_le`: one commitment at the common budget `M`, bounded by
  `avg_nfP_saltedCommitTO_le`.

The bound of the STARK part is `starkPhaseFresh_of'` (`WholeProofFreshGuarded.lean`): a transcript
sample is fresh only under an invariant of the state it starts from.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Stark (saltGroups)
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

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

end Cryptix.CertiFRI.Zk.WholeProof
