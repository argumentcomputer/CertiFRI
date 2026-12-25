import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkHiddenAssembly
import CryptixProofs.CertiFRI.P3.HidingMmcsCongr

/-!
# The opened salts are read where the rows agree

`OpenedAgree` from the agreement of the opened rows (`openedAgree_of_rows`). A hiding
multi-proof opens, for each height group `h` of its batch, the salt of every node
`i >>> (top - h)` above a queried index `i` (`saltNodes`). That node's leaf hashes the rows of
height `h` at that node, which are among the rows opened at `i` (`rowsAt`). So two engines whose
opened rows agree have equal frozen rows (`treeCode`) at every coordinate whose salt is opened.

* Input batches: the opened rows are part of the algebraic part, so they agree when the layout
  reproduces it (`algPartAt pk a c = algPartAt pk b c`).
* Folding rounds: a round tree has one matrix, so its salts are those of the opened rows
  themselves (`RoundRowsAgree`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)
open Cryptix.CertiFRI.Exec

/-! ## Rows, nodes and salts -/

section Rows

theorem exists_of_mem_saltNodes {indices : Array ℕ} {d j : ℕ} (hj : j ∈ saltNodes d indices) :
    ∃ i ∈ indices.toList, j = i >>> d := by
  unfold saltNodes at hj
  have h1 := List.mem_mergeSort.mp (HidingMmcsCongr.mem_of_mem_eraseRepsBy _ hj)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
  exact ⟨a, ha, rfl⟩

theorem map_logHeight_eq {T : Type} {ms₁ ms₂ : List (Matrix T)} (hd : dimsOf ms₁ = dimsOf ms₂) :
    ms₁.map (·.logHeight) = ms₂.map (·.logHeight) := by
  have := congrArg (fun d => d.toList.map (·.logHeight)) hd
  simpa [Merkle.toList_dimsOf, List.map_map, Function.comp_def] using this

/-- **The rows of height `h` at the node above `i`** are among the rows opened at `i`. -/
theorem groupAt_shift_eq {T : Type} (top i h : ℕ) : ∀ {ms₁ ms₂ : List (Matrix T)},
    ms₁.map (·.logHeight) = ms₂.map (·.logHeight) →
    ms₁.map (fun M => M.row (i >>> (top - M.logHeight))) =
      ms₂.map (fun M => M.row (i >>> (top - M.logHeight))) →
    Merkle.Tree.groupAt ms₁ h (i >>> (top - h)) = Merkle.Tree.groupAt ms₂ h (i >>> (top - h))
  | [], [], _, _ => rfl
  | [], _ :: _, h1, _ => by simp at h1
  | _ :: _, [], h1, _ => by simp at h1
  | M₁ :: ms₁, M₂ :: ms₂, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    have ih := groupAt_shift_eq top i h h1.2 h2.2
    unfold Merkle.Tree.groupAt at ih ⊢
    have hr := h2.1
    rw [h1.1] at hr
    by_cases hh : M₂.logHeight = h
    · subst hh
      simp [h1.1, hr, ih]
    · simp [h1.1, hh, ih]

theorem forall_of_map_eq {α γ : Type} {idx : Array α} {f g : α → γ}
    (h : idx.map f = idx.map g) : ∀ i ∈ idx.toList, f i = g i := by
  have := congrArg Array.toList h
  rw [Array.toList_map, Array.toList_map] at this
  exact List.map_inj_left.mp this

theorem saltSalts_congr_tape {T : Type} (ms : List (Matrix T)) (t t' : SaltTape) (idx : Array ℕ)
    (h : ∀ g ∈ saltGroups (dimsOf ms).toList,
      ∀ j ∈ saltNodes (Merkle.maxLogHeight (dimsOf ms).toList - g) idx, t g j = t' g j) :
    saltSalts ms t idx = saltSalts ms t' idx := by
  unfold saltSalts
  split_ifs
  · rfl
  · congr 1
    refine List.map_congr_left fun g hg => ?_
    congr 1
    exact List.map_congr_left fun j hj => h g hg j hj

variable {nF H L : ℕ}

theorem tapeOf_congr (σ σ' : SaltRnd nF H L) (t : Fin (nF + 3)) (g j : ℕ)
    (h : ∀ (hg : g < H) (hj : j < L),
      saltAt σ (t, ⟨g, hg⟩, ⟨j, hj⟩) = saltAt σ' (t, ⟨g, hg⟩, ⟨j, hj⟩)) :
    tapeOf (σ t) g j = tapeOf (σ' t) g j := by
  unfold tapeOf
  split_ifs with h1 h2
  · exact h h1 h2
  · rfl
  · rfl

/-- The salts a batch on tape `t` opens agree on two tables that agree where the frozen rows of
`a` and `b` agree, when the frozen rows agree at every opened coordinate. -/
theorem saltSalts_tape_eq (a b : HidingAlg) (c : RunChal) (σ σ' : SaltRnd nF H L)
    (hK : ∀ k, treeCode a c k = treeCode b c k → saltAt σ k = saltAt σ' k)
    {T : Type} (ms : List (Matrix T)) (t : Fin (nF + 3)) (idx : Array ℕ)
    (hcode : ∀ g ∈ saltGroups (dimsOf ms).toList,
      ∀ j ∈ saltNodes (Merkle.maxLogHeight (dimsOf ms).toList - g) idx,
      ∀ (hg : g < H) (hj : j < L),
        treeCode a c (t, ⟨g, hg⟩, ⟨j, hj⟩) = treeCode b c (t, ⟨g, hg⟩, ⟨j, hj⟩)) :
    saltSalts ms (tapeOf (σ t)) idx = saltSalts ms (tapeOf (σ' t)) idx :=
  saltSalts_congr_tape ms _ _ idx fun g hg j hj =>
    tapeOf_congr σ σ' t g j fun h1 h2 => hK _ (hcode g hg j hj h1 h2)

/-- **Input batch**: agreeing opened rows give agreeing frozen rows at the opened coordinates. -/
theorem code_input (a b : HidingAlg) (c : RunChal) (t : Fin (nF + 3))
    (msa msb : List (Matrix Goldilocks))
    (hcode : ∀ (g : Fin H) (j : Fin L), Merkle.Tree.groupAt msa g j = Merkle.Tree.groupAt msb g j →
      treeCode a c (t, g, j) = treeCode b c (t, g, j))
    (hd : dimsOf msa = dimsOf msb) (idx : Array ℕ)
    (hrow : ∀ i ∈ idx.toList, rowsAt msa i = rowsAt msb i) :
    ∀ g ∈ saltGroups (dimsOf msb).toList,
      ∀ j ∈ saltNodes (Merkle.maxLogHeight (dimsOf msb).toList - g) idx,
      ∀ (hg : g < H) (hj : j < L),
        treeCode a c (t, ⟨g, hg⟩, ⟨j, hj⟩) = treeCode b c (t, ⟨g, hg⟩, ⟨j, hj⟩) := by
  intro g _ j hj hg hjL
  obtain ⟨i, hi, rfl⟩ := exists_of_mem_saltNodes hj
  refine hcode ⟨g, hg⟩ ⟨_, hjL⟩ ?_
  have h2 := congrArg Array.toList (hrow i hi)
  rw [Merkle.toList_rowsAt, Merkle.toList_rowsAt, hd] at h2
  exact groupAt_shift_eq _ i g (map_logHeight_eq hd) h2

/-- **Folding round**: the salts of a round tree are those of its opened rows. -/
theorem code_round (a b : HidingAlg) (c : RunChal) {i : ℕ} (hi : i < nF) (idx : Array ℕ)
    (hd : dimsOf [frozenRound a c i] = dimsOf [frozenRound b c i])
    (hrow : ∀ j ∈ saltNodes 0 idx, (frozenRound a c i).row j = (frozenRound b c i).row j) :
    ∀ g ∈ saltGroups (dimsOf [frozenRound b c i]).toList,
      ∀ j ∈ saltNodes (Merkle.maxLogHeight (dimsOf [frozenRound b c i]).toList - g) idx,
      ∀ (hg : g < H) (hj : j < L),
        treeCode a c (⟨i + 3, Nat.add_lt_add_right hi 3⟩, ⟨g, hg⟩, ⟨j, hj⟩) =
          treeCode b c (⟨i + 3, Nat.add_lt_add_right hi 3⟩, ⟨g, hg⟩, ⟨j, hj⟩) := by
  intro g hg j hj hgH hjL
  have hgl : (frozenRound b c i).logHeight = g := by
    have h1 := (Cryptix.CertiFRI.Oracle.mem_saltGroups.mp hg).2
    rw [Merkle.hasHeight_dimsOf] at h1
    simpa using h1
  rw [Merkle.maxLogHeight_dimsOf_singleton, hgl, Nat.sub_self] at hj
  have hl := map_logHeight_eq hd
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
  unfold treeCode
  dsimp only
  have n0 : i + 3 ≠ 0 := by omega
  have n1 : i + 3 ≠ 1 := by omega
  have n2 : i + 3 ≠ 2 := by omega
  simp only [n0, n1, n2, ↓reduceIte, Nat.add_sub_cancel]
  simp [Merkle.Tree.groupAt, hl, hgl, hrow j hj]

end Rows

/-! ## The opened rows -/

section Opened

variable {nF H L : ℕ}

/-- **The opened input rows agree** when the layout reproduces the algebraic part. -/
theorem inputRows_of_algPart (pk : ProvingKey) (a b : HidingAlg) (c : RunChal)
    (hrep : algPartAt pk a c = algPartAt pk b c) (hG : GenOk pk a b c (a.opened c.stark) nF H L) :
    (∀ i ∈ (inputIdx pk.pub.sys.fri (claimShape (claimsOfRun pk.pub (srAt c)
        (a.opened c.stark))) c.indices b.stage1).toList, rowsAt a.stage1 i = rowsAt b.stage1 i) ∧
      (∀ i ∈ (inputIdx pk.pub.sys.fri (claimShape (claimsOfRun pk.pub (srAt c)
        (a.opened c.stark))) c.indices (b.stage2 c.stark.beta c.stark.gamma)).toList,
        rowsAt (a.stage2 c.stark.beta c.stark.gamma) i =
          rowsAt (b.stage2 c.stark.beta c.stark.gamma) i) ∧
      (∀ i ∈ (inputIdx pk.pub.sys.fri (claimShape (claimsOfRun pk.pub (srAt c)
        (a.opened c.stark))) c.indices
          (b.quotient c.stark.beta c.stark.gamma c.stark.alpha)).toList,
        rowsAt (a.quotient c.stark.beta c.stark.gamma c.stark.alpha) i =
          rowsAt (b.quotient c.stark.beta c.stark.gamma c.stark.alpha) i) := by
  have hO : b.opened c.stark = a.opened c.stark := (congrArg AlgPart.opened hrep).symm
  have h1 := congrArg AlgPart.inputRows hrep
  change ((inputMats pk a c.stark).map fun ms => (inputIdx pk.pub.sys.fri
      (claimShape (claimsOfRun pk.pub (srAt c) (a.opened c.stark))) c.indices ms).map
        (rowsAt ms)).toArray =
    ((inputMats pk b c.stark).map fun ms => (inputIdx pk.pub.sys.fri
      (claimShape (claimsOfRun pk.pub (srAt c) (b.opened c.stark))) c.indices ms).map
        (rowsAt ms)).toArray at h1
  rw [hO] at h1
  have h2 := congrArg Array.toList h1
  have g0 := congrArg (fun l => l[0]?) h2
  have g1 := congrArg (fun l => l[1]?) h2
  have g2 := congrArg (fun l => l[2]?) h2
  simp only [inputMats, List.map_append, List.map_cons, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at g0 g1 g2
  rw [inputIdx_congr _ _ _ hG.d1] at g0
  rw [inputIdx_congr _ _ _ hG.d2] at g1
  rw [inputIdx_congr _ _ _ hG.d3] at g2
  exact ⟨forall_of_map_eq g0, forall_of_map_eq g1, forall_of_map_eq g2⟩

/-- **The folding rows agree at the opened positions**: at every round `i` and every row a query
opens in round `i`, the frozen rounds of `a` and `b` have the same row. -/
def RoundRowsAgree (pk : ProvingKey) (a b : HidingAlg) (c : RunChal) : Prop :=
  ∀ i < (scheduleOfShape pk.pub.sys.fri
      (claimShape (claimsOfRun pk.pub (srAt c) (a.opened c.stark)))).length,
    ∀ j ∈ saltNodes 0 (Array.ofFn (n := pk.pub.sys.fri.numQueries) fun k =>
      c.indices.getD k.val 0 >>> cumLogArity (scheduleOfShape pk.pub.sys.fri
        (claimShape (claimsOfRun pk.pub (srAt c) (a.opened c.stark)))) (i + 1)),
      (frozenRound a c i).row j = (frozenRound b c i).row j

/-- **`OpenedAgree` from the opened rows**: the layout reproduces the algebraic part (so the
opened input rows agree) and the round rows agree at the opened positions. -/
theorem openedAgree_of_rows (pk : ProvingKey) (a b : HidingAlg) (c : RunChal)
    (hG : GenOk pk a b c (a.opened c.stark) nF H L)
    (hrep : algPartAt pk a c = algPartAt pk b c) (hround : RoundRowsAgree pk a b c) :
    OpenedAgree pk a b c nF H L := by
  intro pre hch hidx σ σ' hK
  obtain ⟨⟨sr, t1, t2, t3⟩, fo⟩ := pre
  dsimp only at hch hidx
  have hsh : claimShape (claimsOfRun pk.pub sr (a.opened c.stark)) =
      claimShape (claimsOfRun pk.pub (srAt c) (a.opened c.stark)) :=
    claimShape_claimsOfRun_ch pk.pub _ _ _ hch
  obtain ⟨r1, r2, r3⟩ := inputRows_of_algPart pk a b c hrep hG
  have ho : (frzAlg a b c).opened sr.ch = a.opened c.stark := rfl
  dsimp only [saltPartAt]
  rw [ho, hsh, hidx]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · have e1 := saltSalts_tape_eq a b c σ σ' hK b.stage1 ⟨0, by omega⟩ _
      (code_input a b c ⟨0, by omega⟩ _ _ (fun g j h => by simp [treeCode, h]) hG.d1 _ r1)
    have e2 := saltSalts_tape_eq a b c σ σ' hK (b.stage2 c.stark.beta c.stark.gamma)
      ⟨1, by omega⟩ _
      (code_input a b c ⟨1, by omega⟩ _ _ (fun g j h => by simp [treeCode, h]) hG.d2 _ r2)
    have e3 := saltSalts_tape_eq a b c σ σ' hK
      (b.quotient c.stark.beta c.stark.gamma c.stark.alpha) ⟨2, by omega⟩ _
      (code_input a b c ⟨2, by omega⟩ _ _ (fun g j h => by simp [treeCode, h]) hG.d3 _ r3)
    dsimp only [inputBatches, frzAlg, freezeAlg, saltsOf]
    rcases hp : pk.pub.sys.preprocessedCommit with _ | _ <;>
      simp only [List.map_append, List.map_cons, List.map_nil, e1, e2, e3]
  · congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have hfr : (frzAlg a b c).friRound sr.ch fo.1.sched (nthD fo.2 i (fo.1.rounds, [])).1.betas i =
        frozenRound b c i := rfl
    rw [hfr]
    by_cases hiF : i < nF
    · rw [saltsOf_fri hiF, saltsOf_fri hiF]
      exact saltSalts_tape_eq a b c σ σ' hK _ _ _
        (code_round a b c hiF _ (hG.dR i) (hround i hi'))
    · have h0 : ∀ τ : SaltRnd nF H L, (saltsOf τ).fri i = fun _ _ => default := fun τ => by
        simp [saltsOf, hiF]
      rw [h0, h0]

end Opened

end Cryptix.CertiFRI.Zk.WholeProof
