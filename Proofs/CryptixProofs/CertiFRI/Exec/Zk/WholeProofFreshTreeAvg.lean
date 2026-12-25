import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshTree

/-!
# Counted freshness of a salted commitment over the uniform salt table

`avg_nfP_saltedCommitTO_le`: **a salted commitment whose salt tape is one tape of the uniform salt
table repeats a query with probability at most `mmcsLs · (M / 2 ^ 128) + mmcsNn · (M / 2 ^ 256)`**
from a log with `l.length + mmcsQ ≤ M`, if the height groups of its matrices fit the table
(`DimsFit`). This is `avg_prob_notFresh_mmcs` with

* the leaf key `leafKeyS sep row s`, the leaf input of the bytes of `row` followed by the salt `s`
  (injective in `s`: the salt is the last sixteen bytes, `leafKeyS_injective`);
* the salt table flattened to `Fin ((nF + 3) * (H * L)) → Salt` (`flatRndEquiv`), the salt of node
  `(h, j)` of tape `t` at the position `rndPos t h j`, injective on the nodes the tree reads since
  those are inside the table;
* the tree `nodeFromTO` read as `mmcsNodeG` (`nfP_nodeFromTO`), its leaf keys agreeing with
  `mmcsLk` on the nodes it reads (`groupAt_saltedMs`, `tapeOf_eq`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Stark (saltGroups)
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## The flattened salt table -/

section Flat

variable {nF H L : ℕ}

/-- The position of coordinate `(k, h, j)` of the salt table. -/
def rndIdx (k : Fin (nF + 3)) (h : Fin H) (j : Fin L) : Fin ((nF + 3) * (H * L)) :=
  finProdFinEquiv (k, finProdFinEquiv (h, j))

/-- The salt table read by positions. -/
def flatRnd (σ : SaltRnd nF H L) : Fin ((nF + 3) * (H * L)) → Wire.Salt := fun p =>
  σ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).2

theorem flatRnd_rndIdx (σ : SaltRnd nF H L) (k : Fin (nF + 3)) (h : Fin H) (j : Fin L) :
    flatRnd σ (rndIdx k h j) = σ k h j := by
  simp [flatRnd, rndIdx]

/-- The salt table and its flattening. -/
def flatRndEquiv : SaltRnd nF H L ≃ (Fin ((nF + 3) * (H * L)) → Wire.Salt) where
  toFun := flatRnd
  invFun τ := fun k h j => τ (rndIdx k h j)
  left_inv σ := by
    funext k h j
    exact flatRnd_rndIdx σ k h j
  right_inv τ := by
    funext p
    simp only [flatRnd, rndIdx, Prod.mk.eta, Equiv.apply_symm_apply]

theorem rndIdx_injective {k k' : Fin (nF + 3)} {h h' : Fin H} {j j' : Fin L}
    (e : rndIdx k h j = rndIdx k' h' j') : k = k' ∧ h = h' ∧ j = j' := by
  unfold rndIdx at e
  have e1 := finProdFinEquiv.injective e
  simp only [Prod.mk.injEq] at e1
  have e2 := finProdFinEquiv.injective e1.2
  simp only [Prod.mk.injEq] at e2
  exact ⟨e1.1, e2.1, e2.2⟩

/-- The position of node `(h, j)` of tape `t`, inside the table when `h < H` and `j < L`. -/
def rndPos (hH : 0 < H) (hL : 0 < L) (t : Fin (nF + 3)) (h j : ℕ) : Fin ((nF + 3) * (H * L)) :=
  rndIdx t ⟨h % H, Nat.mod_lt _ hH⟩ ⟨j % L, Nat.mod_lt _ hL⟩

end Flat

/-! ## The leaf key -/

section Leaf

/-- The leaf input of the bytes of `row` followed by the salt `s`. -/
def leafKeyS (sep : DomainSep) (row : List Goldilocks) (s : Wire.Salt) : DomainSep.KeyedInput :=
  sep.leafInput (saltedEntriesBytes (row.map Sum.inl ++ [Sum.inr s]).toArray)

theorem leafKeyS_injective (sep : DomainSep) (row : List Goldilocks) :
    Function.Injective (leafKeyS sep row) := by
  intro s s' heq
  unfold leafKeyS at heq
  rw [saltedEntriesBytes_snoc, saltedEntriesBytes_snoc] at heq
  have hp : (saltedEntriesBytes (row.map Sum.inl).toArray ++ s.toBytes).data.toList =
      (saltedEntriesBytes (row.map Sum.inl).toArray ++ s'.toBytes).data.toList :=
    congrArg (fun k : DomainSep.KeyedInput => k.payload.data.toList) heq
  simp only [ByteArray.data_append, Array.toList_append] at hp
  have hsuf := (List.append_inj' hp (by
    rw [DomainSep.salt_toBytes_length, DomainSep.salt_toBytes_length])).2
  exact DomainSep.salt_toBytes_injective (ByteArray.ext (Array.toList_inj.mp hsuf))

end Leaf

/-! ## The averaged bound -/

section Avg

variable {nF H L : ℕ}

/-- **Counted freshness of a salted commitment over the uniform salt table.** -/
theorem avg_nfP_saltedCommitTO_le (sep : DomainSep) (ms : List (Matrix Goldilocks))
    (hne : ms ≠ []) (t : Fin (nF + 3)) (hH : 0 < H) (hL : 0 < L)
    (hfit : DimsFit H L (saltGroups (dimsOf ms).toList)) (M : ℕ) (l : Log ByteAns)
    (hl : l.length + mmcsQ (Merkle.hasHeight (dimsOf ms).toList)
      (Merkle.maxLogHeight (dimsOf ms).toList) 0 ≤ M) :
    avg (fun σ : SaltRnd nF H L =>
      nfP (saltedCommitTO sep saltedEntriesBytes ms (tapeOf (σ t))) l) ≤
      (mmcsLs (Merkle.hasHeight (dimsOf ms).toList) (Merkle.maxLogHeight (dimsOf ms).toList) 0 :
        ℝ) * ((M : ℝ) / Fintype.card Wire.Salt) +
      (mmcsNn (Merkle.hasHeight (dimsOf ms).toList) (Merkle.maxLogHeight (dimsOf ms).toList) 0 :
        ℝ) * ((M : ℝ) / Fintype.card Digest) := by
  set has := Merkle.hasHeight (dimsOf ms).toList with hhas
  set top := Merkle.maxLogHeight (dimsOf ms).toList with htop
  -- the rows of the tree, by position
  let r : Fin ((nF + 3) * (H * L)) → List Goldilocks := fun p =>
    Merkle.Tree.groupAt ms (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).1.val
      (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).2.val
  let pos := rndPos (nF := nF) hH hL t
  have hdims : (dimsOf ms).toList ≠ [] := by
    intro h0
    apply hne
    have := congrArg List.length h0
    simp [Merkle.dimsOf] at this
    exact this
  -- a node the tree reads is inside the table
  have hread : ∀ x, Reads has top 0 0 x →
      x.1 ≤ top ∧ has x.1 = true ∧ x.1 < H ∧ x.2 < L := by
    intro x hx
    obtain ⟨-, hle, hdiv, hx1⟩ := reads_bounds has hx
    have hhx : has x.1 = true := by
      rcases hx1 with hx1 | hx1
      · exact hx1
      · rw [hx1, Nat.zero_add]
        exact hasHeight_maxLogHeight_of_ne_nil hdims
    have hmem : x.1 ∈ saltGroups (dimsOf ms).toList :=
      mem_saltGroups.mpr ⟨by omega, hhx⟩
    obtain ⟨h1, h2⟩ := hfit x.1 hmem
    rw [Nat.sub_zero, Nat.div_eq_zero_iff] at hdiv
    have hx2 : x.2 < 2 ^ x.1 := by
      rcases hdiv with hdiv | hdiv
      · exact absurd hdiv (Nat.two_pow_pos _).ne'
      · exact hdiv
    exact ⟨by omega, hhx, h1, by omega⟩
  have hposEq : ∀ x (hx : Reads has top 0 0 x),
      pos x.1 x.2 = rndIdx t ⟨x.1, (hread x hx).2.2.1⟩ ⟨x.2, (hread x hx).2.2.2⟩ := by
    intro x hx
    obtain ⟨-, -, h1, h2⟩ := hread x hx
    simp only [pos, rndPos, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hpos : ∀ x y, Reads has top 0 0 x → Reads has top 0 0 y →
      pos x.1 x.2 = pos y.1 y.2 → x = y := by
    intro x y hx hy e
    rw [hposEq x hx, hposEq y hy] at e
    obtain ⟨-, e2, e3⟩ := rndIdx_injective e
    exact Prod.ext (congrArg Fin.val e2) (congrArg Fin.val e3)
  -- the tree as `mmcsNodeG` with the leaf keys of `mmcsLk`
  have htree : ∀ σ : SaltRnd nF H L,
      nfP (saltedCommitTO sep saltedEntriesBytes ms (tapeOf (σ t))) l =
        prob (fun _ l' => l'.length ≠ l.length + mmcsQ has top 0)
          (mmcsNodeG has (mmcsLk (leafKeyS sep) pos r (flatRnd σ))
            (fun a b => sep.nodeInput a b) top 0 0) l := by
    intro σ
    unfold saltedCommitTO
    rw [nfP_nodeFromTO]
    have hh : hasOf (saltedMats ms (tapeOf (σ t))) = has := by
      funext h
      rw [hhas, Merkle.hasHeight_dimsOf]
      exact any_saltedMs ms (tapeOf (σ t)) h
    have ht : Merkle.maxLogHeight (dimsOf (saltedMats ms (tapeOf (σ t)))).toList = top :=
      maxLogHeight_saltedMats ms (tapeOf (σ t))
    rw [hh, ht]
    congr 1
    refine mmcsNodeG_congr has _ top 0 0 fun x hx => ?_
    obtain ⟨hle, hhx, h1, h2⟩ := hread x hx
    have hany : (ms.any fun M => M.logHeight = x.1) = true := by
      rw [← Merkle.hasHeight_dimsOf]
      exact hhx
    unfold lkOf mmcsLk
    have hg : Merkle.Tree.groupAt (saltedMats ms (tapeOf (σ t))) x.1 x.2 =
        (Merkle.Tree.groupAt ms x.1 x.2).map Sum.inl ++ [Sum.inr (tapeOf (σ t) x.1 x.2)] :=
      groupAt_saltedMs ms (tapeOf (σ t)) hany hle x.2
    rw [hg, hposEq x hx, flatRnd_rndIdx, tapeOf_eq (σ t) h1 h2]
    simp only [leafKeyS, r, rndIdx, Equiv.symm_apply_apply]
  simp only [htree]
  exact (avg_equiv flatRndEquiv (fun τ =>
    prob (fun _ l' => l'.length ≠ l.length + mmcsQ has top 0)
      (mmcsNodeG has (mmcsLk (leafKeyS sep) pos r τ) (fun a b => sep.nodeInput a b) top 0 0)
        l)).trans_le
    (avg_prob_notFresh_mmcs (leafKeyS sep) (leafKeyS_injective sep)
      (fun a b => sep.nodeInput a b) (fun a b a' b' e => (DomainSep.nodeInput_injective sep e).1)
      has pos r M top 0 0 hpos l hl)

end Avg

end Cryptix.CertiFRI.Zk.WholeProof
