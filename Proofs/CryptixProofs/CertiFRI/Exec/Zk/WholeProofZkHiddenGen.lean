import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkHiddenFreeze
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkHiddenFour
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoHiddenLeaf
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoSkelProver
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshFriPhase

/-!
# Frozen provers on two salt tables have the same skeleton up to leaves

Two frozen algebraic parts `y₁ = freezeAlg x₁ c₀ A₀ O₀ F₀`, `y₂ = freezeAlg x₂ c₀ A₀ O₀ F₀`
commit to fixed matrices and absorb the same values. Run on the salt tables `σ₁`, `σ₂`, the
memoized provers query, position by position, equal keys or the leaves of one coordinate
`k = (t, h, j)` of the two tables (`KeyR`, an instance of `GenRel`): the leaf input of the bytes
`treeCode xᵢ c₀ k` of the unsalted rows at `k`, followed by the salt `σᵢ` at `k`.

* Tree level: two trees over matrices of equal dimensions whose leaf keys at every position
  inside the tree are related have the same skeleton with equal results (`skelK_nodeFromTO`,
  `skelK_nodeMO`, `skelK_prunedProofMO`, `skelK_saltedCommitTO`, `skelK_hidingProofMO`); for
  salted trees fitting the table the leaf keys are related by `KeyR` (`leafOk_genRel`).
* Prover level: the challenge prefixes have the same skeleton with equal results
  (`skelG_chalPrefixMO`); after a common prefix the openings have the same skeleton, and the
  proofs carry the salts of each table at the opened positions and are equal when these salts
  and their algebraic parts are (`skelG_restMO`, `ResG`).
* `gen_progRun`: fresh programmed runs on a common stream give related proofs and logs that
  extend pairwise by `GenE` entries.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)
open Cryptix.CertiFRI.Exec

/-! ## Trees with related leaves -/

section Tree

/-- The leaf keys of the trees over `ms₁` and `ms₂` at every position inside the trees, at a
height some matrix has, are `Rk`-related. -/
def LeafOk {R : Type} (Rk : DomainSep.KeyedInput → DomainSep.KeyedInput → Prop)
    (sep : DomainSep) (enc : Array R → ByteArray) (ms₁ ms₂ : List (Matrix R)) : Prop :=
  ∀ h j, h ≤ Merkle.maxLogHeight (dimsOf ms₁).toList → j < 2 ^ h →
    (ms₁.any fun M => M.logHeight = h) = true →
    Rk (sep.leafInput (enc (Merkle.Tree.groupAt ms₁ h j).toArray))
      (sep.leafInput (enc (Merkle.Tree.groupAt ms₂ h j).toArray))

theorem leafOk_refl {R : Type} {Rk : DomainSep.KeyedInput → DomainSep.KeyedInput → Prop}
    (hR : ∀ x, Rk x x) (sep : DomainSep) (enc : Array R → ByteArray) (ms : List (Matrix R)) :
    LeafOk Rk sep enc ms ms :=
  fun _ _ _ _ _ => hR _

theorem groupAt_of_any_false {R : Type} {ms : List (Matrix R)} {h : ℕ}
    (ha : (ms.any fun M => M.logHeight = h) = false) (j : ℕ) :
    Merkle.Tree.groupAt ms h j = [] := by
  unfold Merkle.Tree.groupAt
  rw [List.filter_eq_nil_iff.mpr fun M hM => List.any_eq_false.mp ha M hM]
  rfl

variable {Rk : DomainSep.KeyedInput → DomainSep.KeyedInput → Prop} (hR : ∀ x, Rk x x)
  (sep : DomainSep) {R : Type} (enc : Array R → ByteArray)

theorem skel_mapO_eq_mem {α β : Type} {f₁ f₂ : α → OracleComp ByteAns β} :
    ∀ {l : List α}, (∀ a ∈ l, Skel Rk (· = ·) (f₁ a) (f₂ a)) →
      Skel Rk (· = ·) (mapO f₁ l) (mapO f₂ l)
  | [], _ => skel_pure rfl
  | a :: _, hf => (hf a List.mem_cons_self).bind fun b b' hb => by
      subst hb
      exact (skel_mapO_eq_mem fun c hc => hf c (List.mem_cons_of_mem a hc)).bind
        fun bs bs' hbs => by
          subst hbs
          exact skel_pure rfl

include hR in
theorem skelK_compressO (a b : Digest) :
    Skel Rk (· = ·) (compressO sep a b) (compressO sep a b) :=
  skel_query (hR _)

variable {ms₁ ms₂ : List (Matrix R)} (hd : dimsOf ms₁ = dimsOf ms₂)
  (hL : LeafOk Rk sep enc ms₁ ms₂)
include hR hd hL

theorem skelK_hashLeaf {h j : ℕ} (hh : h ≤ Merkle.maxLogHeight (dimsOf ms₁).toList)
    (hj : j < 2 ^ h) :
    Skel Rk (· = ·) (hashRowsO sep enc (Merkle.Tree.groupAt ms₁ h j).toArray)
      (hashRowsO sep enc (Merkle.Tree.groupAt ms₂ h j).toArray) := by
  cases ha : (ms₁.any fun M => M.logHeight = h)
  · have ha₂ : (ms₂.any fun M => M.logHeight = h) = false := by
      rw [← any_logHeight_eq_of_dims hd h]
      exact ha
    rw [groupAt_of_any_false ha, groupAt_of_any_false ha₂]
    exact skel_query (hR _)
  · exact skel_query (hL h j hh hj ha)

theorem skelK_injectAtO {h j : ℕ} (hh : h ≤ Merkle.maxLogHeight (dimsOf ms₁).toList)
    (hj : j < 2 ^ h) (d : Digest) :
    Skel Rk (· = ·) (injectAtO sep enc ms₁ h j d) (injectAtO sep enc ms₂ h j d) := by
  unfold injectAtO
  rw [← any_logHeight_eq_of_dims hd h]
  split
  · exact (skelK_hashLeaf hR sep enc hd hL hh hj).bind fun a b hab => by
      subst hab
      exact skelK_compressO hR sep d a
  · exact skel_pure rfl

theorem skelK_nodeFromTO : ∀ dist h j, dist + h = Merkle.maxLogHeight (dimsOf ms₁).toList →
    j < 2 ^ h →
    Skel Rk (· = ·) (nodeFromTO sep enc ms₁ dist h j) (nodeFromTO sep enc ms₂ dist h j)
  | 0, h, j, ht, hj => (skelK_hashLeaf hR sep enc hd hL (by omega) hj).bind fun a b hab => by
      subst hab
      exact skel_pure rfl
  | dist + 1, h, j, ht, hj => by
    have h0 : 2 * j < 2 ^ (h + 1) := by rw [pow_succ]; omega
    have h1 : 2 * j + 1 < 2 ^ (h + 1) := by rw [pow_succ]; omega
    exact (skelK_nodeFromTO dist (h + 1) (2 * j) (by omega) h0).bind fun a a' ha => by
      subst ha
      exact (skelK_nodeFromTO dist (h + 1) (2 * j + 1) (by omega) h1).bind fun b b' hb => by
        subst hb
        exact (skelK_compressO hR sep a.1 b.1).bind fun c c' hc => by
          subst hc
          exact (skelK_injectAtO hR sep enc hd hL (by omega) hj c).bind fun e e' he => by
            subst he
            exact skel_pure rfl

theorem skelK_nodeFromO : ∀ dist h j, dist + h = Merkle.maxLogHeight (dimsOf ms₁).toList →
    j < 2 ^ h →
    Skel Rk (· = ·) (nodeFromO sep enc ms₁ dist h j) (nodeFromO sep enc ms₂ dist h j)
  | 0, _, _, ht, hj => skelK_hashLeaf hR sep enc hd hL (by omega) hj
  | dist + 1, h, j, ht, hj => by
    have h0 : 2 * j < 2 ^ (h + 1) := by rw [pow_succ]; omega
    have h1 : 2 * j + 1 < 2 ^ (h + 1) := by rw [pow_succ]; omega
    exact (skelK_nodeFromO dist (h + 1) (2 * j) (by omega) h0).bind fun a a' ha => by
      subst ha
      exact (skelK_nodeFromO dist (h + 1) (2 * j + 1) (by omega) h1).bind fun b b' hb => by
        subst hb
        exact (skelK_compressO hR sep a b).bind fun c c' hc => by
          subst hc
          exact skelK_injectAtO hR sep enc hd hL (by omega) hj c

theorem skelK_nodeMO (t : NodeTable) {h j : ℕ}
    (hh : h ≤ Merkle.maxLogHeight (dimsOf ms₁).toList) (hj : j < 2 ^ h) :
    Skel Rk (· = ·) (nodeMO sep enc ms₁ t h j) (nodeMO sep enc ms₂ t h j) := by
  unfold nodeMO
  cases findNode t (h, j) with
  | some d => exact skel_pure rfl
  | none =>
    unfold nodeO
    rw [← hd]
    exact skelK_nodeFromO hR sep enc hd hL _ h j (by omega) hj

end Tree

/-! ## Salted trees -/

section Salted

variable {Rk : DomainSep.KeyedInput → DomainSep.KeyedInput → Prop} (hR : ∀ x, Rk x x)
  (sep : DomainSep) {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)

theorem dimsOf_saltedMats_eq₂ {ms₁ ms₂ : List (Matrix T)} (hd : dimsOf ms₁ = dimsOf ms₂)
    (tp₁ tp₂ : SaltTape) : dimsOf (saltedMats ms₁ tp₁) = dimsOf (saltedMats ms₂ tp₂) := by
  rw [dimsOf_saltedMats, dimsOf_saltedMats, hd]

include hR in
theorem skelK_prunedProofMO {ms₁ ms₂ : List (Matrix (T ⊕ Wire.Salt))}
    (hd : dimsOf ms₁ = dimsOf ms₂) (hL : LeafOk Rk sep enc ms₁ ms₂) (t : NodeTable)
    (idx : Array ℕ) (hidx : ∀ i ∈ idx, i < 2 ^ Merkle.maxLogHeight (dimsOf ms₁).toList) :
    Skel Rk (· = ·) (prunedProofMO sep enc ms₁ t idx) (prunedProofMO sep enc ms₂ t idx) := by
  unfold prunedProofMO
  rw [← hd]
  refine (skel_mapO_eq_mem fun p hp => ?_).bind fun a b hab => by
    subst hab
    exact skel_pure rfl
  obtain ⟨h1, h2⟩ := siblingPositions_range _ (frontierOf idx)
    (fun j hj => hidx j (mem_frontierOf hj)) p hp
  exact skelK_nodeMO hR sep enc hd hL t h1 h2

variable {ms₁ ms₂ : List (Matrix T)} (hd : dimsOf ms₁ = dimsOf ms₂) {tp₁ tp₂ : SaltTape}
  (hL : LeafOk Rk sep enc (saltedMats ms₁ tp₁) (saltedMats ms₂ tp₂))
include hR hd hL

theorem skelK_saltedCommitTO :
    Skel Rk (· = ·) (saltedCommitTO sep enc ms₁ tp₁) (saltedCommitTO sep enc ms₂ tp₂) := by
  have hds := dimsOf_saltedMats_eq₂ hd tp₁ tp₂
  unfold saltedCommitTO
  rw [← hds]
  exact skelK_nodeFromTO hR sep enc hds hL _ 0 0 (by omega) (Nat.two_pow_pos 0)

/-- **Openings of two salted trees with related leaves** have equal pruned paths; each carries
the salts of its tape at the opened positions. -/
theorem skelK_hidingProofMO (t : NodeTable) (idx : Array ℕ)
    (hidx : ∀ i ∈ idx, i < 2 ^ Merkle.maxLogHeight (dimsOf ms₁).toList) :
    Skel Rk (fun a b : HidingMultiProof Wire.Salt (PrunedPaths Digest) =>
        a.pruned = b.pruned ∧ a.salts = saltSalts ms₁ tp₁ idx ∧ b.salts = saltSalts ms₂ tp₂ idx)
      (hidingProofMO sep enc ms₁ tp₁ t idx) (hidingProofMO sep enc ms₂ tp₂ t idx) := by
  unfold hidingProofMO
  refine (skelK_prunedProofMO hR sep enc (dimsOf_saltedMats_eq₂ hd tp₁ tp₂) hL t idx ?_).bind
    fun a b hab => skel_pure ⟨hab, rfl, rfl⟩
  rw [maxLogHeight_saltedMats]
  exact hidx

end Salted

/-! ## Leaves at the coordinates of the salt table -/

section Coord

variable {nF H L : ℕ}

/-- The leaf input of the bytes `e` of unsalted rows followed by the salt `s`. -/
def saltLeafKey (e : ByteArray) (s : Wire.Salt) : DomainSep.KeyedInput :=
  DomainSep.v6ZkSingle.leafInput (e ++ s.toBytes)

/-- **Salted trees fitting the table have related leaves**: a leaf of tape `t` at position
`(h, j)` is the leaf of the coordinate `(t, h, j)`, with the rows `eᵢ` and the salt `σᵢ` there. -/
theorem leafOk_genRel {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (hsnoc : ∀ (xs : List (T ⊕ Wire.Salt)) (s : Wire.Salt),
      enc (xs ++ [Sum.inr s]).toArray = enc xs.toArray ++ s.toBytes)
    {ms₁ ms₂ : List (Matrix T)} (hd : dimsOf ms₁ = dimsOf ms₂) (σ₁ σ₂ : SaltRnd nF H L)
    (t : Fin (nF + 3)) {e₁ e₂ : SaltCoord nF H L → ByteArray}
    (he₁ : ∀ (h : Fin H) (j : Fin L),
      e₁ (t, h, j) = enc ((Merkle.Tree.groupAt ms₁ h j).map Sum.inl).toArray)
    (he₂ : ∀ (h : Fin H) (j : Fin L),
      e₂ (t, h, j) = enc ((Merkle.Tree.groupAt ms₂ h j).map Sum.inl).toArray)
    (hfit : DimsFit H L (saltGroups (dimsOf ms₁).toList)) :
    LeafOk (GenRel saltLeafKey e₁ e₂ (saltAt σ₁) (saltAt σ₂)) .v6ZkSingle enc
      (saltedMats ms₁ (tapeOf (σ₁ t))) (saltedMats ms₂ (tapeOf (σ₂ t))) := by
  intro h j hh hj ha
  rw [maxLogHeight_saltedMats] at hh
  have ha₁ : (ms₁.any fun M => M.logHeight = h) = true :=
    (any_saltedMs ms₁ (tapeOf (σ₁ t)) h).symm.trans ha
  have ha₂ : (ms₂.any fun M => M.logHeight = h) = true :=
    (any_logHeight_eq_of_dims hd h).symm.trans ha₁
  have hh₂ : h ≤ Merkle.maxLogHeight (dimsOf ms₂).toList := by
    rw [← hd]
    exact hh
  have hmem : h ∈ saltGroups (dimsOf ms₁).toList :=
    Cryptix.CertiFRI.Oracle.mem_saltGroups.mpr ⟨hh, by rw [Merkle.hasHeight_dimsOf]; exact ha₁⟩
  obtain ⟨hH, hLh⟩ := hfit h hmem
  have hjL : j < L := by omega
  unfold GenRel
  refine Or.inr ⟨(t, ⟨h, hH⟩, ⟨j, hjL⟩), ?_, ?_⟩
  · have hg : Merkle.Tree.groupAt (saltedMats ms₁ (tapeOf (σ₁ t))) h j =
        (Merkle.Tree.groupAt ms₁ h j).map Sum.inl ++ [Sum.inr (tapeOf (σ₁ t) h j)] :=
      groupAt_saltedMs ms₁ (tapeOf (σ₁ t)) ha₁ hh j
    rw [hg, hsnoc, tapeOf_eq (σ₁ t) hH hjL, he₁]
    rfl
  · have hg : Merkle.Tree.groupAt (saltedMats ms₂ (tapeOf (σ₂ t))) h j =
        (Merkle.Tree.groupAt ms₂ h j).map Sum.inl ++ [Sum.inr (tapeOf (σ₂ t) h j)] :=
      groupAt_saltedMs ms₂ (tapeOf (σ₂ t)) ha₂ hh₂ j
    rw [hg, hsnoc, tapeOf_eq (σ₂ t) hH hjL, he₂]
    rfl

/-- The matrix of folding round `i` of `x` frozen at `c₀`. -/
def frozenRound (x : HidingAlg) (c₀ : RunChal) (i : ℕ) : Matrix Ext :=
  x.friRound c₀.stark c₀.sched (betasBefore c₀.betas i) i

/-- The bytes of the unsalted rows of `x` frozen at `c₀` at the coordinate `k`: tapes `0, 1, 2`
are the stage-1, stage-2 and quotient trees, tape `i + 3` the tree of folding round `i`. -/
def treeCode (x : HidingAlg) (c₀ : RunChal) (k : SaltCoord nF H L) : ByteArray :=
  if k.1.val = 0 then
    saltedEntriesBytes ((Merkle.Tree.groupAt x.stage1 k.2.1 k.2.2).map Sum.inl).toArray
  else if k.1.val = 1 then
    saltedEntriesBytes ((Merkle.Tree.groupAt (x.stage2 c₀.stark.beta c₀.stark.gamma)
      k.2.1 k.2.2).map Sum.inl).toArray
  else if k.1.val = 2 then
    saltedEntriesBytes ((Merkle.Tree.groupAt
      (x.quotient c₀.stark.beta c₀.stark.gamma c₀.stark.alpha) k.2.1 k.2.2).map Sum.inl).toArray
  else
    saltedExt3EntriesBytes ((Merkle.Tree.groupAt [frozenRound x c₀ (k.1.val - 3)]
      k.2.1 k.2.2).map Sum.inl).toArray

/-- Equal keys, or the leaves of the frozen trees of `x₁`, `x₂` at one coordinate, with the
salts of `σ₁`, `σ₂` there. -/
def KeyR (x₁ x₂ : HidingAlg) (c₀ : RunChal) (σ₁ σ₂ : SaltRnd nF H L) :
    DomainSep.KeyedInput → DomainSep.KeyedInput → Prop :=
  GenRel saltLeafKey (treeCode x₁ c₀) (treeCode x₂ c₀) (saltAt σ₁) (saltAt σ₂)

theorem keyR_refl (x₁ x₂ : HidingAlg) (c₀ : RunChal) (σ₁ σ₂ : SaltRnd nF H L)
    (x : DomainSep.KeyedInput) : KeyR x₁ x₂ c₀ σ₁ σ₂ x x :=
  Or.inl rfl

variable (x₁ x₂ : HidingAlg) (c₀ : RunChal) (σ₁ σ₂ : SaltRnd nF H L)

theorem leafOk_stage1 (hd : dimsOf x₁.stage1 = dimsOf x₂.stage1)
    (hfit : DimsFit H L (saltGroups (dimsOf x₁.stage1).toList)) :
    LeafOk (KeyR x₁ x₂ c₀ σ₁ σ₂) .v6ZkSingle saltedEntriesBytes
      (saltedMats x₁.stage1 (saltsOf σ₁).stage1) (saltedMats x₂.stage1 (saltsOf σ₂).stage1) :=
  leafOk_genRel saltedEntriesBytes saltedEntriesBytes_snoc hd σ₁ σ₂ ⟨0, by omega⟩
    (fun _ _ => by simp [treeCode]) (fun _ _ => by simp [treeCode]) hfit

theorem leafOk_stage2
    (hd : dimsOf (x₁.stage2 c₀.stark.beta c₀.stark.gamma) =
      dimsOf (x₂.stage2 c₀.stark.beta c₀.stark.gamma))
    (hfit : DimsFit H L (saltGroups (dimsOf (x₁.stage2 c₀.stark.beta c₀.stark.gamma)).toList)) :
    LeafOk (KeyR x₁ x₂ c₀ σ₁ σ₂) .v6ZkSingle saltedEntriesBytes
      (saltedMats (x₁.stage2 c₀.stark.beta c₀.stark.gamma) (saltsOf σ₁).stage2)
      (saltedMats (x₂.stage2 c₀.stark.beta c₀.stark.gamma) (saltsOf σ₂).stage2) :=
  leafOk_genRel saltedEntriesBytes saltedEntriesBytes_snoc hd σ₁ σ₂ ⟨1, by omega⟩
    (fun _ _ => by simp [treeCode]) (fun _ _ => by simp [treeCode]) hfit

theorem leafOk_quotient
    (hd : dimsOf (x₁.quotient c₀.stark.beta c₀.stark.gamma c₀.stark.alpha) =
      dimsOf (x₂.quotient c₀.stark.beta c₀.stark.gamma c₀.stark.alpha))
    (hfit : DimsFit H L (saltGroups
      (dimsOf (x₁.quotient c₀.stark.beta c₀.stark.gamma c₀.stark.alpha)).toList)) :
    LeafOk (KeyR x₁ x₂ c₀ σ₁ σ₂) .v6ZkSingle saltedEntriesBytes
      (saltedMats (x₁.quotient c₀.stark.beta c₀.stark.gamma c₀.stark.alpha) (saltsOf σ₁).quotient)
      (saltedMats (x₂.quotient c₀.stark.beta c₀.stark.gamma c₀.stark.alpha)
        (saltsOf σ₂).quotient) :=
  leafOk_genRel saltedEntriesBytes saltedEntriesBytes_snoc hd σ₁ σ₂ ⟨2, by omega⟩
    (fun _ _ => by simp [treeCode]) (fun _ _ => by simp [treeCode]) hfit

theorem saltsOf_fri {σ : SaltRnd nF H L} {i : ℕ} (hi : i < nF) :
    (saltsOf σ).fri i = tapeOf (σ ⟨i + 3, by omega⟩) := by
  simp [saltsOf, hi]

theorem leafOk_round {i : ℕ} (hi : i < nF)
    (hd : dimsOf [frozenRound x₁ c₀ i] = dimsOf [frozenRound x₂ c₀ i])
    (hfit : DimsFit H L (saltGroups (dimsOf [frozenRound x₁ c₀ i]).toList)) :
    LeafOk (KeyR x₁ x₂ c₀ σ₁ σ₂) .v6ZkSingle saltedExt3EntriesBytes
      (saltedMats [frozenRound x₁ c₀ i] ((saltsOf σ₁).fri i))
      (saltedMats [frozenRound x₂ c₀ i] ((saltsOf σ₂).fri i)) := by
  rw [saltsOf_fri hi, saltsOf_fri hi]
  exact leafOk_genRel saltedExt3EntriesBytes saltedExt3EntriesBytes_snoc hd σ₁ σ₂
    ⟨i + 3, by omega⟩ (fun _ _ => by simp [treeCode]) (fun _ _ => by simp [treeCode]) hfit

end Coord

/-! ## Lists of computations and openings -/

section Lists

variable {Rk : DomainSep.KeyedInput → DomainSep.KeyedInput → Prop}

/-- `mapO` over related lists, with the value `gᵢ` of every result that of its input. -/
theorem skel_mapO_val {α₁ α₂ β₁ β₂ γ : Type} {P : α₁ → α₂ → Prop} {Res : β₁ → β₂ → Prop}
    {f₁ : α₁ → OracleComp ByteAns β₁} {f₂ : α₂ → OracleComp ByteAns β₂} {g₁ : β₁ → γ}
    {g₂ : β₂ → γ} {v₁ : α₁ → γ} {v₂ : α₂ → γ}
    (hf : ∀ a b, P a b →
      Skel Rk (fun x y => Res x y ∧ g₁ x = v₁ a ∧ g₂ y = v₂ b) (f₁ a) (f₂ b)) :
    ∀ {l₁ : List α₁} {l₂ : List α₂}, List.Forall₂ P l₁ l₂ →
      Skel Rk (fun xs ys => List.Forall₂ Res xs ys ∧ xs.map g₁ = l₁.map v₁ ∧
        ys.map g₂ = l₂.map v₂) (mapO f₁ l₁) (mapO f₂ l₂)
  | _, _, .nil => skel_pure ⟨.nil, rfl, rfl⟩
  | _, _, .cons h hs => (hf _ _ h).bind fun _ _ hxy => (skel_mapO_val hf hs).bind
      fun _ _ hxs => skel_pure ⟨.cons hxy.1 hxs.1,
        by rw [List.map_cons, List.map_cons, hxy.2.1, hxs.2.1],
        by rw [List.map_cons, List.map_cons, hxy.2.2, hxs.2.2]⟩

theorem forall₂_and_of_map_eq {α β γ : Type} {P : α → β → Prop} {g₁ : α → γ} {g₂ : β → γ} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys → xs.map g₁ = ys.map g₂ →
      List.Forall₂ (fun x y => P x y ∧ g₁ x = g₂ y) xs ys
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hm => by
    simp only [List.map_cons, List.cons.injEq] at hm
    exact .cons ⟨h, hm.1⟩ (forall₂_and_of_map_eq hs hm.2)

theorem hidingMultiProof_ext {S P : Type} {a b : HidingMultiProof S P} (h1 : a.salts = b.salts)
    (h2 : a.pruned = b.pruned) : a = b := by
  obtain ⟨s, p⟩ := a
  obtain ⟨s', p'⟩ := b
  dsimp only at h1 h2
  subst h1 h2
  rfl

/-- Two input batches of equal dimensions with related leaves, on the same table, at most
`logMaxHeight` high. -/
def PairG (Rk : DomainSep.KeyedInput → DomainSep.KeyedInput → Prop) (params : FriParams)
    (shape : ClaimShape) (e₁ e₂ : (List (Matrix Goldilocks) × SaltTape) × NodeTable) : Prop :=
  dimsOf e₁.1.1 = dimsOf e₂.1.1 ∧ e₁.2 = e₂.2 ∧
    LeafOk Rk .v6ZkSingle saltedEntriesBytes (saltedMats e₁.1.1 e₁.1.2)
      (saltedMats e₂.1.1 e₂.1.2) ∧
    Merkle.maxLogHeight (dimsOf e₁.1.1).toList ≤ logMaxHeight params.logBlowup shape

/-- **Openings of input batches with related leaves** have equal pruned paths and the salts of
their tapes at the opened positions. -/
theorem skelG_inputOpeningMO (hR : ∀ x, Rk x x) (params : FriParams) (shape : ClaimShape)
    (idx : Array ℕ) (hidx : ∀ i ∈ idx, i < 2 ^ logMaxHeight params.logBlowup shape)
    {e₁ e₂ : (List (Matrix Goldilocks) × SaltTape) × NodeTable}
    (he : PairG Rk params shape e₁ e₂) :
    Skel Rk (fun o₁ o₂ : BatchOpening Goldilocks Wire.HidingPaths =>
        o₁.openingProof.pruned = o₂.openingProof.pruned ∧
        o₁.openingProof.salts = saltSalts e₁.1.1 e₁.1.2 (inputIdx params shape idx e₁.1.1) ∧
        o₂.openingProof.salts = saltSalts e₂.1.1 e₂.1.2 (inputIdx params shape idx e₂.1.1))
      (inputOpeningMO params shape idx e₁.1 e₁.2) (inputOpeningMO params shape idx e₂.1 e₂.2) := by
  obtain ⟨⟨ms, tp⟩, t⟩ := e₁
  obtain ⟨⟨ms', tp'⟩, t'⟩ := e₂
  obtain ⟨hd, ht, hL, hH⟩ := he
  dsimp only at hd ht hL hH ⊢
  subst ht
  unfold inputOpeningMO
  rw [← inputIdx_congr params shape idx hd]
  exact (skelK_hidingProofMO hR _ _ hd hL t _ (lt_of_mem_inputIdx hidx hH)).bind
    fun _ _ hab => skel_pure ⟨hab.1, hab.2.1, hab.2.2⟩

end Lists

/-! ## The frozen provers -/

section Prover

variable {nF H L : ℕ}

/-- **The premises on two algebraic parts frozen at `c₀`** with the opened values `O₀`: their
trees have equal dimensions and fit the salt table, there are at most `nF` folding rounds, and
the input batches and the rounds are tall enough for the query indices. -/
structure GenOk (pk : ProvingKey) (x₁ x₂ : HidingAlg) (c₀ : RunChal) (O₀ : Opened)
    (nF H L : ℕ) : Prop where
  d1 : dimsOf x₁.stage1 = dimsOf x₂.stage1
  d2 : dimsOf (x₁.stage2 c₀.stark.beta c₀.stark.gamma) =
    dimsOf (x₂.stage2 c₀.stark.beta c₀.stark.gamma)
  d3 : dimsOf (x₁.quotient c₀.stark.beta c₀.stark.gamma c₀.stark.alpha) =
    dimsOf (x₂.quotient c₀.stark.beta c₀.stark.gamma c₀.stark.alpha)
  dR : ∀ i, dimsOf [frozenRound x₁ c₀ i] = dimsOf [frozenRound x₂ c₀ i]
  f1 : DimsFit H L (saltGroups (dimsOf x₁.stage1).toList)
  f2 : DimsFit H L (saltGroups (dimsOf (x₁.stage2 c₀.stark.beta c₀.stark.gamma)).toList)
  f3 : DimsFit H L
    (saltGroups (dimsOf (x₁.quotient c₀.stark.beta c₀.stark.gamma c₀.stark.alpha)).toList)
  fR : ∀ i < nF, DimsFit H L (saltGroups (dimsOf [frozenRound x₁ c₀ i]).toList)
  nR : ∀ sr : StarkRun,
    (scheduleOfShape pk.pub.sys.fri (claimShape (claimsOfRun pk.pub sr O₀))).length ≤ nF
  hIn : ∀ sr : StarkRun,
    Merkle.maxLogHeight (dimsOf x₁.stage1).toList ≤
        logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (claimsOfRun pk.pub sr O₀)) ∧
      Merkle.maxLogHeight (dimsOf (x₁.stage2 c₀.stark.beta c₀.stark.gamma)).toList ≤
        logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (claimsOfRun pk.pub sr O₀)) ∧
      Merkle.maxLogHeight
          (dimsOf (x₁.quotient c₀.stark.beta c₀.stark.gamma c₀.stark.alpha)).toList ≤
        logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (claimsOfRun pk.pub sr O₀)) ∧
      Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤
        logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (claimsOfRun pk.pub sr O₀))
  hRd : ∀ (sr : StarkRun) i,
    i < (scheduleOfShape pk.pub.sys.fri (claimShape (claimsOfRun pk.pub sr O₀))).length →
    logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (claimsOfRun pk.pub sr O₀)) ≤
      Merkle.maxLogHeight (dimsOf [frozenRound x₁ c₀ i]).toList +
        cumLogArity (scheduleOfShape pk.pub.sys.fri (claimShape (claimsOfRun pk.pub sr O₀)))
          (i + 1)

/-- The prover after its challenge prefix: the openings and the proof. -/
def restMO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts) (fx : NodeTable)
    (pre : (StarkRun × NodeTable × NodeTable × NodeTable) ×
      (FriRun × List (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable))) :
    OracleComp ByteAns Wire.ZkShardProof :=
  let st := pre.1
  let fo := pre.2
  let sr := st.1
  let op := alg.opened sr.ch
  let cl := claimsOfRun pk.pub sr op
  let params := pk.pub.sys.fri
  let shape := claimShape cl
  let arities := scheduleOfShape params shape
  (mapO (fun e => inputOpeningMO params shape fo.1.indices e.1 e.2)
    (inputPairs pk alg salts sr.ch st.2.1 st.2.2.1 st.2.2.2 fx)).bind fun ins =>
  (mapO (fun i => roundOpeningMO params.numQueries arities salts fo.1.indices
      (alg.friRound sr.ch fo.1.sched (nthD fo.2 i (fo.1.rounds, [])).1.betas i) i
      (nthD fo.2 i (fo.1.rounds, [])).2)
    (List.range arities.length)).bind fun rounds =>
  .pure (shardWith pk.pub sr op
    { commitPhaseCommits := fo.1.rounds.commits
      commitPowWitnesses := fo.1.rounds.witnesses
      inputOpenings := ins.toArray
      commitPhaseOpenings := rounds.toArray
      finalPoly := fo.1.finalPoly
      queryPowWitness := fo.1.queryWitness })

theorem proofMO_eq_bind_restMO (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (cl : Claims) (fuel : ℕ) (fx : NodeTable) :
    hidingSingleProofMOWith pk alg salts cl fuel fx =
      (chalPrefixMO alg salts pk cl fuel).bind (restMO pk alg salts fx) := by
  unfold hidingSingleProofMOWith chalPrefixMO
  rw [OracleComp.bind_assoc]
  refine congrArg _ (funext fun st => ?_)
  rw [OracleComp.bind_assoc]
  rfl

/-- The salts a proof opens: those of its input openings and of its round openings. -/
def saltPartOf (p : Wire.ZkShardProof) :
    Array (Array (Array Wire.Salt)) × Array (Array (Array Wire.Salt)) :=
  (p.openingProof.inputOpenings.map (·.openingProof.salts),
    p.openingProof.commitPhaseOpenings.map (·.openingProof.salts))

/-- The salts the prover on `alg` and `salts` opens after the challenge prefix `pre`. -/
def saltPartAt (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (pre : (StarkRun × NodeTable × NodeTable × NodeTable) ×
      (FriRun × List (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable))) :
    Array (Array (Array Wire.Salt)) × Array (Array (Array Wire.Salt)) :=
  let sr := pre.1.1
  let fo := pre.2
  let params := pk.pub.sys.fri
  let shape := claimShape (claimsOfRun pk.pub sr (alg.opened sr.ch))
  let arities := scheduleOfShape params shape
  (((inputBatches pk alg salts sr.ch).map fun b =>
      saltSalts b.1 b.2 (inputIdx params shape fo.1.indices b.1)).toArray,
    ((List.range arities.length).map fun i =>
      saltSalts [alg.friRound sr.ch fo.1.sched (nthD fo.2 i (fo.1.rounds, [])).1.betas i]
        (salts.fri i) (Array.ofFn (n := params.numQueries) fun k =>
          fo.1.indices.getD k.val 0 >>> cumLogArity arities (i + 1))).toArray)

/-- Two proofs after the prefix `pre`: each opens the salts of its prover at `pre`, and they are
equal when their algebraic parts and their opened salts are. -/
def ResG (pk : ProvingKey) (a₁ a₂ : HidingAlg) (salts₁ salts₂ : HidingSalts)
    (pre : (StarkRun × NodeTable × NodeTable × NodeTable) ×
      (FriRun × List (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)))
    (p₁ p₂ : Wire.ZkShardProof) : Prop :=
  (algPartOf p₁ = algPartOf p₂ → saltPartOf p₁ = saltPartOf p₂ → p₁ = p₂) ∧
    saltPartOf p₁ = saltPartAt pk a₁ salts₁ pre ∧ saltPartOf p₂ = saltPartAt pk a₂ salts₂ pre

variable (pk : ProvingKey) (x₁ x₂ : HidingAlg) (c₀ : RunChal) (A₀ : Array Ext) (O₀ : Opened)
  (F₀ : Array Ext) (σ₁ σ₂ : SaltRnd nF H L) (hG : GenOk pk x₁ x₂ c₀ O₀ nF H L)
include hG

theorem skelG_starkRunMO (cl : Claims) :
    Skel (KeyR x₁ x₂ c₀ σ₁ σ₂) (· = ·)
      (starkRunMO pk (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) cl)
      (starkRunMO pk (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₂) cl) := by
  have hR := keyR_refl x₁ x₂ c₀ σ₁ σ₂
  unfold starkRunMO
  refine (skelK_saltedCommitTO hR _ _ hG.d1
    (leafOk_stage1 x₁ x₂ c₀ σ₁ σ₂ hG.d1 hG.f1)).bind fun c1 c1' hc => ?_
  subst hc
  refine (skel_refl hR _).bind fun lc lc' hl => ?_
  subst hl
  refine (skelK_saltedCommitTO hR _ _ hG.d2
    (leafOk_stage2 x₁ x₂ c₀ σ₁ σ₂ hG.d2 hG.f2)).bind fun c2 c2' hc => ?_
  subst hc
  refine (skel_refl hR _).bind fun al al' ha => ?_
  subst ha
  refine (skelK_saltedCommitTO hR _ _ hG.d3
    (leafOk_quotient x₁ x₂ c₀ σ₁ σ₂ hG.d3 hG.f3)).bind fun c3 c3' hc => ?_
  subst hc
  exact (skel_refl hR _).bind fun z z' hz => by
    subst hz
    exact skel_pure rfl

theorem skelG_friStepMO (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ) {i : ℕ}
    (hi : i < nF) (r : HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    Skel (KeyR x₁ x₂ c₀ σ₁ σ₂) (· = ·)
      (friStepMO (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) ch sched bits fuel i r)
      (friStepMO (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₂) ch sched bits fuel i r) := by
  have hR := keyR_refl x₁ x₂ c₀ σ₁ σ₂
  unfold friStepMO
  exact (skelK_saltedCommitTO hR _ _ (hG.dR i)
    (leafOk_round x₁ x₂ c₀ σ₁ σ₂ hi (hG.dR i) (hG.fR i hi))).bind fun ct ct' hc => by
      subst hc
      exact skel_refl hR _

theorem skelG_friRunMO (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ)
    (s : ChallengerState) : ∀ n, n ≤ nF →
    Skel (KeyR x₁ x₂ c₀ σ₁ σ₂) (· = ·)
      (friRunMO (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) ch sched bits fuel s n)
      (friRunMO (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₂) ch sched bits fuel s n)
  | 0, _ => skel_pure rfl
  | n + 1, hn => (skelG_friRunMO ch sched bits fuel s n (by omega)).bind fun a b hab => by
      subst hab
      exact (skelG_friStepMO pk x₁ x₂ c₀ A₀ O₀ F₀ σ₁ σ₂ hG ch sched bits fuel
        (by omega : n < nF) a.1).bind fun c d hcd => by
          subst hcd
          exact skel_pure rfl

theorem skelG_friOutMO (params : FriParams) (ch : StarkChal) (fuel : ℕ)
    (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState)
    (hn : (scheduleOfShape params (claimShape claims)).length ≤ nF) :
    Skel (KeyR x₁ x₂ c₀ σ₁ σ₂) (· = ·)
      (friOutMO params (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) ch fuel claims s)
      (friOutMO params (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₂) ch fuel claims s) := by
  have hR := keyR_refl x₁ x₂ c₀ σ₁ σ₂
  unfold friOutMO
  refine (skel_refl hR _).bind fun sc sc' h => ?_
  subst h
  exact (skelG_friRunMO pk x₁ x₂ c₀ A₀ O₀ F₀ σ₁ σ₂ hG ch _ _ fuel _ _ hn).bind
    fun rr rr' h => by
      subst h
      exact skel_refl hR _

/-- **The challenge prefixes of the frozen provers** have the same skeleton, with equal
results. -/
theorem skelG_chalPrefixMO (cl : Claims) (fuel : ℕ) :
    Skel (KeyR x₁ x₂ c₀ σ₁ σ₂) (· = ·)
      (chalPrefixMO (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) pk cl fuel)
      (chalPrefixMO (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₂) pk cl fuel) := by
  unfold chalPrefixMO
  exact (skelG_starkRunMO pk x₁ x₂ c₀ A₀ O₀ F₀ σ₁ σ₂ hG cl).bind fun st st' hs => by
    subst hs
    exact (skelG_friOutMO pk x₁ x₂ c₀ A₀ O₀ F₀ σ₁ σ₂ hG _ _ fuel _ _ (hG.nR st.1)).bind
      fun fo fo' hf => by
        subst hf
        exact skel_pure rfl

theorem forall₂_pairG (sr : StarkRun) (t1 t2 t3 fx : NodeTable) :
    List.Forall₂ (PairG (KeyR x₁ x₂ c₀ σ₁ σ₂) pk.pub.sys.fri
        (claimShape (claimsOfRun pk.pub sr O₀)))
      (inputPairs pk (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) sr.ch t1 t2 t3 fx)
      (inputPairs pk (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₂) sr.ch t1 t2 t3 fx) := by
  obtain ⟨h1, h2, h3, h4⟩ := hG.hIn sr
  have l1 := leafOk_stage1 x₁ x₂ c₀ σ₁ σ₂ hG.d1 hG.f1
  have l2 := leafOk_stage2 x₁ x₂ c₀ σ₁ σ₂ hG.d2 hG.f2
  have l3 := leafOk_quotient x₁ x₂ c₀ σ₁ σ₂ hG.d3 hG.f3
  unfold inputPairs
  cases pk.pub.sys.preprocessedCommit with
  | none =>
    exact .cons ⟨hG.d1, rfl, l1, h1⟩ (.cons ⟨hG.d2, rfl, l2, h2⟩
      (.cons ⟨hG.d3, rfl, l3, h3⟩ .nil))
  | some _ =>
    exact .cons ⟨hG.d1, rfl, l1, h1⟩ (.cons ⟨hG.d2, rfl, l2, h2⟩
      (.cons ⟨hG.d3, rfl, l3, h3⟩ (.cons ⟨rfl, rfl,
        leafOk_refl (keyR_refl x₁ x₂ c₀ σ₁ σ₂) _ _ _, h4⟩ .nil)))

/-- **The openings of the frozen provers after a common prefix** have the same skeleton: the
proofs open the salts of each table and are equal when these salts and their algebraic parts
are. -/
theorem skelG_restMO (fx : NodeTable)
    (pre : (StarkRun × NodeTable × NodeTable × NodeTable) ×
      (FriRun × List (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)))
    (hidx : ∀ x ∈ pre.2.1.indices,
      x < 2 ^ logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (claimsOfRun pk.pub pre.1.1 O₀))) :
    Skel (KeyR x₁ x₂ c₀ σ₁ σ₂)
      (ResG pk (freezeAlg x₁ c₀ A₀ O₀ F₀) (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₁) (saltsOf σ₂)
        pre)
      (restMO pk (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) fx pre)
      (restMO pk (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₂) fx pre) := by
  have hR := keyR_refl x₁ x₂ c₀ σ₁ σ₂
  obtain ⟨⟨sr, t1, t2, t3⟩, fo⟩ := pre
  unfold restMO
  refine (skel_mapO_val (Res := fun o₁ o₂ : BatchOpening Goldilocks Wire.HidingPaths =>
      o₁.openingProof.pruned = o₂.openingProof.pruned)
    (fun e₁ e₂ he => skelG_inputOpeningMO hR _ _ _ hidx he)
    (forall₂_pairG pk x₁ x₂ c₀ A₀ O₀ F₀ σ₁ σ₂ hG sr t1 t2 t3 fx)).bind fun ins ins' hins => ?_
  refine (skel_mapO_val (P := fun i j => i = j ∧
      i < (scheduleOfShape pk.pub.sys.fri (claimShape (claimsOfRun pk.pub sr O₀))).length)
    (Res := fun a b : CommitPhaseStep Ext Wire.HidingPaths =>
      a.logArity = b.logArity ∧ a.openingProof.pruned = b.openingProof.pruned)
    (g₁ := fun a : CommitPhaseStep Ext Wire.HidingPaths => a.openingProof.salts)
    (g₂ := fun a : CommitPhaseStep Ext Wire.HidingPaths => a.openingProof.salts)
    (v₁ := fun i => saltSalts [frozenRound x₁ c₀ i] ((saltsOf σ₁).fri i)
      (Array.ofFn (n := pk.pub.sys.fri.numQueries) fun k => fo.1.indices.getD k.val 0 >>>
        cumLogArity (scheduleOfShape pk.pub.sys.fri (claimShape (claimsOfRun pk.pub sr O₀)))
          (i + 1)))
    (v₂ := fun i => saltSalts [frozenRound x₂ c₀ i] ((saltsOf σ₂).fri i)
      (Array.ofFn (n := pk.pub.sys.fri.numQueries) fun k => fo.1.indices.getD k.val 0 >>>
        cumLogArity (scheduleOfShape pk.pub.sys.fri (claimShape (claimsOfRun pk.pub sr O₀)))
          (i + 1)))
    (fun i j hij => ?_) (List.forall₂_same.mpr fun i hi => ⟨rfl, List.mem_range.mp hi⟩)).bind
    fun rs rs' hrs => ?_
  · obtain ⟨rfl, hi⟩ := hij
    have hiF : i < nF := lt_of_lt_of_le hi (hG.nR sr)
    unfold roundOpeningMO
    exact (skelK_hidingProofMO hR _ _ (hG.dR i)
      (leafOk_round x₁ x₂ c₀ σ₁ σ₂ hiF (hG.dR i) (hG.fR i hiF)) _ _
      (lt_of_mem_roundIdx hidx (hG.hRd sr i hi))).bind
      fun _ _ hab => skel_pure ⟨⟨rfl, hab.1⟩, hab.2.1, hab.2.2⟩
  · refine skel_pure ⟨fun hA hS => ?_, ?_, ?_⟩
    · have e1 := congrArg (fun q => q.1.toList) hS
      have e2 := congrArg (fun q => q.2.toList) hS
      simp only [saltPartOf, shardWith, Array.toList_map] at e1 e2
      refine shardWith_eq_of_algPart pk.pub rfl rfl rfl rfl rfl
        ((forall₂_and_of_map_eq hins.1 e1).imp fun _ _ h => hidingMultiProof_ext h.2 h.1)
        ((forall₂_and_of_map_eq hrs.1 e2).imp fun _ _ h =>
          ⟨h.1.1, hidingMultiProof_ext h.2 h.1.2⟩) rfl hA
    · refine Prod.ext ?_ ?_
      · show ins.toArray.map _ = _
        rw [List.map_toArray, hins.2.1]
        show _ = ((inputBatches pk (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) sr.ch).map _).toArray
        rw [← map_fst_inputPairs pk _ _ sr.ch t1 t2 t3 fx, List.map_map]
        rfl
      · show rs.toArray.map _ = _
        rw [List.map_toArray, hrs.2.1]
        rfl
    · refine Prod.ext ?_ ?_
      · show ins'.toArray.map _ = _
        rw [List.map_toArray, hins.2.2]
        show _ = ((inputBatches pk (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₂) sr.ch).map _).toArray
        rw [← map_fst_inputPairs pk _ _ sr.ch t1 t2 t3 fx, List.map_map]
        rfl
      · show rs'.toArray.map _ = _
        rw [List.map_toArray, hrs.2.2]
        rfl

/-- **Fresh programmed runs of the frozen provers on a common stream**: the proofs are related
by `ResG` at the challenge prefix of the first run, and the logs extend their starting logs by
entries pairwise related by `GenE` (equal keys or the leaves of one coordinate, equal
answers). -/
theorem gen_progRun (cl : Claims) (fuel : ℕ) (fx : NodeTable) (l₁ l₂ : Log ByteAns)
    (ω : List Digest)
    (hf₁ : ProgFresh (hidingSingleProofMOWith pk (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) cl
      fuel fx) l₁ ω)
    (hf₂ : ProgFresh (hidingSingleProofMOWith pk (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₂) cl
      fuel fx) l₂ ω) :
    ResG pk (freezeAlg x₁ c₀ A₀ O₀ F₀) (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₁) (saltsOf σ₂)
        (progRun (chalPrefixMO (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) pk cl fuel) l₁ ω).1
        (progRun (hidingSingleProofMOWith pk (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) cl
          fuel fx) l₁ ω).1
        (progRun (hidingSingleProofMOWith pk (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₂) cl
          fuel fx) l₂ ω).1 ∧
      (∃ t₁ t₂,
        (progRun (hidingSingleProofMOWith pk (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) cl
          fuel fx) l₁ ω).2 = l₁ ++ t₁ ∧
        (progRun (hidingSingleProofMOWith pk (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₂) cl
          fuel fx) l₂ ω).2 = l₂ ++ t₂ ∧
        List.Forall₂ (GenE saltLeafKey (treeCode x₁ c₀) (treeCode x₂ c₀) (saltAt σ₁)
          (saltAt σ₂)) t₁ t₂) ∧
      progRest (hidingSingleProofMOWith pk (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) cl
          fuel fx) l₁ ω =
        progRest (hidingSingleProofMOWith pk (freezeAlg x₂ c₀ A₀ O₀ F₀) (saltsOf σ₂) cl
          fuel fx) l₂ ω := by
  rw [proofMO_eq_bind_restMO] at hf₁ hf₂
  rw [proofMO_eq_bind_restMO, proofMO_eq_bind_restMO]
  rw [progFresh_bind_iff] at hf₁ hf₂
  obtain ⟨hr, ⟨a₁, a₂, ea₁, ea₂, hA⟩, hrest⟩ :=
    Skel.progRun (skelG_chalPrefixMO pk x₁ x₂ c₀ A₀ O₀ F₀ σ₁ σ₂ hG cl fuel) l₁ l₂ ω hf₁.1 hf₂.1
  have hf₂' := hf₂.2
  rw [← hr, ← hrest] at hf₂'
  have hidx : ∀ x ∈ (progRun (chalPrefixMO (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) pk cl fuel)
      l₁ ω).1.2.1.indices, x < 2 ^ logMaxHeight pk.pub.sys.fri.logBlowup (claimShape
        (claimsOfRun pk.pub (progRun (chalPrefixMO (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) pk
          cl fuel) l₁ ω).1.1.1 O₀)) := by
    have ho := (outcome_progRun (chalPrefixMO (freezeAlg x₁ c₀ A₀ O₀ F₀) (saltsOf σ₁) pk cl
      fuel) l₁ ω).run_toFun (fun _ => default)
    intro x hx
    rw [← ho] at hx ⊢
    simp only [chalPrefixMO, OracleComp.run_bind, OracleComp.run_pure] at hx ⊢
    exact indices_friOutMO_lt _ _ _ _ _ _ _ _ x hx
  obtain ⟨hres, ⟨b₁, b₂, eb₁, eb₂, hB⟩, hrest'⟩ :=
    Skel.progRun (skelG_restMO pk x₁ x₂ c₀ A₀ O₀ F₀ σ₁ σ₂ hG fx _ hidx) _ _ _ hf₁.2 hf₂'
  rw [progRun_bind₂, progRun_bind₂, progRest_bind₂, progRest_bind₂, ← hr, ← hrest]
  refine ⟨hres, ⟨a₁ ++ b₁, a₂ ++ b₂, ?_, ?_, List.rel_append hA hB⟩, hrest'⟩
  · rw [eb₁, ea₁, List.append_assoc]
  · rw [eb₂, ea₂, List.append_assoc]

end Prover

end Cryptix.CertiFRI.Zk.WholeProof
