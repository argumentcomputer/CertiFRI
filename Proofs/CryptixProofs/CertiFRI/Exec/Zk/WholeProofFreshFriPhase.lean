import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshStarkPhase
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshPhases

/-!
# Tools for the counted freshness of the FRI part, and the whole memoized prover

* `avg_nfP_saltedCommitTO_gen_le`: the averaged bound of one salted commitment
  (`avg_nfP_saltedCommitTO_le`) for rows of any type whose encoding appends the salt bytes last
  (`saltedEntriesBytes`, `saltedExt3EntriesBytes`, `saltedExt3EntriesBytes_snoc`).
* Query bounds of the folding phase (`qb_friStepMO`, `qb_friRunMO`, `qb_starkRunMO'`), the
  folding tapes (`friRunMO_congr`, `saltsOf_fri_eq`: round `i` reads tape `i + 3` of the salt
  table), and the pieces of the FRI part (`friClaims`, `friRounds`, `friSchedO`).
* `avg_nfP_hidingSingleProveMOWith_total`: **the whole memoized prover**, averaged over the salts,
  repeats a query with probability at most the STARK and FRI losses (the opening phases make no
  query).

The bounds of the folding rounds and of the FRI part are in `WholeProofFreshGuarded.lean`: a
transcript sample is fresh only under an invariant of the state it starts from.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingProverKeyed
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## One salted commitment, for any row type -/

section Gen

variable {nF H L : ℕ}

theorem saltedExt3EntriesBytes_snoc (xs : List (GoldilocksExt3 ⊕ Wire.Salt)) (s : Wire.Salt) :
    saltedExt3EntriesBytes (xs ++ [Sum.inr s]).toArray =
      saltedExt3EntriesBytes xs.toArray ++ s.toBytes := by
  unfold saltedExt3EntriesBytes
  simp only [← Array.foldl_toList, List.foldl_append]
  rfl

/-- The leaf input of the encoded row followed by the salt. -/
def leafKeyG (sep : DomainSep) {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (row : List T) (s : Wire.Salt) : DomainSep.KeyedInput :=
  sep.leafInput (enc (row.map Sum.inl ++ [Sum.inr s]).toArray)

theorem leafKeyG_injective (sep : DomainSep) {T : Type} {enc : Array (T ⊕ Wire.Salt) → ByteArray}
    (hsnoc : ∀ (xs : List (T ⊕ Wire.Salt)) (s : Wire.Salt),
      enc (xs ++ [Sum.inr s]).toArray = enc xs.toArray ++ s.toBytes) (row : List T) :
    Function.Injective (leafKeyG sep enc row) := by
  intro s s' heq
  unfold leafKeyG at heq
  rw [hsnoc, hsnoc] at heq
  have hp : (enc (row.map Sum.inl).toArray ++ s.toBytes).data.toList =
      (enc (row.map Sum.inl).toArray ++ s'.toBytes).data.toList :=
    congrArg (fun k : DomainSep.KeyedInput => k.payload.data.toList) heq
  simp only [ByteArray.data_append, Array.toList_append] at hp
  have hsuf := (List.append_inj' hp (by
    rw [DomainSep.salt_toBytes_length, DomainSep.salt_toBytes_length])).2
  exact DomainSep.salt_toBytes_injective (ByteArray.ext (Array.toList_inj.mp hsuf))

/-- **Counted freshness of a salted commitment over the uniform salt table**, for rows of any type
whose encoding appends the salt bytes last. -/
theorem avg_nfP_saltedCommitTO_gen_le (sep : DomainSep) {T : Type}
    (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (hsnoc : ∀ (xs : List (T ⊕ Wire.Salt)) (s : Wire.Salt),
      enc (xs ++ [Sum.inr s]).toArray = enc xs.toArray ++ s.toBytes)
    (ms : List (Matrix T)) (hne : ms ≠ []) (t : Fin (nF + 3)) (hH : 0 < H) (hL : 0 < L)
    (hfit : DimsFit H L (saltGroups (dimsOf ms).toList)) (M : ℕ) (l : Log ByteAns)
    (hl : l.length + mmcsQ (Merkle.hasHeight (dimsOf ms).toList)
      (Merkle.maxLogHeight (dimsOf ms).toList) 0 ≤ M) :
    avg (fun σ : SaltRnd nF H L => nfP (saltedCommitTO sep enc ms (tapeOf (σ t))) l) ≤
      (mmcsLs (Merkle.hasHeight (dimsOf ms).toList) (Merkle.maxLogHeight (dimsOf ms).toList) 0 :
        ℝ) * ((M : ℝ) / Fintype.card Wire.Salt) +
      (mmcsNn (Merkle.hasHeight (dimsOf ms).toList) (Merkle.maxLogHeight (dimsOf ms).toList) 0 :
        ℝ) * ((M : ℝ) / Fintype.card Digest) := by
  set has := Merkle.hasHeight (dimsOf ms).toList with hhas
  set top := Merkle.maxLogHeight (dimsOf ms).toList with htop
  let r : Fin ((nF + 3) * (H * L)) → List T := fun p =>
    Merkle.Tree.groupAt ms (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).1.val
      (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).2.val
  let pos := rndPos (nF := nF) hH hL t
  have hdims : (dimsOf ms).toList ≠ [] := by
    intro h0
    apply hne
    have := congrArg List.length h0
    simp [Merkle.dimsOf] at this
    exact this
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
  have htree : ∀ σ : SaltRnd nF H L,
      nfP (saltedCommitTO sep enc ms (tapeOf (σ t))) l =
        prob (fun _ l' => l'.length ≠ l.length + mmcsQ has top 0)
          (mmcsNodeG has (mmcsLk (leafKeyG sep enc) pos r (flatRnd σ))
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
    simp only [leafKeyG, r, rndIdx, Equiv.symm_apply_apply]
  simp only [htree]
  exact (avg_equiv flatRndEquiv (fun τ =>
    prob (fun _ l' => l'.length ≠ l.length + mmcsQ has top 0)
      (mmcsNodeG has (mmcsLk (leafKeyG sep enc) pos r τ) (fun a b => sep.nodeInput a b) top 0 0)
        l)).trans_le
    (avg_prob_notFresh_mmcs (leafKeyG sep enc) (leafKeyG_injective sep hsnoc)
      (fun a b => sep.nodeInput a b) (fun a b a' b' e => (DomainSep.nodeInput_injective sep e).1)
      has pos r M top 0 0 hpos l hl)

/-- The salted inputs and compressions of a commitment are at most `LS` and `NN`, its height at
most `h`, its height groups fit the salt table, and it is not empty. -/
structure TreeOkG {T : Type} (ms : List (Matrix T)) (H L h LS NN : ℕ) : Prop where
  ne : ms ≠ []
  fit : DimsFit H L (saltGroups (dimsOf ms).toList)
  height : Merkle.maxLogHeight (dimsOf ms).toList ≤ h
  ls : mmcsLs (Merkle.hasHeight (dimsOf ms).toList) (Merkle.maxLogHeight (dimsOf ms).toList) 0 ≤
    LS
  nn : mmcsNn (Merkle.hasHeight (dimsOf ms).toList) (Merkle.maxLogHeight (dimsOf ms).toList) 0 ≤
    NN

theorem avg_nfP_tree_gen_le (sep : DomainSep) {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (hsnoc : ∀ (xs : List (T ⊕ Wire.Salt)) (s : Wire.Salt),
      enc (xs ++ [Sum.inr s]).toArray = enc xs.toArray ++ s.toBytes)
    {ms : List (Matrix T)} {h LS NN : ℕ} (hT : TreeOkG ms H L h LS NN) (t : Fin (nF + 3))
    (hH : 0 < H) (hL : 0 < L) (M : ℕ) (l : Log ByteAns) (hl : l.length + treeQ h ≤ M) :
    avg (fun σ : SaltRnd nF H L => nfP (saltedCommitTO sep enc ms (tapeOf (σ t))) l) ≤
      (LS : ℝ) * ((M : ℝ) / Fintype.card Wire.Salt) +
        (NN : ℝ) * ((M : ℝ) / Fintype.card Digest) := by
  have hq : mmcsQ (Merkle.hasHeight (dimsOf ms).toList) (Merkle.maxLogHeight (dimsOf ms).toList)
      0 ≤ treeQ h :=
    (mmcsQ_le_nodeQ _ _ 0).trans (nodeQ_le_treeQ hT.height)
  refine (avg_nfP_saltedCommitTO_gen_le sep enc hsnoc ms hT.ne t hH hL hT.fit M l
    (by omega)).trans ?_
  have hS : (0 : ℝ) ≤ (M : ℝ) / Fintype.card Wire.Salt :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hD : (0 : ℝ) ≤ (M : ℝ) / Fintype.card Digest :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have e1 : (mmcsLs (Merkle.hasHeight (dimsOf ms).toList)
      (Merkle.maxLogHeight (dimsOf ms).toList) 0 : ℝ) ≤ LS := by exact_mod_cast hT.ls
  have e2 : (mmcsNn (Merkle.hasHeight (dimsOf ms).toList)
      (Merkle.maxLogHeight (dimsOf ms).toList) 0 : ℝ) ≤ NN := by exact_mod_cast hT.nn
  exact add_le_add (mul_le_mul_of_nonneg_right e1 hS) (mul_le_mul_of_nonneg_right e2 hD)

end Gen

/-! ## Query bounds of the folding phase -/

section QB

theorem qb_grindCheckMO (sep : DomainSep) (bits : ℕ) :
    ∀ (fuel w : ℕ) (first : Option (ℕ × ChallengerState)) (s : ChallengerState),
      (grindCheckMO sep bits fuel w first s).QueryBound (8 * fuel + 8)
  | 0, _, none, s => by
    simp only [grindCheckMO]
    exact qb_bind_le (qb_sampleBitsO sep _ bits) (fun _ => queryBound_pure _ 0) (by omega)
  | 0, _, some _, _ => by
    simp only [grindCheckMO]
    exact queryBound_pure _ _
  | fuel + 1, w, first, s => by
    simp only [grindCheckMO]
    refine qb_bind_le (qb_sampleBitsO sep _ bits) (m := 8 * fuel + 8) (fun p => ?_) (by omega)
    split_ifs
    · exact queryBound_pure _ _
    · exact qb_grindCheckMO sep bits fuel (w + 1) _ s

theorem qb_powCheckMO (sep : DomainSep) (bits fuel : ℕ) (s : ChallengerState) :
    (powCheckMO sep bits fuel s).QueryBound (8 * fuel + 8) := by
  unfold powCheckMO
  split_ifs
  · exact queryBound_pure _ _
  · exact queryBound_pure _ _
  · exact qb_grindCheckMO sep bits fuel 0 none s

variable {alg : HidingAlg} {h : ℕ}

theorem qb_friStepMO
    (hfri : ∀ ch sched betas i,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h)
    (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel i : ℕ)
    (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    (friStepMO alg salts ch sched bits fuel i r).QueryBound (stepQ h fuel) := by
  unfold friStepMO stepQ
  refine qb_bind_le (qb_saltedCommitTO .v6ZkSingle saltedExt3EntriesBytes _ _ (t := h)
    (hfri ch sched r.betas i)) (m := 8 * fuel + 8 + extQ) (fun ct => ?_) (by omega)
  refine qb_bind_le (qb_powCheckMO .v6ZkSingle bits fuel _) (m := extQ) (fun pw => ?_) le_rfl
  exact qb_bind_le (qb_sampleExt3O .v6ZkSingle _) (fun _ => queryBound_pure _ 0) (by omega)

theorem qb_friRunMO
    (hfri : ∀ ch sched betas i,
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList ≤ h)
    (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ)
    (s : ChallengerState) :
    ∀ i, (friRunMO alg salts ch sched bits fuel s i).QueryBound (i * stepQ h fuel)
  | 0 => queryBound_pure _ _
  | i + 1 => by
    simp only [friRunMO]
    refine qb_bind_le (qb_friRunMO hfri salts ch sched bits fuel s i) (m := stepQ h fuel)
      (fun rl => ?_) (le_of_eq (by ring))
    exact qb_bind_le (qb_friStepMO hfri salts ch sched bits fuel i rl.1)
      (fun _ => queryBound_pure _ 0) (by omega)

end QB

/-! ## The folding tapes -/

section Tapes

variable {nF H L : ℕ}

theorem saltsOf_fri_of_lt (σ : SaltRnd nF H L) {i : ℕ} (hi : i < nF) :
    (saltsOf σ).fri i = tapeOf (σ ⟨i + 3, by omega⟩) := by
  simp [saltsOf, hi]

theorem saltsOf_fri_eq {σ σ' : SaltRnd nF H L} {i : ℕ}
    (h : ∀ (hi : i < nF) a b, σ ⟨i + 3, by omega⟩ a b = σ' ⟨i + 3, by omega⟩ a b) :
    (saltsOf σ).fri i = (saltsOf σ').fri i := by
  by_cases hi : i < nF
  · rw [saltsOf_fri_of_lt σ hi, saltsOf_fri_of_lt σ' hi,
      show σ ⟨i + 3, by omega⟩ = σ' ⟨i + 3, by omega⟩ from
        funext fun a => funext fun b => h hi a b]
  · simp [saltsOf, hi]

/-- The folding phase after `i` rounds reads the folding tapes of the rounds before `i`. -/
theorem friRunMO_congr (alg : HidingAlg) {s₁ s₂ : HidingSalts} (ch : StarkChal)
    (sched : TensorSchedule Ext) (bits fuel : ℕ) (s : ChallengerState) :
    ∀ i, (∀ j < i, s₁.fri j = s₂.fri j) →
      friRunMO alg s₁ ch sched bits fuel s i = friRunMO alg s₂ ch sched bits fuel s i
  | 0, _ => rfl
  | i + 1, h => by
    simp only [friRunMO]
    rw [friRunMO_congr alg ch sched bits fuel s i fun j hj => h j (by omega)]
    congr 1
    funext rl
    simp only [friStepMO, h i (by omega)]

/-- The predicate of the coordinates of tape `i + 3`. -/
def tapeP (i : ℕ) : Fin (nF + 3) → Fin H → Fin L → Bool := fun k _ _ => k.val == i + 3

end Tapes

/-! ## The folding rounds -/

section Rounds

variable {nF H L : ℕ}

/-- The commitments of the folding rounds fit the salt table and the budget, at every input. -/
def FriTreesOk (alg : HidingAlg) (H L h LS NN : ℕ) : Prop :=
  ∀ ch sched betas i, TreeOkG [alg.friRound ch sched betas i] H L h LS NN

end Rounds

/-! ## The FRI part -/

section Phase

variable {nF H L : ℕ}

/-- The claims of the opened values at a STARK run. -/
def friClaims (pk : ProvingKey) (alg : HidingAlg) (st : StarkRun) :
    Array (CommitmentOpening Ext Digest) :=
  claimsOfRun pk.pub st (alg.opened st.ch)

/-- The number of folding rounds at a STARK run. -/
def friRounds (pk : ProvingKey) (alg : HidingAlg) (st : StarkRun) : ℕ :=
  (scheduleOfShape pk.pub.sys.fri (claimShape (friClaims pk alg st))).length

/-- The tensor schedule sample of the FRI part at a STARK run. -/
def friSchedO (pk : ProvingKey) (alg : HidingAlg) (st : StarkRun) :
    OracleComp ByteAns (TensorSchedule Ext × ChallengerState) :=
  scheduleO .v6ZkSingle (obs3 st.state ((claimValues (friClaims pk alg st)).toList.map .ext))
    (maxWidth (claimShape (friClaims pk alg st)))
    (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup (claimShape (friClaims pk alg st)))

theorem starkRunMO_congr (pk : ProvingKey) (alg : HidingAlg) {s₁ s₂ : HidingSalts}
    (claims : Claims) (h1 : s₁.stage1 = s₂.stage1) (h2 : s₁.stage2 = s₂.stage2)
    (h3 : s₁.quotient = s₂.quotient) :
    starkRunMO pk alg s₁ claims = starkRunMO pk alg s₂ claims := by
  simp only [starkRunMO, h1, h2, h3]

theorem eq_of_agree_none {σ σ' : SaltRnd nF H L}
    (h : ∀ (k : Fin (nF + 3)) (a : Fin H) (b : Fin L),
      (fun _ _ _ => false : Fin (nF + 3) → Fin H → Fin L → Bool) k a b = false →
        σ k a b = σ' k a b) : σ = σ' :=
  funext fun k => funext fun a => funext fun b => h k a b rfl

theorem qb_starkRunMO' {pk : ProvingKey} {alg : HidingAlg} {H L h LS NN : ℕ}
    (hT : StarkTreesOk alg H L h LS NN) (salts : HidingSalts) (claims : Claims) :
    (starkRunMO pk alg salts claims).QueryBound (3 * treeQ h + 4 * extQ) := by
  unfold starkRunMO
  refine qb_bind_le (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ _ hT.stage1.height)
    (m := 2 * treeQ h + 4 * extQ) (fun c1 => ?_) (by omega)
  refine qb_bind_le (qb_lookupChallengesO .v6ZkSingle _) (m := 2 * treeQ h + 2 * extQ)
    (fun lc => ?_) (by omega)
  refine qb_bind_le (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ _
    (hT.stage2 _ _).height) (m := treeQ h + 2 * extQ) (fun c2 => ?_) (by omega)
  refine qb_bind_le (qb_sampleExt3O .v6ZkSingle _) (m := treeQ h + extQ) (fun alpha => ?_)
    (by omega)
  refine qb_bind_le (qb_saltedCommitTO .v6ZkSingle saltedEntriesBytes _ _
    (hT.quotient _ _ _).height) (m := extQ) (fun c3 => ?_) (by omega)
  exact qb_bind_le (qb_sampleExt3O .v6ZkSingle _) (fun _ => queryBound_pure _ 0) (by omega)

end Phase

/-! ## The whole memoized prover -/

section Whole

variable {nF H L : ℕ}

/-- **Counted freshness of the whole memoized prover**, averaged over the salts, from the STARK
and FRI losses, the opening phases making no query. -/
theorem avg_nfP_hidingSingleProveMOWith_total (pk : ProvingKey) (alg : HidingAlg)
    (claims : Claims) (fuel : ℕ) (fx : NodeTable) (l₀ : Log ByteAns) {ε₁ ε₂ : ℝ}
    (hS : StarkPhaseFresh (nF := nF) (H := H) (L := L) pk alg claims l₀ ε₁)
    (hF : FriPhaseFresh (nF := nF) (H := H) (L := L) pk alg claims fuel l₀ ε₂)
    (hin : InputHeightsOk pk alg) (hrd : RoundHeightsOk pk alg)
    (hfx : Cover (saltedMats pk.fixed pk.fixedSalt) fx) :
    avg (fun σ : SaltRnd nF H L =>
      nfP (hidingSingleProveMOWith pk alg (saltsOf σ) claims fuel fx) l₀) ≤ ε₁ + ε₂ := by
  have := avg_nfP_hidingSingleProveMOWith_le pk alg claims fuel fx l₀ hS hF
    (inputsPhaseFresh_zero pk alg claims fuel fx l₀ hin hfx)
    (roundsPhaseFresh_zero pk alg claims fuel l₀ hrd)
  simpa using this

end Whole

end Cryptix.CertiFRI.Zk.WholeProof
