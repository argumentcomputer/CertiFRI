import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshBound

/-!
# The opening phases of the memoized prover make no query

The memoized prover opens a salted tree by reading the sibling digests from the table its
commitment kept. Every position of the tree is in that table (`cover_nodeFromTO`,
`cover_saltedCommitTO`, `cover_starkRunMO`, `cover_of_outcome_keygenTableOf`), and every sibling
position a pruned opening reads lies in the tree when the opened indices do
(`siblingPositions_range`). The query indices are below `2 ^ logMaxHeight`
(`lt_of_mem_sampleIndicesO`, `indices_friOutMO_lt`), so the positions an input batch opens lie
in its tree when its height is at most `logMaxHeight` (`lt_of_mem_inputIdx`).

`inputsPhaseFresh_zero`: **the input openings make no query**, hence `InputsPhaseFresh … 0`, when
the committed batches are at most `logMaxHeight` high and the fixed table covers the fixed tree.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingProverKeyed
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Tables -/

section Tables

theorem findNode_isSome_head (p : ℕ × ℕ) (d : Digest) (t : NodeTable) :
    (findNode ((p, d) :: t) p).isSome = true := by
  simp [findNode]

theorem findNode_isSome_cons {e : (ℕ × ℕ) × Digest} {t : NodeTable} {p : ℕ × ℕ}
    (h : (findNode t p).isSome = true) : (findNode (e :: t) p).isSome = true := by
  unfold findNode
  split
  · rfl
  · exact h

theorem findNode_isSome_append_left {t : NodeTable} (t' : NodeTable) {p : ℕ × ℕ}
    (h : (findNode t p).isSome = true) : (findNode (t ++ t') p).isSome = true := by
  induction t with
  | nil => simp [findNode] at h
  | cons e t ih =>
    show (findNode (e :: (t ++ t')) p).isSome = true
    unfold findNode at h ⊢
    split
    · rfl
    · rename_i he
      simp only [he, ↓reduceIte] at h
      exact ih h

theorem findNode_isSome_append_right (t : NodeTable) {t' : NodeTable} {p : ℕ × ℕ}
    (h : (findNode t' p).isSome = true) : (findNode (t ++ t') p).isSome = true := by
  induction t with
  | nil => exact h
  | cons e t ih => exact findNode_isSome_cons ih

/-- The table `t` holds every position of the tree over `ms`. -/
def Cover {T : Type} (ms : List (Matrix T)) (t : NodeTable) : Prop :=
  ∀ h' j', h' ≤ Merkle.maxLogHeight (dimsOf ms).toList → j' < 2 ^ h' →
    (findNode t (h', j')).isSome = true

/-- **`nodeFromTO` records every node of its subtree**: node `(h', j')` with `h ≤ h' ≤ dist + h`
below node `(h, j)`. -/
theorem cover_nodeFromTO (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) {R : Type}
    (enc : Array R → ByteArray) (ms : List (Matrix R)) : ∀ dist h j h' j', h ≤ h' →
    h' ≤ dist + h → j' >>> (h' - h) = j →
      (findNode ((nodeFromTO sep enc ms dist h j).run G).2 (h', j')).isSome = true
  | 0, h, j, h', j', h1, h2, h3 => by
    have hh : h' = h := by omega
    subst hh
    rw [Nat.sub_self, Nat.shiftRight_zero] at h3
    subst h3
    exact findNode_isSome_head _ _ _
  | dist + 1, h, j, h', j', h1, h2, h3 => by
    simp only [nodeFromTO, OracleComp.run_bind, OracleComp.run_pure]
    rcases Nat.eq_or_lt_of_le h1 with heq | hlt
    · subst heq
      rw [Nat.sub_self, Nat.shiftRight_zero] at h3
      subst h3
      exact findNode_isSome_head _ _ _
    · apply findNode_isSome_cons
      have e : h' - h = (h' - (h + 1)) + 1 := by omega
      rw [e, Nat.shiftRight_succ] at h3
      have hk : j' >>> (h' - (h + 1)) = 2 * j ∨ j' >>> (h' - (h + 1)) = 2 * j + 1 := by omega
      rcases hk with hk | hk
      · exact findNode_isSome_append_left _
          (cover_nodeFromTO sep G enc ms dist (h + 1) (2 * j) h' j' (by omega) (by omega) hk)
      · exact findNode_isSome_append_right _
          (cover_nodeFromTO sep G enc ms dist (h + 1) (2 * j + 1) h' j' (by omega) (by omega) hk)

theorem cover_root {R : Type} (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)
    (enc : Array R → ByteArray) (ms : List (Matrix R)) :
    Cover ms ((nodeFromTO sep enc ms (Merkle.maxLogHeight (dimsOf ms).toList) 0 0).run G).2 :=
  fun h' j' hh hj => cover_nodeFromTO sep G enc ms _ 0 0 h' j' (Nat.zero_le _) (by omega) (by
    rw [Nat.sub_zero, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hj)

theorem cover_saltedCommitTO (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) {T : Type}
    (enc : Array (T ⊕ Wire.Salt) → ByteArray) (ms : List (Matrix T)) (salt : SaltTape) :
    Cover (saltedMats ms salt) ((saltedCommitTO sep enc ms salt).run G).2 :=
  cover_root sep G enc (saltedMats ms salt)

/-- An outcome of key generation records every position of the fixed tree. -/
theorem cover_of_outcome_keygenTableOf (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    {l l₀ : Log ByteAns} {dt : Digest × NodeTable} (h : Outcome (keygenTableOf ms) l dt l₀) :
    Cover ms dt.2 := by
  have hr := h.run_toFun (fun _ => default)
  rw [← hr]
  exact cover_root .v6ZkBatch _ saltedEntriesBytes ms

/-- The STARK part records every position of its three trees. -/
theorem cover_starkRunMO (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (alg : HidingAlg)
    (salts : HidingSalts) (claims : Claims) :
    Cover (saltedMats alg.stage1 salts.stage1) ((starkRunMO pk alg salts claims).run G).2.1 ∧
      Cover (saltedMats (alg.stage2 ((starkRunMO pk alg salts claims).run G).1.ch.beta
        ((starkRunMO pk alg salts claims).run G).1.ch.gamma) salts.stage2)
        ((starkRunMO pk alg salts claims).run G).2.2.1 ∧
      Cover (saltedMats (alg.quotient ((starkRunMO pk alg salts claims).run G).1.ch.beta
        ((starkRunMO pk alg salts claims).run G).1.ch.gamma
        ((starkRunMO pk alg salts claims).run G).1.ch.alpha) salts.quotient)
        ((starkRunMO pk alg salts claims).run G).2.2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [starkRunMO, OracleComp.run_bind, OracleComp.run_pure]
    exact cover_saltedCommitTO _ G _ _ _
  · simp only [starkRunMO, OracleComp.run_bind, OracleComp.run_pure]
    exact cover_saltedCommitTO _ G _ _ _
  · simp only [starkRunMO, OracleComp.run_bind, OracleComp.run_pure]
    exact cover_saltedCommitTO _ G _ _ _

end Tables

/-! ## Positions in range -/

section Range

theorem mem_missingIdx_fp : ∀ (fr : List ℕ), ∀ x ∈ missingIdx fr, ∃ j ∈ fr, x = j ^^^ 1
  | [], x, hx => by simp [missingIdx] at hx
  | [j], x, hx => by
    simp only [missingIdx, List.mem_singleton] at hx
    exact ⟨j, List.mem_singleton_self j, hx⟩
  | j :: k :: rest, x, hx => by
    simp only [missingIdx] at hx
    split_ifs at hx
    · obtain ⟨i, hi, rfl⟩ := mem_missingIdx_fp rest x hx
      exact ⟨i, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi), rfl⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨j, List.mem_cons_self, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := mem_missingIdx_fp (k :: rest) x hx
        exact ⟨i, List.mem_cons_of_mem _ hi, rfl⟩

theorem mem_parentIndices_fp : ∀ (fr : List ℕ), ∀ x ∈ parentIndices fr, ∃ j ∈ fr, x = j / 2
  | [], x, hx => by simp [parentIndices] at hx
  | [j], x, hx => by
    simp only [parentIndices, List.mem_singleton] at hx
    exact ⟨j, List.mem_singleton_self j, hx⟩
  | j :: k :: rest, x, hx => by
    simp only [parentIndices] at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨j, List.mem_cons_self, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := mem_parentIndices_fp rest x hx
        exact ⟨i, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi), rfl⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨j, List.mem_cons_self, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := mem_parentIndices_fp (k :: rest) x hx
        exact ⟨i, List.mem_cons_of_mem _ hi, rfl⟩

/-- **The siblings of a frontier inside the tree lie inside the tree.** -/
theorem siblingPositions_range : ∀ (top : ℕ) (fr : List ℕ), (∀ j ∈ fr, j < 2 ^ top) →
    ∀ p ∈ siblingPositions top fr, p.1 ≤ top ∧ p.2 < 2 ^ p.1
  | 0, _, _, p, hp => by simp [siblingPositions] at hp
  | top + 1, fr, hfr, p, hp => by
    simp only [siblingPositions, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨x, hx, rfl⟩ | hp
    · obtain ⟨j, hj, rfl⟩ := mem_missingIdx_fp fr x hx
      refine ⟨le_rfl, Nat.xor_lt_two_pow (hfr j hj) ?_⟩
      have := Nat.one_lt_two_pow (n := top + 1) (by omega)
      omega
    · have hpar : ∀ x ∈ parentIndices fr, x < 2 ^ top := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_parentIndices_fp fr x hx
        have := hfr j hj
        rw [pow_succ] at this
        omega
      obtain ⟨h1, h2⟩ := siblingPositions_range top (parentIndices fr) hpar p hp
      exact ⟨by omega, h2⟩

theorem mem_frontierOf {indices : Array ℕ} {j : ℕ} (h : j ∈ frontierOf indices) : j ∈ indices := by
  unfold frontierOf at h
  simpa using h

theorem lt_of_mem_sampleIndicesO (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)
    (bits : ℕ) : ∀ (count : ℕ) (s : ChallengerState) (x : ℕ),
    x ∈ (sampleIndicesO sep bits count s).run G → x < 2 ^ bits
  | 0, _, x, h => by simp [sampleIndicesO] at h
  | count + 1, s, x, h => by
    simp only [sampleIndicesO, OracleComp.run_bind, OracleComp.run_pure] at h
    rcases List.mem_cons.mp h with rfl | h
    · simp only [sampleBitsO, OracleComp.run_bind, OracleComp.run_pure]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact lt_of_mem_sampleIndicesO sep G bits count _ x h

/-- The query indices of the FRI part are below `2 ^ logMaxHeight`. -/
theorem indices_friOutMO_lt (G : DomainSep.KeyedInput → Digest) (params : FriParams)
    (alg : HidingAlg) (salts : HidingSalts) (ch : StarkChal) (fuel : ℕ)
    (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) :
    ∀ x ∈ ((friOutMO params alg salts ch fuel claims s).run G).1.indices,
      x < 2 ^ logMaxHeight params.logBlowup (claimShape claims) := by
  intro x hx
  simp only [friOutMO, OracleComp.run_bind, OracleComp.run_pure] at hx
  exact lt_of_mem_sampleIndicesO _ G _ _ _ x (by simpa using hx)

/-- The positions an input batch opens lie in its tree. -/
theorem lt_of_mem_inputIdx {params : FriParams} {shape : ClaimShape} {indices : Array ℕ}
    {b : List (Matrix Goldilocks)}
    (hidx : ∀ i ∈ indices, i < 2 ^ logMaxHeight params.logBlowup shape)
    (hb : Merkle.maxLogHeight (dimsOf b).toList ≤ logMaxHeight params.logBlowup shape) :
    ∀ x ∈ inputIdx params shape indices b, x < 2 ^ Merkle.maxLogHeight (dimsOf b).toList := by
  intro x hx
  obtain ⟨t, rfl⟩ := Array.mem_ofFn.mp hx
  have hi : indices.getD t.val 0 < 2 ^ logMaxHeight params.logBlowup shape := by
    rw [Array.getD_eq_getD_getElem?]
    cases h : indices[t.val]? with
    | none => exact Nat.two_pow_pos _
    | some v => exact hidx v (Array.mem_of_getElem? h)
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add, Nat.sub_add_cancel hb]
  exact hi

end Range

/-! ## No query in the openings -/

section NoQuery

theorem queryBound_zero_prunedProofMO (sep : DomainSep) {T : Type}
    (enc : Array (T ⊕ Wire.Salt) → ByteArray) (ms : List (Matrix (T ⊕ Wire.Salt)))
    {t : NodeTable} (hcov : Cover ms t) {indices : Array ℕ}
    (hidx : ∀ i ∈ indices, i < 2 ^ Merkle.maxLogHeight (dimsOf ms).toList) :
    (prunedProofMO sep enc ms t indices).QueryBound 0 := by
  unfold prunedProofMO
  refine (queryBound_zero_mapO _ _ fun p hp => ?_).bind fun _ => queryBound_pure _ 0
  obtain ⟨h1, h2⟩ := siblingPositions_range _ (frontierOf indices)
    (fun j hj => hidx j (mem_frontierOf hj)) p hp
  exact queryBound_zero_nodeMO sep enc ms t p.1 p.2 (hcov p.1 p.2 h1 h2)

theorem queryBound_zero_hidingProofMO (sep : DomainSep) {T : Type}
    (enc : Array (T ⊕ Wire.Salt) → ByteArray) (ms : List (Matrix T)) (salt : SaltTape)
    {t : NodeTable} (hcov : Cover (saltedMats ms salt) t) {indices : Array ℕ}
    (hidx : ∀ i ∈ indices, i < 2 ^ Merkle.maxLogHeight (dimsOf ms).toList) :
    (hidingProofMO sep enc ms salt t indices).QueryBound 0 := by
  unfold hidingProofMO
  refine (queryBound_zero_prunedProofMO sep enc _ hcov ?_).bind fun _ => queryBound_pure _ 0
  rw [maxLogHeight_saltedMats]
  exact hidx

theorem queryBound_zero_inputOpeningMO (params : FriParams) (shape : ClaimShape)
    (indices : Array ℕ) (b : List (Matrix Goldilocks) × SaltTape) {t : NodeTable}
    (hcov : Cover (saltedMats b.1 b.2) t)
    (hidx : ∀ i ∈ indices, i < 2 ^ logMaxHeight params.logBlowup shape)
    (hb : Merkle.maxLogHeight (dimsOf b.1).toList ≤ logMaxHeight params.logBlowup shape) :
    (inputOpeningMO params shape indices b t).QueryBound 0 := by
  unfold inputOpeningMO
  exact (queryBound_zero_hidingProofMO _ _ b.1 b.2 hcov (lt_of_mem_inputIdx hidx hb)).bind
    fun _ => queryBound_pure _ 0

theorem run_withCount_fst {α : Type} (c : OracleComp ByteAns α)
    (G : DomainSep.KeyedInput → Digest) : ((withCount c).run G).1 = c.run G := by
  induction c with
  | pure a => rfl
  | queryBind x k ih =>
    simp only [withCount, OracleComp.run_queryBind, OracleComp.run_bind, OracleComp.run_pure]
    exact ih _

/-- The heights of the input batches are at most `logMaxHeight` of the claims of every STARK
run. -/
def InputHeightsOk (pk : ProvingKey) (alg : HidingAlg) : Prop :=
  ∀ sr : StarkRun,
    Merkle.maxLogHeight (dimsOf alg.stage1).toList ≤ logMaxHeight pk.pub.sys.fri.logBlowup
      (claimShape (claimsOfRun pk.pub sr (alg.opened sr.ch))) ∧
    Merkle.maxLogHeight (dimsOf (alg.stage2 sr.ch.beta sr.ch.gamma)).toList ≤
      logMaxHeight pk.pub.sys.fri.logBlowup
        (claimShape (claimsOfRun pk.pub sr (alg.opened sr.ch))) ∧
    Merkle.maxLogHeight (dimsOf (alg.quotient sr.ch.beta sr.ch.gamma sr.ch.alpha)).toList ≤
      logMaxHeight pk.pub.sys.fri.logBlowup
        (claimShape (claimsOfRun pk.pub sr (alg.opened sr.ch))) ∧
    Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤
      logMaxHeight pk.pub.sys.fri.logBlowup
        (claimShape (claimsOfRun pk.pub sr (alg.opened sr.ch)))

/-- **The input openings make no query** when the batches fit `logMaxHeight` and the fixed table
covers the fixed tree: `InputsPhaseFresh … 0`. -/
theorem inputsPhaseFresh_zero {nF H L : ℕ} (pk : ProvingKey) (alg : HidingAlg)
    (claims : Claims) (fuel : ℕ) (fx : NodeTable) (l₀ : Log ByteAns)
    (hheights : InputHeightsOk pk alg) (hfx : Cover (saltedMats pk.fixed pk.fixedSalt) fx) :
    InputsPhaseFresh (nF := nF) (H := H) (L := L) pk alg claims fuel fx l₀ 0 := by
  intro σ p l₁ hp q l₂ hq l₃
  refine le_of_eq (nfP_eq_zero_of_queryBound_zero ?_ l₃)
  have hp1 : p.1 = (starkRunMO pk alg (saltsOf σ) claims).run (Log.toFun l₁ fun _ => default) := by
    rw [← hp.run_toFun (fun _ => default), run_withCount_fst]
  have hq1 : q.1 = (phaseFri pk alg (saltsOf σ) fuel p.1).run (Log.toFun l₂ fun _ => default) := by
    rw [← hq.run_toFun (fun _ => default), run_withCount_fst]
  obtain ⟨c1, c2, c3⟩ := cover_starkRunMO (Log.toFun l₁ fun _ => default) pk alg (saltsOf σ) claims
  rw [← hp1] at c1 c2 c3
  have hidx := indices_friOutMO_lt (Log.toFun l₂ fun _ => default) pk.pub.sys.fri alg (saltsOf σ)
    p.1.1.ch fuel (claimsOfRun pk.pub p.1.1 (alg.opened p.1.1.ch)) p.1.1.state
  have hidx' : ∀ i ∈ q.1.1.indices, i < 2 ^ logMaxHeight pk.pub.sys.fri.logBlowup
      (claimShape (claimsOfRun pk.pub p.1.1 (alg.opened p.1.1.ch))) := by
    rw [hq1]
    exact hidx
  obtain ⟨b1, b2, b3, b4⟩ := hheights p.1.1
  unfold phaseInputs
  refine queryBound_zero_mapO _ _ fun e he => ?_
  refine queryBound_zero_inputOpeningMO _ _ _ e.1 ?_ hidx' ?_
  · unfold inputPairs at he
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact c1
      · exact c2
      · exact c3
    · revert he
      cases pk.pub.sys.preprocessedCommit with
      | none => intro he; simp at he
      | some _ =>
        intro he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact hfx
  · unfold inputPairs at he
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact b1
      · exact b2
      · exact b3
    · revert he
      cases pk.pub.sys.preprocessedCommit with
      | none => intro he; simp at he
      | some _ =>
        intro he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact b4

end NoQuery

/-! ## No query in the round openings -/

section Rounds

/-- A folding round records every position of its tree. -/
theorem cover_friStepMO (G : DomainSep.KeyedInput → Digest) (alg : HidingAlg)
    (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel i : ℕ)
    (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    Cover (saltedMats [alg.friRound ch sched r.betas i] (salts.fri i))
      ((friStepMO alg salts ch sched bits fuel i r).run G).2 := by
  simp only [friStepMO, OracleComp.run_bind, OracleComp.run_pure]
  exact cover_saltedCommitTO _ G _ _ _

/-- The folding phase keeps, for each round, a table recording every position of the round
tree. -/
theorem cover_friRunMO (G : DomainSep.KeyedInput → Digest) (alg : HidingAlg)
    (salts : HidingSalts) (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ)
    (s : ChallengerState) : ∀ i,
    ((friRunMO alg salts ch sched bits fuel s i).run G).2.length = i ∧
      ∀ k < i, ∀ d, Cover (saltedMats [alg.friRound ch sched
          (nthD ((friRunMO alg salts ch sched bits fuel s i).run G).2 k d).1.betas k]
          (salts.fri k))
        (nthD ((friRunMO alg salts ch sched bits fuel s i).run G).2 k d).2
  | 0 => ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | i + 1 => by
    have IH := cover_friRunMO G alg salts ch sched bits fuel s i
    simp only [friRunMO, OracleComp.run_bind, OracleComp.run_pure]
    generalize (friRunMO alg salts ch sched bits fuel s i).run G = P at IH ⊢
    obtain ⟨h1, h2⟩ := IH
    refine ⟨by simp [h1], fun k hk d => ?_⟩
    by_cases hki : k < i
    · rw [nthD_append_lt _ _ _ _ (by omega)]
      exact h2 k hki d
    · have hk' : k = i := by omega
      subst hk'
      rw [nthD_append_of_length h1]
      exact cover_friStepMO G alg salts ch sched bits fuel k P.1

/-- The positions a round opening opens lie in its tree. -/
theorem lt_of_mem_roundIdx {indices : Array ℕ} {q c m Lm : ℕ}
    (hidx : ∀ i ∈ indices, i < 2 ^ Lm) (hm : Lm ≤ m + c) :
    ∀ x ∈ Array.ofFn (n := q) (fun k => indices.getD k.val 0 >>> c), x < 2 ^ m := by
  intro x hx
  obtain ⟨t, rfl⟩ := Array.mem_ofFn.mp hx
  have hi : indices.getD t.val 0 < 2 ^ Lm := by
    rw [Array.getD_eq_getD_getElem?]
    cases h : indices[t.val]? with
    | none => exact Nat.two_pow_pos _
    | some v => exact hidx v (Array.mem_of_getElem? h)
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add]
  exact lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem queryBound_zero_roundOpeningMO (numQueries : ℕ) (arities : List ℕ)
    (salts : HidingSalts) (indices : Array ℕ) (M : Matrix Ext) (i : ℕ) {t : NodeTable} {Lm : ℕ}
    (hcov : Cover (saltedMats [M] (salts.fri i)) t) (hidx : ∀ x ∈ indices, x < 2 ^ Lm)
    (hM : Lm ≤ Merkle.maxLogHeight (dimsOf [M]).toList + cumLogArity arities (i + 1)) :
    (roundOpeningMO numQueries arities salts indices M i t).QueryBound 0 := by
  unfold roundOpeningMO
  exact (queryBound_zero_hidingProofMO _ _ [M] (salts.fri i) hcov
    (lt_of_mem_roundIdx hidx hM)).bind fun _ => queryBound_pure _ 0

/-- The folding rounds are tall enough for the query indices: the index of a query, shifted by
the arities of the rounds up to round `i`, is a position of the round-`i` tree. -/
def RoundHeightsOk (pk : ProvingKey) (alg : HidingAlg) : Prop :=
  ∀ (sr : StarkRun) ch sched betas i,
    i < (scheduleOfShape pk.pub.sys.fri
      (claimShape (claimsOfRun pk.pub sr (alg.opened sr.ch)))).length →
    logMaxHeight pk.pub.sys.fri.logBlowup
        (claimShape (claimsOfRun pk.pub sr (alg.opened sr.ch))) ≤
      Merkle.maxLogHeight (dimsOf [alg.friRound ch sched betas i]).toList +
        cumLogArity (scheduleOfShape pk.pub.sys.fri
          (claimShape (claimsOfRun pk.pub sr (alg.opened sr.ch)))) (i + 1)

/-- **The round openings make no query** when the rounds are tall enough for the query indices:
`RoundsPhaseFresh … 0`. -/
theorem roundsPhaseFresh_zero {nF H L : ℕ} (pk : ProvingKey) (alg : HidingAlg)
    (claims : Claims) (fuel : ℕ) (l₀ : Log ByteAns) (hheights : RoundHeightsOk pk alg) :
    RoundsPhaseFresh (nF := nF) (H := H) (L := L) pk alg claims fuel l₀ 0 := by
  intro σ p l₁ _ q l₂ hq l₃
  refine le_of_eq (nfP_eq_zero_of_queryBound_zero ?_ l₃)
  have hq1 : q.1 = (phaseFri pk alg (saltsOf σ) fuel p.1).run (Log.toFun l₂ fun _ => default) := by
    rw [← hq.run_toFun (fun _ => default), run_withCount_fst]
  have hidx := indices_friOutMO_lt (Log.toFun l₂ fun _ => default) pk.pub.sys.fri alg (saltsOf σ)
    p.1.1.ch fuel (claimsOfRun pk.pub p.1.1 (alg.opened p.1.1.ch)) p.1.1.state
  obtain ⟨hS, hL⟩ := run_friOutMO (Log.toFun l₂ fun _ => default) pk.pub.sys.fri alg (saltsOf σ)
    p.1.1.ch fuel (claimsOfRun pk.pub p.1.1 (alg.opened p.1.1.ch)) p.1.1.state
  have hcov := (cover_friRunMO (Log.toFun l₂ fun _ => default) alg (saltsOf σ) p.1.1.ch
    (schedOf (Log.toFun l₂ fun _ => default) pk.pub.sys.fri
      (claimsOfRun pk.pub p.1.1 (alg.opened p.1.1.ch)) p.1.1.state).1
    pk.pub.sys.fri.commitPowBits fuel
    (schedOf (Log.toFun l₂ fun _ => default) pk.pub.sys.fri
      (claimsOfRun pk.pub p.1.1 (alg.opened p.1.1.ch)) p.1.1.state).2
    (scheduleOfShape pk.pub.sys.fri
      (claimShape (claimsOfRun pk.pub p.1.1 (alg.opened p.1.1.ch)))).length).2
  unfold phaseRounds
  rw [hq1]
  unfold phaseFri
  rw [hL]
  refine queryBound_zero_mapO _ _ fun i hi => ?_
  have hi' := List.mem_range.mp hi
  refine queryBound_zero_roundOpeningMO _ _ _ _ _ i ?_ hidx (hheights _ _ _ _ i hi')
  rw [hS]
  exact hcov i hi' _

end Rounds

end Cryptix.CertiFRI.Zk.WholeProof
