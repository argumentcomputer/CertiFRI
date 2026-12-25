import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoKeyOrigin

/-!
# Where the keys of the memoized trees come from

A tree that keeps its nodes (`nodeFromTO`) queries node inputs whose left child is an answer of
the log, and leaf inputs of its height groups; it returns an answer of the log
(`qokp_nodeFromTO`). A salted leaf input ends with the salt of its coordinate, which is a salt of
the table when the height groups fit it (`saltHit_leaf`), so a salted commitment from the table
queries only keys that carry an earlier answer in their `Wset` or a salt of the table
(`qokp_saltedCommitTO`).

The STARK part, whose first transcript input carries the stage-1 root at offset `oOf pk`, and
the FRI part, whose round `i` is salted from tape `i + 3`, keep every transcript input led by an
answer; the openings make no query. Hence `CodeKeysFrom pk fuel (fun _ => Wset (oOf pk))` for
algebraic parts with `MemoShape` and at most `nF` rounds (`codeKeysFrom_memo`), and the
unpredictability bounds at `w = 2` (`proverUnpredictable_memo`, `simUnpredictable_memo`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

section Tree

variable {Q : Log ByteAns → DomainSep.KeyedInput → Prop}

/-- A query, then a continuation from every log that holds its answer. -/
theorem QOKP.queryThen {α : Type} {x : DomainSep.KeyedInput} {g : Digest → OracleComp ByteAns α}
    {l : Log ByteAns} {P : α → Log ByteAns → Prop} (hx : Q l x)
    (hk : ∀ y l₁, l <+: l₁ → (⟨x, y⟩ : Sigma ByteAns) ∈ l₁ → QOKP Q (g y) l₁ P) :
    QOKP Q ((OracleComp.query x).bind g) l P :=
  QOKP.query (k := g) hx hk

/-- The result is an answer of the log. -/
def IsAns (d : Digest) (l : Log ByteAns) : Prop := ∃ x, (⟨x, d⟩ : Sigma ByteAns) ∈ l

theorem IsAns.mono {d : Digest} {l l' : Log ByteAns} (h : IsAns d l) (hl : l <+: l') :
    IsAns d l' :=
  let ⟨x, hx⟩ := h
  ⟨x, hl.subset hx⟩

/-- **A node input with an answer as left child** has it in its `Wset`. -/
theorem ansOr_nodeInput {o : ℕ} {S : DomainSep.KeyedInput → Prop} (sep : DomainSep)
    {l : Log ByteAns} {a : Digest} (ha : IsAns a l) (b : Digest) :
    AnsOr (Wset o) S l (sep.nodeInput a b) := by
  obtain ⟨x, hx⟩ := ha
  refine Or.inl ⟨⟨x, a⟩, hx, mem_Wset (Or.inl ?_)⟩
  show bl a.toBytes <+: bl (a.toBytes ++ b.toBytes)
  rw [bl_append]
  exact List.prefix_append _ _

variable (sep : DomainSep) {R : Type} (enc : Array R → ByteArray) (ms : List (Matrix R))

theorem qokp_injectAtO (hnode : ∀ l a b, IsAns a l → Q l (sep.nodeInput a b)) {h j : ℕ}
    (hleaf : (ms.any fun M => M.logHeight = h) = true →
      ∀ l, Q l (sep.leafInput (enc (Merkle.Tree.groupAt ms h j).toArray)))
    {c : Digest} {l : Log ByteAns} (hc : IsAns c l) :
    QOKP Q (injectAtO sep enc ms h j c) l fun r l' => IsAns r l' := by
  unfold injectAtO
  split_ifs with hany
  · refine QOKP.queryThen (hleaf hany l) fun r l₁ hl₁ _ => ?_
    exact QOKP.query (k := OracleComp.pure) (hnode l₁ c r (hc.mono hl₁))
      fun y l₂ _ hy => QOKP.pure ⟨_, hy⟩
  · exact QOKP.pure hc

/-- **The keys of a tree that keeps its nodes**: node inputs carry their left child, an answer;
leaf inputs are those of the height groups; the result is an answer. -/
theorem qokp_nodeFromTO (hnode : ∀ l a b, IsAns a l → Q l (sep.nodeInput a b)) (top : ℕ)
    (hleaf : ∀ h j, h ≤ top → j < 2 ^ h → (ms.any fun M => M.logHeight = h) = true →
      ∀ l, Q l (sep.leafInput (enc (Merkle.Tree.groupAt ms h j).toArray)))
    (htop : (ms.any fun M => M.logHeight = top) = true) :
    ∀ dist h j (l : Log ByteAns), h + dist = top → j < 2 ^ h →
      QOKP Q (nodeFromTO sep enc ms dist h j) l fun r l' => IsAns r.1 l'
  | 0, h, j, l, hh, hj => by
    have e : h = top := by omega
    subst e
    exact QOKP.queryThen (hleaf h j le_rfl hj htop l) fun d l₁ _ hd => QOKP.pure ⟨_, hd⟩
  | dist + 1, h, j, l, hh, hj => by
    have hp : 2 ^ (h + 1) = 2 ^ h * 2 := pow_succ 2 h
    refine (qokp_nodeFromTO hnode top hleaf htop dist (h + 1) (2 * j) l (by omega)
      (by omega)).bind fun a l₁ _ ha => ?_
    refine (qokp_nodeFromTO hnode top hleaf htop dist (h + 1) (2 * j + 1) l₁ (by omega)
      (by omega)).bind fun b l₂ hl₂ _ => ?_
    refine QOKP.queryThen (hnode l₂ a.1 b.1 (ha.mono hl₂)) fun c l₃ _ hc => ?_
    refine (qokp_injectAtO sep enc ms hnode (fun hany => hleaf h j (by omega) hj hany)
      ⟨_, hc⟩).bind fun d l₄ _ hd => QOKP.pure hd

end Tree

/-! ## Salted leaves -/

section Salted

variable {nF H L : ℕ} {T : Type}

/-- **A salted leaf of a tree that fits the table carries a salt of the table.** -/
theorem saltHit_leaf (sep : DomainSep) (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (hsnoc : ∀ (xs : List (T ⊕ Wire.Salt)) (s : Wire.Salt),
      enc (xs ++ [Sum.inr s]).toArray = enc xs.toArray ++ s.toBytes)
    {ms : List (Matrix T)} (hfit : DimsFit H L (saltGroups (dimsOf ms).toList))
    (σ : SaltRnd nF H L) (t : Fin (nF + 3)) {h j : ℕ}
    (hle : h ≤ Merkle.maxLogHeight (dimsOf ms).toList) (hj : j < 2 ^ h)
    (hany : (ms.any fun M => M.logHeight = h) = true) :
    SaltHit σ (sep.leafInput
      (enc (Merkle.Tree.groupAt (saltedMats ms (tapeOf (σ t))) h j).toArray)) := by
  have hmem : h ∈ saltGroups (dimsOf ms).toList :=
    Cryptix.CertiFRI.Oracle.mem_saltGroups.mpr ⟨hle, by rw [Merkle.hasHeight_dimsOf]; exact hany⟩
  obtain ⟨h1, h2⟩ := hfit h hmem
  have hg : Merkle.Tree.groupAt (saltedMats ms (tapeOf (σ t))) h j =
      (Merkle.Tree.groupAt ms h j).map Sum.inl ++ [Sum.inr (tapeOf (σ t) h j)] :=
    groupAt_saltedMs ms (tapeOf (σ t)) hany hle j
  refine ⟨t, ⟨h, h1⟩, ⟨j, by omega⟩, ?_⟩
  show (σ t ⟨h, h1⟩ ⟨j, _⟩).toBytes.data.toList <:+
    (enc (Merkle.Tree.groupAt (saltedMats ms (tapeOf (σ t))) h j).toArray).data.toList
  rw [hg, hsnoc, tapeOf_eq (σ t) h1 (by omega), ByteArray.data_append, Array.toList_append]
  exact List.suffix_append _ _

/-- **The keys of a salted commitment from the table**: node inputs carry an answer in their
`Wset`, leaf inputs a salt of the table; the root is an answer. -/
theorem qokp_saltedCommitTO {o : ℕ} (sep : DomainSep) (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (hsnoc : ∀ (xs : List (T ⊕ Wire.Salt)) (s : Wire.Salt),
      enc (xs ++ [Sum.inr s]).toArray = enc xs.toArray ++ s.toBytes)
    {ms : List (Matrix T)} (hne : ms ≠ []) (hfit : DimsFit H L (saltGroups (dimsOf ms).toList))
    (σ : SaltRnd nF H L) (t : Fin (nF + 3)) (l : Log ByteAns) :
    QOKP (AnsOr (Wset o) (SaltHit σ)) (saltedCommitTO sep enc ms (tapeOf (σ t))) l
      fun r l' => IsAns r.1 l' := by
  unfold saltedCommitTO
  refine qokp_nodeFromTO sep enc _ (fun l a b ha => ansOr_nodeInput sep ha b) _ ?_
    (any_maxLogHeight (saltedMats_ne_nil hne _)) _ 0 0 l (by omega) (by simp)
  intro h j hle hj hany l'
  rw [maxLogHeight_saltedMats] at hle
  have hany' : (ms.any fun M => M.logHeight = h) = true :=
    (any_saltedMs ms (tapeOf (σ t)) h).symm.trans hany
  exact Or.inr (saltHit_leaf sep enc hsnoc hfit σ t hle hj hany')

end Salted

/-! ## The phases -/

section Phases

variable {nF H L : ℕ}

theorem QOKP.withRun {Q : Log ByteAns → DomainSep.KeyedInput → Prop} {α : Type}
    {c : OracleComp ByteAns α} {l : Log ByteAns} {P : α → Log ByteAns → Prop}
    (hc : QOKP Q c l P) :
    QOKP Q c l fun a l' => P a l' ∧ a = c.run (Log.toFun l' fun _ => default) :=
  ⟨hc.1, fun a l' ho => ⟨hc.2 a l' ho, (ho.run_toFun _).symm⟩⟩

/-- **The STARK part**: its transcript inputs are led by an answer (the first one by the
stage-1 root at offset `oOf pk`), its trees are salted from tapes `0, 1, 2`. -/
theorem qokp_starkRunMO (pk : ProvingKey) (alg : HidingAlg) (claims : Claims)
    (σ : SaltRnd nF H L) {h LS NN : ℕ} (hs : StarkTreesOk alg H L h LS NN) (l : Log ByteAns) :
    QOKP (AnsOr (Wset (oOf pk)) (SaltHit σ)) (starkRunMO pk alg (saltsOf σ) claims) l
      fun p l' => Lead (oOf pk) l' p.1.state := by
  unfold starkRunMO
  refine (qokp_saltedCommitTO .v6ZkSingle saltedEntriesBytes saltedEntriesBytes_snoc
    hs.stage1.ne hs.stage1.fit σ ⟨0, by omega⟩ l).bind fun c1 l₁ _ hc1 => ?_
  have hL : Lead (oOf pk) l₁ (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub c1.1 claims)) := by
    obtain ⟨x, hx⟩ := hc1
    exact ⟨⟨x, c1.1⟩, hx, Or.inr (firstMsg_bytes pk c1.1 claims)⟩
  refine (qokp_lookupChallengesO .v6ZkSingle hL).bind fun lc l₂ _ hlc => ?_
  refine (qokp_saltedCommitTO .v6ZkSingle saltedEntriesBytes saltedEntriesBytes_snoc
    (hs.stage2 _ _).ne (hs.stage2 _ _).fit σ ⟨1, by omega⟩ l₂).bind fun c2 l₃ hl₃ _ => ?_
  refine (qokp_sampleExt3O .v6ZkSingle ((hlc.mono hl₃).obs3 _)).bind fun alpha l₄ _ ha => ?_
  refine (qokp_saltedCommitTO .v6ZkSingle saltedEntriesBytes saltedEntriesBytes_snoc
    (hs.quotient _ _ _).ne (hs.quotient _ _ _).fit σ ⟨2, by omega⟩ l₄).bind
    fun c3 l₅ hl₅ _ => ?_
  exact (qokp_sampleExt3O .v6ZkSingle ((ha.mono hl₅).observe3 _)).bind fun _ _ _ hz =>
    QOKP.pure hz

/-- Round `i < nF` of the folding phase, its tree salted from tape `i + 3`. -/
theorem qokp_friStepMO {o hF LSF NNF : ℕ} (alg : HidingAlg) (σ : SaltRnd nF H L)
    (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel i : ℕ)
    (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) (hi : i < nF)
    (hT : TreeOkG [alg.friRound ch sched r.betas i] H L hF LSF NNF) {l : Log ByteAns}
    (h : Lead o l r.state) :
    QOKP (AnsOr (Wset o) (SaltHit σ)) (friStepMO alg (saltsOf σ) ch sched bits fuel i r) l
      fun p l' => Lead o l' p.1.state := by
  unfold friStepMO
  rw [saltsOf_fri_of_lt σ hi]
  refine (qokp_saltedCommitTO .v6ZkSingle saltedExt3EntriesBytes saltedExt3EntriesBytes_snoc
    hT.ne hT.fit σ ⟨i + 3, by omega⟩ l).bind fun ct l₁ hl₁ _ => ?_
  refine (qokp_powCheckMO .v6ZkSingle bits fuel ((h.mono hl₁).observe3 _)).bind
    fun pw l₂ _ hpw => ?_
  exact (qokp_sampleExt3O .v6ZkSingle hpw).bind fun _ _ _ hb => QOKP.pure hb

theorem qokp_friRunMO {o hF LSF NNF : ℕ} (alg : HidingAlg) (σ : SaltRnd nF H L)
    (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ) (s : ChallengerState)
    (hFr : FriTreesOk alg H L hF LSF NNF) :
    ∀ (i : ℕ) (l : Log ByteAns), i ≤ nF → Lead o l s →
      QOKP (AnsOr (Wset o) (SaltHit σ)) (friRunMO alg (saltsOf σ) ch sched bits fuel s i) l
        fun p l' => Lead o l' p.1.state
  | 0, _, _, h => QOKP.pure h
  | i + 1, l, hi, h =>
    (qokp_friRunMO alg σ ch sched bits fuel s hFr i l (by omega) h).bind fun rl _ _ hrl =>
      (qokp_friStepMO alg σ ch sched bits fuel i rl.1 (by omega) (hFr ch sched rl.1.betas i)
        hrl).bind fun _ _ _ hrt => QOKP.pure hrt

/-- **The FRI part**, with at most `nF` rounds. -/
theorem qokp_friOutMO {o hF LSF NNF : ℕ} (params : FriParams) (alg : HidingAlg)
    (σ : SaltRnd nF H L) (ch : StarkChal) (fuel : ℕ)
    (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState)
    (hFr : FriTreesOk alg H L hF LSF NNF)
    (hn : (scheduleOfShape params (claimShape claims)).length ≤ nF) {l : Log ByteAns}
    (h : Lead o l s) :
    QOKP (AnsOr (Wset o) (SaltHit σ)) (friOutMO params alg (saltsOf σ) ch fuel claims s) l
      fun _ _ => True := by
  unfold friOutMO
  refine (qokp_scheduleO .v6ZkSingle _ _ (h.obs3 _)).bind fun sched l₁ _ hs => ?_
  refine (qokp_friRunMO alg σ ch sched.1 _ fuel sched.2 hFr _ l₁ hn hs).bind
    fun rr l₂ _ hrr => ?_
  refine (qokp_powCheckMO .v6ZkSingle _ fuel (hrr.obs3 _)).bind fun pq l₃ _ hpq => ?_
  exact (qokp_sampleIndicesO .v6ZkSingle _ _ _ l₃ hpq).bind fun _ _ _ _ => QOKP.pure trivial

/-- **The input openings make no query** after a STARK part and a FRI part computed against
any oracles. -/
theorem qb_zero_phaseInputs (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) (fx : NodeTable) (G₁ G₂ : DomainSep.KeyedInput → Digest)
    (hheights : InputHeightsOk pk alg) (hfx : Cover (saltedMats pk.fixed pk.fixedSalt) fx) :
    (phaseInputs pk alg salts fx ((starkRunMO pk alg salts claims).run G₁)
      ((phaseFri pk alg salts fuel ((starkRunMO pk alg salts claims).run G₁)).run G₂)).QueryBound
      0 := by
  obtain ⟨c1, c2, c3⟩ := cover_starkRunMO G₁ pk alg salts claims
  generalize (starkRunMO pk alg salts claims).run G₁ = p at c1 c2 c3 ⊢
  have hidx := indices_friOutMO_lt G₂ pk.pub.sys.fri alg salts p.1.ch fuel
    (claimsOfRun pk.pub p.1 (alg.opened p.1.ch)) p.1.state
  obtain ⟨b1, b2, b3, b4⟩ := hheights p.1
  unfold phaseInputs
  refine queryBound_zero_mapO _ _ fun e he => ?_
  refine queryBound_zero_inputOpeningMO _ _ _ e.1 ?_ hidx ?_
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

/-- **The round openings make no query** after a FRI part computed against any oracle. -/
theorem qb_zero_phaseRounds (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (fuel : ℕ) (p : StarkRun × NodeTable × NodeTable × NodeTable)
    (G : DomainSep.KeyedInput → Digest) (hheights : RoundHeightsOk pk alg) :
    (phaseRounds pk alg salts p ((phaseFri pk alg salts fuel p).run G)).QueryBound 0 := by
  have hidx := indices_friOutMO_lt G pk.pub.sys.fri alg salts p.1.ch fuel
    (claimsOfRun pk.pub p.1 (alg.opened p.1.ch)) p.1.state
  obtain ⟨hS, hL⟩ := run_friOutMO G pk.pub.sys.fri alg salts p.1.ch fuel
    (claimsOfRun pk.pub p.1 (alg.opened p.1.ch)) p.1.state
  have hcov := (cover_friRunMO G alg salts p.1.ch
    (schedOf G pk.pub.sys.fri (claimsOfRun pk.pub p.1 (alg.opened p.1.ch)) p.1.state).1
    pk.pub.sys.fri.commitPowBits fuel
    (schedOf G pk.pub.sys.fri (claimsOfRun pk.pub p.1 (alg.opened p.1.ch)) p.1.state).2
    (scheduleOfShape pk.pub.sys.fri
      (claimShape (claimsOfRun pk.pub p.1 (alg.opened p.1.ch)))).length).2
  unfold phaseRounds
  unfold phaseFri
  rw [hL]
  refine queryBound_zero_mapO _ _ fun i hi => ?_
  have hi' := List.mem_range.mp hi
  refine queryBound_zero_roundOpeningMO _ _ _ _ _ i ?_ hidx (hheights _ _ _ _ i hi')
  rw [hS]
  exact hcov i hi' _

theorem qb_zero_phaseInputs' (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) (fx : NodeTable) (G₁ G₂ : DomainSep.KeyedInput → Digest)
    (hheights : InputHeightsOk pk alg) (hfx : Cover (saltedMats pk.fixed pk.fixedSalt) fx)
    {p : StarkRun × NodeTable × NodeTable × NodeTable}
    {q : FriRun × List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)}
    (hp : p = (starkRunMO pk alg salts claims).run G₁)
    (hq : q = (phaseFri pk alg salts fuel p).run G₂) :
    (phaseInputs pk alg salts fx p q).QueryBound 0 := by
  subst hq hp
  exact qb_zero_phaseInputs pk alg salts claims fuel fx G₁ G₂ hheights hfx

theorem qb_zero_phaseRounds' (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (fuel : ℕ) (p : StarkRun × NodeTable × NodeTable × NodeTable)
    {q : FriRun × List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)}
    (G : DomainSep.KeyedInput → Digest) (hheights : RoundHeightsOk pk alg)
    (hq : q = (phaseFri pk alg salts fuel p).run G) :
    (phaseRounds pk alg salts p q).QueryBound 0 := by
  subst hq
  exact qb_zero_phaseRounds pk alg salts fuel p G hheights

/-- **The keys of the memoized code**: from the empty log, every query of the code on an
algebraic part with `MemoShape` and at most `nF` rounds carries an answer in its `Wset` at the
offset `oOf pk`, or a salt of the table. -/
theorem qok_codeK (pk : ProvingKey) (fuel : ℕ) (st : KStmt) (alg : HidingAlg)
    (σ : SaltRnd nF H L) {h LS NN hF LSF NNF nR TS : ℕ}
    (hs : MemoShape pk alg H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hfx : Cover (saltedMats pk.fixed pk.fixedSalt) st.2) :
    QOK (AnsOr (Wset (oOf pk)) (SaltHit σ)) (codeK pk fuel st alg (saltsOf σ)) [] := by
  have key : QOKP (AnsOr (Wset (oOf pk)) (SaltHit σ))
      (hidingSingleProofMOWith pk alg (saltsOf σ) st.1 fuel st.2) [] fun _ _ => True := by
    unfold hidingSingleProofMOWith
    refine (qokp_starkRunMO pk alg st.1 σ hs.stark []).withRun.bind fun p l₁ _ hp => ?_
    refine (qokp_friOutMO pk.pub.sys.fri alg σ p.1.ch fuel _ p.1.state hs.fri
      ((hs.shape p.1).1.trans hnR) hp.1).withRun.bind fun q l₂ _ hq => ?_
    have hi := qb_zero_phaseInputs' pk alg (saltsOf σ) st.1 fuel st.2 _ _ hs.inputs hfx hp.2 hq.2
    have hr := qb_zero_phaseRounds' pk alg (saltsOf σ) fuel p _ hs.rounds hq.2
    exact (qokp_of_queryBound_zero hi l₂).bind fun _ l₃ _ _ =>
      (qokp_of_queryBound_zero hr l₃).bind fun _ _ _ _ => QOKP.pure trivial
  unfold codeK HidingProverKeyed.hidingSingleProveMOWith
  exact (key.bind fun _ _ _ _ => QOKP.pure (P := fun _ _ => True) trivial).1

/-- **`CodeKeysFrom` of the memoized code**, with `W = Wset (oOf pk)` (at most two digests,
`card_Wset_le`) and `Ok = MemoShape …`, when the shape allows at most `nF` rounds. -/
theorem codeKeysFrom_memo (pk : ProvingKey) (fuel : ℕ) {h LS NN hF LSF NNF nR TS : ℕ}
    (hnR : nR ≤ nF) :
    CodeKeysFrom pk fuel (fun _ => Wset (oOf pk))
      (fun alg => MemoShape pk alg H L h LS NN hF LSF NNF nR TS) nF H L :=
  fun st alg σ hfx hs => qok_codeK pk fuel st alg σ hs hnR hfx

end Phases

/-! ## Unpredictability of the keyed prover and of the simulator -/

section Unpred

open Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

/-- **`ProverUnpredictable` of the keyed prover** at `N · 2 / |Digest| + (nF + 3) · H · L / |Salt|`
for algebraic parts with `MemoShape` and at most `nF` rounds, for any relation whose statements
carry a covering table. -/
theorem proverUnpredictable_memo (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) {h LS NN hF LSF NNF nR TS N : ℕ}
    (hs : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hq : ∀ st wt ρ, (wholeProve C₀ pk fuel algOf nF H L st wt ρ).QueryBound N) :
    ProverUnpredictable Rel (wholeProve C₀ pk fuel algOf nF H L)
      (N * (((2 : ℕ) : ℝ) / Fintype.card Digest) +
        ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) :=
  proverUnpredictable_of_keys C₀ Rel pk hcov fuel algOf (codeKeysFrom_memo pk fuel hnR) hs hq
    fun _ x => card_Wset_le _ x

/-- **`SimUnpredictable` of the per-mask simulator** at
`B · 2 / |Digest| + (nF + 3) · H · L / |Salt|` for layouts with `MemoShape`, at most `nF` rounds
and at most `N ≤ B` queries. -/
theorem simUnpredictable_memo (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2)
    (fuel : ℕ) (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) {β : Type}
    (V : (x : Cf) → Polynomial Fp3Model → (Fin R → Polynomial Fp3Model) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    {h LS NN hF LSF NNF nR TS N : ℕ}
    (hs : ∀ cl c v, MemoShape pk (lay cl c v) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hq : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound N) (hNB : N ≤ B) :
    SimUnpredictable Rel (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec V lay nF H L B)
      (B * (((2 : ℕ) : ℝ) / Fintype.card Digest) +
        ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) :=
  simUnpredictable_of_keys C₀ NumOf rd Rel pk hcov fuel dummy toC dec V lay
    (codeKeysFrom_memo pk fuel hnR) hs hq hNB fun _ x => card_Wset_le _ x

end Unpred

end Cryptix.CertiFRI.Zk.WholeProof
