import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoSkelChal

/-!
# Skeletons of the memoized prover

Two runs of the memoized hiding prover on algebraic engines `alg₁`, `alg₂`, with the same key,
salt tapes, claims, fuel and fixed table, have the same skeleton when every branching point
agrees: equal tree dimensions (`SameDimsK`) and claims of the same shape (`ClaimShapeEq`) fix the
trees, the number of rounds, the schedule widths and the opening layouts.

Everything is first proved for a key relation `R` and a relation `SR` of challenger states that
satisfy `ProverSkels R SR`: `R` contains `LeafRel .v6ZkSingle`, observing one value keeps `SR`,
and the challenger draws (`sampleExt3O`, `scheduleO`, `powCheckMO`, `sampleIndicesO`) from
`SR`-related states have the same skeleton with equal draws and `SR`-related end states. Where
the two engines observe different values (the accumulators, the claimed values, the final
polynomial), the observed states are assumed `SR`-related.

* `skel_starkRunMO`, `skel_inputOpeningMO`, `skel_roundOpeningMO`, `skel_mapO`,
  `skel_friStepMO`, `skel_friRunMO`, `skel_friOutMO`, `skel_chalPrefixMO_gen`,
  `skel_hidingSingleProofMOWith_gen`.
* The challenge prefixes are related by `PrefixRel`, which gives equal STARK challenges, schedule
  and folding challenges (`PrefixRel.chal_eq`).
* The proofs are related by `ProofRel`: the observed values are those of each engine at common
  challenges, and `algPartOf p₁ = algPartOf p₂ → p₁ = p₂`, since every field outside the
  algebraic part is a commitment, a transcript draw, a witness of proof of work or an
  authentication path, all equal on the two sides.

Two instances:

* `skel_hidingSingleProofMOWith`, `skel_hidingSingleProveMOWith`: key relation
  `ChalKeyRel .v6ZkSingle`, state relation `ChalRel` (equal output buffers and exhausted flags),
  under `SameDimsK`, `ClaimShapeEq` and `ObsEmptyEq` (the claimed values, and the final
  polynomials, are empty on both sides or on neither: an empty observation keeps the output
  buffer, a nonempty one empties it).
* `skel_hidingSingleProofMOWith_eqObs`, `skel_hidingSingleProveMOWith_eqObs`,
  `skel_chalPrefixMO_eqObs`: engines with equal accumulators, opened values and final
  polynomials; key relation `LeafRel .v6ZkSingle`, state relation `Eq`; the proofs are equal
  outside the opened rows and the sibling values (`ProofEqExcept`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)
open Cryptix.CertiFRI.Exec

/-! ## The premises on the relations -/

section Premises

/-- The relations `R` of keys and `SR` of challenger states support the prover: `R` contains the
leaf relation of the single-proof domain, observing one value keeps `SR`, and the challenger
draws from `SR`-related states have the same skeleton, equal draws and `SR`-related ends. -/
structure ProverSkels (R : DomainSep.KeyedInput → DomainSep.KeyedInput → Prop)
    (SR : ChallengerState → ChallengerState → Prop) : Prop where
  leaf : ∀ x x', LeafRel .v6ZkSingle x x' → R x x'
  observe : ∀ s₁ s₂ (o : Observation Goldilocks Ext Digest), SR s₁ s₂ →
    SR (s₁.observe3 o) (s₂.observe3 o)
  ext3 : ∀ s₁ s₂, SR s₁ s₂ →
    Skel R (fun a b : Ext × ChallengerState => a.1 = b.1 ∧ SR a.2 b.2)
      (sampleExt3O .v6ZkSingle s₁) (sampleExt3O .v6ZkSingle s₂)
  sched : ∀ s₁ s₂ (mw mo : ℕ), SR s₁ s₂ →
    Skel R (fun a b : TensorSchedule Ext × ChallengerState => a.1 = b.1 ∧ SR a.2 b.2)
      (scheduleO .v6ZkSingle s₁ mw mo) (scheduleO .v6ZkSingle s₂ mw mo)
  pow : ∀ (bits fuel : ℕ) s₁ s₂, SR s₁ s₂ →
    Skel R (fun a b : Goldilocks × Bool × ChallengerState =>
        a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ SR a.2.2 b.2.2)
      (powCheckMO .v6ZkSingle bits fuel s₁) (powCheckMO .v6ZkSingle bits fuel s₂)
  idx : ∀ (bits n : ℕ) s₁ s₂, SR s₁ s₂ →
    Skel R (· = ·) (sampleIndicesO .v6ZkSingle bits n s₁) (sampleIndicesO .v6ZkSingle bits n s₂)

/-- The challenger skeletons between states with equal output buffers and exhausted flags. -/
theorem proverSkels_chalRel : ProverSkels (ChalKeyRel .v6ZkSingle) ChalRel where
  leaf _ _ h := chalKeyRel_of_leafRel h
  observe _ _ o h := h.observe3 o
  ext3 _ _ h := skel_sampleExt3O _ h
  sched _ _ mw mo h := skel_scheduleO _ h mw mo
  pow bits fuel _ _ h := skel_powCheckMO _ bits fuel h
  idx bits n _ _ h := skel_sampleIndicesO _ bits n h

/-- The challenger skeletons between equal states. -/
theorem proverSkels_eq : ProverSkels (LeafRel .v6ZkSingle) (· = ·) where
  leaf _ _ h := h
  observe _ _ _ h := by rw [h]
  ext3 _ _ h := by
    subst h
    exact Skel.mono (fun _ _ h => h) (fun _ _ h => by subst h; exact ⟨rfl, rfl⟩)
      (skel_sampleExt3O_eq _ _)
  sched _ _ mw mo h := by
    subst h
    exact Skel.mono (fun _ _ h => h) (fun _ _ h => by subst h; exact ⟨rfl, rfl⟩)
      (skel_scheduleO_eq _ _ mw mo)
  pow bits fuel _ _ h := by
    subst h
    exact Skel.mono (fun _ _ h => h) (fun _ _ h => by subst h; exact ⟨rfl, rfl, rfl⟩)
      (skel_powCheckMO_eq _ bits fuel _)
  idx bits n _ _ h := by
    subst h
    exact skel_sampleIndicesO_eq _ bits n _

end Premises

/-! ## Lists of computations -/

section MapO

variable {R : DomainSep.KeyedInput → DomainSep.KeyedInput → Prop}

theorem skel_mapO {α₁ α₂ β₁ β₂ : Type} {P : α₁ → α₂ → Prop} {Res : β₁ → β₂ → Prop}
    {f₁ : α₁ → OracleComp ByteAns β₁} {f₂ : α₂ → OracleComp ByteAns β₂}
    (hf : ∀ a b, P a b → Skel R Res (f₁ a) (f₂ b)) :
    ∀ {l₁ : List α₁} {l₂ : List α₂}, List.Forall₂ P l₁ l₂ →
      Skel R (List.Forall₂ Res) (mapO f₁ l₁) (mapO f₂ l₂)
  | _, _, .nil => skel_pure .nil
  | _, _, .cons h hs => (hf _ _ h).bind fun _ _ hb =>
      (skel_mapO hf hs).bind fun _ _ hbs => skel_pure (.cons hb hbs)

theorem skel_mapO_same {α β₁ β₂ : Type} {Res : β₁ → β₂ → Prop}
    {f₁ : α → OracleComp ByteAns β₁} {f₂ : α → OracleComp ByteAns β₂}
    (hf : ∀ a, Skel R Res (f₁ a) (f₂ a)) :
    ∀ l : List α, Skel R (List.Forall₂ Res) (mapO f₁ l) (mapO f₂ l)
  | [] => skel_pure .nil
  | a :: l => (hf a).bind fun _ _ hb =>
      (skel_mapO_same hf l).bind fun _ _ hbs => skel_pure (.cons hb hbs)

theorem skel_mapO_eq {α β : Type} {f₁ f₂ : α → OracleComp ByteAns β}
    (hf : ∀ a, Skel R (· = ·) (f₁ a) (f₂ a)) :
    ∀ l : List α, Skel R (· = ·) (mapO f₁ l) (mapO f₂ l)
  | [] => skel_pure rfl
  | a :: l => (hf a).bind fun b b' hb => by
      subst hb
      exact (skel_mapO_eq hf l).bind fun bs bs' hbs => by
        subst hbs
        exact skel_pure rfl

end MapO

/-! ## Openings read from a table -/

section Openings

variable (sep : DomainSep)

theorem skel_nodeFromO {T : Type} (enc : Array T → ByteArray) {ms ms' : List (Matrix T)}
    (hd : dimsOf ms = dimsOf ms') : ∀ dist h j,
    Skel (LeafRel sep) (· = ·) (nodeFromO sep enc ms dist h j) (nodeFromO sep enc ms' dist h j)
  | 0, _, _ => skel_hashRowsO sep enc _ _
  | dist + 1, h, j => (skel_nodeFromO enc hd dist (h + 1) (2 * j)).bind fun a a' ha => by
      subst ha
      exact (skel_nodeFromO enc hd dist (h + 1) (2 * j + 1)).bind fun b b' hb => by
        subst hb
        exact (skel_compressO sep a b).bind fun c c' hc => by
          subst hc
          exact skel_injectAtO sep enc hd h j c

theorem skel_nodeMO {T : Type} (enc : Array T → ByteArray) {ms ms' : List (Matrix T)}
    (hd : dimsOf ms = dimsOf ms') (t : NodeTable) (h j : ℕ) :
    Skel (LeafRel sep) (· = ·) (nodeMO sep enc ms t h j) (nodeMO sep enc ms' t h j) := by
  unfold nodeMO
  cases findNode t (h, j) with
  | some d => exact skel_pure rfl
  | none =>
    unfold nodeO
    rw [hd]
    exact skel_nodeFromO sep enc hd _ h j

theorem skel_prunedProofMO {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    {ms ms' : List (Matrix (T ⊕ Wire.Salt))} (hd : dimsOf ms = dimsOf ms') (t : NodeTable)
    (indices : Array ℕ) :
    Skel (LeafRel sep) (· = ·) (prunedProofMO sep enc ms t indices)
      (prunedProofMO sep enc ms' t indices) := by
  unfold prunedProofMO
  rw [hd]
  exact (skel_mapO_eq (fun p : ℕ × ℕ => skel_nodeMO sep enc hd t p.1 p.2) _).bind fun a b h => by
    subst h
    exact skel_pure rfl

theorem saltSalts_congr {T : Type} {ms ms' : List (Matrix T)} (hd : dimsOf ms = dimsOf ms')
    (salt : SaltTape) (indices : Array ℕ) :
    saltSalts ms salt indices = saltSalts ms' salt indices := by
  unfold saltSalts
  rw [hd]

theorem skel_hidingProofMO {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    {ms ms' : List (Matrix T)} (hd : dimsOf ms = dimsOf ms') (salt : SaltTape) (t : NodeTable)
    (indices : Array ℕ) :
    Skel (LeafRel sep) (· = ·) (hidingProofMO sep enc ms salt t indices)
      (hidingProofMO sep enc ms' salt t indices) := by
  unfold hidingProofMO
  rw [saltSalts_congr hd salt indices]
  exact (skel_prunedProofMO sep enc (dimsOf_saltedMats_eq hd salt) t indices).bind
    fun a b h => by
      subst h
      exact skel_pure rfl

theorem inputIdx_congr (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    {ms ms' : List (Matrix Goldilocks)} (hd : dimsOf ms = dimsOf ms') :
    inputIdx params shape indices ms = inputIdx params shape indices ms' := by
  unfold inputIdx
  rw [hd]

/-- Two input batches of equal dimensions, on the same salt tape and table. -/
def PairRel (e₁ e₂ : (List (Matrix Goldilocks) × SaltTape) × NodeTable) : Prop :=
  dimsOf e₁.1.1 = dimsOf e₂.1.1 ∧ e₁.1.2 = e₂.1.2 ∧ e₁.2 = e₂.2

/-- **Openings of input batches of equal dimensions** have the same skeleton and equal
authentication data; only the opened rows differ. -/
theorem skel_inputOpeningMO (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    {e₁ e₂ : (List (Matrix Goldilocks) × SaltTape) × NodeTable} (he : PairRel e₁ e₂) :
    Skel (LeafRel .v6ZkSingle)
      (fun o₁ o₂ : BatchOpening Goldilocks Wire.HidingPaths => o₁.openingProof = o₂.openingProof)
      (inputOpeningMO params shape indices e₁.1 e₁.2)
      (inputOpeningMO params shape indices e₂.1 e₂.2) := by
  obtain ⟨⟨ms, salt⟩, t⟩ := e₁
  obtain ⟨⟨ms', salt'⟩, t'⟩ := e₂
  obtain ⟨hd, hs, ht⟩ := he
  dsimp only at hd hs ht
  subst hs ht
  unfold inputOpeningMO
  rw [inputIdx_congr params shape indices hd]
  exact (skel_hidingProofMO _ _ hd salt t _).bind fun _ _ h => skel_pure h

/-- **Openings of folding rounds of equal dimensions** have the same skeleton, the same arity and
equal authentication data; only the sibling values differ. -/
theorem skel_roundOpeningMO (numQueries : ℕ) (arities : List ℕ) (salts : HidingSalts)
    (indices : Array ℕ) {M M' : Matrix Ext} (hd : dimsOf [M] = dimsOf [M']) (i : ℕ)
    {t t' : NodeTable} (ht : t = t') :
    Skel (LeafRel .v6ZkSingle)
      (fun a b : CommitPhaseStep Ext Wire.HidingPaths =>
        a.logArity = b.logArity ∧ a.openingProof = b.openingProof)
      (roundOpeningMO numQueries arities salts indices M i t)
      (roundOpeningMO numQueries arities salts indices M' i t') := by
  subst ht
  unfold roundOpeningMO
  exact (skel_hidingProofMO _ _ hd _ t _).bind fun _ _ h => skel_pure ⟨rfl, h⟩

theorem forall₂_inputPairs {pk : ProvingKey} {alg₁ alg₂ : HidingAlg} (hd : SameDimsK pk alg₁ alg₂)
    (salts : HidingSalts) (ch : StarkChal) (t1 t2 t3 fx : NodeTable) :
    List.Forall₂ PairRel (inputPairs pk alg₁ salts ch t1 t2 t3 fx)
      (inputPairs pk alg₂ salts ch t1 t2 t3 fx) := by
  unfold inputPairs
  cases pk.pub.sys.preprocessedCommit with
  | none =>
    exact .cons ⟨hd.1, rfl, rfl⟩ (.cons ⟨hd.2.1 _ _, rfl, rfl⟩
      (.cons ⟨hd.2.2.1 _ _ _, rfl, rfl⟩ .nil))
  | some _ =>
    exact .cons ⟨hd.1, rfl, rfl⟩ (.cons ⟨hd.2.1 _ _, rfl, rfl⟩
      (.cons ⟨hd.2.2.1 _ _ _, rfl, rfl⟩ (.cons ⟨rfl, rfl, rfl⟩ .nil)))

end Openings

/-! ## The generic skeletons of the prover -/

section Generic

variable {R : DomainSep.KeyedInput → DomainSep.KeyedInput → Prop}
  {SR : ChallengerState → ChallengerState → Prop}

theorem skelR_saltedCommitTO (hP : ProverSkels R SR) {T : Type}
    (enc : Array (T ⊕ Wire.Salt) → ByteArray) {ms ms' : List (Matrix T)}
    (hd : dimsOf ms = dimsOf ms') (salt : SaltTape) :
    Skel R (· = ·) (saltedCommitTO .v6ZkSingle enc ms salt)
      (saltedCommitTO .v6ZkSingle enc ms' salt) :=
  Skel.mono hP.leaf (fun _ _ h => h) (skel_saltedCommitTO _ enc hd salt)

theorem skelR_mono (hP : ProverSkels R SR) {α β : Type} {Res : α → β → Prop}
    {c₁ : OracleComp ByteAns α} {c₂ : OracleComp ByteAns β}
    (h : Skel (LeafRel .v6ZkSingle) Res c₁ c₂) : Skel R Res c₁ c₂ :=
  Skel.mono hP.leaf (fun _ _ h => h) h

/-- Two runs of the folding phase: equal commitments, witnesses, folding challenges and checks,
`SR`-related states. -/
def RunRel (SR : ChallengerState → ChallengerState → Prop)
    (r₁ r₂ : HonestProver.Run ChallengerState Goldilocks Ext Digest) : Prop :=
  r₁.commits = r₂.commits ∧ r₁.witnesses = r₂.witnesses ∧ r₁.betas = r₂.betas ∧
    r₁.powOk = r₂.powOk ∧ SR r₁.state r₂.state

/-- A run with the table of its round tree, related by `RunRel` with equal tables. -/
def RunTabRel (SR : ChallengerState → ChallengerState → Prop)
    (a b : HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable) : Prop :=
  RunRel SR a.1 b.1 ∧ a.2 = b.2

theorem skel_friStepMO (hP : ProverSkels R SR) {alg₁ alg₂ : HidingAlg} (salts : HidingSalts)
    (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel i : ℕ)
    {r₁ r₂ : HonestProver.Run ChallengerState Goldilocks Ext Digest} (hr : RunRel SR r₁ r₂)
    (hd : dimsOf [alg₁.friRound ch sched r₁.betas i] = dimsOf [alg₂.friRound ch sched r₁.betas i]) :
    Skel R (RunTabRel SR) (friStepMO alg₁ salts ch sched bits fuel i r₁)
      (friStepMO alg₂ salts ch sched bits fuel i r₂) := by
  obtain ⟨st₁, c₁, w₁, b₁, p₁⟩ := r₁
  obtain ⟨st₂, c₂, w₂, b₂, p₂⟩ := r₂
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  dsimp only at h1 h2 h3 h4 h5 hd
  subst h1 h2 h3 h4
  unfold friStepMO
  refine (skelR_saltedCommitTO hP _ hd _).bind fun ct ct' hct => ?_
  subst hct
  refine (hP.pow _ _ _ _ (hP.observe _ _ _ h5)).bind fun pw pw' hpw => ?_
  refine (hP.ext3 _ _ hpw.2.2).bind fun be be' hbe => ?_
  refine skel_pure ⟨⟨rfl, ?_, ?_, ?_, hbe.2⟩, rfl⟩
  · show w₁.push pw.1 = w₁.push pw'.1
    rw [hpw.1]
  · show b₁.push be.1 = b₁.push be'.1
    rw [hbe.1]
  · show (p₁ && pw.2.1) = (p₁ && pw'.2.1)
    rw [hpw.2.1]

theorem skel_friRunMO (hP : ProverSkels R SR) {alg₁ alg₂ : HidingAlg} (salts : HidingSalts)
    (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ) {s₁ s₂ : ChallengerState}
    (hs : SR s₁ s₂)
    (hd : ∀ betas i, dimsOf [alg₁.friRound ch sched betas i] =
      dimsOf [alg₂.friRound ch sched betas i]) : ∀ n,
    Skel R (fun a b => RunRel SR a.1 b.1 ∧ List.Forall₂ (RunTabRel SR) a.2 b.2)
      (friRunMO alg₁ salts ch sched bits fuel s₁ n) (friRunMO alg₂ salts ch sched bits fuel s₂ n)
  | 0 => skel_pure ⟨⟨rfl, rfl, rfl, rfl, hs⟩, .nil⟩
  | n + 1 => (skel_friRunMO hP salts ch sched bits fuel hs hd n).bind fun _ _ hab =>
      (skel_friStepMO hP salts ch sched bits fuel n hab.1 (hd _ n)).bind fun _ _ hcd =>
        skel_pure ⟨hcd.1, List.rel_append hab.2 (.cons ⟨hab.1, hcd.2⟩ .nil)⟩

/-- Two outcomes of the FRI part: equal schedule, related rounds, the final polynomial of each
engine, equal query witness, check and indices, related runs with equal tables. -/
def FriOutRel (SR : ChallengerState → ChallengerState → Prop) (alg₁ alg₂ : HidingAlg)
    (ch : StarkChal)
    (a b : FriRun × List (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable)) :
    Prop :=
  a.1.sched = b.1.sched ∧ RunRel SR a.1.rounds b.1.rounds ∧
    a.1.finalPoly = alg₁.finalPoly ch a.1.sched a.1.rounds.betas ∧
    b.1.finalPoly = alg₂.finalPoly ch b.1.sched b.1.rounds.betas ∧
    a.1.queryWitness = b.1.queryWitness ∧ a.1.queryPowOk = b.1.queryPowOk ∧
    a.1.indices = b.1.indices ∧ List.Forall₂ (RunTabRel SR) a.2 b.2

theorem skel_friOutMO (hP : ProverSkels R SR) (params : FriParams) {alg₁ alg₂ : HidingAlg}
    (salts : HidingSalts) (ch : StarkChal) (fuel : ℕ)
    {cl₁ cl₂ : Array (CommitmentOpening Ext Digest)} (hsh : claimShape cl₁ = claimShape cl₂)
    {s₁ s₂ : ChallengerState}
    (hcv : SR (obs3 s₁ ((claimValues cl₁).toList.map .ext))
      (obs3 s₂ ((claimValues cl₂).toList.map .ext)))
    (hd : ∀ sched betas i, dimsOf [alg₁.friRound ch sched betas i] =
      dimsOf [alg₂.friRound ch sched betas i])
    (hfp : ∀ sched betas t₁ t₂, SR t₁ t₂ →
      SR (obs3 t₁ (finalMessageMulti (scheduleOfShape params (claimShape cl₁))
          (alg₁.finalPoly ch sched betas)))
        (obs3 t₂ (finalMessageMulti (scheduleOfShape params (claimShape cl₁))
          (alg₂.finalPoly ch sched betas)))) :
    Skel R (FriOutRel SR alg₁ alg₂ ch) (friOutMO params alg₁ salts ch fuel cl₁ s₁)
      (friOutMO params alg₂ salts ch fuel cl₂ s₂) := by
  unfold friOutMO
  dsimp only
  rw [← hsh]
  refine (hP.sched _ _ _ _ hcv).bind fun sc sc' hsc => ?_
  obtain ⟨sch, st⟩ := sc
  obtain ⟨sch', st'⟩ := sc'
  obtain ⟨h1, h2⟩ := hsc
  dsimp only at h1 h2 ⊢
  subst h1
  refine (skel_friRunMO hP salts ch sch _ fuel h2 (hd sch) _).bind fun rr rr' hrr => ?_
  have hb : rr'.1.betas = rr.1.betas := hrr.1.2.2.1.symm
  rw [hb]
  refine (hP.pow _ _ _ _ (hfp sch rr.1.betas _ _ hrr.1.2.2.2.2)).bind fun pq pq' hpq => ?_
  refine (hP.idx _ _ _ _ hpq.2.2).bind fun ix ix' hix => ?_
  subst hix
  refine skel_pure ⟨rfl, hrr.1, rfl, ?_, hpq.1, hpq.2.1, rfl, hrr.2⟩
  show alg₂.finalPoly ch sch rr.1.betas = alg₂.finalPoly ch sch rr'.1.betas
  rw [hb]

/-- Two outcomes of the STARK part: equal commitments, challenges and lookup state, `SR`-related
states, the accumulators of each engine, equal tables. -/
def StarkRel (SR : ChallengerState → ChallengerState → Prop) (alg₁ alg₂ : HidingAlg)
    (a b : StarkRun × NodeTable × NodeTable × NodeTable) : Prop :=
  a.1.stage1Commit = b.1.stage1Commit ∧ a.1.stage2Commit = b.1.stage2Commit ∧
    a.1.quotientCommit = b.1.quotientCommit ∧ a.1.ch = b.1.ch ∧
    a.1.lookupState = b.1.lookupState ∧ SR a.1.state b.1.state ∧
    a.1.accs = alg₁.accs a.1.ch.beta a.1.ch.gamma ∧
    b.1.accs = alg₂.accs b.1.ch.beta b.1.ch.gamma ∧ a.2 = b.2

theorem skel_starkRunMO (hP : ProverSkels R SR) (pk : ProvingKey) {alg₁ alg₂ : HidingAlg}
    (hd : SameDimsK pk alg₁ alg₂)
    (hacc : ∀ s d β γ,
      SR (obs3 s (.digest d :: (alg₁.accs β γ).toList.map .ext))
        (obs3 s (.digest d :: (alg₂.accs β γ).toList.map .ext)))
    (salts : HidingSalts) (claims : Claims) :
    Skel R (StarkRel SR alg₁ alg₂) (starkRunMO pk alg₁ salts claims)
      (starkRunMO pk alg₂ salts claims) := by
  unfold starkRunMO
  refine (skelR_saltedCommitTO hP _ hd.1 _).bind fun c1 c1' h => ?_
  subst h
  refine (skelR_mono hP (skel_self _ (lookupChallengesO .v6ZkSingle
    (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub c1.1 claims))))).bind
    fun lc lc' h => ?_
  subst h
  refine (skelR_saltedCommitTO hP _ (hd.2.1 _ _) _).bind fun c2 c2' h => ?_
  subst h
  refine (hP.ext3 _ _ (hacc _ c2.1 lc.1 lc.2.1)).bind fun al al' hal => ?_
  obtain ⟨a1, sa⟩ := al
  obtain ⟨a1', sa'⟩ := al'
  obtain ⟨h1, h2⟩ := hal
  dsimp only at h1 h2 ⊢
  subst h1
  refine (skelR_saltedCommitTO hP _ (hd.2.2.1 _ _ _) _).bind fun c3 c3' h => ?_
  subst h
  refine (hP.ext3 _ _ (hP.observe _ _ _ h2)).bind fun z z' hz => ?_
  refine skel_pure ⟨rfl, rfl, rfl, ?_, rfl, hz.2, rfl, rfl, rfl⟩
  show (⟨lc.1, lc.2.1, a1, z.1⟩ : StarkChal) = ⟨lc.1, lc.2.1, a1, z'.1⟩
  rw [hz.1]

theorem list_eq_of_forall₂_map {α γ : Type} {P : α → α → Prop} {f : α → γ}
    (hinj : ∀ a b, P a b → f a = f b → a = b) :
    ∀ {l₁ l₂ : List α}, List.Forall₂ P l₁ l₂ → l₁.map f = l₂.map f → l₁ = l₂
  | _, _, .nil, _ => rfl
  | _, _, .cons h hs, hm => by
    simp only [List.map_cons, List.cons.injEq] at hm
    rw [hinj _ _ h hm.1, list_eq_of_forall₂_map hinj hs hm.2]

theorem array_eq_of_forall₂_map {α γ : Type} {P : α → α → Prop} {f : α → γ}
    (hinj : ∀ a b, P a b → f a = f b → a = b) {a₁ a₂ : Array α}
    (h : List.Forall₂ P a₁.toList a₂.toList) (hm : a₁.map f = a₂.map f) : a₁ = a₂ := by
  apply Array.toList_inj.mp
  refine list_eq_of_forall₂_map hinj h ?_
  have := congrArg Array.toList hm
  simpa only [Array.toList_map] using this

/-- **A proof is fixed by its algebraic part** and the fields outside it. -/
theorem shardWith_eq_of_algPart (pub : SinglePublic) {sr₁ sr₂ : StarkRun} {op₁ op₂ : Opened}
    {fp₁ fp₂ : FriProof Goldilocks Ext Digest Wire.HidingPaths Wire.HidingPaths}
    (hc1 : sr₁.stage1Commit = sr₂.stage1Commit) (hc2 : sr₁.stage2Commit = sr₂.stage2Commit)
    (hc3 : sr₁.quotientCommit = sr₂.quotientCommit)
    (hcc : fp₁.commitPhaseCommits = fp₂.commitPhaseCommits)
    (hcw : fp₁.commitPowWitnesses = fp₂.commitPowWitnesses)
    (hin : List.Forall₂ (fun a b : BatchOpening Goldilocks Wire.HidingPaths =>
      a.openingProof = b.openingProof) fp₁.inputOpenings.toList fp₂.inputOpenings.toList)
    (hro : List.Forall₂ (fun a b : CommitPhaseStep Ext Wire.HidingPaths =>
        a.logArity = b.logArity ∧ a.openingProof = b.openingProof)
      fp₁.commitPhaseOpenings.toList fp₂.commitPhaseOpenings.toList)
    (hq : fp₁.queryPowWitness = fp₂.queryPowWitness)
    (hA : algPartOf (shardWith pub sr₁ op₁ fp₁) = algPartOf (shardWith pub sr₂ op₂ fp₂)) :
    shardWith pub sr₁ op₁ fp₁ = shardWith pub sr₂ op₂ fp₂ := by
  obtain ⟨q₁, p₁, s₁, t₁⟩ := op₁
  obtain ⟨q₂, p₂, s₂, t₂⟩ := op₂
  obtain ⟨cc₁, cw₁, io₁, co₁, fl₁, qw₁⟩ := fp₁
  obtain ⟨cc₂, cw₂, io₂, co₂, fl₂, qw₂⟩ := fp₂
  simp only [algPartOf, shardWith, AlgPart.mk.injEq, Opened.mk.injEq] at hA
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, hacc, hrows, hsib, rfl⟩ := hA
  dsimp only at hcc hcw hin hro hq
  subst hcc hcw hq
  have hio : io₁ = io₂ := array_eq_of_forall₂_map (fun a b h hv => by
    obtain ⟨v, p⟩ := a
    obtain ⟨v', p'⟩ := b
    dsimp only at h hv
    rw [h, hv]) hin hrows
  have hco : co₁ = co₂ := array_eq_of_forall₂_map (fun a b h hv => by
    obtain ⟨l, v, p⟩ := a
    obtain ⟨l', v', p'⟩ := b
    obtain ⟨h1, h2⟩ := h
    dsimp only at h1 h2 hv
    rw [h1, h2, hv]) hro hsib
  subst hio hco
  unfold shardWith
  rw [hc1, hc2, hc3, hacc]

theorem claimsOfRun_of_starkRel (pub : SinglePublic) {SR : ChallengerState → ChallengerState → Prop}
    {alg₁ alg₂ : HidingAlg} {a b : StarkRun × NodeTable × NodeTable × NodeTable}
    (h : StarkRel SR alg₁ alg₂ a b) (op : Opened) :
    claimsOfRun pub b.1 op = claimsOfRun pub a.1 op := by
  obtain ⟨⟨c1, c2, c3, accs, ch, ls, s⟩, _⟩ := a
  obtain ⟨⟨c1', c2', c3', accs', ch', ls', s'⟩, _⟩ := b
  obtain ⟨e1, e2, e3, e4, -⟩ := h
  dsimp only at e1 e2 e3 e4
  subst e1 e2 e3 e4
  rfl

/-- Two proofs of the engines `alg₁`, `alg₂`: their opened values, accumulators and final
polynomials are those of the engines at common challenges, and the proofs are equal as soon as
their algebraic parts are. -/
def ProofRel (alg₁ alg₂ : HidingAlg) (p₁ p₂ : Wire.ZkShardProof) : Prop :=
  (∃ (ch : StarkChal) (sched : TensorSchedule Ext) (betas : Array Ext),
    (algPartOf p₁).opened = alg₁.opened ch ∧ (algPartOf p₂).opened = alg₂.opened ch ∧
    (algPartOf p₁).accs = alg₁.accs ch.beta ch.gamma ∧
    (algPartOf p₂).accs = alg₂.accs ch.beta ch.gamma ∧
    (algPartOf p₁).finalPoly = alg₁.finalPoly ch sched betas ∧
    (algPartOf p₂).finalPoly = alg₂.finalPoly ch sched betas) ∧
  (algPartOf p₁ = algPartOf p₂ → p₁ = p₂)

/-- Two challenge prefixes: related STARK parts and related FRI parts. -/
def PrefixRel (SR : ChallengerState → ChallengerState → Prop) (alg₁ alg₂ : HidingAlg)
    (p q : (StarkRun × NodeTable × NodeTable × NodeTable) ×
      (FriRun × List (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable))) :
    Prop :=
  StarkRel SR alg₁ alg₂ p.1 q.1 ∧ FriOutRel SR alg₁ alg₂ p.1.1.ch p.2 q.2

/-- Related challenge prefixes draw the same STARK challenges, schedule and folding
challenges. -/
theorem PrefixRel.chal_eq {SR : ChallengerState → ChallengerState → Prop} {alg₁ alg₂ : HidingAlg}
    {p q : (StarkRun × NodeTable × NodeTable × NodeTable) ×
      (FriRun × List (HonestProver.Run ChallengerState Goldilocks Ext Digest × NodeTable))}
    (h : PrefixRel SR alg₁ alg₂ p q) :
    p.1.1.ch = q.1.1.ch ∧ p.2.1.sched = q.2.1.sched ∧ p.2.1.rounds.betas = q.2.1.rounds.betas :=
  ⟨h.1.2.2.2.1, h.2.1, h.2.2.1.2.2.1⟩

/-- **The challenge prefixes of the memoized prover on two engines of the same skeleton.** -/
theorem skel_chalPrefixMO_gen (hP : ProverSkels R SR) (pk : ProvingKey)
    {alg₁ alg₂ : HidingAlg} (hd : SameDimsK pk alg₁ alg₂) (hsh : ClaimShapeEq pk alg₁ alg₂)
    (hacc : ∀ s d β γ,
      SR (obs3 s (.digest d :: (alg₁.accs β γ).toList.map .ext))
        (obs3 s (.digest d :: (alg₂.accs β γ).toList.map .ext)))
    (hcv : ∀ (sr : StarkRun) t₁ t₂, SR t₁ t₂ →
      SR (obs3 t₁ ((claimValues (claimsOfRun pk.pub sr (alg₁.opened sr.ch))).toList.map .ext))
        (obs3 t₂ ((claimValues (claimsOfRun pk.pub sr (alg₂.opened sr.ch))).toList.map .ext)))
    (hfp : ∀ ch sched betas (ar : List ℕ) t₁ t₂, SR t₁ t₂ →
      SR (obs3 t₁ (finalMessageMulti ar (alg₁.finalPoly ch sched betas)))
        (obs3 t₂ (finalMessageMulti ar (alg₂.finalPoly ch sched betas))))
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) :
    Skel R (PrefixRel SR alg₁ alg₂) (chalPrefixMO alg₁ salts pk claims fuel)
      (chalPrefixMO alg₂ salts pk claims fuel) := by
  unfold chalPrefixMO
  refine (skel_starkRunMO hP pk hd hacc salts claims).bind fun st st' hst => ?_
  have e4 : st'.1.ch = st.1.ch := hst.2.2.2.1.symm
  rw [e4, claimsOfRun_of_starkRel pk.pub hst (alg₂.opened st.1.ch)]
  exact (skel_friOutMO hP _ salts st.1.ch fuel (hsh st.1) (hcv st.1 _ _ hst.2.2.2.2.2.1)
    (fun sched betas i => hd.2.2.2 st.1 sched betas i (hsh st.1))
    (fun sched betas t₁ t₂ h => hfp _ sched betas _ t₁ t₂ h)).bind fun _ _ hfo =>
      skel_pure ⟨hst, hfo⟩

/-- **The memoized prover on two engines of the same skeleton**, for relations supporting the
prover. -/
theorem skel_hidingSingleProofMOWith_gen (hP : ProverSkels R SR) (pk : ProvingKey)
    {alg₁ alg₂ : HidingAlg} (hd : SameDimsK pk alg₁ alg₂) (hsh : ClaimShapeEq pk alg₁ alg₂)
    (hacc : ∀ s d β γ,
      SR (obs3 s (.digest d :: (alg₁.accs β γ).toList.map .ext))
        (obs3 s (.digest d :: (alg₂.accs β γ).toList.map .ext)))
    (hcv : ∀ (sr : StarkRun) t₁ t₂, SR t₁ t₂ →
      SR (obs3 t₁ ((claimValues (claimsOfRun pk.pub sr (alg₁.opened sr.ch))).toList.map .ext))
        (obs3 t₂ ((claimValues (claimsOfRun pk.pub sr (alg₂.opened sr.ch))).toList.map .ext)))
    (hfp : ∀ ch sched betas (ar : List ℕ) t₁ t₂, SR t₁ t₂ →
      SR (obs3 t₁ (finalMessageMulti ar (alg₁.finalPoly ch sched betas)))
        (obs3 t₂ (finalMessageMulti ar (alg₂.finalPoly ch sched betas))))
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) (fx : NodeTable) :
    Skel R (ProofRel alg₁ alg₂)
      (hidingSingleProofMOWith pk alg₁ salts claims fuel fx)
      (hidingSingleProofMOWith pk alg₂ salts claims fuel fx) := by
  unfold hidingSingleProofMOWith
  refine (skel_starkRunMO hP pk hd hacc salts claims).bind fun st st' hst => ?_
  dsimp only
  have e4 : st'.1.ch = st.1.ch := hst.2.2.2.1.symm
  have et : st'.2 = st.2 := hst.2.2.2.2.2.2.2.2.symm
  rw [e4, et, claimsOfRun_of_starkRel pk.pub hst (alg₂.opened st.1.ch), ← hsh st.1]
  have hdK : ∀ sched betas i, dimsOf [alg₁.friRound st.1.ch sched betas i] =
      dimsOf [alg₂.friRound st.1.ch sched betas i] := fun sched betas i =>
    hd.2.2.2 st.1 sched betas i (hsh st.1)
  refine (skel_friOutMO hP _ salts st.1.ch fuel (hsh st.1) (hcv st.1 _ _ hst.2.2.2.2.2.1) hdK
    (fun sched betas t₁ t₂ h => hfp _ sched betas _ t₁ t₂ h)).bind fun fo fo' hfo => ?_
  obtain ⟨hsch, hrounds, hfp1, hfp2, hqw, -, hidx, hl⟩ := hfo
  rw [← hsch, ← hidx]
  refine (skelR_mono hP (skel_mapO (fun e₁ e₂ he => skel_inputOpeningMO _ _ _ he)
    (forall₂_inputPairs hd salts st.1.ch _ _ _ fx))).bind fun ins ins' hins => ?_
  refine (skelR_mono hP (skel_mapO_same (Res := fun a b : CommitPhaseStep Ext Wire.HidingPaths =>
      a.logArity = b.logArity ∧ a.openingProof = b.openingProof) (fun i => ?_) _)).bind
    fun rs rs' hrs => ?_
  · have hn : RunTabRel SR (nthD fo.2 i (fo.1.rounds, [])) (nthD fo'.2 i (fo'.1.rounds, [])) :=
      nthD_rel hl i ⟨hrounds, rfl⟩
    refine skel_roundOpeningMO _ _ _ _ ?_ i hn.2
    rw [← hn.1.2.2.1]
    exact hdK _ _ _
  · refine skel_pure ⟨⟨st.1.ch, fo.1.sched, fo.1.rounds.betas, rfl, rfl, hst.2.2.2.2.2.2.1, ?_,
      hfp1, ?_⟩, fun hA => shardWith_eq_of_algPart pk.pub hst.1 hst.2.1 hst.2.2.1 hrounds.1
        hrounds.2.1 hins hrs hqw hA⟩
    · rw [← e4]
      exact hst.2.2.2.2.2.2.2.1
    · rw [hsch, hrounds.2.2.1]
      exact hfp2
where
  nthD_rel {β₁ β₂ : Type} {P : β₁ → β₂ → Prop} :
      ∀ {l₁ : List β₁} {l₂ : List β₂}, List.Forall₂ P l₁ l₂ → ∀ (n : ℕ) {d₁ : β₁} {d₂ : β₂},
        P d₁ d₂ → P (nthD l₁ n d₁) (nthD l₂ n d₂)
    | _, _, .nil, _, _, _, hd => hd
    | _, _, .cons h _, 0, _, _, _ => h
    | _, _, .cons _ hs, n + 1, _, _, hd => nthD_rel hs n hd

/-- The bytes of the memoized prover on two engines of the same skeleton: the encodings of two
proofs that are equal as soon as their algebraic parts are. -/
theorem skel_hidingSingleProveMOWith_gen (hP : ProverSkels R SR) (pk : ProvingKey)
    {alg₁ alg₂ : HidingAlg} (hd : SameDimsK pk alg₁ alg₂) (hsh : ClaimShapeEq pk alg₁ alg₂)
    (hacc : ∀ s d β γ,
      SR (obs3 s (.digest d :: (alg₁.accs β γ).toList.map .ext))
        (obs3 s (.digest d :: (alg₂.accs β γ).toList.map .ext)))
    (hcv : ∀ (sr : StarkRun) t₁ t₂, SR t₁ t₂ →
      SR (obs3 t₁ ((claimValues (claimsOfRun pk.pub sr (alg₁.opened sr.ch))).toList.map .ext))
        (obs3 t₂ ((claimValues (claimsOfRun pk.pub sr (alg₂.opened sr.ch))).toList.map .ext)))
    (hfp : ∀ ch sched betas (ar : List ℕ) t₁ t₂, SR t₁ t₂ →
      SR (obs3 t₁ (finalMessageMulti ar (alg₁.finalPoly ch sched betas)))
        (obs3 t₂ (finalMessageMulti ar (alg₂.finalPoly ch sched betas))))
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) (fx : NodeTable) :
    Skel R (fun b₁ b₂ => ∃ p₁ p₂, b₁ = Wire.encodeZkSingle p₁ ∧ b₂ = Wire.encodeZkSingle p₂ ∧
        ProofRel alg₁ alg₂ p₁ p₂)
      (HidingProverKeyed.hidingSingleProveMOWith pk alg₁ salts claims fuel fx)
      (HidingProverKeyed.hidingSingleProveMOWith pk alg₂ salts claims fuel fx) := by
  unfold HidingProverKeyed.hidingSingleProveMOWith
  exact (skel_hidingSingleProofMOWith_gen hP pk hd hsh hacc hcv hfp salts claims fuel fx).bind
    fun p₁ p₂ h => skel_pure ⟨p₁, p₂, rfl, rfl, h⟩

end Generic

/-! ## Different observed values -/

section Rel

/-- Observing a nonempty list empties the output buffer and keeps the exhausted flag. -/
theorem obs3_cons_chal : ∀ (l : List (Observation Goldilocks Ext Digest)) (s : ChallengerState)
    (o : Observation Goldilocks Ext Digest),
    (obs3 s (o :: l)).output = [] ∧ (obs3 s (o :: l)).exhausted = s.exhausted
  | [], s, o => by cases o <;> exact ⟨rfl, rfl⟩
  | o' :: l, s, o => by
    have h := obs3_cons_chal l (s.observe3 o) o'
    refine ⟨h.1, h.2.trans ?_⟩
    cases o <;> rfl

/-- Lists that are empty together keep `ChalRel`. -/
theorem chalRel_obs3 {s₁ s₂ : ChallengerState} (h : ChalRel s₁ s₂) :
    ∀ {l₁ l₂ : List (Observation Goldilocks Ext Digest)}, (l₁ = [] ↔ l₂ = []) →
      ChalRel (obs3 s₁ l₁) (obs3 s₂ l₂)
  | [], [], _ => h
  | [], _ :: _, he => absurd (he.mp rfl) (List.cons_ne_nil _ _)
  | _ :: _, [], he => absurd (he.mpr rfl) (List.cons_ne_nil _ _)
  | o :: l, o' :: l', _ =>
    And.intro ((obs3_cons_chal l s₁ o).1.trans (obs3_cons_chal l' s₂ o').1.symm)
      ((obs3_cons_chal l s₁ o).2.trans (h.2.trans (obs3_cons_chal l' s₂ o').2.symm))

/-- **The observed values are empty on both sides or on neither**: the claimed values at every
STARK run, and the final polynomials. -/
def ObsEmptyEq (pk : ProvingKey) (a b : HidingAlg) : Prop :=
  (∀ sr : StarkRun, (claimValues (claimsOfRun pk.pub sr (a.opened sr.ch))).toList = [] ↔
      (claimValues (claimsOfRun pk.pub sr (b.opened sr.ch))).toList = []) ∧
    ∀ ch sched betas, (a.finalPoly ch sched betas).toList = [] ↔
      (b.finalPoly ch sched betas).toList = []

theorem ObsEmptyEq.refl (pk : ProvingKey) (a : HidingAlg) : ObsEmptyEq pk a a :=
  ⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

variable (pk : ProvingKey) {alg₁ alg₂ : HidingAlg}

theorem chalRel_obs_accs (s : ChallengerState) (d : Digest) (β γ : Ext) :
    ChalRel (obs3 s (.digest d :: (alg₁.accs β γ).toList.map .ext))
      (obs3 s (.digest d :: (alg₂.accs β γ).toList.map .ext)) :=
  chalRel_obs3 (chalRel_refl s)
    ⟨fun h => absurd h (List.cons_ne_nil _ _), fun h => absurd h (List.cons_ne_nil _ _)⟩

theorem chalRel_obs_claims (he : ObsEmptyEq pk alg₁ alg₂) (sr : StarkRun)
    {t₁ t₂ : ChallengerState} (h : ChalRel t₁ t₂) :
    ChalRel (obs3 t₁ ((claimValues (claimsOfRun pk.pub sr (alg₁.opened sr.ch))).toList.map .ext))
      (obs3 t₂ ((claimValues (claimsOfRun pk.pub sr (alg₂.opened sr.ch))).toList.map .ext)) :=
  chalRel_obs3 h (by simp only [List.map_eq_nil_iff]; exact he.1 sr)

theorem chalRel_obs_final (he : ObsEmptyEq pk alg₁ alg₂) (ch : StarkChal)
    (sched : TensorSchedule Ext) (betas : Array Ext) (ar : List ℕ) {t₁ t₂ : ChallengerState}
    (h : ChalRel t₁ t₂) :
    ChalRel (obs3 t₁ (finalMessageMulti ar (alg₁.finalPoly ch sched betas)))
      (obs3 t₂ (finalMessageMulti ar (alg₂.finalPoly ch sched betas))) :=
  chalRel_obs3 h (by
    simp only [finalMessageMulti, List.append_eq_nil_iff, List.map_eq_nil_iff]
    rw [he.2 ch sched betas])

/-- **The challenge prefixes of two engines of the same skeleton**, keys related by
`ChalKeyRel .v6ZkSingle`: equal STARK challenges, schedule and folding challenges
(`PrefixRel.chal_eq`). -/
theorem skel_chalPrefixMO (hd : SameDimsK pk alg₁ alg₂) (hsh : ClaimShapeEq pk alg₁ alg₂)
    (he : ObsEmptyEq pk alg₁ alg₂) (salts : HidingSalts) (claims : Claims) (fuel : ℕ) :
    Skel (ChalKeyRel .v6ZkSingle) (PrefixRel ChalRel alg₁ alg₂)
      (chalPrefixMO alg₁ salts pk claims fuel) (chalPrefixMO alg₂ salts pk claims fuel) :=
  skel_chalPrefixMO_gen proverSkels_chalRel pk hd hsh chalRel_obs_accs
    (fun sr _ _ h => chalRel_obs_claims pk he sr h)
    (fun ch sched betas ar _ _ h => chalRel_obs_final pk he ch sched betas ar h) salts claims fuel

/-- **The memoized prover on two engines of the same skeleton**, keys related by
`ChalKeyRel .v6ZkSingle`: the proofs are equal as soon as their algebraic parts are. -/
theorem skel_hidingSingleProofMOWith (hd : SameDimsK pk alg₁ alg₂)
    (hsh : ClaimShapeEq pk alg₁ alg₂) (he : ObsEmptyEq pk alg₁ alg₂) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) (fx : NodeTable) :
    Skel (ChalKeyRel .v6ZkSingle) (fun p₁ p₂ => algPartOf p₁ = algPartOf p₂ → p₁ = p₂)
      (hidingSingleProofMOWith pk alg₁ salts claims fuel fx)
      (hidingSingleProofMOWith pk alg₂ salts claims fuel fx) :=
  Skel.mono (fun _ _ h => h) (fun _ _ h => h.2)
    (skel_hidingSingleProofMOWith_gen proverSkels_chalRel pk hd hsh chalRel_obs_accs
      (fun sr _ _ h => chalRel_obs_claims pk he sr h)
      (fun ch sched betas ar _ _ h => chalRel_obs_final pk he ch sched betas ar h)
      salts claims fuel fx)

/-- The bytes of the memoized prover on two engines of the same skeleton. -/
theorem skel_hidingSingleProveMOWith (hd : SameDimsK pk alg₁ alg₂)
    (hsh : ClaimShapeEq pk alg₁ alg₂) (he : ObsEmptyEq pk alg₁ alg₂) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) (fx : NodeTable) :
    Skel (ChalKeyRel .v6ZkSingle)
      (fun b₁ b₂ => ∃ p₁ p₂, b₁ = Wire.encodeZkSingle p₁ ∧ b₂ = Wire.encodeZkSingle p₂ ∧
        (algPartOf p₁ = algPartOf p₂ → p₁ = p₂))
      (HidingProverKeyed.hidingSingleProveMOWith pk alg₁ salts claims fuel fx)
      (HidingProverKeyed.hidingSingleProveMOWith pk alg₂ salts claims fuel fx) :=
  Skel.mono (fun _ _ h => h) (fun _ _ ⟨p₁, p₂, h1, h2, h⟩ => ⟨p₁, p₂, h1, h2, h.2⟩)
    (skel_hidingSingleProveMOWith_gen proverSkels_chalRel pk hd hsh chalRel_obs_accs
      (fun sr _ _ h => chalRel_obs_claims pk he sr h)
      (fun ch sched betas ar _ _ h => chalRel_obs_final pk he ch sched betas ar h)
      salts claims fuel fx)

end Rel

/-! ## Equal observed values -/

section EqObs

/-- Two proofs equal outside the opened rows of the input batches and the sibling values of the
folding rounds. -/
def ProofEqExcept (p₁ p₂ : Wire.ZkShardProof) : Prop :=
  (algPartOf p₁).inputRows = (algPartOf p₂).inputRows →
    (algPartOf p₁).siblings = (algPartOf p₂).siblings → p₁ = p₂

variable (pk : ProvingKey) {alg₁ alg₂ : HidingAlg}

/-- Engines with equal observed values give proofs equal outside the opened rows and sibling
values. -/
theorem ProofRel.eqExcept (hacc : alg₁.accs = alg₂.accs) (hop : alg₁.opened = alg₂.opened)
    (hfin : alg₁.finalPoly = alg₂.finalPoly) {p₁ p₂ : Wire.ZkShardProof}
    (h : ProofRel alg₁ alg₂ p₁ p₂) : ProofEqExcept p₁ p₂ := by
  intro hr hs
  obtain ⟨⟨ch, sched, betas, h1, h2, h3, h4, h5, h6⟩, h⟩ := h
  apply h
  generalize algPartOf p₁ = A at *
  generalize algPartOf p₂ = B at *
  obtain ⟨o, a, r, s, f⟩ := A
  obtain ⟨o', a', r', s', f'⟩ := B
  dsimp only at h1 h2 h3 h4 h5 h6 hr hs
  subst h1 h2 h3 h4 h5 h6 hr hs
  rw [hop, hacc, hfin]

theorem obsEq_obligations (hacc : alg₁.accs = alg₂.accs) (hop : alg₁.opened = alg₂.opened)
    (hfin : alg₁.finalPoly = alg₂.finalPoly) :
    ClaimShapeEq pk alg₁ alg₂ ∧
    (∀ s d β γ, obs3 s (.digest d :: (alg₁.accs β γ).toList.map .ext) =
      obs3 s (.digest d :: (alg₂.accs β γ).toList.map .ext)) ∧
    (∀ (sr : StarkRun) (t₁ t₂ : ChallengerState), t₁ = t₂ →
      obs3 t₁ ((claimValues (claimsOfRun pk.pub sr (alg₁.opened sr.ch))).toList.map .ext) =
        obs3 t₂ ((claimValues (claimsOfRun pk.pub sr (alg₂.opened sr.ch))).toList.map .ext)) ∧
    ∀ ch sched betas (ar : List ℕ) (t₁ t₂ : ChallengerState), t₁ = t₂ →
      obs3 t₁ (finalMessageMulti ar (alg₁.finalPoly ch sched betas)) =
        obs3 t₂ (finalMessageMulti ar (alg₂.finalPoly ch sched betas)) :=
  ⟨fun _ => by rw [hop], fun _ _ _ _ => by rw [hacc], fun _ _ _ h => by rw [h, hop],
    fun _ _ _ _ _ _ h => by rw [h, hfin]⟩

/-- **Engines with equal observed values** (accumulators, opened values, final polynomials) and
equal dimensions: the memoized prover queries leaf inputs of the single-proof domain where the
matrices differ and equal keys elsewhere, from equal challenger states; the proofs are equal
outside the opened rows and the sibling values. -/
theorem skel_hidingSingleProofMOWith_eqObs (hd : SameDimsK pk alg₁ alg₂)
    (hacc : alg₁.accs = alg₂.accs) (hop : alg₁.opened = alg₂.opened)
    (hfin : alg₁.finalPoly = alg₂.finalPoly) (salts : HidingSalts) (claims : Claims) (fuel : ℕ)
    (fx : NodeTable) :
    Skel (LeafRel .v6ZkSingle) ProofEqExcept
      (hidingSingleProofMOWith pk alg₁ salts claims fuel fx)
      (hidingSingleProofMOWith pk alg₂ salts claims fuel fx) :=
  have ho := obsEq_obligations pk hacc hop hfin
  Skel.mono (fun _ _ h => h) (fun _ _ h => h.eqExcept hacc hop hfin)
    (skel_hidingSingleProofMOWith_gen proverSkels_eq pk hd ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
      salts claims fuel fx)

theorem skel_hidingSingleProveMOWith_eqObs (hd : SameDimsK pk alg₁ alg₂)
    (hacc : alg₁.accs = alg₂.accs) (hop : alg₁.opened = alg₂.opened)
    (hfin : alg₁.finalPoly = alg₂.finalPoly) (salts : HidingSalts) (claims : Claims) (fuel : ℕ)
    (fx : NodeTable) :
    Skel (LeafRel .v6ZkSingle)
      (fun b₁ b₂ => ∃ p₁ p₂, b₁ = Wire.encodeZkSingle p₁ ∧ b₂ = Wire.encodeZkSingle p₂ ∧
        ProofEqExcept p₁ p₂)
      (HidingProverKeyed.hidingSingleProveMOWith pk alg₁ salts claims fuel fx)
      (HidingProverKeyed.hidingSingleProveMOWith pk alg₂ salts claims fuel fx) :=
  have ho := obsEq_obligations pk hacc hop hfin
  Skel.mono (fun _ _ h => h)
    (fun _ _ ⟨p₁, p₂, h1, h2, h⟩ => ⟨p₁, p₂, h1, h2, h.eqExcept hacc hop hfin⟩)
    (skel_hidingSingleProveMOWith_gen proverSkels_eq pk hd ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
      salts claims fuel fx)

/-- The challenge prefixes of engines with equal observed values, from equal states. -/
theorem skel_chalPrefixMO_eqObs (hd : SameDimsK pk alg₁ alg₂)
    (hacc : alg₁.accs = alg₂.accs) (hop : alg₁.opened = alg₂.opened)
    (hfin : alg₁.finalPoly = alg₂.finalPoly) (salts : HidingSalts) (claims : Claims)
    (fuel : ℕ) :
    Skel (LeafRel .v6ZkSingle) (PrefixRel (· = ·) alg₁ alg₂)
      (chalPrefixMO alg₁ salts pk claims fuel) (chalPrefixMO alg₂ salts pk claims fuel) :=
  have ho := obsEq_obligations pk hacc hop hfin
  skel_chalPrefixMO_gen proverSkels_eq pk hd ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 salts claims fuel

end EqObs

end Cryptix.CertiFRI.Zk.WholeProof
