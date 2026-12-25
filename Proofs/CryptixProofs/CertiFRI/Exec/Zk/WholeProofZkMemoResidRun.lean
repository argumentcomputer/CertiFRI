import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoResidSkel

/-!
# Algebraic parts that agree at the run's challenges have the same programmed run

The memoized prover reads the absorbed values of its algebraic part (`accs`, `opened`,
`finalPoly`) only at the challenges its run draws. Replacing these three functions by others that
agree with them at those challenges changes neither the programmed run's result nor its log nor
the unused answers (`progRun_proofMO_patch`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-- The algebraic part `x` with its absorbed values replaced. -/
def patchAlg (x : HidingAlg) (A : Ext → Ext → Array Ext) (O : StarkChal → Opened)
    (F : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) : HidingAlg :=
  { x with accs := A, opened := O, finalPoly := F }

/-- Two programmed runs with the same result, log and unused answers, fresh together. -/
def ProgEq {α : Type} (c c' : OracleComp ByteAns α) (l : Log ByteAns) (ω : List Digest) : Prop :=
  progRun c l ω = progRun c' l ω ∧ progRest c l ω = progRest c' l ω ∧
    (ProgFresh c l ω ↔ ProgFresh c' l ω)

theorem progFresh_pure {α : Type} (a : α) (l : Log ByteAns) (ω : List Digest) :
    ProgFresh (OracleComp.pure a : OracleComp ByteAns α) l ω ↔ True :=
  Iff.rfl

/-- A programmed run of `c.bind g` is fresh when that of `c` is and that of `g` from its log and
unused answers is. -/
theorem progFresh_bind_iff {α β : Type} (c : OracleComp ByteAns α)
    (g : α → OracleComp ByteAns β) : ∀ (l : Log ByteAns) (ω : List Digest),
      ProgFresh (c.bind g) l ω ↔ ProgFresh c l ω ∧
        ProgFresh (g (progRun c l ω).1) (progRun c l ω).2 (progRest c l ω) := by
  induction c with
  | pure a => exact fun _ _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | queryBind x k ih =>
    intro l ω
    rw [OracleComp.queryBind_bind]
    cases hx : l.dlookup x with
    | some y =>
      have h1 : ¬ ProgFresh (OracleComp.queryBind x fun y => (k y).bind g) l ω :=
        fun h => by rw [h.1] at hx; cases hx
      have h2 : ¬ ProgFresh (OracleComp.queryBind x k) l ω :=
        fun h => by rw [h.1] at hx; cases hx
      exact ⟨fun h => absurd h h1, fun h => absurd h.1 h2⟩
    | none =>
      rw [progRun_queryBind_fresh' hx, progRest_queryBind_fresh hx]
      have e1 : ProgFresh (OracleComp.queryBind x fun y => (k y).bind g) l ω ↔
          ProgFresh ((k (ω.headD default)).bind g) (l ++ [⟨x, ω.headD default⟩]) ω.tail :=
        ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      have e2 : ProgFresh (OracleComp.queryBind x k) l ω ↔
          ProgFresh (k (ω.headD default)) (l ++ [⟨x, ω.headD default⟩]) ω.tail :=
        ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      rw [e1, e2]
      exact ih _ _ _

section Patch

variable (pk : ProvingKey) (x : HidingAlg) (A : Ext → Ext → Array Ext) (O : StarkChal → Opened)
  (F : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) (salts : HidingSalts)

theorem friStepMO_patch (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel i : ℕ)
    (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) :
    friStepMO (patchAlg x A O F) salts ch sched bits fuel i r =
      friStepMO x salts ch sched bits fuel i r :=
  rfl

theorem friRunMO_patch (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ)
    (s : ChallengerState) :
    ∀ n, friRunMO (patchAlg x A O F) salts ch sched bits fuel s n =
      friRunMO x salts ch sched bits fuel s n
  | 0 => rfl
  | n + 1 => by
    simp only [friRunMO, friRunMO_patch ch sched bits fuel s n, friStepMO_patch]

theorem inputPairs_patch (ch : StarkChal) (t1 t2 t3 fx : NodeTable) :
    inputPairs pk (patchAlg x A O F) salts ch t1 t2 t3 fx = inputPairs pk x salts ch t1 t2 t3 fx :=
  rfl

/-- **The STARK part** reads `accs` only at the run's `(β, γ)`. -/
theorem progRun_starkRunMO_patch (cl : ByteZk.Claims) (l : Log ByteAns) (ω : List Digest)
    (hA : A (progRun (starkRunMO pk x salts cl) l ω).1.1.ch.beta
        (progRun (starkRunMO pk x salts cl) l ω).1.1.ch.gamma =
      x.accs (progRun (starkRunMO pk x salts cl) l ω).1.1.ch.beta
        (progRun (starkRunMO pk x salts cl) l ω).1.1.ch.gamma) :
    ProgEq (starkRunMO pk (patchAlg x A O F) salts cl) (starkRunMO pk x salts cl) l ω := by
  unfold ProgEq
  simp only [starkRunMO, patchAlg, progRun_bind₂, progRest_bind₂, progRun_pure,
    progRest_pure, progFresh_bind_iff, progFresh_pure] at hA ⊢
  rw [hA]
  exact ⟨rfl, rfl, Iff.rfl⟩

/-- **The FRI part** reads `finalPoly` only at the run's challenges, schedule and folding
challenges. -/
theorem progRun_friOutMO_patch (params : FriParams) (ch : StarkChal) (fuel : ℕ)
    (cl : Array (CommitmentOpening Ext Digest)) (s : ChallengerState) (l : Log ByteAns)
    (ω : List Digest)
    (hF : F ch (progRun (friOutMO params x salts ch fuel cl s) l ω).1.1.sched
        (progRun (friOutMO params x salts ch fuel cl s) l ω).1.1.rounds.betas =
      x.finalPoly ch (progRun (friOutMO params x salts ch fuel cl s) l ω).1.1.sched
        (progRun (friOutMO params x salts ch fuel cl s) l ω).1.1.rounds.betas) :
    ProgEq (friOutMO params (patchAlg x A O F) salts ch fuel cl s)
      (friOutMO params x salts ch fuel cl s) l ω := by
  unfold ProgEq
  simp only [friOutMO, friRunMO_patch] at hF ⊢
  simp only [patchAlg, progRun_bind₂, progRest_bind₂, progRun_pure, progRest_pure,
    progFresh_bind_iff, progFresh_pure] at hF ⊢
  rw [hF]
  exact ⟨rfl, rfl, Iff.rfl⟩

theorem patchAlg_opened : (patchAlg x A O F).opened = O := rfl

theorem patchAlg_friRound : (patchAlg x A O F).friRound = x.friRound := rfl

/-- **The memoized prover** reads `accs`, `opened` and `finalPoly` only at the challenges its run
draws: replaced by functions that agree there, its programmed run is unchanged. -/
theorem progRun_proofMO_patch (cl : ByteZk.Claims) (fuel : ℕ) (fx : NodeTable) (l : Log ByteAns)
    (ω : List Digest)
    (hA : A (progRun (starkRunMO pk x salts cl) l ω).1.1.ch.beta
        (progRun (starkRunMO pk x salts cl) l ω).1.1.ch.gamma =
      x.accs (progRun (starkRunMO pk x salts cl) l ω).1.1.ch.beta
        (progRun (starkRunMO pk x salts cl) l ω).1.1.ch.gamma)
    (hO : O (progRun (starkRunMO pk x salts cl) l ω).1.1.ch =
      x.opened (progRun (starkRunMO pk x salts cl) l ω).1.1.ch)
    (hF : let st := (progRun (starkRunMO pk x salts cl) l ω).1
      let fo := (progRun (friOutMO pk.pub.sys.fri x salts st.1.ch fuel
        (claimsOfRun pk.pub st.1 (x.opened st.1.ch)) st.1.state)
        (progRun (starkRunMO pk x salts cl) l ω).2
        (progRest (starkRunMO pk x salts cl) l ω)).1
      F st.1.ch fo.1.sched fo.1.rounds.betas = x.finalPoly st.1.ch fo.1.sched fo.1.rounds.betas) :
    ProgEq (hidingSingleProofMOWith pk (patchAlg x A O F) salts cl fuel fx)
      (hidingSingleProofMOWith pk x salts cl fuel fx) l ω := by
  obtain ⟨e1, e2, e1f⟩ := progRun_starkRunMO_patch pk x A O F salts cl l ω hA
  unfold ProgEq
  simp only [hidingSingleProofMOWith, progRun_bind₂, progRest_bind₂, progRun_pure,
    progRest_pure, progFresh_bind_iff, progFresh_pure]
  rw [e1, e2, e1f, patchAlg_opened, hO]
  obtain ⟨e3, e4, e3f⟩ := progRun_friOutMO_patch x A O F salts pk.pub.sys.fri _ fuel _ _ _ _ hF
  rw [e3, e4, e3f, inputPairs_patch, patchAlg_friRound]
  exact ⟨rfl, rfl, Iff.rfl⟩


end Patch

/-! ## The run's challenges are those its log reads -/

section Chal

variable (pk : ProvingKey) (x : HidingAlg) (salts : HidingSalts)

/-- **The challenges the log of the memoized prover's programmed run gives** are those its
STARK and FRI parts drew in the run. -/
theorem runChalOf_progRun_proofMO (cl : ByteZk.Claims) (fuel : ℕ) (fx : NodeTable)
    (l : Log ByteAns) (ω : List Digest) :
    runChalOf (logOracle (progRun (hidingSingleProofMOWith pk x salts cl fuel fx) l ω).2)
        pk x salts cl fuel =
      chalOfPair ((progRun (chalPrefixMO x salts pk cl fuel) l ω).1.1.1,
        (progRun (chalPrefixMO x salts pk cl fuel) l ω).1.2.1) := by
  rw [runChalOf_eq_run]
  have hM := progRun_prefix_of_eq (hidingSingleProofMOWith pk x salts cl fuel fx)
    (starkRunMO pk x salts cl) (fun st => friOutMO pk.pub.sys.fri x salts st.1.ch fuel
      (claimsOfRun pk.pub st.1 (x.opened st.1.ch)) st.1.state) rfl l ω
  change (progRun (chalPrefixMO x salts pk cl fuel) l ω).2 <+: _ at hM
  obtain ⟨h1, hlog, -⟩ := psim_chalPrefixMO x salts pk cl fuel l ω
  rw [hlog] at hM
  have ho := outcome_progRun (chalPrefixO pk x salts cl fuel) l ω
  rw [ho.run_eq (f := logOracle (progRun (hidingSingleProofMOWith pk x salts cl fuel fx) l ω).2)
    fun _ _ hxy => Log.toFun_of_dlookup _ (dlookup_of_prefix hxy hM), ← h1]


/-- **The absorbed values in the proof of a programmed run** are those of the algebraic part at
the challenges its STARK and FRI parts drew. -/
theorem algPart_progRun_proofMO (cl : ByteZk.Claims) (fuel : ℕ) (fx : NodeTable)
    (l : Log ByteAns) (ω : List Digest) (S : (StarkRun × NodeTable × NodeTable × NodeTable) ×
      Log ByteAns) (hS : progRun (starkRunMO pk x salts cl) l ω = S)
    (Fo : (FriRun × List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest ×
      NodeTable)) × Log ByteAns)
    (hF : progRun (friOutMO pk.pub.sys.fri x salts S.1.1.ch fuel
      (claimsOfRun pk.pub S.1.1 (x.opened S.1.1.ch)) S.1.1.state) S.2
      (progRest (starkRunMO pk x salts cl) l ω) = Fo) :
    (algPartOf (progRun (hidingSingleProofMOWith pk x salts cl fuel fx) l ω).1).accs =
        x.accs S.1.1.ch.beta S.1.1.ch.gamma ∧
      (algPartOf (progRun (hidingSingleProofMOWith pk x salts cl fuel fx) l ω).1).opened =
        x.opened S.1.1.ch ∧
      (algPartOf (progRun (hidingSingleProofMOWith pk x salts cl fuel fx) l ω).1).finalPoly =
        x.finalPoly S.1.1.ch Fo.1.1.sched Fo.1.1.rounds.betas := by
  simp only [hidingSingleProofMOWith, progRun_bind₂, progRun_pure, hS]
  rw [hF]
  have hA : (S.1.1.accs) = x.accs S.1.1.ch.beta S.1.1.ch.gamma := by
    rw [← hS]
    simp only [starkRunMO, progRun_bind₂, progRun_pure]
  have hFp : Fo.1.1.finalPoly = x.finalPoly S.1.1.ch Fo.1.1.sched Fo.1.1.rounds.betas := by
    rw [← hF]
    simp only [friOutMO, progRun_bind₂, progRun_pure]
  exact ⟨hA, rfl, hFp⟩


/-- **Two algebraic parts whose runs draw the same challenges and whose proofs have the same
algebraic part**: the second, with its absorbed values replaced by those of the first, has its
own programmed run. -/
theorem progEq_patch_of_algPart (a b : HidingAlg) (cl : ByteZk.Claims) (fuel : ℕ)
    (fx : NodeTable) (l : Log ByteAns) (ω : List Digest)
    (Sa Sb : (StarkRun × NodeTable × NodeTable × NodeTable) × Log ByteAns)
    (hSa : progRun (starkRunMO pk a salts cl) l ω = Sa)
    (hSb : progRun (starkRunMO pk b salts cl) l ω = Sb)
    (Fa Fb : (FriRun × List (Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest ×
      NodeTable)) × Log ByteAns)
    (hFa : progRun (friOutMO pk.pub.sys.fri a salts Sa.1.1.ch fuel
      (claimsOfRun pk.pub Sa.1.1 (a.opened Sa.1.1.ch)) Sa.1.1.state) Sa.2
      (progRest (starkRunMO pk a salts cl) l ω) = Fa)
    (hFb : progRun (friOutMO pk.pub.sys.fri b salts Sb.1.1.ch fuel
      (claimsOfRun pk.pub Sb.1.1 (b.opened Sb.1.1.ch)) Sb.1.1.state) Sb.2
      (progRest (starkRunMO pk b salts cl) l ω) = Fb)
    (hch : Sa.1.1.ch = Sb.1.1.ch) (hsc : Fa.1.1.sched = Fb.1.1.sched)
    (hbe : Fa.1.1.rounds.betas = Fb.1.1.rounds.betas)
    (halg : algPartOf (progRun (hidingSingleProofMOWith pk a salts cl fuel fx) l ω).1 =
      algPartOf (progRun (hidingSingleProofMOWith pk b salts cl fuel fx) l ω).1) :
    ProgEq (hidingSingleProofMOWith pk (patchAlg b a.accs a.opened a.finalPoly) salts cl fuel fx)
      (hidingSingleProofMOWith pk b salts cl fuel fx) l ω := by
  obtain ⟨a1, a2, a3⟩ := algPart_progRun_proofMO pk a salts cl fuel fx l ω Sa hSa Fa hFa
  obtain ⟨b1, b2, b3⟩ := algPart_progRun_proofMO pk b salts cl fuel fx l ω Sb hSb Fb hFb
  refine progRun_proofMO_patch pk b a.accs a.opened a.finalPoly salts cl fuel fx l ω ?_ ?_ ?_
  · rw [hSb, ← hch, ← a1, halg, b1, hch]
  · rw [hSb, ← hch, ← a2, halg, b2, hch]
  · intro st fo
    simp only [st, fo]
    rw [hSb, hFb, ← hch, ← hsc, ← hbe, ← a3, halg, b3, hch, hsc, hbe]

end Chal

end Cryptix.CertiFRI.Zk.WholeProof
