import CryptixProofs.CertiAkita.PairedPublicMeter
import Ix.Cert.Akita.BindingBytes

/-!
# The APQ2 oracle game of Ix's independent comparison verifier

The policy and resolver are fixed before the quantum experiment.
One measured prover output can determine all four byte strings,
including an adaptive inner proof. Only the APQ2 hash oracle is
randomized. The existing Ix checks are ordinary deterministic calls
on the issued inputs, including their own hash evaluations.

A positive comparison requires both proof bodies. The probability
bound below concerns the public multiplication gates and LogUp
relation of the APQ2 statement. A reduction for the inner verifier,
its resource costs and a proof that a trace implements Ix are all
separate obligations.
-/

set_option autoImplicit false
noncomputable section

namespace Ix.Cert.Akita.Binding.QromBridge

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Fp128 (setup? seed)
open FirstFold (Setup)
open scoped Classical

structure Issue where
  vk : ByteArray
  claims : ByteArray
  envelope : ByteArray
  packet : ByteArray

/-- The expected statement is computed solely from the host policy.
The oracle and the prover's choice of issue do not enter this rule. -/
def permit (p : Policy) (st : Public.Statement) :=
  decide (statement? p.claimsBytes p.cm = some st)

variable (p : Policy) (i : Issue)

theorem permit_eq {pin : Pins} {st : Public.Statement}
    (ok : inner? p i.vk i.claims i.envelope = some (pin,st)) :
    permit p = fun parsed => decide (parsed = st) := by
  obtain ⟨expected,h,_⟩ := (inner_iff ..).mp ok
  rw [((expects_iff ..).mp expected).2.2] at h
  funext parsed
  simp only [permit,h,Option.some.injEq,eq_comm]

/-- This is the same order of checks as `verifyLinked`. On a valid
inner result the only oracle calls are the authorized APQ2 replay. -/
def program : Sequence.Comp Public.Domain Bool :=
  if i.packet.size ≥ 100000 then .pure false
  else
    match inner? p i.vk i.claims i.envelope, setup? seed with
    | some (_,st), some s =>
        Public.real (fun parsed => decide (parsed = st)) s p.context i.packet
    | _, _ => .pure false

attribute [local irreducible] inner? setup? Public.parse? Public.real Public.program

theorem program_cost : (program p i).QueryBound 100 := by
  unfold program
  split
  · exact OracleComp.queryBound_pure ..
  split
  · exact Public.real_cost ..
  · exact OracleComp.queryBound_pure ..

theorem executable :
    (program p i).run Family.concrete =
      verifyLinked p i.vk i.claims i.envelope i.packet := by
  rw [program,verifyLinked]
  split
  · rfl
  cases inner? p i.vk i.claims i.envelope with
  | none => rfl
  | some pair =>
    obtain ⟨pin,st⟩ := pair
    cases setup? seed with
    | none => rfl
    | some s => exact Public.real_concrete ..

theorem concrete_identity (yes : (program p i).run Family.concrete = true) :
    ∃ m hex machine,
      Ix.Cli.FormalKeys.pinnedFrom? Ix.FormalAiurKeys.text p.route.root.machine = .ok (some m) ∧
      m.entry = some 0 ∧ m.keyB2m16 = some hex ∧ Digest64.ofHex? hex = some machine ∧
      p.allowed = Aggr.allowedOfDigests machine.toBytes 0 (Address.b2m16 i.vk).hash 0 ∧
      i.claims = Ix.Cli.PureStarkVerifier.aggrClaimsBytes p.allowed 0 p.outClaimBytes ∧
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes i.claims =
        .ok (i.packet.extract 4 68) ∧
      i.packet.extract 68 324 = Fp128.encode p.cm :=
  linked_identity ((executable p i).symm.trans yes)

/-- Deterministic eligibility for the matrix extraction experiment.
Every condition concerns the same issue that the prover emitted. -/
def eligible :=
  decide (i.packet.size < 100000) && verifyInner p i.vk i.claims i.envelope &&
    (Public.parse? i.packet).any (fun pair => permit p pair.1)

theorem eligible_iff : eligible p i = true ↔
    i.packet.size < 100000 ∧ (∃ pin st, inner? p i.vk i.claims i.envelope = some (pin,st)) ∧
    ∃ st b, Public.parse? i.packet = some (st,b) ∧ permit p st = true := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,and_assoc,verifyInner,
    Option.isSome_iff_exists,Option.any_eq_true]
  constructor
  · rintro ⟨short,⟨⟨pin,st⟩,inner⟩,⟨a,b⟩,read,ok⟩
    exact ⟨short,⟨pin,st,inner⟩,a,b,read,ok⟩
  · rintro ⟨short,⟨pin,st,inner⟩,a,b,read,ok⟩
    exact ⟨short,⟨(pin,st),inner⟩,(a,b),read,ok⟩

variable {s : Setup} (setup : setup? seed = some s)

include setup in
theorem run_iff (H : Public.Hash) :
    (program p i).run H = true ↔
      eligible p i = true ∧ (Public.real (permit p) s p.context i.packet).run H = true := by
  rw [program,setup,eligible_iff]
  split
  · next large => simp only [OracleComp.run_pure,Bool.false_eq_true,Nat.not_lt_of_ge large,
      false_and]
  next small =>
    cases inside : inner? p i.vk i.claims i.envelope with
    | none => simp [OracleComp.run_pure]
    | some pair =>
      obtain ⟨pin,st⟩ := pair
      have allowed := permit_eq p i inside
      dsimp only
      rw [←allowed]
      exact ⟨fun ok => ⟨⟨Nat.lt_of_not_ge small,⟨pin,st,rfl⟩,(Public.real_iff ..).mp ok |>.2⟩,ok⟩,
        fun h => h.2⟩

/-- Original claim and key binding in every oracle experiment.
The final fields concern the parsed outer packet and its
canonical byte lengths. -/
def Bound (st : Public.Statement) : Prop :=
  i.claims = p.claimsBytes ∧ p.allowed.size = 144 ∧ i.claims.size = 160 ∧
  statement? i.claims p.cm = some st ∧ st.cm = p.cm ∧
  Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes i.claims =
    .ok (i.packet.extract 4 68) ∧ i.packet.extract 4 68 = st.claim.toBytes ∧
  i.packet.extract 68 324 = Fp128.encode p.cm ∧
  (∃ pin, inner? p i.vk i.claims i.envelope = some (pin,st) ∧
    KeyBinding p.route.root pin i.vk ∧ Identity p.route.root pin p.allowed ∧
    p.route.Accepted pin st i.vk i.claims i.envelope) ∧
  ∃ o, Public.parse? i.packet = some (st,Paired.encode o) ∧
    Public.encode st (Paired.encode o) = i.packet ∧ Paired.Fits o ∧
    (Paired.encode o).size < 99676

include setup in
theorem binds {H : Public.Hash} (ok : (program p i).run H = true) :
    Bound p i (Public.label i.packet) := by
  obtain ⟨active,real⟩ := (run_iff p i setup H).mp ok
  obtain ⟨_,⟨pin,st,inside⟩,_,_,_,_⟩ := (eligible_iff ..).mp active
  obtain ⟨expected,source,_⟩ := (inner_iff ..).mp inside
  obtain ⟨len,size,exactBytes⟩ := (expects_iff ..).mp expected
  obtain ⟨hash,cm⟩ := (statement_iff ..).mp source
  obtain ⟨apq,parsed,b,read,authorized⟩ := (Public.real_iff ..).mp real
  rw [permit_eq p i inside,decide_eq_true_eq] at authorized
  subst parsed
  rw [Public.label,read]
  dsimp only [Option.map_some, Option.getD_some]
  rw [Public.program_run] at apq
  obtain ⟨_,st',o,packet,fits,limit⟩ := Public.canonical _ _ s p.context i.packet apq
  have outer := (Public.parse_iff i.packet st' _).mpr
    ⟨((Public.parse_iff ..).mp read).1,packet.symm⟩
  have eq := (Prod.mk.inj (Option.some.inj (outer.symm.trans read))).1
  subst st'
  obtain ⟨first,second,_⟩ := public_scope st (Paired.encode o)
  rw [←packet] at first second
  exact ⟨exactBytes,len,size,source,cm,by rw [first,hash],first,by rw [second,cm],
    ⟨pin,inside,inner_accepts inside⟩,o,outer,packet.symm,fits,limit⟩

/-- Only eligible packets can contribute to the matrix residual. This
projection is part of the reduction and leaves every acceptance intact. -/
def screened := if eligible p i then i.packet else ByteArray.empty

private theorem empty_rejected : Public.parse? ByteArray.empty = none := by
  rw [Public.parse?,ite_eq_right (by decide),ite_eq_left (by decide +kernel)]

theorem screen_run (s : Setup) (H : Public.Hash) :
    (Public.real (permit p) s p.context (screened p i)).run H = true ↔
      eligible p i = true ∧ (Public.real (permit p) s p.context i.packet).run H = true := by
  unfold screened
  split
  · next h => exact (and_iff_right h).symm
  next h =>
    rw [Public.real_iff]
    simp only [empty_rejected,reduceCtorEq,false_and,exists_false,and_false,h]

theorem found_pass (s : Setup) (table : Public.Resolver) (H : Public.Hash)
    (active : eligible p i = true)
    (found : Pinned.MatrixWitness.Success s
      ((Public.extract s p.context table i.packet).run H)) :
    (Public.real (permit p) s p.context i.packet).run H = true := by
  obtain ⟨_,_,st,b,read,authorized⟩ := (eligible_iff ..).mp active
  obtain ⟨st',b',parsed,_,pass,_⟩ := (Public.extraction_iff ..).mp found
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (parsed.symm.trans read))
  exact (Public.real_iff ..).mpr ⟨(Public.at_label s p.context i.packet H parsed).trans pass,
    _,_,parsed,authorized⟩

/-- This assignment is required only for the APQ2 statement determined
by the fixed expected aggregation data. No table can depend on the
oracle instance or the measured packet. -/
theorem assignment_iff (s : Setup) (table : Public.Resolver) :
    Public.Assigned (permit p) s table ↔
      ∀ st, statement? p.claimsBytes p.cm = some st → p.cm = Fp128.commit s (table st) := by
  constructor
  · intro rule st h
    have assigned := rule st (show permit p st = true from decide_eq_true h)
    exact (((statement_iff ..).mp h).2).symm.trans assigned
  · intro rule st authorized
    have h : statement? p.claimsBytes p.cm = some st := of_decide_eq_true authorized
    exact ((statement_iff ..).mp h).2.trans (rule st h)

section Games

variable {W : Type} (s : Setup) (table : Public.Resolver) (issue : W → Issue)

/-- A public witness is a grid with the declared commitment, all row
gates and the rational LogUp boundary in the policy's context. -/
def Good : Prop :=
  ∃ st : Public.Statement, Bound p i st ∧ ∃ g, Public.Relation s p.context st g

theorem good_iff :
    Good p i s ↔
      ∃ st g, Bound p i st ∧ st.cm = Fp128.commit s g ∧ GatesOK 9 (asTrace g) ∧
        ∃ den, OuterLogUp.verify (p.context st.claim).alpha (p.context st.claim).beta 14
          (groups 9 (asTrace g)) (p.context st.claim).publicEntries den = true := by
  constructor
  · rintro ⟨st,bound,g,ok⟩
    exact ⟨st,g,bound,ok⟩
  · rintro ⟨st,g,bound,ok⟩
    exact ⟨st,bound,g,ok⟩

def failure (w : W) (H : Public.Hash) :=
  (program p (issue w)).run H = true ∧ ¬Good p (issue w) s

/-- The exact residual uses the same setup, the same measured packet,
and the same oracle as acceptance. It does not charge matrix events
on rejected inner checks or on a different public statement. -/
def matrixEvent (w : W) (H : Public.Hash) :=
  (program p (issue w)).run H = true ∧
    Pinned.MatrixWitness.Success s
      ((Public.extract s p.context table (issue w).packet).run H)

theorem matrix_iff (w : W) (H : Public.Hash) :
    matrixEvent p s table issue w H ↔
      (program p (issue w)).run H = true ∧
      ∃ st b, Public.parse? (issue w).packet = some (st,b) ∧
        Public.matchesTable s table st ∧
        Paired.verifyWith (Family.airCoins (H ∘ Sum.inl) st) (Family.last (H ∘ Sum.inr) st)
          s (p.context st.claim) st.cm b = true ∧
        Matrix s (p.context st.claim) (table st) b
          (Family.airCoins (H ∘ Sum.inl) st) (Family.last (H ∘ Sum.inr) st) :=
  and_congr_right fun _ => Public.extraction_iff ..

variable (pin : setup? seed = some s)
include pin

/-- On an accepted comparison, the only remaining question in
`failure` is whether the packet's actual label admits a public grid. -/
theorem failure_iff (w : W) (H : Public.Hash) :
    failure p s issue w H ↔
      (program p (issue w)).run H = true ∧
      ¬∃ g, Public.Relation s p.context (Public.label (issue w).packet) g := by
  unfold failure
  apply and_congr_right
  intro ok
  apply not_congr
  constructor
  · rintro ⟨st,bound,g,relation⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,o,read,_⟩ := bound
    rw [Public.label,read]
    exact ⟨g,relation⟩
  · rintro ⟨g,relation⟩
    exact ⟨_,binds p _ pin ok,g,relation⟩

theorem matrix_exact :
    Public.found s p.context table (fun w => screened p (issue w)) =
      matrixEvent p s table issue := by
  funext w H
  apply propext
  rw [Public.found,matrixEvent,run_iff p _ pin,screened]
  split
  · next active =>
    exact ⟨fun found => ⟨⟨active,found_pass p _ s table H active found⟩,found⟩,And.right⟩
  next no =>
    simp only [Public.extract,empty_rejected,OracleComp.run_pure,Pinned.MatrixWitness.Success,
      reduceCtorEq,false_and,exists_false,no]

theorem to_public (w : W) (H : Public.Hash) (bad : failure p s issue w H) :
    Public.unsound (permit p) s p.context (fun w => (issue w).packet) w H := by
  obtain ⟨pass,failed⟩ := (failure_iff p s issue pin w H).mp bad
  exact ⟨((run_iff p _ pin H).mp pass).2,failed⟩

theorem to_screened (w : W) (H : Public.Hash) (bad : failure p s issue w H) :
    Public.unsound (permit p) s p.context (fun w => screened p (issue w)) w H := by
  have active := ((run_iff p _ pin H).mp bad.1).1
  simp only [Public.unsound,screened,ite_eq_left active]
  exact to_public p s issue pin w H bad

/-- Only APQ2 oracle queries enter Q. The same measured output selects
the key bytes, the original claim batch, the entire inner envelope
or raw batch, and the public APQ2 packet. -/
theorem reduction [Fintype W] (A : Qrom.Prover Public.Domain Digest64 W) (Q : ℕ)
    (assigned : Public.Assigned (permit p) s table) :
    Qrom.probability A Qrom.xor Q (failure p s issue) ≤
      Qrom.probability A Qrom.xor Q (matrixEvent p s table issue) + 21/256 * Pinned.target Q := by
  have h := Public.relation_bound (permit p) s p.context table
    (fun w => screened p (issue w)) A Q assigned
  rw [matrix_exact p s table issue pin] at h
  exact (Public.mono A Qrom.xor Q (to_screened p s issue pin)).trans h

end Games

section Metered

open Meter (Circuit Cost Word Realization)
open Meter.Matrix (publicPorts Limit)

variable {n : ℕ} (table : Public.Resolver) (issue : Word n → Issue)
  (M : Realization (publicPorts n) (fun w => (issue w).packet)
    (Public.extract s p.context table) 100)
  (A : Circuit Public.Domain Digest64 (Word n))

include setup in
/-- For the resource-bounded version it suffices to implement the
ordinary APQ2 extractor on the packet alone. This can only enlarge
the matrix event, and it avoids assuming that the bit program has
implemented the deterministic Ix check. -/
theorem metered (assigned : Public.Assigned (permit p) s table) :
    A.probability Qrom.xor (failure p s issue) ≤
      A.probability Qrom.xor (M.plan.success (Pinned.MatrixWitness.Success s)) +
        21/256 * Pinned.target A.calls :=
  (Public.mono A.prover Qrom.xor A.calls (to_public p s issue setup)).trans
    (Public.metered (permit p) M A assigned)

include setup in
theorem conditional (assigned : Public.Assigned (permit p) s table) {cap : Cost}
    (fits : (M.cost A).Fits cap) (range : A.calls + 101 ≤ 2^64)
    (paid : Limit (publicPorts n) s cap (235/256 * Pinned.target A.calls)) :
    A.probability Qrom.xor (failure p s issue) ≤ Pinned.target A.calls ∧
      Pinned.target A.calls ≤ 1/2^128 := by
  have h := Public.at_64 (permit p) M A assigned fits range paid
  exact ⟨(Public.mono A.prover Qrom.xor A.calls (to_public p s issue setup)).trans h.1,h.2⟩

end Metered

#print axioms program_cost
#print axioms executable
#print axioms concrete_identity
#print axioms binds
#print axioms assignment_iff
#print axioms good_iff
#print axioms matrix_iff
#print axioms failure_iff
#print axioms matrix_exact
#print axioms reduction
#print axioms metered
#print axioms conditional

end Ix.Cert.Akita.Binding.QromBridge
