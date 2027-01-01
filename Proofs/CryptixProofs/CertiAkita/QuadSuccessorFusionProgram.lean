import CryptixProofs.CertiAkita.QuadSuccessorFusionMark

/-!
# Bounded oracle program for the additional opening

The typed input fixes one nonce, one message for every variable
and one outgoing scalar. This is a proof-level verifier. The public
endpoint uses the two-direction formula. Authentication of the last
scalar remains separate.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion

open QuadField (p K L F scalar model)
open QuadRoot (Profile Key Row)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (G T contract recover liftCarrier)
open QuadFold (Issue point)
open LinkPath (Hash)
open RangeSum (Claims Opened)

open QuadField (E)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space payload put put_size put_inj)
open Fp128 (le le_size)
open Qrom (Prover probability xor)
open RangeSum (PacketData)
open scoped Classical

open QuadRound (Wrong Target Cursor Hit beginAt step)
open OracleReplay (trace)
open RangeSum (Program)

structure Ticket where
  prior : Prior
  nonce : Nonce
  rows : List Step
  value : E
  count : rows.length = Radix16.variables prior.profile
  cap : prior.packet.bundle.packet.size + prior.packet.bundle.extension.size +
    prior.packet.proof.size + size prior.profile < 100000

def Ticket.seed (p : Ticket) : KeyData :=
  ⟨p.prior,true,0,0,[],0,0,p.nonce,by decide⟩

def roundKey (p : Prior) (α : E) (c : Cursor) (r : Step) (h : c.point.length ≤ 29) : KeyData :=
  ⟨p,false,α,c.value,c.point,r.low,r.high,r.nonce,h⟩

def call {α : Type} (z : KeyData) (k : E → Program α) : Program α :=
  .queryBind (addr z) fun d =>
    match QuadDraw.draw? d with
    | none => .pure none
    | some x => k x

def walk (p : Prior) (α : E) : List Step → Cursor → Program Cursor
  | [],c => .pure (some c)
  | r::rs,c =>
    if h : c.point.length ≤ 29 then
      call (roundKey p α c r h) (fun w => walk p α rs (step c r.low r.high w))
    else .pure none

def play (p : Ticket) (t : Trial) : Program (E × Cursor) :=
  call p.seed fun α =>
    (walk p.prior α p.rows (beginAt (t.goal α))).bind (fun out => .pure (out.map (α,·)))

theorem cost_call {α : Type} (z : KeyData) {k : E → Program α} {n : ℕ}
    (ok : ∀ x, (k x).QueryBound n) : (call z k).QueryBound (n+1) := by
  intro d
  dsimp only
  split
  · trivial
  · exact ok _

theorem cost_walk (p : Prior) (α : E) (rs : List Step) (c : Cursor) :
    (walk p α rs c).QueryBound rs.length := by
  induction rs generalizing c with
  | nil => trivial
  | cons r rs ih =>
    rw [walk,List.length_cons]
    split
    · exact cost_call _ (fun _ => ih _)
    · trivial

theorem cost_play (p : Ticket) (t : Trial) : (play p t).QueryBound 30 := by
  unfold play
  apply cost_call
  intro x
  have le : p.rows.length ≤ 29 := p.count.trans_le (width p.prior.profile).1
  exact ((cost_walk p.prior x p.rows _).mono le).bind (m:=0) fun _ => by trivial

def Clean (D : Directory) (H : Hash) {α : Type} (c : Program α) :=
  ∀ z d, (z,d) ∈ trace H c → ¬ marked D z d

variable {D : Directory} {H : Hash} {t : Trial}

theorem Clean.call {α : Type} {z : KeyData} {k : E → Program α} {y : α}
    (entry : D z.prior = some t) (ok : Clean D H (call z k)) (yes : (call z k).run H = some y) :
    ∃ x, (k x).run H = some y ∧ Clean D H (k x) ∧
      ¬ t.Bad z.first z.alpha z.claim z.point z.low z.high x := by
  rw [Fusion.call,OracleComp.run_queryBind] at yes
  unfold Clean at ok
  rw [Fusion.call,trace] at ok
  cases read : QuadDraw.draw? (H (addr z)) with
  | none => rw [read] at yes;cases yes
  | some x =>
    simp only [read] at yes ok
    exact ⟨x,yes,fun q d mem => ok q d (List.mem_cons_of_mem _ mem),
      fun hit => ok _ _ List.mem_cons_self ⟨z,t,rfl,entry,x,read,hit⟩⟩

theorem clean_walk {p : Prior} {α : E} {rs : List Step} {c last : Cursor}
    (entry : D p = some t) (len : c.point.length+rs.length = (t.goal α).n)
    (ok : Clean D H (walk p α rs c)) (yes : (walk p α rs c).run H = some last)
    (final : ¬Wrong (t.goal α) last 0) : ¬Wrong (t.goal α) c rs.length := by
  induction rs generalizing c with
  | nil =>
    have eq : c = last := Option.some.inj yes
    rwa [eq,List.length_nil]
  | cons r rs ih =>
    rw [walk] at ok yes
    split at yes
    · next h =>
      rw [dite_eq_left h] at ok
      obtain ⟨x,run,safe,absent⟩ := ok.call entry yes
      have good := ih (c:=step c r.low r.high x)
        (by simp only [step,List.length_append,List.length_cons,List.length_nil];rw [List.length_cons] at len;omega)
        safe run
      intro wrong
      exact absent (show Hit (t.goal α) c r.low r.high x from
        ⟨t.problem.low t.vector (model α),rs.length,len,wrong,good⟩)
    · cases yes

def Pass (p : Ticket) (t : Trial) (H : Hash) :=
  ∃ α c, (play p t).run H = some (α,c) ∧
    model c.value = t.problem.publicEval (model α) c.point * model p.value ∧
    eval (t.problem.column t.vector) c.point = model p.value

theorem clean_pass {p : Ticket} (entry : D p.prior = some t)
    (shape : t.problem.profile = p.prior.profile) (fit : t.vector.size ≤ t.problem.Width)
    (ok : Clean D H (play p t)) (yes : Pass p t H) : t.problem.Holds t.vector := by
  obtain ⟨α,c,run,eq,opening⟩ := yes
  unfold play at run ok
  obtain ⟨x,hit,safe,absent⟩ := ok.call entry run
  rw [OracleComp.run_bind,OracleComp.run_pure] at hit
  obtain ⟨last,walked,pair⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  have bs : Clean D H (walk p.prior x p.rows (beginAt (t.goal x))) := by
    intro z d mem
    apply safe z d
    rw [OracleReplay.trace_bind]
    exact List.mem_append_left _ mem
  have len : (beginAt (t.goal x)).point.length+p.rows.length = (t.goal x).n := by
    change 0+p.rows.length = Radix16.variables t.problem.profile
    rw [zero_add,shape,p.count]
  have same := clean_walk entry len bs walked (t.problem.terminal t.vector _ last _ eq opening)
  have count : p.rows.length = (t.goal x).n := by simpa [beginAt] using len
  rw [count] at same
  by_contra wrong
  exact absent (show t.vector.size ≤ t.problem.Width ∧ ¬ t.problem.Holds t.vector ∧
    ¬Wrong (t.goal x) (beginAt (t.goal x)) (t.goal x).n from ⟨fit,wrong,same⟩)

end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
