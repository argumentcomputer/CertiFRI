import CryptixProofs.CertiAkita.DirectControlController
import CryptixProofs.CertiAkita.DirectTailSignMachine
import CryptixProofs.CertiAkita.DirectTailSignScore

/-!
# Checking the retained PFold03 comparison records

Reconstruct the header from the public prefix of each supplied work
word. The seed input consists of that header's prior claim, its
opening and the fold number. A missing header contributes an empty
entry. All retained entries are read before the comparison is made,
including those after a matching record. The query bound is uniform
over malformed words and requires no continuation or readout.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Digest

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Product.Physical
open LinkDigest (Space)
open TraceLine (Hash)
open Direct.Tail (Header seedAddress seedMessage)
open Direct.Tail.Replay (Route)
open Direct.Tail.Sign (OneProgram seedTag selectHeader selectHeader_bound)
open DigitCheck (Program andThen? bound_next run_next limit)
open Fork.Tail (Output Replies width)
open scoped Classical

structure Entry where
  site : Space
  label : site.personal = seedTag
  answer : Digest64

def readSeed (h : Header) : Program Entry :=
  if room : (seedMessage h).size ≤ limit then
    .queryBind (seedAddress h room) fun d => .pure (some ⟨seedAddress h room,rfl,d⟩)
  else .pure none

variable {W : Type} (r : Route W)

def fetch (w : W) : Program Entry :=
  andThen? (selectHeader r.front (r.input w) (r.proof w)) readSeed

def batch : List W → Pair.Calls (List (Option Entry))
  | [] => .pure []
  | w :: ws => (fetch r w).bind fun item =>
      (batch ws).bind fun rest => .pure (item :: rest)

def retained (a : Profile) (zs : Replies W a) : List W :=
  (List.finRange (width a)).map fun i => (zs i).2

def passes (x : Entry) : Option Entry → Bool
  | none => false
  | some y => decide (x.site.message ≠ y.site.message ∧ x.answer = y.answer)

def report (head : Option Entry) (items : List (Option Entry)) : Option Pair.Output :=
  match head with
  | none => none
  | some x => match items.find? (passes x) with
    | some (some y) => some (.digest seedTag x.site.message y.site.message)
    | _ => none

def gather (w : W) (ws : List W) : Program Pair.Output :=
  (fetch r w).bind fun head =>
    (batch r ws).bind fun items => .pure (report head items)

def program (a : Profile) : OneProgram (Output W a) := fun data =>
  gather r data.1 (retained a data.2.1)

theorem readSeed_queries (h : Header) : (readSeed h).QueryBound 1 := by
  unfold readSeed
  split
  · rw [OracleComp.queryBound_queryBind_succ]
    exact fun _ => trivial
  · trivial

theorem fetch_queries (w : W) : (fetch r w).QueryBound 1500 :=
  bound_next (selectHeader_bound ..) readSeed_queries

theorem batch_queries (ws : List W) : (batch r ws).QueryBound (1500*ws.length) := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    rw [batch,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact (fetch_queries r w).bind fun _ => ih.bind (m:=0) fun _ => trivial

def budget (a : Profile) := 1500 * (1+width a)

theorem budget_le (a : Profile) : budget a ≤ 105000 := by cases a <;> decide +kernel

theorem gather_queries (w : W) (ws : List W) :
    (gather r w ws).QueryBound (1500*(1+ws.length)) := by
  rw [Nat.mul_add,Nat.mul_one,gather]
  refine (fetch_queries r w).bind (m:=1500*ws.length) fun _ => ?_
  exact (batch_queries r ws).bind (m:=0) fun _ => trivial

theorem retained_length (a : Profile) (zs : Replies W a) :
    (retained a zs).length = width a := by
  rw [retained,List.length_map,List.length_finRange]

theorem queries (a : Profile) (data : Output W a) :
    (program r a data).QueryBound (budget a) :=
  (gather_queries r data.1 (retained a data.2.1)).mono
    (le_of_eq (congrArg (fun n => 1500*(1+n)) (retained_length a data.2.1)))

theorem batch_run (ws : List W) (H : Hash) :
    (batch r ws).run H = ws.map fun w => (fetch r w).run H := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [batch,OracleComp.run_bind,OracleComp.run_bind,OracleComp.run_pure,ih];rfl

theorem program_run (a : Profile) (data : Output W a) (H : Hash) :
    (program r a data).run H = report ((fetch r data.1).run H)
      ((retained a data.2.1).map fun w => (fetch r w).run H) := by
  simp only [program,gather,OracleComp.run_bind,OracleComp.run_pure,batch_run]

end Cryptix.CertiAkita.Direct.Control.Digest
