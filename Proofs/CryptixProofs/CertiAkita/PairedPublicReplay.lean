import CryptixProofs.CertiAkita.PairedFamilyKey
import Cryptix.CertiAkita.PairedPublic

/-!
# Oracle replay for the APQ2 public verifier

Parse the full envelope first. The actual claim chooses the context,
and the supplied commitment is used in the AIR prefix and in both
folding responses. Every recorded key carries the same full statement.
The verifier uses at most 83 prefix queries and 17 fold queries.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public

open Fp128 OuterGkr Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open FirstFold (Setup)
open Sequence (Comp move reanswer)

abbrev Domain := Family.Domain Statement
abbrev Hash := Family.Hash Statement

variable (s : Setup) (ctx : Context) (cm : Commitment)

def finalCheck (o : Proof) (r : Request) (p : QuadraticRoot.Point) (h : Answers) :=
  checkAt (fun k => h k.2) s cm r p o

def rows (o : Proof) (r : Request) : Comp Pinned.Lane Bool :=
  match QuadraticRoot.Point.ofCoords? r.point with
  | none => .pure false
  | some p =>
    (Pinned.collect 17 (fun i => (ticket cm r p o,i))).bind fun h =>
      .pure (finalCheck s cm o r p h)

def body (b : ByteArray) : Comp Pinned.Domain Bool :=
  match Paired.decode? b with
  | none => .pure false
  | some o =>
    (move Sum.inl (reanswer Work.filter (OuterAir.program 9 ctx cm o.pre))).bind fun r =>
      match r with
      | none => .pure false
      | some req => move Sum.inr (rows s cm o req)

attribute [local irreducible] Pinned.collect

theorem rows_cost (o : Proof) (r : Request) : (rows s cm o r).QueryBound 17 := by
  unfold rows
  split
  · exact OracleComp.queryBound_pure ..
  · exact OracleComp.QueryBound.bind (m := 0) (Pinned.collect_cost 17 _)
      (fun _ => OracleComp.queryBound_pure ..)

theorem body_cost (b : ByteArray) : (body s ctx cm b).QueryBound 100 := by
  unfold body
  split
  · exact OracleComp.queryBound_pure ..
  · apply OracleComp.QueryBound.bind (m := 17) (Sequence.move_cost _ _
      (Sequence.reanswer_cost _ _ (OuterAir.program_cost ..)))
    rintro (_|r)
    · exact OracleComp.queryBound_pure ..
    · exact Sequence.move_cost _ _ (rows_cost ..)

theorem rows_run (o : Proof) (r : Request) (G : Coins) :
    (rows s cm o r).run G =
      (QuadraticRoot.Point.ofCoords? r.point).any (fun p => checkAt G s cm r p o) := by
  unfold rows
  cases QuadraticRoot.Point.ofCoords? r.point with
  | none => rfl
  | some p => rw [OracleComp.run_bind, Pinned.collect_run]; rfl

theorem body_run (b : ByteArray) (H : Pinned.Hash) :
    (body s ctx cm b).run H =
      Paired.verifyWith (Work.coins (H ∘ Sum.inl)) (H ∘ Sum.inr) s ctx cm b := by
  unfold body Paired.verifyWith
  cases Paired.decode? b with
  | none => rfl
  | some o =>
    rw [OracleComp.run_bind, Sequence.move_run, Sequence.reanswer_run, OuterAir.program_run,
      Option.any_some]
    unfold Work.coins
    cases requestWith (n := 9) (fun k => Work.filter k ((H ∘ Sum.inl) k)) ctx cm o.pre with
    | none => rfl
    | some r => rw [Sequence.move_run, rows_run]; rfl

variable (context : Digest64 → Context) (bs : ByteArray)

def program : Comp Domain Bool :=
  match parse? bs with
  | none => .pure false
  | some (st,b) => move (Family.address st) (body s (context st.claim) st.cm b)

theorem program_cost : (program s context bs).QueryBound 100 := by
  unfold program
  split
  · exact OracleComp.queryBound_pure ..
  · exact Sequence.move_cost _ _ (body_cost ..)

theorem program_run (H : Hash) :
    (program s context bs).run H =
      verifyWith (fun st k => H (.inl (st,k))) (fun st k => H (.inr ((st,k.1),k.2)))
        s context bs := by
  unfold program verifyWith
  cases parse? bs with
  | none => rfl
  | some pair =>
    obtain ⟨st,b⟩ := pair
    rw [Sequence.move_run, body_run]
    rfl

theorem executable :
    (program s context bs).run Family.concrete = verify s context bs := by
  rw [program_run]
  rfl

theorem at_label (H : Hash) {st : Statement} {b : ByteArray}
    (parse : parse? bs = some (st,b)) :
    (program s context bs).run H =
      Paired.verifyWith (Family.airCoins (H ∘ Sum.inl) st) (Family.last (H ∘ Sum.inr) st)
        s (context st.claim) st.cm b := by
  rw [program_run, verifyWith, parse]
  rfl

theorem trace_label (H : Hash) {st : Statement} {b : ByteArray}
    (parse : parse? bs = some (st,b)) {k : Domain} {d : Digest64}
    (seen : (k,d) ∈ OracleReplay.trace H (program s context bs)) :
    (Family.parts k).1 = st := by
  rw [program,parse,Sequence.move_trace] at seen
  obtain ⟨⟨a,v⟩,_,e⟩ := List.mem_map.mp seen
  have key : Family.address st a = k := (Prod.mk.inj e).1
  rw [← key]
  cases a <;> rfl

end Cryptix.CertiAkita.OuterAir.Paired.Public
