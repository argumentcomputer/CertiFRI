import CryptixProofs.CertiAkita.MatrixWitnessRows
import CryptixProofs.CertiAkita.PairedStandard

/-!
# Replaying the verifier to obtain the matrix output

The setup is supplied by the caller, with its public pin checked in
the theorem about binding. The script reuses the AIR replay and the
same 17 fold lanes. Its count covers 83 AIR draws and 17 fold draws.
This is an oracle query count. Parsing, arithmetic, reference responses
and all other classical work still need a separate time accounting.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness

open Fp128
open Fp128.QuadraticRoot (Point)
open FirstFold (Setup)
open Cryptix.CertiFRI.Oracle
open Sequence (Comp move reanswer)

/-- Reuse the answers for both verification and postprocessing. -/
def decideRows (s : Setup) (o : Proof) (r : Request) (p : Point) (h : Answers) :
    Option Witness :=
  if finalTest s o r p h then post s (grid Example.rows) o h else none

def finalRows (s : Setup) (o : Proof) (r : Request) : Comp Lane (Option Witness) :=
  match Point.ofCoords? r.point with
  | none => .pure none
  | some p =>
    (collect 17 (fun i => (ticket Example.commitment r p o,i))).bind fun h =>
      .pure (decideRows s o r p h)

def runProof (s : Setup) (o : Proof) : Comp Domain (Option Witness) :=
  (move Sum.inl (reanswer Work.filter
    (OuterAir.program 9 Example.context Example.commitment o.pre))).bind fun r =>
    match r with
    | some req => move Sum.inr (finalRows s o req)
    | none => .pure none

def extract (s : Setup) (b : ByteArray) : Comp Domain (Option Witness) :=
  if compactInput b then
    match decode? b with
    | some o => runProof s o
    | none => .pure none
  else .pure none

attribute [local irreducible] collect

private theorem collected (n : ℕ) (f : Fin n → Lane)
    (g : (Fin n → Cryptix.CertiBlake2b.Digest64) → Option Witness) :
    ((collect n f).bind fun h => .pure (g h)).QueryBound n :=
  OracleComp.QueryBound.bind (m := 0) (collect_cost n f) (fun _ => OracleComp.queryBound_pure ..)

theorem final_cost (s : Setup) (o : Proof) (r : Request) :
    (finalRows s o r).QueryBound 17 := by
  unfold finalRows
  split
  · exact OracleComp.queryBound_pure ..
  · next p _ =>
    exact collected 17 (fun i => (ticket Example.commitment r p o,i)) (decideRows s o r p)

theorem proof_cost (s : Setup) (o : Proof) : (runProof s o).QueryBound 100 := by
  apply OracleComp.QueryBound.bind (m := 17) (Sequence.move_cost _ _
    (Sequence.reanswer_cost _ _ (OuterAir.program_cost ..)))
  rintro (_|r)
  · exact OracleComp.queryBound_pure ..
  · exact Sequence.move_cost _ _ (final_cost ..)

theorem extract_cost (s : Setup) (b : ByteArray) : (extract s b).QueryBound 100 := by
  unfold extract
  split
  · split
    · exact proof_cost ..
    · exact OracleComp.queryBound_pure ..
  · exact OracleComp.queryBound_pure ..

def atPoint (s : Setup) (cm : Commitment) (o : Proof) (r : Request) (p : Point)
    (G : Coins) : Option Witness :=
  if checkAt G s cm r p o then post s (grid Example.rows) o (answers G (ticket cm r p o))
  else none

theorem final_run (s : Setup) (o : Proof) (r : Request) (G : Coins) :
    (finalRows s o r).run G =
      (Point.ofCoords? r.point).bind (fun p => atPoint s Example.commitment o r p G) := by
  unfold finalRows
  cases Point.ofCoords? r.point with
  | none => rfl
  | some p => rw [OracleComp.run_bind, collect_run]; rfl

def atProof (s : Setup) (cm : Commitment) (o : Proof) (H : Hash) : Option Witness :=
  (requestWith (Work.coins (H ∘ Sum.inl)) Example.context cm o.pre).bind fun r =>
    (Point.ofCoords? r.point).bind fun p => atPoint s cm o r p (H ∘ Sum.inr)

theorem proof_run (s : Setup) (o : Proof) (H : Hash) :
    (runProof s o).run H = atProof s Example.commitment o H := by
  rw [runProof, OracleComp.run_bind, Sequence.move_run, Sequence.reanswer_run, OuterAir.program_run]
  unfold atProof Work.coins
  cases requestWith (n := 9) (fun k => Work.filter k ((H ∘ Sum.inl) k))
      Example.context Example.commitment o.pre with
  | none => rfl
  | some r => rw [Sequence.move_run,final_run]; rfl

theorem extract_run (s : Setup) (b : ByteArray) (H : Hash) :
    (extract s b).run H =
      if compactInput b then (decode? b).bind (fun o => atProof s Example.commitment o H)
      else none := by
  unfold extract
  split
  · cases decode? b with
    | none => rfl
    | some o => exact proof_run s o H
  · rfl

end Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness
