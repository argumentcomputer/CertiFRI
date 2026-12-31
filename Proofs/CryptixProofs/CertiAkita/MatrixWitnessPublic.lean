import CryptixProofs.CertiAkita.MatrixWitnessReplay

/-!
# Extraction for a public context and grid fixed before the oracle

The commitment is computed from the supplied setup and reference grid.
The packet is decoded and the ordinary paired verifier is replayed.
This script has no compact-partials condition and no example-table
pin. The same postprocessing function serves both scripts.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness

open Fp128 OuterGkr
open Fp128.QuadraticRoot (Point)
open FirstFold (Setup)
open Cryptix.CertiFRI.Oracle
open Sequence (Comp move reanswer)

variable (s : Setup) (ctx : Context) (g : Grid) (b : ByteArray) (H : Hash)

def publicAt (o : Proof) (r : Request) (p : Point) (h : Answers) : Option Witness :=
  if checkAt (fun k => h k.2) s (commit s g) r p o then post s g o h else none

def publicFinish (o : Proof) (r : Request) : Comp Domain (Option Witness) :=
  match Point.ofCoords? r.point with
  | none => .pure none
  | some p =>
    (move Sum.inr (collect 17 (fun i => (ticket (commit s g) r p o,i)))).bind fun h =>
      .pure (publicAt s g o r p h)

def extractPublic : Comp Domain (Option Witness) :=
  match decode? b with
  | none => .pure none
  | some o =>
    (move Sum.inl (reanswer Work.filter (OuterAir.program 9 ctx (commit s g) o.pre))).bind fun r =>
      match r with
      | some req => publicFinish s g o req
      | none => .pure none

attribute [local irreducible] collect

private theorem finish_cost (o : Proof) (r : Request) :
    (publicFinish s g o r).QueryBound 17 := by
  unfold publicFinish
  split
  · exact OracleComp.queryBound_pure ..
  · exact OracleComp.QueryBound.bind (m := 0)
      (Sequence.move_cost _ _ (collect_cost 17 _)) (fun _ => OracleComp.queryBound_pure ..)

theorem public_cost : (extractPublic s ctx g b).QueryBound 100 := by
  unfold extractPublic
  split
  · exact OracleComp.queryBound_pure ..
  · apply OracleComp.QueryBound.bind (m := 17) (Sequence.move_cost _ _
      (Sequence.reanswer_cost _ _ (OuterAir.program_cost ..)))
    rintro (_|r)
    · exact OracleComp.queryBound_pure ..
    · exact finish_cost ..

private theorem finish_run (o : Proof) (r : Request) :
    (publicFinish s g o r).run H =
      (Point.ofCoords? r.point).bind fun p =>
        if checkAt (H ∘ Sum.inr) s (commit s g) r p o then
          post s g o (answers (H ∘ Sum.inr) (ticket (commit s g) r p o))
        else none := by
  unfold publicFinish
  cases Point.ofCoords? r.point with
  | none => rfl
  | some p => rw [OracleComp.run_bind,Sequence.move_run,collect_run]; rfl

theorem public_run :
    (extractPublic s ctx g b).run H =
      (decode? b).bind fun o =>
        (requestWith (Work.coins (H ∘ Sum.inl)) ctx (commit s g) o.pre).bind fun r =>
          (Point.ofCoords? r.point).bind fun p =>
            if checkAt (H ∘ Sum.inr) s (commit s g) r p o then
              post s g o (answers (H ∘ Sum.inr) (ticket (commit s g) r p o))
            else none := by
  unfold extractPublic
  cases decode? b with
  | none => rfl
  | some o =>
    rw [OracleComp.run_bind,Sequence.move_run,Sequence.reanswer_run,OuterAir.program_run,
      Option.bind_some]
    unfold Work.coins
    cases requestWith (n := 9) (fun k => Work.filter k ((H ∘ Sum.inl) k))
        ctx (commit s g) o.pre with
    | none => rfl
    | some r => exact finish_run s g H o r

theorem public_emitted {w : Witness} (out : (extractPublic s ctx g b).run H = some w) :
    Relation s w ∧
    Paired.verifyWith (Work.coins (H ∘ Sum.inl)) (H ∘ Sum.inr) s ctx (commit s g) b = true ∧
    Matrix s ctx g b (Work.coins (H ∘ Sum.inl)) (H ∘ Sum.inr) := by
  rw [public_run] at out
  obtain ⟨o,read,out⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨r,req,out⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨p,point,out⟩ := Option.bind_eq_some_iff.mp out
  split at out
  · next accepted =>
    obtain ⟨_,l,u⟩ := (at_iff ..).mp accepted
    obtain ⟨ok,bad⟩ := post_some l u out
    refine ⟨ok, ?_, o, r, p, read, req, (Point.ofCoords_iff _ _).mp point, bad⟩
    simpa only [Paired.verifyWith,read,Option.any_some,req,point] using accepted
  · cases out

theorem public_iff :
    (Paired.verifyWith (Work.coins (H ∘ Sum.inl)) (H ∘ Sum.inr) s ctx (commit s g) b = true ∧
      Matrix s ctx g b (Work.coins (H ∘ Sum.inl)) (H ∘ Sum.inr)) ↔
    Success s ((extractPublic s ctx g b).run H) := by
  constructor
  · rintro ⟨ok,o,r,p,read,req,coords,bad⟩
    have point := (Point.ofCoords_iff _ _).mpr coords
    simp only [Paired.verifyWith,read,Option.any_some,req,point] at ok
    obtain ⟨_,l,u⟩ := (at_iff ..).mp ok
    rw [public_run,read,Option.bind_some,req,Option.bind_some,point,Option.bind_some,ite_eq_left ok]
    exact post_success l u bad
  · rintro ⟨w,out,_⟩
    exact (public_emitted s ctx g b H out).2

/-- At the pin only the explicit compact-input gate separates the
reference script from the public version. -/
theorem script_eq (pin : Example.pin? = some s) :
    (extract s b).run H =
      if compactInput b then (extractPublic s Example.context (grid Example.rows) b).run H
      else none := by
  rw [extract_run, public_run, ← ((Example.pin_iff s).mp pin).2]
  rfl

end Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness
