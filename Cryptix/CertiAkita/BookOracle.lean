import Cryptix.CertiAkita.BookOracleCompression

/-!
# Stage 2 output checks for direct singleton fp128_dense openings

The input equations come from Book.replay?. This module reconstructs
the digit, trace, compression and physical oracles. The relation
weight and the optional coefficient-packing weight must be evaluated
independently by the caller from the same equation and sparse rows.
The equation check alone does not authenticate those values.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookOracle

open Fp128 (F)
open BookWire (Profile)

/-- The remaining two verifier evaluations. Packing is present exactly
at levels 0 and 1, even if its evaluated field element is zero. -/
structure Weights where
  relation : F
  packing : Option F
  deriving DecidableEq, Repr

structure Components where
  virtualTerm : F
  compression : F
  traceTerm : F
  physicalTerm : F
  deriving DecidableEq, Repr

def Components.total (v : Components) (e : Book.Equation) (w : Weights) : F :=
  let relation := e.witness * (w.relation + w.packing.getD 0) + v.compression
  e.stage.mix * v.virtualTerm + relation + v.traceTerm + v.physicalTerm

def pieces (p : Plan) (e : Book.Equation) (setup : Setup) : Components :=
  let r := e.body.challenges
  let u := e.stage.endpoint.point
  let tau := e.stage.prepared.tau1
  let alpha := e.stage.prepared.alpha
  let v := e.witness
  let virtualTerm := eq u r * v * (v+1)
  let compression := v * compressionWeight p setup alpha tau r +
    e.stage.binary * binaryWeight p u r * v * (v+1)
  let traceTerm :=
    if p.level.packing then 0
    else BookRhs.weight tau p.rhs.scalarRow * v *
      trace e.input.point r p.shape.positionBits p.shape.blocks p.shape.depth
        p.shape.openDigits p.level.basis
  let physicalTerm :=
    match e.stage.tree.direct with
    | none => 0
    | some d => v * physical u r d.eta (2^p.shape.positionBits) p.shape.depth p.level.basis
  ⟨virtualTerm,compression,traceTerm,physicalTerm⟩

/-- Recheck the public schedule, the Stage 1 endpoint, the Stage 2
input and the exact output of the compact sumcheck rounds. This
does not replace the byte transcript replay. -/
def matchesPlan (profile : Profile) (p : Plan) (e : Book.Equation) : Bool :=
  let s := e.stage
  let t := s.prepared
  p.valid && e.input.point.size == p.shape.inputBits &&
    t.tau0.size == p.level.rounds && s.endpoint.point.size == p.level.rounds &&
    e.body.challenges.size == p.level.rounds &&
    (p.slices != 0 || s.binary == 0) &&
    s.tree.validate? profile e.index t.tau0 == some s.endpoint &&
    BookRhs.level? profile e.index e.input.cm t.payload e.input.value t.alpha t.tau1 ==
      some e.claims &&
    BookSum.replay? p.level.rounds 3 (Book.linear e.claims s) none e.body.bodies
      e.body.challenges == some e.target

def context? (profile : Profile) (e : Book.Equation) :
    Option (Plan × Array BookSparse.Challenge) := do
  let p ← plan? profile e.index
  guard (matchesPlan profile p e)
  let rows ← BookSparse.decodeLevel? profile.nv e.index e.stage.prepared.tape
  guard (rows.size == p.shape.blocks)
  return (p,rows)

def components? (profile : Profile) (e : Book.Equation) : Option Components := do
  let (p,_) ← context? profile e
  let setup ← Fp128.setup? Fp128.seed
  return pieces p e setup

def finish? (p : Plan) (e : Book.Equation) (setup : Setup) (w : Weights) : Option F :=
  if w.packing.isSome = p.level.packing then some ((pieces p e setup).total e w)
  else none

def expected? (profile : Profile) (e : Book.Equation) (w : Weights) : Option F := do
  let (p,_) ← context? profile e
  let setup ← Fp128.setup? Fp128.seed
  finish? p e setup w

def check (profile : Profile) (e : Book.Equation) (w : Weights) : Bool :=
  expected? profile e w == some e.target

abbrev Resolve := Book.Equation → Array BookSparse.Challenge → Option Weights

def resolved? (profile : Profile) (setup : Setup) (resolve : Resolve) (e : Book.Equation) :
    Option F := do
  let (p,rows) ← context? profile e
  let w ← resolve e rows
  finish? p e setup w

/-- Evaluate every nonterminal equation in order, sharing one pinned
public setup. A successful result is conditional on the supplied
resolver implementing the two relation evaluations. -/
def checkAll (profile : Profile) (es : List Book.Equation) (resolve : Resolve) : Bool :=
  es.length == (shapes profile).size &&
    match Fp128.setup? Fp128.seed with
    | none => false
    | some setup =>
      es.zipIdx.all fun x =>
        x.1.index == x.2 && resolved? profile setup resolve x.1 == some x.1.target

end Cryptix.CertiAkita.BookOracle
