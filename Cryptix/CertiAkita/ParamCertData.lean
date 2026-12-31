import Cryptix.CertiAkita.PairedPinned
import Cryptix.CertiAkita.DisclosureBudget
import Cryptix.CertiAkita.Shallow

/-!
# Compact AFQ2 parameter record

This is a local verifier configuration. A packet cannot choose it.
The fold width counts bits per sampled polynomial. The quadratic AIR
coordinates, the number of responses and the work fields are separate.
One public SHAKE stream supplies every matrix prefix.
-/

namespace Cryptix.CertiAkita.ParamCert

open Cryptix.CertiBlake2b Fp128 OuterAir
open Fp128.CommitBinding (Stage)

/-- One row of a polynomial matrix. The digit radius is the input
alphabet parameter, separate from the folded response bound. -/
structure Matrix where
  columns : Nat
  dimension : Nat
  radius : Nat
  deriving DecidableEq, Repr

def matrix (stage : Stage) : Matrix := ⟨stage.width,stage.dimension,stage.radius⟩

structure Shape where
  modulus : Nat
  extension : Nat
  nonresidue : Nat
  airVariables : Nat
  pcsVariables : Nat
  commitment : List Matrix
  dLimb : List Matrix
  setupScalars : Nat
  deriving DecidableEq, Repr

/-- A single slot. `bits` is the input width prior to decoding. -/
structure Draw where
  dimension : Nat
  units : Nat
  doubles : Nat
  bits : Nat
  deriving DecidableEq, Repr

structure Folding where
  nonterminal : List Draw
  terminal : Option Draw
  responses : Nat
  blocks : Nat
  maxAbs : Nat
  deriving DecidableEq, Repr

structure Transcript where
  airWork : Nat
  extraWork : Nat
  foldWork : Nat
  workLane : Nat
  airQueries : Nat
  foldQueries : Nat
  ceiling : Nat
  domains : List ByteArray
  deriving DecidableEq

structure Wire where
  magic : ByteArray
  nonceBytes : Nat
  airBytes : Nat
  lengthBytes : Nat
  compact : Bool
  exclusiveCap : Nat
  deriving DecidableEq

/-- The public pin includes the original anchor and the complete bus,
even when the application does not transmit either value. -/
structure Public where
  seed : ByteArray
  commitment : Commitment
  anchor : Digest64
  alpha : Ext
  beta : Ext
  bus : List OuterLogUp.Entry
  deriving DecidableEq

def Public.context (p : Public) : OuterGkr.Context := ⟨p.anchor,p.alpha,p.beta,p.bus⟩

structure Certificate where
  shape : Shape
  folding : Folding
  transcript : Transcript
  wire : Wire
  publicInput : Public
  deriving DecidableEq

def geometry : Shape :=
  ⟨q,2,7,9,14,[.a,.b,.first,.last].map matrix,
    [matrix .b,⟨256,32,1⟩,matrix .last],65536⟩

def paired : Folding :=
  ⟨[⟨64,31,10,128⟩],none,2,8,QuadraticResponse.cap⟩

def transcript : Transcript :=
  ⟨12,3,18,16,OuterAir.queries 9,17,2^64,
    [OuterGkr.V2.personal,OuterAir.personal,Work.freshPersonal,commitDomain,Paired.personal]⟩

def wire : Wire := ⟨Paired.header,4,OuterAir.byteSize 9,2,true,100000⟩

def publicInput : Public :=
  ⟨seed,Example.commitment,Example.context.anchor,Example.context.alpha,
    Example.context.beta,Example.context.publicEntries⟩

def reference : Certificate := ⟨geometry,paired,transcript,wire,publicInput⟩

/-- Every view starts at coefficient zero. Reusing the same prefix
is an explicit part of this profile. -/
def Shape.fits (s : Shape) : Bool :=
  (s.commitment ++ s.dLimb).all fun m =>
    decide (0 < m.dimension ∧ 0 < m.columns ∧ m.columns * m.dimension ≤ s.setupScalars)

/-- Arithmetic consistency across the field, response, transcript
and framing. This does not select the supported client. -/
def coherent (c : Certificate) : Bool :=
  c.shape.fits && decide (
    c.shape.pcsVariables = c.shape.airVariables + 5 ∧
    c.transcript.airQueries = OuterAir.queries c.shape.airVariables ∧
    c.wire.airBytes = OuterAir.byteSize c.shape.airVariables ∧
    c.transcript.workLane = c.folding.blocks * c.folding.responses ∧
    c.transcript.foldQueries = c.transcript.workLane + 1 ∧
    c.publicInput.seed.size = 32 ∧ c.transcript.domains.Nodup)

theorem coherent_reference : coherent reference = true := by decide +kernel

/-- Check exact identity before using any proposed arity in arithmetic. -/
def check (c : Certificate) : Bool :=
  decide (c = reference) && coherent c

theorem check_iff (c : Certificate) : check c = true ↔ c = reference := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨And.left,fun h => ⟨h,h.symm ▸ coherent_reference⟩⟩

theorem checked : check reference = true := (check_iff _).mpr rfl

end Cryptix.CertiAkita.ParamCert
