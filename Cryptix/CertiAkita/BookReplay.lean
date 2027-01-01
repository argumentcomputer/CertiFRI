import Cryptix.CertiAkita.BookLevel
import Cryptix.CertiAkita.BookRhs

/-!
# All nonterminal rounds of the public direct Akita rows

Carry the point and value obtained at one level into the next
transcript. Each Stage 2 replay yields a terminal evaluation that
still has to be checked against its matrix polynomial. Keeping that
claim as data makes the boundary with the relation verifier explicit.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F le)

structure Claim where
  cm : Array F
  point : Array F
  value : F
  deriving DecidableEq

def bind (c : Cursor) (input : Claim) : Cursor :=
  c.feed (encode input.point ++ le 16 input.value.val)

def linear (claims : BookRhs.Claims) (stage : First) :=
  stage.mix * stage.endpoint.image + claims.relation + claims.opening +
    stage.endpoint.physical.getD 0

/-- One opening equation in the actual fold order. The first stage
has checked the range claim and any physical L2 constraints. The
second stage has reconstructed the univariate polynomials. -/
structure Equation where
  index : Nat
  input : Claim
  stage : First
  claims : BookRhs.Claims
  body : BookSum.Pass
  target : F
  witness : F

def Equation.next (r : Equation) : Claim :=
  ⟨r.stage.prepared.nextWitness,r.body.challenges,r.witness⟩

def second? (p : Profile) (i : Nat) (input : Claim) (s : First) :
    Option (Equation × Cursor) := do
  let l ← (BookSum.levels p.nv)[i]?
  let claims ← BookRhs.level? p i input.cm s.prepared.payload input.value
    s.prepared.alpha s.prepared.tau1
  let initial := linear claims s
  let rs ← receive? l.rounds 3 2 initial s.remaining
  let target ← BookSum.replay? l.rounds 3 initial none rs.bodies rs.challenges
  let (v,out) ← value? rs.remaining
  return (⟨i,input,s,claims,rs.pass,target,v⟩,out)

def level? (p : Profile) (i : Nat) (input : Claim) (c : Cursor) :
    Option (Equation × Cursor) := do
  let first ← first? p i (if i = 0 then c else bind c input)
  second? p i input first

structure Carry where
  input : Claim
  cursor : Cursor

def advance? (p : Profile) (x : Carry) (i : Nat) : Option (Equation × Carry) := do
  let (v,c) ← level? p i x.input x.cursor
  return (v,⟨v.next,c⟩)

def loop? (p : Profile) : List Nat → Carry → Option (List Equation × Carry)
  | [],x => some ([],x)
  | i :: rest,x => do
    let (v,y) ← advance? p x i
    let (vs,z) ← loop? p rest y
    return (v::vs,z)

structure Terminal where
  input : Claim
  data : BookWire.Terminal
  tape : ByteArray
  state : BookSponge.State

def terminal? (frame : Fp128.Wire.Framed) (last : Equation) (carry : Carry) :
    Option Terminal := do
  let data ← BookWire.terminal? frame
  guard (last.stage.digest == some data.tDigest && carry.input.cm == data.t)
  let (e,c) ← fields? 320 (bind carry.cursor carry.input)
  let (ed,c) ← digest? c
  let (nonce,c) ← fold? c
  let (tape,c) ← challengeTape? 3 5360 c
  guard (c.frames.isEmpty && data.e == e && data.eDigest == ed && data.foldNonce == nonce)
  return ⟨carry.input,data,tape,BookSponge.absorb c.state (Spongefish.bytesMsg frame.response)⟩

structure Obligations where
  profile : Profile
  frame : Fp128.Wire.Framed
  equations : List Equation
  terminal : Terminal

/-- Run the duplex stream to EOF. Produces the ordered obligations
for the sparse, matrix and revealed terminal checks. -/
def replay? (o : WideAir.Frame) : Option Obligations := do
  let p ← Profile.ofNv? o.nv
  let point ← o.point?
  let (frame,c) ← open? p o
  let start : Carry := ⟨⟨o.group,point,o.value⟩,c⟩
  let (eqs,last) ← loop? p (List.range (formats p).size) start
  let top ← eqs.getLast?
  let terminal ← terminal? frame top last
  return ⟨p,frame,eqs,terminal⟩

end Cryptix.CertiAkita.Book
