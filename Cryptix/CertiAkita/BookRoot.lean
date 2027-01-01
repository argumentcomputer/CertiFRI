import Cryptix.CertiAkita.BookStart
import Cryptix.CertiAkita.BookSumRange

/-!
# Noninteractive root verification through the range sum-check

Arguments and work nonces are consumed in the order of the selected
direct schedule. Public tags, claims and all resulting challenges stay
off the wire. Later reductions consume both the state and the ordered
opening obligations reconstructed here.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F le)

def rounds : Profile → Nat
  | .nv32 => 28
  | .nv30 => 27
  | .nv28 => 26

def low : Profile → Nat
  | .nv32 | .nv30 => 7
  | .nv28 => 6

def tapeLen : Profile → Nat
  | .nv32 => 33024
  | .nv30 => 16512
  | .nv28 => 8192

structure Setup where
  payload : Array F
  responseNonce : Nat
  tape : ByteArray
  nextWitness : Array F
  alpha : F
  tau0 : Array F
  tau1 : Array F
  remaining : Cursor

def foldTape? (p : Profile) (c : Cursor) : Option (Array F × Nat × ByteArray × Cursor) := do
  let (payload,c) ← fields? 16 c
  let (v,c) ← fold? c
  let (tape,c) ← challengeTape? (if p = .nv32 then 10 else 9) (tapeLen p) c
  return (payload,v,tape,c)

def setup? (p : Profile) (c : Cursor) : Option Setup := do
  let (payload,v,tape,c) ← foldTape? p c
  let (next,c) ← fields? 16 c
  let (alpha,c) ← scalar? 11 c
  let (tau0,c) ← draw? 5 (rounds p) c
  let (tau1,c) ← draw? 3 4 c
  return ⟨payload,v,tape,next,alpha,tau0,tau1,c⟩

structure Rounds where
  bodies : Array (Array F)
  challenges : Array F
  remaining : Cursor

def receive? (n degree work : Nat) (claim : F) (c : Cursor) : Option Rounds := do
  let mut current := c.feed (le 16 claim.val)
  let mut bodies := Array.mkEmpty n
  let mut challenges := Array.mkEmpty n
  for _ in [:n] do
    let (body,next) ← fields? degree current
    let (r,next) ← scalar? work next
    bodies := bodies.push body
    challenges := challenges.push r
    current := next
  return ⟨bodies,challenges,current⟩

def value? (c : Cursor) : Option (F × Cursor) := do
  let (xs,t) ← fields? 1 c
  let v ← xs[0]?
  return (v,t)

structure StageOne where
  initial : Setup
  range : Rounds
  image : F
  binary : F
  mix : F
  remaining : Cursor

def stageOne? (p : Profile) (s : Setup) : Option StageOne := do
  let range ← receive? (rounds p) 4 3 0 s.remaining
  let (image,c) ← value? range.remaining
  guard (BookSum.root (rounds p) (low p) s.tau0 range.bodies range.challenges image)
  let (binary,c) ← scalar? 1 c
  let (mix,c) ← scalar? 1 c
  return ⟨s,range,image,binary,mix,c⟩

def root? (p : Profile) (o : WideAir.Frame) : Option StageOne := do
  let (_,c) ← open? p o
  let s ← setup? p c
  stageOne? p s

end Cryptix.CertiAkita.Book
