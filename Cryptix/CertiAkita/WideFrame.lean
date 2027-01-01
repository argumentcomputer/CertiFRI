import Cryptix.CertiAkita.WideOpening
import Cryptix.CertiAkita.WideCatalog

/-!
# Bind the public AIR transcript to the packed commitment

The group and field values are canonical. The final schedule-specific
opening proof is an explicit remaining obligation. A caller must check
both that proof and the relation between its packed polynomial and
the 20 Goldilocks columns.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.WideAir

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
open Fp128 (F le readScalar?)

structure Frame where
  nv : Nat
  root : Digest64
  group : Array F
  value : F
  proof : ByteArray
  deriving DecidableEq

def hashParts (personal : String) (parts : List ByteArray) : Digest64 :=
  Blake2b.hashWithPersonal personal.toUTF8
    (parts.foldl (fun acc p => pushU64LE acc p.size.toUInt64 ++ p) ByteArray.empty)

def groupRoot (ctx prefixBytes : ByteArray) := hashParts "IX.Akita.Root.v1" [ctx,prefixBytes]

def Frame.session (p : Frame) := hashParts "IX.Akita.Open.v1" [p.root.toBytes]

def draw? (root : Digest64) (axis : Nat) (fuel : Nat) : Option F := Id.run do
  for i in [:fuel] do
    let d := hashParts "IX.Akita.Draw.v1" [root.toBytes,le 4 axis,le 4 i]
    if let some x := readScalar? d.toBytes 0 then return some x
  return none

def Frame.point? (p : Frame) : Option (Array F) := do
  let mut xs := #[]
  for i in [:p.nv] do
    let x ← draw? p.root i (2^32)
    xs := xs.push x
  return xs

/-- Header up to the 256-byte variable commitment. All dimensions
are determined before reading any group coefficient. -/
def header (s : Shape) (n : Nat) (profile : ByteArray) :=
  ("IxAkPCS1".toUTF8.push n.toUInt8 ++ le 8 s.words) ++ profile

def readFrame? (s : Shape) (ctx bs : ByteArray) : Option Frame := do
  let nv ← s.nv?
  let profile ← profile? nv
  guard (bs.size > 576 && bs.size ≤ 2^20)
  guard (decide (bs.extract 0 300 = header s nv profile))
  guard (decide (bs.extract 572 576 = le 4 (bs.size - 576)))
  let mut group := #[]
  for i in [:16] do
    let x ← readScalar? bs (300 + 16*i)
    group := group.push x
  let value ← readScalar? bs 556
  return ⟨nv,groupRoot ctx (bs.extract 0 556),group,value,bs.extract 576 bs.size⟩

structure Obligations where
  shape : Shape
  pcs : Frame
  air : OuterAirTransparentResult
  deriving DecidableEq

/-- Parse the joint public statement and derive the two claims.
The outer root comes exclusively from the canonical PCS prefix. -/
def prepareWith (H : WhirHashOracle) (x : Public) (ctx pcs air : ByteArray) :
    Option Obligations := do
  let s ← shape? x ctx
  let p ← readFrame? s ctx pcs
  let a ← (replay H x s air).filter (bound s p.root)
  return ⟨s,p,a⟩

theorem prepare_iff (H : WhirHashOracle) (x : Public) (ctx pcs air : ByteArray)
    (s : Shape) (p : Frame) (a : OuterAirTransparentResult) :
    prepareWith H x ctx pcs air = some ⟨s,p,a⟩ ↔
    shape? x ctx = some s ∧ readFrame? s ctx pcs = some p ∧
    replay H x s air = some a ∧ a.root0 = p.root ∧ a.zWhir.size = s.logN ∧
    a.targets.size = 20 := by
  simp only [prepareWith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff,
    bound, decide_eq_true_eq, Option.pure_def, Option.some.injEq, Obligations.mk.injEq]
  constructor
  · rintro ⟨_,hs,_,hp,_,⟨ha,hb⟩,rfl,rfl,rfl⟩
    exact ⟨hs,hp,ha,hb⟩
  · rintro ⟨hs,hp,ha,hb⟩
    exact ⟨s,hs,p,hp,a,⟨ha,hb⟩,rfl,rfl,rfl⟩

theorem prepared {H : WhirHashOracle} {x : Public} {ctx pcs air : ByteArray} {o : Obligations}
    (h : prepareWith H x ctx pcs air = some o) :
    o.shape.valid = true ∧ context x o.shape = ctx ∧
    readFrame? o.shape ctx pcs = some o.pcs ∧
    requestWith H x ctx o.pcs.root air = some o.air := by
  obtain ⟨hs,hp,ha,hb⟩ := (prepare_iff H x ctx pcs air o.shape o.pcs o.air).mp h
  exact ⟨(shape_valid hs).1,(shape_valid hs).2,hp,(request_iff ..).mpr ⟨_,hs,ha,hb⟩⟩

end Cryptix.CertiAkita.WideAir
