import Cryptix.CertiAkita.AirRelation
import Cryptix.CertiAkita.Fp128Codec

/-!
# Reducing a LogUp boundary and multiplication gates to one opening

The caller fixes the context, commitment, row count and opening verifier.
The proof supplies the indexed GKR transcript, work nonces, sum-check
messages and 32 row evaluations. The opening point and scalar are derived.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr OuterLogUp Cryptix.CertiBlake2b

abbrev Commitment := Vector F 16

def commitDomain := "Ix-Akita-Q2-TR01".toUTF8

theorem domains :
    [commitDomain, personal, V2.personal, rootDomain, OuterRound.personal].Nodup ∧
    commitDomain.size = 16 := by decide +kernel

/-- The caller's original anchor includes the setup and application
identity. The rational boundary itself is absorbed by GKR initialization. -/
def bindTrace (n : Nat) (ctx : Context) (cm : Commitment) : Context :=
  let key := ctx.anchor.toBytes ++ le 1 n ++ ctx.alpha.encode ++ ctx.beta.encode ++ Fp128.encode cm
  { ctx with anchor := hashWithPersonal commitDomain key }

def byteSize (n : Nat) := V2.byteSize (n+5) + 4*(n+1) + n*OuterRound.Stage.air.size + 32*32 + 4

def queries (n : Nat) := V2.queries (n+5) + n + 1 + n + 1

structure Packet where
  tree : ByteArray
  nonces : ByteArray
  rounds : ByteArray
  targets : List Ext
  width : targets.length = 32
  nonce : V2.Nonce

def Packet.encode (p : Packet) :=
  p.tree ++ p.nonces ++ p.rounds ++ Ext.encodeList p.targets ++ p.nonce.val

/-- Total list indexing avoids pulling the unused panic formatter of
the partial indexing method into the IxCC executable. -/
def target : List Ext → Nat → Ext
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, j+1 => target xs j

theorem target_eq (xs : List Ext) (j : Nat) : target xs j = xs[j]?.getD 0 := by
  induction xs generalizing j with
  | nil => simp [target]
  | cons x xs ih => cases j <;> simp [target, ih]

def Packet.val (p : Packet) : Values := target p.targets

def parse? (n : Nat) (b : ByteArray) : Option Packet := do
  if n > 252 then return ← none
  if b.size != byteSize n then return ← none
  let a := V2.byteSize (n+5)
  let r := a + 4*(n+1)
  let c := r + n*OuterRound.Stage.air.size
  let targets ← Ext.readList? b c 32
  let last ← V2.nonce? b (c+32*32)
  if h : targets.length = 32 then
    return ⟨b.extract 0 a,b.extract a r,b.extract r c,targets,h,last⟩
  else none

structure Cursor where
  link : Digest64
  past : List Ext
  deriving BEq, DecidableEq

structure Request where
  link : Digest64
  point : List Ext
  value : Ext
  deriving BEq, DecidableEq

abbrev Check := Commitment → Request → ByteArray → Bool

variable {n : Nat}

def drawWith (H : Oracle n) (h : Head n) (p : Packet) (c : Cursor) :
    Option (Digest64 × Ext) := do
  if bound : c.past.length ≤ n then
    let nonce ← V2.nonce? p.nonces (4*c.past.length)
    let d := H (.draw h c.link c.past bound nonce)
    let r ← OuterRound.draw? d
    return (d,r)
  else none

def weightsWith (H : Oracle n) (h : Head n) (p : Packet) :
    Nat → Cursor → Option Cursor
  | 0, c => some c
  | k+1, c => do
    let (d,r) ← drawWith H h p c
    weightsWith H h p k ⟨d,c.past ++ [r]⟩

def claim (h : Head n) (p : Packet) (link : Digest64) (lam : Ext) : OuterRound.Claim :=
  ⟨link, mix lam h.state.node,p.rounds⟩

def finish (p : Packet) (out : OuterRound.Result) (d : Digest64) :
    Option Request := do
  let r ← OuterRound.draw? d
  let cols := powers 5 r
  return ⟨d, out.point ++ cols, eval cols p.val⟩

def batchWith (H : Oracle n) (ctx : Context) (h : Head n) (p : Packet)
    (ys : List Ext) (lam : Ext) (out : OuterRound.Result) : Option Request :=
  if ok : out.point.length = n ∧ out.value = combine ctx h ys lam out.point p.val then
    let d := H (.batch h out.link out.point ok.1 p.targets p.width p.nonce)
    finish p out d
  else none

def chainWith (H : Oracle n) (ctx : Context) (h : Head n) (p : Packet) (c : Cursor) :
    Option Request := do
  if len : c.past.length = n then
    let (link,lam) ← drawWith H h p c
    let out ← (claim h p link lam).replayWith (fun k => H (.sc h c.past len lam k))
    batchWith H ctx h p c.past lam out
  else none

def afterTree (H : Oracle n) (ctx : Context) (p : Packet) (s : OuterGkr.State) :
    Option Request := do
  if size : s.point.length = n+5 then
    let h : Head n := ⟨ctx.anchor,s,size⟩
    let c ← weightsWith H h p n ⟨s.link,[]⟩
    chainWith H ctx h p c
  else none

def requestWith (H : Oracle n) (ctx : Context) (cm : Commitment) (b : ByteArray) :
    Option Request := do
  let p ← parse? n b
  let st := bindTrace n ctx cm
  let s ← V2.replayWith (fun k => H (.tree k)) st (n+5) p.tree
  afterTree H st p s

def request? (n : Nat) := requestWith (Key.blake (n := n))

/-- Only the final callback receives the proof-specific opening bytes.
It is called once for the original commitment and a derived request. -/
def verifyWith (H : Oracle n) (ctx : Context) (cm : Commitment)
    (b opening : ByteArray) (check : Check) : Bool :=
  (requestWith H ctx cm b).any (fun req => check cm req opening)

def verify (n : Nat) := verifyWith (Key.blake (n := n))

theorem verify_iff (H : Oracle n) (ctx : Context) (cm : Commitment)
    (b opening : ByteArray) (check : Check) :
    verifyWith H ctx cm b opening check = true ↔
      ∃ req, requestWith H ctx cm b = some req ∧ check cm req opening = true :=
  Option.any_eq_true _ _

end Cryptix.CertiAkita.OuterAir
