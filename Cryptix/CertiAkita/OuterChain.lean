import Cryptix.CertiAkita.OuterRound

/-!
# Quadratic-field outer sum-check replay

A chain has one verifier-selected stage and number of rounds. Hash the
previous challenges as well as the linking digest so the oracle key
determines the full partial evaluation point. The anchor identifies the
statement and committed table for this chain. Its binding is external.
-/

namespace Cryptix.CertiAkita.OuterRound

open Fp128 Cryptix.CertiBlake2b

variable {s : Stage} {n : Nat}

structure Key (s : Stage) (n : Nat) where
  anchor : Digest64
  link : Digest64
  claim : Ext
  packet : ByteArray
  past : List Ext
  fits : packet.size = s.size
  bound : past.length ≤ n

def Key.request (k : Key s n) : Request := ⟨s, k.link, k.claim, k.packet⟩

def Key.input (k : Key s n) :=
  le 1 n ++ (k.anchor.toBytes ++ (k.request.input ++ Ext.encodeList k.past))

def Key.blake (k : Key s n) := hashWithPersonal personal k.input

private theorem Key.request_size (k : Key s n) :
    k.request.input.size = 1 + (64 + (32 + s.size)) := by
  simp only [Request.input, request, ByteArray.size_append, Digest64.toBytes_size,
    Ext.encode_size, k.fits]
  rfl

theorem Key.input_size (k : Key s n) :
    k.input.size = 162 + s.size + k.past.length * 32 := by
  simp only [input, ByteArray.size_append, le_size, Digest64.toBytes_size,
    request_size, Ext.encodeList_size]
  omega

theorem Key.input_injective {x y : Key s n} (h : x.input = y.input) : x = y := by
  rw [input, input, ByteArray.append_right_inj] at h
  have a := ByteArray.append_inj_left h (by rw [Digest64.toBytes_size, Digest64.toBytes_size])
  rw [a, ByteArray.append_right_inj] at h
  have b := ByteArray.append_inj_left h (by rw [request_size, request_size])
  rw [b, ByteArray.append_right_inj] at h
  have ha := Digest64.toBytes_injective a
  have hb := Request.input_injective b
  have hp := Ext.encodeList_injective h
  cases x; cases y
  cases hb
  congr

structure Result where
  link : Digest64
  point : List Ext
  value : Ext
  deriving DecidableEq, BEq

structure Claim where
  anchor : Digest64
  initial : Ext
  proof : ByteArray

def Claim.frame (c : Claim) (s : Stage) (i : Nat) :=
  c.proof.extract (i * s.size) ((i+1) * s.size)

def Claim.walk (c : Claim) (H : Key s n → Digest64) :
    Nat → Digest64 → List Ext → Ext → Option Result
  | 0, link, past, v => some ⟨link, past, v⟩
  | j+1, link, past, v => do
    let b := c.frame s past.length
    if h : b.size = s.size ∧ past.length ≤ n then
      let k : Key s n := ⟨c.anchor, link, v, b, past, h.1, h.2⟩
      let d := H k
      let (r,y) ← k.request.reply? d
      c.walk H j d (past ++ [r]) y
    else none

/-- Check length before deriving any challenges. The count has a
one-byte encoding and comes from the caller. -/
def Claim.replayWith (c : Claim) (H : Key s n → Digest64) : Option Result :=
  if n < 256 ∧ c.proof.size = n * s.size then c.walk H n c.anchor [] c.initial else none

def Claim.replay (c : Claim) (s : Stage) (n : Nat) :=
  c.replayWith (Key.blake (s := s) (n := n))

/-- Bind acceptance to a final evaluation supplied by the caller. -/
def Claim.verifyWith (c : Claim) (H : Key s n → Digest64) (check : Result → Bool) : Bool :=
  match c.replayWith H with
  | none => false
  | some out => check out

theorem Claim.verify_iff (c : Claim) (H : Key s n → Digest64) (check : Result → Bool) :
    c.verifyWith H check = true ↔ ∃ out, c.replayWith H = some out ∧ check out = true := by
  cases h : c.replayWith H <;> simp [verifyWith, h]

/-- Search at most the given number of four-byte nonces for one message.
Each nonce changes both the work predicate and the scalar. -/
def grind? (s : Stage) (n : Nat) (anchor link : Digest64) (past : List Ext)
    (v : Ext) (m : Message) (tries : Nat) : Option (ByteArray × Digest64 × Ext × Ext) := Id.run do
  if n ≥ 256 || tries > 2^32 || m.higher.length + 1 != s.degree then return none
  for i in [0:tries] do
    let b := m.encode (le 4 i)
    if h : b.size = s.size ∧ past.length ≤ n then
      let k : Key s n := ⟨anchor, link, v, b, past, h.1, h.2⟩
      let d := k.blake
      if let some r := draw? d then return some (b,d,r,m.next v r)
  return none

/-- Transcript driver for a prover that supplies a message at each partial
point. The final evaluation still needs authentication. -/
def prove? (s : Stage) (n tries : Nat) (anchor : Digest64) (initial : Ext)
    (message : List Ext → Ext → Message) : Option (Claim × Result) := do
  if n ≥ 256 then return ← none
  let mut out : Result := ⟨anchor, [], initial⟩
  let mut b := ByteArray.empty
  for _ in [0:n] do
    let m := message out.point out.value
    let (packet,link,r,y) ← grind? s n anchor out.link out.point out.value m tries
    b := b ++ packet
    out := ⟨link,out.point ++ [r],y⟩
  return (⟨anchor,initial,b⟩, out)

end Cryptix.CertiAkita.OuterRound
