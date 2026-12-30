import Cryptix.CertiAkita.Fp128
import Cryptix.CertiAkita.Rice

/-!
# Standalone v8 wire layout of the pinned 14-variable fp128_dense row

The five nonterminal folds use two packing levels and three reduced
evaluation levels. The last two have the additional L2 sum-check. Only
the last message has a transmitted length. All counts and nonce widths
below are fixed public data for the selected row, never proof advice.

Parsing checks structure and canonical encoding. It does not check
Fiat–Shamir grinding, sum-check identities or the ring equations.
-/

namespace Cryptix.CertiAkita.Fp128.Wire

/-- Message groups in prover order. A work nonce includes seven slack
bits. The fold response nonce is sampled separately. -/
inductive Site where
  | fields (count : Nat)
  | fold
  | work (bits : Nat)
  | digest
  deriving Repr, DecidableEq

private def rounds (count degree bits : Nat) : List Site :=
  (List.replicate count [Site.fields degree, .work bits]).flatten

private def packing (first : Bool) : List Site :=
  [.fields 16, .fold] ++ (if first then [.work 3] else []) ++
  [.fields 16, .work (if first then 10 else 9), .work 5, .work 3] ++
  rounds 19 4 3 ++ [.fields 1, .work 1, .work 1] ++ rounds 19 3 2 ++ [.fields 1]

private def reduced : List Site :=
  [.fields 16, .fold, .work 4, .fields 128, .work 7, .work 5, .work 3] ++
  rounds 19 2 2 ++ [.fields 2, .work 1] ++ rounds 19 4 3 ++
  [.fields 1, .work 1, .work 1] ++ rounds 19 3 2 ++ [.fields 1]

private def norm (last : Bool) : List Site :=
  [.fields 64, .fold, .work (if last then 2 else 4)] ++
  (if last then [.fields 1280, .digest] else [.fields 64]) ++
  [.work 7, .work 5, .work (if last then 2 else 3)] ++
  rounds 17 2 2 ++ [.fields 2, .work 1] ++ rounds 17 4 3 ++
  [.fields 8, .work 3, .fields 1, .fields 0, .work 1] ++ rounds 17 5 3 ++
  [.fields 1, .fields 1, .work 1, .work 1] ++ rounds 17 3 2 ++ [.fields 1]

/-- The terminal response length and body come after this prefix. -/
def levels : List (List Site) :=
  [packing true, packing false, reduced, norm false, norm true, [.fields 320, .digest, .fold, .work 3]]

def sites := levels.flatten

inductive Message where
  | fields (values : Array F)
  | nonce (value : Nat)
  | digest (bytes : ByteArray)

structure Frame where
  site : Site
  offset : Nat
  stop : Nat
  message : Message

def Site.kind : Site → Nat
  | .fields _ | .digest => 3
  | .fold => 7
  | .work _ => 5

/-- The canonical LEB128 encoding occupies at most ceil(bits / 7) bytes.
Each non-final byte contributes seven low bits, little endian. -/
private def readVar (bs : ByteArray) (start : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel+1, i, acc => do
    let byte ← bs[start+i]?
    let v := acc + ((byte.toNat % 128) <<< (7*i))
    if byte.toNat < 128 then
      if i > 0 && byte == 0 then none else some (v, start+i+1)
    else readVar bs start fuel (i+1) v

def readNonce (bs : ByteArray) (start bits : Nat) : Option (Nat × Nat) := do
  if bits > 64 then return ← none
  let (v, stop) ← readVar bs start ((bits+6)/7) 0 0
  if v < 2^bits then return (v,stop) else none

theorem readNonce_fits (bs : ByteArray) (start bits v stop : Nat)
    (h : readNonce bs start bits = some (v,stop)) : v < 2^bits := by
  unfold readNonce at h
  split at h
  · contradiction
  obtain ⟨⟨a,b⟩, _, h'⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h'
  split at h' <;> simp_all

private def nonceFrame (bs : ByteArray) (site : Site) (offset bits : Nat) : Option Frame := do
  let (v,stop) ← readNonce bs offset bits
  return ⟨site,offset,stop,.nonce v⟩

def readFrame (bs : ByteArray) (offset : Nat) (site : Site) : Option Frame := do
  match site with
  | .fold => nonceFrame bs site offset 12
  | .work bits => nonceFrame bs site offset (bits+7)
  | .digest =>
    if offset + 32 > bs.size then return ← none
    return ⟨site,offset,offset+32,.digest (bs.extract offset (offset+32))⟩
  | .fields count =>
    if offset + count*16 > bs.size then return ← none
    let mut values := Array.mkEmpty count
    for i in [0:count] do
      let v ← readScalar? bs (offset+16*i)
      values := values.push v
    return ⟨site,offset,offset+count*16,.fields values⟩

/-- The last message is one bounded Rice-coded response. -/
structure Framed where
  messages : Array Frame
  responseOffset : Nat
  response : ByteArray
  coordinates : Array Int

def Site.maxBytes : Site → Nat
  | .fold => 2
  | .work b => (b+13)/7
  | .fields n => n * 16
  | .digest => 32

def maxBytes : Nat := (sites.map Site.maxBytes).sum + 4 + Rice.maxBytes

private def prefix? (bs : ByteArray) : Option (Array Frame × Nat × Nat) := do
  let mut messages := Array.mkEmpty sites.length
  let mut offset := 0
  for site in sites do
    let frame ← readFrame bs offset site
    messages := messages.push frame
    offset := frame.stop
  let mut len := 0
  for i in [0:4] do
    let b ← bs[offset+i]?
    len := len + (b.toNat <<< (8*i))
  return (messages, offset + 4, len)

/-- Validate the full encoded response before exposing its coordinates. -/
def parse (bs : ByteArray) : Option Framed := do
  if bs.size > maxBytes then return ← none
  let (messages, first, len) ← prefix? bs
  if len > Rice.maxBytes || first + len != bs.size then return ← none
  let payload := bs.extract first bs.size
  let coords ← Rice.decode payload
  return ⟨messages, first, payload, coords⟩

theorem parse_valid {bs : ByteArray} {f : Framed} (h : parse bs = some f) :
    bs.size ≤ maxBytes ∧ f.responseOffset + f.response.size = bs.size ∧
    f.response = bs.extract f.responseOffset bs.size ∧ Rice.Valid f.response f.coordinates := by
  unfold parse at h
  generalize maxBytes = cap at h ⊢
  split at h <;> try contradiction
  obtain ⟨⟨frames,first,len⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h <;> try contradiction
  next hl =>
    obtain ⟨coords, hc, heq⟩ := Option.bind_eq_some_iff.mp h
    cases heq
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hl
    refine ⟨by omega, ?_, rfl, Rice.decode_valid hc⟩
    simp
    omega

end Cryptix.CertiAkita.Fp128.Wire
