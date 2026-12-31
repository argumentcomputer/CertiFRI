import Cryptix.CertiAkita.V7Guard
import Cryptix.CertiAkita.V7Profile

/-!
# Bounded policy check on the transparent v7 preamble

First scan only length words, checking them against the key and the
public bounds before decoding any variable-size vector. Only the
identified preamble is copied into the list-based wire decoder. The
remaining bytes belong to the original verifier. This check is meant
to accompany that verifier and does not validate the proof suffix.
-/

namespace Cryptix.CertiAkita.V7.Prefix

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.Wire.Decoder

abbrev Header := ShardHeader Goldilocks Digest64
abbrev Messages := Array (BatchMessage Goldilocks)
abbrev Fields := Header × Messages

/-- The transparent v7 Merkle cap contains one eight-word digest. -/
def digest64 : Decoder Digest64 := do
  let w0 ← u64
  let w1 ← u64
  let w2 ← u64
  let w3 ← u64
  let w4 ← u64
  let w5 ← u64
  let w6 ← u64
  let w7 ← u64
  return ⟨w0.toUInt64,w1.toUInt64,w2.toUInt64,w3.toUInt64,
    w4.toUInt64,w5.toUInt64,w6.toUInt64,w7.toUInt64⟩

def cap64 : Decoder Digest64 := do
  let n ← u64
  ensure (n == 1)
  digest64

def header : Decoder Header := do
  let active ← vec bool
  let root ← cap64
  let logs ← vec u8
  let cs ← claims
  return ⟨active,root,logs,cs⟩

def fields : Decoder Fields := do
  let n ← u64
  ensure (n == 1)
  let h ← header
  let ms ← messages
  return (h,ms)

def word? (raw : ByteArray) (i : Nat) : Option Nat :=
  run u64 (raw.extract i (i+8))

/-- A claim has no trailer. A message has one more field element for
its multiplicity. Both kinds of rows begin with a u64 element count. -/
def rows? (raw : ByteArray) (limit trailer : Nat) : Nat → Nat → Option Nat
  | 0, pos => some pos
  | n+1, pos => do
    let width ← word? raw pos
    if width ≤ limit then rows? raw limit trailer n (pos + (8 + 8*width + trailer))
    else none

def rowsEnd? (raw : ByteArray) (count limit trailer pos : Nat) : Option Nat := do
  let n ← word? raw pos
  if n ≤ count then rows? raw limit trailer n (pos+8)
  else none

variable (sys : Profile.Key) (bounds : BatchBounds) (raw : ByteArray)

/-- Two length words precede the activation bitmap. The 72-byte cap
then precedes the list of one-byte log degrees. -/
def stop? : Option Nat := do
  if V7Guard.count raw && decide (0 < bounds.shards) then
    let n ← word? raw 8
    if n = sys.circuits.size then
      let logs ← word? raw (88+n)
      if logs ≤ n then
        let mid ← rowsEnd? raw bounds.claims bounds.len 0 (96+n+logs)
        rowsEnd? raw bounds.messages bounds.len 8 mid
      else none
    else none
  else none

/-- The offset identifies the untouched suffix, without copying it. -/
def read? : Option (Fields × Nat) := do
  let stop ← stop? sys bounds raw
  if stop ≤ raw.size then
    let v ← run fields (raw.extract 0 stop)
    return (v,stop)
  else none

def policy (v : Fields) :=
  let pre : BatchPreamble Goldilocks Digest64 := ⟨#[v.1],v.2⟩
  Admissible.preambleCoveredOk bounds pre &&
    Admissible.rowBudgetOk (Profile.capped sys) bounds pre &&
    decide (V7Degree.headerDegree sys v.1 ≤ (Profile.schedule sys).maximum)

def check :=
  V7Guard.eligible sys raw && Profile.prepared sys bounds &&
    (read? sys bounds raw).any (fun v => policy sys bounds v.1)

end Cryptix.CertiAkita.V7.Prefix
