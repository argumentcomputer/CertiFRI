import Cryptix.CertiFRI.Stark.Admissible
import Cryptix.CertiFRI.P3.Wire

/-!
# Single-shard policy on the raw aggregation-v7 proof

The raw batch begins with a little-endian u64 header count. Its first
header starts with a u64 activity-vector length followed by Boolean
bytes. This check is used together with the actual key and batch
decoders. On its own it only checks the indicated prefix.
-/

namespace Cryptix.CertiAkita.V7Guard

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire

def count (body : ByteArray) :=
  body.extract 0 8 == ByteArray.mk (encU64 1).toArray

def active (body : ByteArray) (i : Nat) :=
  body.data[16+i]? == some 1

def mask (n : Nat) (required : Nat → Bool) (body : ByteArray) :=
  body.extract 8 16 == ByteArray.mk (encU64 n).toArray &&
    (List.range n).all fun i => active body i || !(required i)

def eligible {F D : Type} (sys : System F D) (body : ByteArray) :=
  count body && mask sys.circuits.size (Admissible.hasFixed sys) body

end Cryptix.CertiAkita.V7Guard
