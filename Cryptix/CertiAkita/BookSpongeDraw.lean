import Cryptix.CertiAkita.BookSpongeCore

/-!
# Jolt pooled-rejection challenges for the fp128_dense transcript

The prime is 2^128 − 0x6a23801f, so R = 128 − 31 = 97 in the Jolt
pool rule. The least k with (k+1)(97 − ceilLog2(n+k)) ≥ 161 is
one through n = 65535, then two through the 2^24-byte cap. Every
candidate is a complete 16-byte word. A single vector request uses
one pool, independent of how soon it finds enough canonical scalars.
-/

namespace Cryptix.CertiAkita.BookSponge

open Fp128 (F)

def maxChallengeBytes : Nat := 16777216

def challengeBytes? (n : Nat) : Option Nat :=
  if n = 0 then some 0
  else if n < 65536 then some ((n+1)*16)
  else if n ≤ 1048574 then some ((n+2)*16)
  else none

theorem challengeBytes_bounded {n count : Nat} (h : challengeBytes? n = some count) :
    count ≤ maxChallengeBytes ∧ count % 16 = 0 ∧ 16*n ≤ count := by
  unfold maxChallengeBytes
  unfold challengeBytes? at h
  split at h
  · cases h
    omega
  split at h
  · cases h
    omega
  split at h
  · cases h
    omega
  · contradiction

private def accepted (bs : ByteArray) (n : Nat) : Array F := Id.run do
  let mut out : Array F := Array.mkEmpty n
  for i in [0:bs.size/16] do
    if let some x := Fp128.readScalar? bs (16*i) then
      out := out.push x
      if out.size == n then break
  return out

/-- Decode precisely one complete field message. A candidate at or
above the modulus is skipped. Pool exhaustion is a rejection. -/
def decodePool? (bs : ByteArray) (n : Nat) : Option (Array F) :=
  if challengeBytes? n = some bs.size then
    let out := accepted bs n
    if out.size = n then some out else none
  else none

theorem decodePool_spec {bs : ByteArray} {n : Nat} {xs : Array F}
    (h : decodePool? bs n = some xs) :
    challengeBytes? n = some bs.size ∧ xs.size = n := by
  unfold decodePool? at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      exact ⟨by assumption,by assumption⟩
    · contradiction
  · contradiction

/-- Draw one vector from one tape. An empty vector bypasses the
duplex entirely, as in Jolt's draw_challenges. -/
def draws? (s : State) (n : Nat) : Option (Array F × State) := do
  if n = 0 then return (#[],s)
  let count ← challengeBytes? n
  let tape := squeeze s count
  let xs ← decodePool? tape.1 n
  return (xs,tape.2)

/-- A standalone scalar uses its own two-candidate pool. -/
def draw? (s : State) : Option (F × State) := do
  let (xs,t) ← draws? s 1
  let x ← xs[0]?
  return (x,t)

theorem challengeBytes_one : challengeBytes? 1 = some 32 := rfl

theorem draws_zero (s : State) : draws? s 0 = some (#[],s) := rfl

end Cryptix.CertiAkita.BookSponge
