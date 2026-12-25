/-
  Pure zero-dependency NIST FIPS 202 `SHA3-256`, `SHA3-512`, `SHAKE128`,
  and `SHAKE256`, reusing `Keccak-f[1600]` and `shake256` from
  `Cryptix.BlackQuartz.Shake256`.

  Also provides an incremental `XofState` API (`init128`, `init256`,
  `squeezeBlock`, `squeeze`) for lattice sampling (`SampleNTT`,
  `RejNTTPoly`, `RejBoundedPoly`, `SampleInBall`).

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero `bv_decide`, zero `unsafe`, zero `partial`.
-/

module

public import Cryptix.BlackQuartz.Shake256

set_option autoImplicit false

@[expose] public section

namespace Cryptix.Sha3

open Cryptix.BlackQuartz.Shake256

/-! ## Rate Constants & FIPS 202 Domain-Separation Bytes -/

/-- `SHA3-512` rate in bytes: `(1600 - 2 * 512) / 8 = 72`. -/
def rateSha3_512 : Nat := 72
/-- `SHA3-256` / `SHAKE256` rate in bytes: `(1600 - 2 * 256) / 8 = 136`. -/
def rateSha3_256 : Nat := 136
/-- `SHAKE128` rate in bytes: `(1600 - 2 * 128) / 8 = 168`. -/
def rateShake128 : Nat := 168

/-- FIPS 202 domain-separation suffix byte for `SHA3-*`. -/
def domainSha3 : UInt8 := 0x06
/-- FIPS 202 domain-separation suffix byte for `SHAKE*`. -/
def domainShake : UInt8 := 0x1F

/-! ## Rate-Specific Absorb & Squeeze Blocks -/

/-- Absorb one 72-byte (9-lane) block into `s` and apply `Keccak-f[1600]`. -/
def absorbBlock72 (s : State) (bytes : ByteArray) (off : Nat) : State :=
  keccakF1600
    { s with
      s0 := s.s0 ^^^ readU64LE bytes off
      s1 := s.s1 ^^^ readU64LE bytes (off + 8)
      s2 := s.s2 ^^^ readU64LE bytes (off + 16)
      s3 := s.s3 ^^^ readU64LE bytes (off + 24)
      s4 := s.s4 ^^^ readU64LE bytes (off + 32)
      s5 := s.s5 ^^^ readU64LE bytes (off + 40)
      s6 := s.s6 ^^^ readU64LE bytes (off + 48)
      s7 := s.s7 ^^^ readU64LE bytes (off + 56)
      s8 := s.s8 ^^^ readU64LE bytes (off + 64) }

/-- Absorb one 168-byte (21-lane) block into `s` and apply `Keccak-f[1600]`. -/
def absorbBlock168 (s : State) (bytes : ByteArray) (off : Nat) : State :=
  keccakF1600
    { s with
      s0  := s.s0  ^^^ readU64LE bytes off
      s1  := s.s1  ^^^ readU64LE bytes (off + 8)
      s2  := s.s2  ^^^ readU64LE bytes (off + 16)
      s3  := s.s3  ^^^ readU64LE bytes (off + 24)
      s4  := s.s4  ^^^ readU64LE bytes (off + 32)
      s5  := s.s5  ^^^ readU64LE bytes (off + 40)
      s6  := s.s6  ^^^ readU64LE bytes (off + 48)
      s7  := s.s7  ^^^ readU64LE bytes (off + 56)
      s8  := s.s8  ^^^ readU64LE bytes (off + 64)
      s9  := s.s9  ^^^ readU64LE bytes (off + 72)
      s10 := s.s10 ^^^ readU64LE bytes (off + 80)
      s11 := s.s11 ^^^ readU64LE bytes (off + 88)
      s12 := s.s12 ^^^ readU64LE bytes (off + 96)
      s13 := s.s13 ^^^ readU64LE bytes (off + 104)
      s14 := s.s14 ^^^ readU64LE bytes (off + 112)
      s15 := s.s15 ^^^ readU64LE bytes (off + 120)
      s16 := s.s16 ^^^ readU64LE bytes (off + 128)
      s17 := s.s17 ^^^ readU64LE bytes (off + 136)
      s18 := s.s18 ^^^ readU64LE bytes (off + 144)
      s19 := s.s19 ^^^ readU64LE bytes (off + 152)
      s20 := s.s20 ^^^ readU64LE bytes (off + 160) }

/-- Squeeze 72 bytes (9 lanes) from `s`. -/
def squeezeBlock72 (s : State) : ByteArray :=
  let out := ByteArray.emptyWithCapacity rateSha3_512
  let out := pushU64LE out s.s0
  let out := pushU64LE out s.s1
  let out := pushU64LE out s.s2
  let out := pushU64LE out s.s3
  let out := pushU64LE out s.s4
  let out := pushU64LE out s.s5
  let out := pushU64LE out s.s6
  let out := pushU64LE out s.s7
  pushU64LE out s.s8

/-- Squeeze 168 bytes (21 lanes) from `s`. -/
def squeezeBlock168 (s : State) : ByteArray :=
  let out := ByteArray.emptyWithCapacity rateShake128
  let out := pushU64LE out s.s0
  let out := pushU64LE out s.s1
  let out := pushU64LE out s.s2
  let out := pushU64LE out s.s3
  let out := pushU64LE out s.s4
  let out := pushU64LE out s.s5
  let out := pushU64LE out s.s6
  let out := pushU64LE out s.s7
  let out := pushU64LE out s.s8
  let out := pushU64LE out s.s9
  let out := pushU64LE out s.s10
  let out := pushU64LE out s.s11
  let out := pushU64LE out s.s12
  let out := pushU64LE out s.s13
  let out := pushU64LE out s.s14
  let out := pushU64LE out s.s15
  let out := pushU64LE out s.s16
  let out := pushU64LE out s.s17
  let out := pushU64LE out s.s18
  let out := pushU64LE out s.s19
  pushU64LE out s.s20

private theorem size_emptyWithCapacity (n : Nat) :
    (ByteArray.emptyWithCapacity n).size = 0 := by
  change (Array.emptyWithCapacity (α := UInt8) n).size = 0
  simp

private theorem pushU64LE_size (b : ByteArray) (w : UInt64) :
    (pushU64LE b w).size = b.size + 8 := by
  simp [pushU64LE, ByteArray.size_push]

theorem squeezeBlock72_size (s : State) : (squeezeBlock72 s).size = 72 := by
  simp [squeezeBlock72, pushU64LE_size, size_emptyWithCapacity]

theorem squeezeBlock136_size (s : State) : (squeezeBlock s).size = 136 := by
  simp [squeezeBlock, pushU64LE_size, size_emptyWithCapacity]

theorem squeezeBlock168_size (s : State) : (squeezeBlock168 s).size = 168 := by
  simp [squeezeBlock168, pushU64LE_size, size_emptyWithCapacity]

/-! ## Rate-Parameterized Sponge Helpers -/

/-- Supported FIPS 202 sponge rates. -/
inductive Rate where
  | r72
  | r136
  | r168
  deriving BEq, DecidableEq, Inhabited

def Rate.bytes : Rate → Nat
  | .r72  => 72
  | .r136 => 136
  | .r168 => 168

theorem Rate.bytes_pos (r : Rate) : 0 < r.bytes := by
  cases r <;> decide

def absorbBlockRate : Rate → State → ByteArray → Nat → State
  | .r72,  s, b, off => absorbBlock72 s b off
  | .r136, s, b, off => absorbBlock s b off
  | .r168, s, b, off => absorbBlock168 s b off

def squeezeBlockRate : Rate → State → ByteArray
  | .r72,  s => squeezeBlock72 s
  | .r136, s => squeezeBlock s
  | .r168, s => squeezeBlock168 s

theorem squeezeBlockRate_size (r : Rate) (s : State) :
    (squeezeBlockRate r s).size = r.bytes := by
  cases r
  · exact squeezeBlock72_size s
  · exact squeezeBlock136_size s
  · exact squeezeBlock168_size s

def absorbFullBlocksRate (r : Rate) (s : State) (bytes : ByteArray) (off : Nat) : Nat → State
  | 0 => s
  | k + 1 =>
    absorbFullBlocksRate r (absorbBlockRate r s bytes off) bytes (off + r.bytes) k

/-- Construct the padded final block of exact length `r.bytes` per FIPS 202 `pad10*1`. -/
def padFinalBlock (r : Rate) (domainSep : UInt8) (input : ByteArray) (baseOff rem : Nat) :
    ByteArray :=
  let rBytes := r.bytes
  let tail := Array.ofFn (n := rBytes) fun idx =>
    let b := if idx.val < rem then byteOrZero input (baseOff + idx.val) else 0
    let b := if idx.val == rem then b ^^^ domainSep else b
    if idx.val == rBytes - 1 then b ^^^ 0x80 else b
  ByteArray.mk tail

/-- Absorb `input` completely with domain byte `domainSep` and return ready-to-squeeze state. -/
def absorbFinal (r : Rate) (domainSep : UInt8) (input : ByteArray) : State :=
  let rBytes := r.bytes
  let numFull := input.size / rBytes
  let rem := input.size % rBytes
  let sPre := absorbFullBlocksRate r State.zero input 0 numFull
  let padded := padFinalBlock r domainSep input (numFull * rBytes) rem
  absorbBlockRate r sPre padded 0

/-- Squeeze `remaining` bytes across full blocks starting from `s`. -/
def squeezeLoopRate (r : Rate) (s : State) (remaining : Nat) (acc : ByteArray) :
    Nat → ByteArray × State
  | 0 => (acc, s)
  | fuel + 1 =>
    if remaining == 0 then (acc, s)
    else
      let blk := squeezeBlockRate r s
      let sNext := keccakF1600 s
      let take := Nat.min remaining r.bytes
      let acc' := if take == r.bytes then acc ++ blk else acc ++ blk.extract 0 take
      if remaining ≤ take then (acc', sNext)
      else squeezeLoopRate r sNext (remaining - take) acc' fuel

private theorem squeezeLoopRate_size (r : Rate) (s : State) (remaining : Nat)
    (acc : ByteArray) (fuel : Nat)
    (hfuel : remaining ≤ fuel * r.bytes) :
    (squeezeLoopRate r s remaining acc fuel).1.size = acc.size + remaining := by
  induction fuel generalizing s remaining acc with
  | zero =>
    simp at hfuel
    subst hfuel
    simp [squeezeLoopRate]
  | succ f ih =>
    unfold squeezeLoopRate
    by_cases hrem : remaining = 0
    · subst hrem
      simp
    · have hbeq : (remaining == 0) = false := by simp [hrem]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : remaining ≤ r.bytes
      · have hmin : Nat.min remaining r.bytes = remaining := Nat.min_eq_left hle
        rw [hmin, ite_eq_left (Nat.le_refl remaining)]
        dsimp only
        by_cases heq : remaining = r.bytes
        · subst heq
          simp [ByteArray.size_append, squeezeBlockRate_size]
        · have hne : (remaining == r.bytes) = false := by simp [heq]
          rw [ite_eq_right (by simp [hne]), ByteArray.size_append, ByteArray.size_extract,
              squeezeBlockRate_size]
          omega
      · have hgt : r.bytes < remaining := Nat.lt_of_not_ge hle
        have hmin : Nat.min remaining r.bytes = r.bytes := Nat.min_eq_right (Nat.le_of_lt hgt)
        rw [hmin, ite_eq_right (Nat.not_le_of_gt hgt)]
        simp only [beq_self_eq_true, ↓reduceIte]
        have hfuel' : remaining - r.bytes ≤ f * r.bytes := by
          have : (f + 1) * r.bytes = f * r.bytes + r.bytes := Nat.succ_mul f r.bytes
          omega
        rw [ih (keccakF1600 s) (remaining - r.bytes) (acc ++ squeezeBlockRate r s) hfuel',
            ByteArray.size_append, squeezeBlockRate_size]
        omega

/-- Generic FIPS 202 sponge producing exactly `outLen` bytes. -/
def spongeHash (r : Rate) (domainSep : UInt8) (input : ByteArray) (outLen : Nat) : ByteArray :=
  let sReady := absorbFinal r domainSep input
  let blocksNeeded := (outLen + r.bytes - 1) / r.bytes
  (squeezeLoopRate r sReady outLen (ByteArray.emptyWithCapacity outLen) (blocksNeeded + 1)).1

theorem spongeHash_size (r : Rate) (domainSep : UInt8) (input : ByteArray) (outLen : Nat) :
    (spongeHash r domainSep input outLen).size = outLen := by
  unfold spongeHash
  have hpos : 0 < r.bytes := r.bytes_pos
  have hfuel : outLen ≤ ((outLen + r.bytes - 1) / r.bytes + 1) * r.bytes := by
    have hdiv : outLen + r.bytes - 1 < ((outLen + r.bytes - 1) / r.bytes + 1) * r.bytes := by
      rw [Nat.add_mul, Nat.one_mul]
      have h := Nat.div_add_mod (outLen + r.bytes - 1) r.bytes
      have hm := Nat.mod_lt (outLen + r.bytes - 1) hpos
      have hc : r.bytes * ((outLen + r.bytes - 1) / r.bytes) =
          (outLen + r.bytes - 1) / r.bytes * r.bytes := Nat.mul_comm _ _
      omega
    omega
  rw [squeezeLoopRate_size r _ outLen _ _ hfuel]
  simp [size_emptyWithCapacity]

/-! ## Public FIPS 202 Functions -/

/-- Compute FIPS 202 `SHA3-256(input)` (32 bytes). -/
def sha3_256 (input : ByteArray) : ByteArray :=
  spongeHash .r136 domainSha3 input 32

/-- Compute FIPS 202 `SHA3-512(input)` (64 bytes). -/
def sha3_512 (input : ByteArray) : ByteArray :=
  spongeHash .r72 domainSha3 input 64

/-- Compute FIPS 202 `SHAKE128(input, outLen)` (exact `outLen` bytes). -/
def shake128 (input : ByteArray) (outLen : Nat) : ByteArray :=
  spongeHash .r168 domainShake input outLen

/-- Compute FIPS 202 `SHAKE256(input, outLen)` (reuses `Cryptix.BlackQuartz.Shake256`). -/
@[inline] def shake256 (input : ByteArray) (outLen : Nat) : ByteArray :=
  Cryptix.BlackQuartz.Shake256.shake256 input outLen

theorem sha3_256_size (input : ByteArray) : (sha3_256 input).size = 32 :=
  spongeHash_size .r136 domainSha3 input 32

theorem sha3_512_size (input : ByteArray) : (sha3_512 input).size = 64 :=
  spongeHash_size .r72 domainSha3 input 64

theorem shake128_size (input : ByteArray) (outLen : Nat) :
    (shake128 input outLen).size = outLen :=
  spongeHash_size .r168 domainShake input outLen

/-! ## Incremental XOF State (`SHAKE128` / `SHAKE256`) -/

/-- Finalized Keccak sponge state ready for arbitrary incremental squeezing. -/
structure XofState where
  rate : Rate
  state : State
  deriving Inhabited

namespace XofState

/-- Initialize an incremental `SHAKE128` XOF stream from `input`. -/
def init128 (input : ByteArray) : XofState :=
  { rate := .r168, state := absorbFinal .r168 domainShake input }

/-- Initialize an incremental `SHAKE256` XOF stream from `input`. -/
def init256 (input : ByteArray) : XofState :=
  { rate := .r136, state := absorbFinal .r136 domainShake input }

/-- Squeeze one full rate block (`168` B for `SHAKE128`, `136` B for `SHAKE256`). -/
def squeezeBlock (x : XofState) : ByteArray × XofState :=
  (squeezeBlockRate x.rate x.state, { x with state := keccakF1600 x.state })

theorem squeezeBlock_size (x : XofState) :
    (x.squeezeBlock).1.size = x.rate.bytes :=
  squeezeBlockRate_size x.rate x.state

/-- Squeeze `outLen` bytes from `x` and return the advanced stream state. -/
def squeeze (x : XofState) (outLen : Nat) : ByteArray × XofState :=
  let blocksNeeded := (outLen + x.rate.bytes - 1) / x.rate.bytes
  let (out, s') := squeezeLoopRate x.rate x.state outLen
    (ByteArray.emptyWithCapacity outLen) (blocksNeeded + 1)
  (out, { x with state := s' })

end XofState

end Cryptix.Sha3
