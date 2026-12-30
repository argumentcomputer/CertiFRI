import Cryptix.Sha3

/-!
# Standalone Akita v8 Spongefish transcript

The session identifier uses the SHAKE128 XOF suite. The argument channel
uses the Keccak-f[1600] overwrite duplex of spongefish 0.8.0 with a
136-byte rate. A full block is permuted only when the next byte needs
it. Switching to a read starts with a permutation. Switching to a write
starts at byte zero, preserving all bytes the caller does not overwrite.

`init` matches the standalone channel constructor. The protocol tag and
descriptor belong to the subsequent Akita instance binding.
-/

namespace Cryptix.CertiAkita.Spongefish

open Cryptix.BlackQuartz.Shake256 (keccakF1600 readU64LE pushU64LE squeezeBlock)

private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- SHAKE128 starts the 32-byte domain on its own 168-byte block. The
standalone tag occupies 31 ASCII bytes plus one trailing zero. -/
def sessionId : ByteArray :=
  Sha3.shake128 ("irtf-cfrg-fiat-shamir/session-id".toUTF8 ++ zeros 136 ++
    "akita-pcs/standalone-session/v8".toUTF8.push 0) 32

theorem sessionId_size : sessionId.size = 32 := Sha3.shake128_size _ _

/-- Jolt's length-prefixed `BytesMsg`, padded to the next eight-byte word. -/
def bytesMsg (bs : ByteArray) : ByteArray :=
  pushU64LE .empty bs.size.toUInt64 ++ bs ++ zeros ((8 - bs.size % 8) % 8)

theorem bytesMsg_size (bs : ByteArray) :
    (bytesMsg bs).size = 8 + bs.size + (8 - bs.size % 8) % 8 := by
  have hz (n : Nat) : (zeros n).size = n := by
    change (Array.replicate n (0 : UInt8)).size = n
    simp
  simp only [bytesMsg, ByteArray.size_append, hz, pushU64LE,
    ByteArray.size_push, ByteArray.size_empty]

theorem bytesMsg_aligned (bs : ByteArray) : (bytesMsg bs).size % 8 = 0 := by
  rw [bytesMsg_size]
  omega

private structure Capacity where
  w17 : UInt64
  w18 : UInt64
  w19 : UInt64
  w20 : UInt64
  w21 : UInt64
  w22 : UInt64
  w23 : UInt64
  w24 : UInt64

/-- Both offsets range from the first byte through the end-of-block
sentinel. Only `permute` can change the eight capacity lanes. -/
structure State where
  private mk ::
  private block : Vector UInt8 136
  private cap : Capacity
  absorbPos : Fin 137
  squeezePos : Fin 137

private def empty : State :=
  ⟨Vector.replicate 136 0, ⟨0,0,0,0,0,0,0,0⟩, 0, 136⟩

private def permute (s : State) : State :=
  let b : ByteArray := ⟨s.block.toArray⟩
  let a := keccakF1600
    ⟨readU64LE b 0, readU64LE b 8, readU64LE b 16, readU64LE b 24,
     readU64LE b 32, readU64LE b 40, readU64LE b 48, readU64LE b 56,
     readU64LE b 64, readU64LE b 72, readU64LE b 80, readU64LE b 88,
     readU64LE b 96, readU64LE b 104, readU64LE b 112, readU64LE b 120,
     readU64LE b 128, s.cap.w17, s.cap.w18, s.cap.w19, s.cap.w20,
     s.cap.w21, s.cap.w22, s.cap.w23, s.cap.w24⟩
  ⟨⟨(squeezeBlock a).data, Sha3.squeezeBlock136_size a⟩,
    ⟨a.s17,a.s18,a.s19,a.s20,a.s21,a.s22,a.s23,a.s24⟩, 0, 0⟩

private def put (s : State) (i : Fin 136) (b : UInt8) : State :=
  { s with block := s.block.set i.val b i.isLt, absorbPos := i.succ, squeezePos := 136 }

private def absorbByte (s : State) (b : UInt8) : State :=
  if h : s.absorbPos.val < 136 then put s ⟨_,h⟩ b
  else put (permute s) 0 b

/-- Overwrite the next rate bytes without extra padding or domain labels. -/
def absorb (s : State) (bs : ByteArray) : State :=
  bs.data.foldl absorbByte s

/-- Initialize a standalone session, before the protocol's first message. -/
def init (session : ByteArray) : State :=
  absorb (absorb empty sessionId) (bytesMsg session)

private def takeAt (s : State) (i : Fin 136) : UInt8 × State :=
  (s.block.get i, { s with absorbPos := 0, squeezePos := i.succ })

private def squeezeByte (s : State) : UInt8 × State :=
  if h : s.squeezePos.val < 136 then takeAt s ⟨_,h⟩
  else takeAt (permute s) 0

private def squeezeLoop (s : State) (out : ByteArray) : Nat → ByteArray × State
  | 0 => (out, s)
  | n+1 =>
    let next := squeezeByte s
    squeezeLoop next.2 (out.push next.1) n

/-- Return exactly n bytes and the state for the next duplex operation. -/
def squeeze (s : State) (n : Nat) : ByteArray × State :=
  squeezeLoop s .empty n

theorem absorb_empty (s : State) : absorb s .empty = s := by
  simp [absorb]

theorem absorb_append (s : State) (a b : ByteArray) :
    absorb s (a ++ b) = absorb (absorb s a) b := by
  simp [absorb]

theorem squeeze_zero (s : State) : squeeze s 0 = (.empty, s) := rfl

private theorem squeezeLoop_size (s : State) (out : ByteArray) (n : Nat) :
    (squeezeLoop s out n).1.size = out.size + n := by
  induction n generalizing s out with
  | zero => rfl
  | succ n ih =>
    simp only [squeezeLoop, ih, ByteArray.size_push]
    omega

theorem squeeze_size (s : State) (n : Nat) : (squeeze s n).1.size = n := by
  simp [squeeze, squeezeLoop_size]

private theorem splitLoop (s : State) (out : ByteArray) (m n : Nat) :
    squeezeLoop s out (m+n) =
      squeezeLoop (squeezeLoop s out m).2 (squeezeLoop s out m).1 n := by
  induction m generalizing s out with
  | zero => simp [squeezeLoop]
  | succ m ih => simp only [Nat.succ_add, squeezeLoop, ih]

private theorem prependLoop (s : State) (pre out : ByteArray) (n : Nat) :
    squeezeLoop s (pre ++ out) n =
      (pre ++ (squeezeLoop s out n).1, (squeezeLoop s out n).2) := by
  have append_push (b : ByteArray) (x : UInt8) : (pre ++ b).push x = pre ++ b.push x := by
    apply ByteArray.ext
    simp [ByteArray.data_push]
  induction n generalizing s out with
  | zero => rfl
  | succ n ih => simp only [squeezeLoop, append_push, ih]

/-- Splitting an output request at any byte boundary preserves both the
stream and the next state. This includes exact multiples of the rate. -/
theorem squeeze_add (s : State) (m n : Nat) :
    squeeze s (m+n) =
      let a := squeeze s m
      let b := squeeze a.2 n
      (a.1 ++ b.1, b.2) := by
  unfold squeeze
  rw [splitLoop]
  simpa only [ByteArray.append_empty] using
    prependLoop (squeezeLoop s .empty m).2 (squeezeLoop s .empty m).1 .empty n

theorem squeeze_resets_absorb (s : State) (n : Nat) : (squeeze s (n+1)).2.absorbPos = 0 := by
  have step (t : State) : (squeezeByte t).2.absorbPos = 0 := by
    by_cases h : t.squeezePos.val < 136 <;> simp [squeezeByte, h, takeAt]
  rw [squeeze_add]
  simp only [squeeze, squeezeLoop, step]

theorem absorb_resets_squeeze (s : State) (bs : ByteArray) (h : 0 < bs.size) :
    (absorb s bs).squeezePos = 136 := by
  have step (t : State) (b : UInt8) : (absorbByte t b).squeezePos = 136 := by
    by_cases h : t.absorbPos.val < 136 <;> simp [absorbByte, h, put]
  obtain ⟨xs,b,hp⟩ := Array.eq_push_of_size_ne_zero (xs := bs.data) (Nat.ne_of_gt h)
  rw [absorb, hp, Array.foldl_push, step]

end Cryptix.CertiAkita.Spongefish
