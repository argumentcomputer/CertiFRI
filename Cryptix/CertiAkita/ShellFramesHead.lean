import Cryptix.CertiAkita.ShellMessage

/-!
# Shallow plan frames

Each frame starts with the prefix length, encoded little-endian in the
minimum positive width determined by the public cap. What follows is
the complete and unmodified lane-zero parent preimage. The length word
is transport data outside the parent's hash. Every plan level, including
the terminal, has one frame. This is an internal public format.
-/

namespace Cryptix.CertiAkita.Shallow.ShellFrames

open Cryptix.CertiBlake2b
open Cryptix.CertiAkita.OuterAir.Paired
open ShellMessage (Level Message bounded parentInput)

def width (cap : Nat) := cap.log2 / 8 + 1

theorem fits (cap : Nat) : cap < 256 ^ width cap := by
  rw [show 256 = 2^8 from rfl,← Nat.pow_mul]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold width;omega))

def lengthBytes (cap n : Nat) : ByteArray :=
  ⟨(encodeLittleEndian (width cap) n).toArray⟩

theorem length_size (cap n : Nat) : (lengthBytes cap n).size = width cap := by
  simp only [lengthBytes,ByteArray.size,List.size_toArray,encodeLittleEndian_length]

variable (p : Plan) (cap : Nat)

def frame (m : Message p cap) :=
  lengthBytes cap m.2.2.bytes.size ++ parentInput p (bounded p cap) m 0

theorem parent_size (m : Message p cap) :
    (parentInput p (bounded p cap) m 0).size = 384 + m.2.2.bytes.size :=
  ShellMessage.parent_size ..

theorem frame_size (m : Message p cap) :
    (frame p cap m).size = width cap + 384 + m.2.2.bytes.size := by
  rw [frame,ByteArray.size_append,length_size,parent_size,Nat.add_assoc]

def encode : List (Message p cap) → ByteArray
  | [] => ByteArray.empty
  | m :: ms => frame p cap m ++ encode ms

def bound := p.levels.length * (width cap + 384 + cap)

theorem encode_bound (ms : List (Message p cap)) :
    (encode p cap ms).size ≤ ms.length * (width cap + 384 + cap) := by
  induction ms with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    rw [encode,ByteArray.size_append,frame_size,List.length_cons,Nat.succ_mul]
    have := m.2.2.bound
    omega

end Cryptix.CertiAkita.Shallow.ShellFrames
