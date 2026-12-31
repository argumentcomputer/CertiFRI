import CheckBindingHash

/-!
# Byte-level inputs to the claim-hash constraint rows

Each input bit is the selected bit of an individual public byte.
Reading beyond the message returns a zero bit. The message schedule
only rewires these cells. It does not inspect a witness.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimTrace

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterBlake
open Cryptix.CertiBlake2b
open Fp128 (F)

abbrev Eight := Fin 8 → Word
abbrev Sixteen := Fin 16 → Word

def byteWord (b : ByteArray) (off : ℕ) : Word := fun i =>
  bit ((byteOrZero b (off + i.val/8)).toNat.testBit (i.val%8))

theorem little_endian (b : ByteArray) (off : ℕ) :
    byteWord b off = word (word64 b off) := by
  funext i
  have k : i.val / 8 < 8 := by omega
  have m : i.val % 8 < 8 := by omega
  have lt : 8 * (i.val / 8) < 64 := by omega
  change bit ((byteOrZero b (off + i.val/8)).toNat.testBit (i.val%8)) =
    bit ((word64 b off).toNat.testBit i.val)
  rw [←word64_byte b off _ k,UInt64.toNat_toUInt8,Nat.testBit_mod_two_pow,
    decide_eq_true m,Bool.true_and,UInt64.toNat_shiftRight,UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show 8 * (i.val/8) < 2^64 by omega),Nat.mod_eq_of_lt lt,
    Nat.testBit_shiftRight,Nat.div_add_mod]

theorem padded (b : ByteArray) (off : ℕ) (past : b.size ≤ off) :
    byteWord b off = word 0 := by
  rw [little_endian,word64_zero_of_le past]

def eight (a0 a1 a2 a3 a4 a5 a6 a7 : Word) : Eight :=
  fun i => match i.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7

def sixteen (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Word) : Sixteen :=
  fun i => match i.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7
    | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11
    | 12 => a12 | 13 => a13 | 14 => a14 | _ => a15

def digest (d : Digest64) : Eight :=
  eight (word d.w0) (word d.w1) (word d.w2) (word d.w3)
    (word d.w4) (word d.w5) (word d.w6) (word d.w7)

def block (m : Block) : Sixteen :=
  sixteen (word m.m0) (word m.m1) (word m.m2) (word m.m3)
    (word m.m4) (word m.m5) (word m.m6) (word m.m7)
    (word m.m8) (word m.m9) (word m.m10) (word m.m11)
    (word m.m12) (word m.m13) (word m.m14) (word m.m15)

def state (s : Compression.Working) : Sixteen :=
  sixteen (word s.v0) (word s.v1) (word s.v2) (word s.v3)
    (word s.v4) (word s.v5) (word s.v6) (word s.v7)
    (word s.v8) (word s.v9) (word s.v10) (word s.v11)
    (word s.v12) (word s.v13) (word s.v14) (word s.v15)

def output (b : ByteArray) : Eight := fun i => byteWord b (8*i.val)

def input (b : ByteArray) (off : ℕ) : Sixteen := fun i => byteWord b (off+8*i.val)

theorem input_eq (b : ByteArray) (off : ℕ) :
    input b off = block (bytesBlock b off) := by
  funext i
  rw [input,little_endian]
  fin_cases i <;> rfl

theorem output_eq (d : Digest64) : output d.toBytes = digest d := by
  obtain ⟨a,b,c,e,f,g,h,j⟩ := d.word64_toBytes
  funext i
  rw [output,little_endian]
  fin_cases i <;> norm_num [a,b,c,e,f,g,h,j] <;> rfl

private theorem recover_digest (d : Digest64) :
    (⟨value (digest d 0), value (digest d 1), value (digest d 2), value (digest d 3),
    value (digest d 4), value (digest d 5), value (digest d 6), value (digest d 7)⟩ : Digest64) = d := by
  simp [digest,eight]

theorem digest_injective : Function.Injective digest := by
  intro d e h
  exact (recover_digest d).symm.trans (by rw [h,recover_digest])

theorem output_iff {b : ByteArray} (size : b.size = 64) (d : Digest64) :
    output b = digest d ↔ b = d.toBytes := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ((Digest64.ofBytes?_isSome_iff _).mpr size)
  rw [(Digest64.ofBytes?_some_iff ..).mp hx,output_eq]
  exact ⟨fun h => congrArg Digest64.toBytes (digest_injective h),
    fun h => congrArg digest (Digest64.toBytes_injective h)⟩

private def labels : Block := ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15⟩

/-- Apply the RFC message permutation to constant labels, then use
those labels to select the actual message wires. -/
def schedule (i : ℕ) (m : Sixteen) : Sixteen :=
  let s := sigmaBlock i labels
  sixteen (m (Fin.ofNat 16 s.m0.toNat)) (m (Fin.ofNat 16 s.m1.toNat))
    (m (Fin.ofNat 16 s.m2.toNat)) (m (Fin.ofNat 16 s.m3.toNat))
    (m (Fin.ofNat 16 s.m4.toNat)) (m (Fin.ofNat 16 s.m5.toNat))
    (m (Fin.ofNat 16 s.m6.toNat)) (m (Fin.ofNat 16 s.m7.toNat))
    (m (Fin.ofNat 16 s.m8.toNat)) (m (Fin.ofNat 16 s.m9.toNat))
    (m (Fin.ofNat 16 s.m10.toNat)) (m (Fin.ofNat 16 s.m11.toNat))
    (m (Fin.ofNat 16 s.m12.toNat)) (m (Fin.ofNat 16 s.m13.toNat))
    (m (Fin.ofNat 16 s.m14.toNat)) (m (Fin.ofNat 16 s.m15.toNat))

theorem schedule_eq (i : ℕ) (m : Block) :
    schedule i (block m) = block (sigmaBlock i m) := by
  unfold schedule sigmaBlock
  split <;> rfl

end Ix.Cert.Akita.Binding.QromBridge.ClaimTrace
