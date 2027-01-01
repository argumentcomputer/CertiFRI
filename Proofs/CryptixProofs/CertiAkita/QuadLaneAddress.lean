import CryptixProofs.CertiAkita.QuadShell
import CryptixProofs.CertiAkita.QuadRootCodec
import CryptixProofs.CertiAkita.LinkPathSecurity

/-!
# Labeled p275 lane queries

The exact 64-byte seed and eight-byte little-endian lane index
are distinct length-framed inputs. Equality of labels recovers both
fields. No equality of hash outputs is used for this argument.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadLane

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space blake payload put put_inj put_size toDigest)
open LinkPath (Hash)
open Fp128 (le le_size)
open QuadShell (Challenge)
open QuadRoot (Profile)


def tag := "IX.Akita.QLane01"
def foldTag := "IX.Akita.QFold01"

def message (seed : P3.Digest64) (i : Fin 2048) :=
  payload [seed.toBytes,le 8 i.val]

theorem message_size (seed : P3.Digest64) (i : Fin 2048) :
    (message seed i).size = 88 := by
  change (put (put .empty seed.toBytes) (le 8 i.val)).size = 88
  rw [put_size,put_size,P3.Digest64.toBytes_size,le_size,ByteArray.size_empty]

def addr (seed : P3.Digest64) (i : Fin 2048) : Space :=
  ⟨tag.toUTF8,message seed i,rfl,by rw [message_size]; decide⟩

theorem addr_tag (d : P3.Digest64) (i : Fin 2048) : (addr d i).personal = tag.toUTF8 := rfl

theorem addr_blocks (d : P3.Digest64) (i : Fin 2048) :
    LinkCoin.Calls.blocks (addr d i) = 1 := by
  change ((message d i).size - 1) / 128 + 1 = 1
  rw [message_size]

private theorem le_fold (n x : ℕ) :
    le n x = (List.range n).foldl
      (fun b j => b.push (x >>> (8*j)).toUInt8) ByteArray.empty := by
  simp [le,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    List.range_eq_range']

private theorem byte (n x k : ℕ) (hk : k < n) :
    (le n x)[k]'(by rw [le_size]; exact hk) = (x >>> (8*k)).toUInt8 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have step : le (n+1) x = (le n x).push (x >>> (8*n)).toUInt8 := by
      rw [le_fold,List.range_succ,List.foldl_append,le_fold]
      rfl
    simp only [step,ByteArray.getElem_eq_getElem_data,ByteArray.data_push]
    by_cases before : k < n
    · rw [Array.getElem_push_lt (by simpa [le_size] using before)]
      exact ih before
    · simp [Array.getElem_push,le_size,show k = n by omega]

theorem index_injective {i j : Fin 2048} (same : le 8 i.val = le 8 j.val) : i = j := by
  have eq (k : ℕ) (hk : k < 8) :
      (i.val >>> (8*k)).toUInt8 = (j.val >>> (8*k)).toUInt8 := by
    rw [← byte 8 i.val k hk,← byte 8 j.val k hk]
    simp only [same]
  have low := congrArg UInt8.toNat (eq 0 (by decide))
  have high := congrArg UInt8.toNat (eq 1 (by decide))
  change (i.val >>> 0) % 256 = (j.val >>> 0) % 256 at low
  change (i.val >>> 8) % 256 = (j.val >>> 8) % 256 at high
  rw [Nat.shiftRight_zero,Nat.shiftRight_zero] at low
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at high
  exact Fin.ext (by omega)

theorem addr_injective {d e : P3.Digest64} {i j : Fin 2048}
    (same : addr d i = addr e j) : d = e ∧ i = j := by
  have raw := congrArg Space.message same
  change put (put .empty d.toBytes) (le 8 i.val) =
    put (put .empty e.toBytes) (le 8 j.val) at raw
  obtain ⟨pre,lane⟩ := put_inj raw (.inr (by rw [le_size,le_size]))
  obtain ⟨_,seed⟩ := put_inj pre (.inl rfl)
  exact ⟨P3.digest64_toBytes_injective seed,index_injective lane⟩

def embed : P3.Digest64 × Fin 2048 ↪ Space where
  toFun pair := addr pair.1 pair.2
  inj' := fun _ _ eq => Prod.ext (addr_injective eq).1 (addr_injective eq).2

def draw (H : Hash) (seed : P3.Digest64) (i : Fin 2048) : Challenge :=
  QuadShell.draw (H (addr seed i))

theorem addr_blake (d : P3.Digest64) (i : Fin 2048) :
    blake (addr d i) = toDigest (WideAir.hashParts "IX.Akita.QLane01" [d.toBytes,le 8 i.val]) :=
  LinkDigest.concrete_eq tag [d.toBytes,le 8 i.val]

theorem draw_blake (d : P3.Digest64) (i : Fin 2048) :
    draw blake d i =
      QuadShell.draw (toDigest (WideAir.hashParts "IX.Akita.QLane01" [d.toBytes,le 8 i.val])) :=
  congrArg QuadShell.draw (addr_blake d i)

theorem width_le (p : Profile) : p.width ≤ 2048 := by cases p <;> decide

def index (p : Profile) (i : Fin p.width) : Fin 2048 := Fin.castLE (width_le p) i

theorem addr_profile {p : Profile} {d e : P3.Digest64} {i j : Fin p.width}
    (same : addr d (index p i) = addr e (index p j)) : d = e ∧ i = j := by
  obtain ⟨a,b⟩ := addr_injective same
  have val := congrArg Fin.val b
  exact ⟨a,Fin.ext val⟩

end Cryptix.CertiAkita.QuadLane
