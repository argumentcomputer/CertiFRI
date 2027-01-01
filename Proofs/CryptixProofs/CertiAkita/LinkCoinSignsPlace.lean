import CryptixProofs.CertiAkita.LinkCoinSignsWire
import CryptixProofs.CertiAkita.LinkDigestSpace

/-!
# Sign queries in the finite personalized input space

Every position has one side, one 16-bit coordinate encoded as a
little-endian u32, and a block number in {0,1}. The two sides share
the same personalization. The seed and all three indices occur in
the length-framed message.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open Fp128 (le le_size)
open LinkDigest (Space blake payload put put_size put_inj toDigest)

private def rightSide (j : Fin 262144) := decide (131072 ≤ j.val)
private def position (j : Fin 262144) : Fin 65536 := ⟨j.val/2%65536,by omega⟩
private def part (j : Fin 262144) : Fin 2 := ⟨j.val%2,by omega⟩

private theorem reconstruct (j : Fin 262144) :
    signIndex (rightSide j) (position j) (part j) = j := by
  apply Fin.ext
  simp only [signIndex,rightSide,position,part,decide_eq_true_eq]
  split <;> omega

def signPayload (d : Digest64) (side : Bool) (i : Fin 65536) (b : Fin 2) :=
  payload [d.toBytes,le 1 side.toNat,le 4 i.val,le 4 b.val]

theorem signPayload_size (d : Digest64) (side : Bool) (i : Fin 65536) (b : Fin 2) :
    (signPayload d side i b).size = 105 := by
  change (put (put (put (put .empty d.toBytes) (le 1 side.toNat)) (le 4 i.val))
    (le 4 b.val)).size = 105
  simp only [put_size,Digest64.toBytes_size,le_size,ByteArray.size_empty]

def signPlace (d : Digest64) (j : Fin 262144) : Space :=
  ⟨"IX.Akita.LSign01".toUTF8,signPayload d (rightSide j) (position j) (part j),
    rfl,by rw [signPayload_size]; decide⟩

theorem signPlace_tag (d : Digest64) (j : Fin 262144) :
    (signPlace d j).personal = "IX.Akita.LSign01".toUTF8 := rfl

theorem signPlace_index (d : Digest64) (side : Bool) (i : Fin 65536) (b : Fin 2) :
    (signPlace d (signIndex side i b)).message =
      payload [d.toBytes,le 1 side.toNat,le 4 i.val,le 4 b.val] := by
  obtain ⟨s,x,k⟩ := signIndex_inj (reconstruct (signIndex side i b))
  simp only [signPlace,s,x,k,signPayload]

private theorem le_fold (n x : ℕ) :
    le n x = (List.range n).foldl
      (fun b j => b.push (x >>> (8*j)).toUInt8) ByteArray.empty := by
  simp [le,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    List.range_eq_range']

private theorem octet (n x i : ℕ) (hi : i < n) :
    (le n x)[i]'(by rw [le_size]; exact hi) = (x >>> (8*i)).toUInt8 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have step : le (n+1) x = (le n x).push (x >>> (8*n)).toUInt8 := by
      rw [le_fold,List.range_succ,List.foldl_append,le_fold]
      rfl
    simp only [step,ByteArray.getElem_eq_getElem_data,ByteArray.data_push]
    by_cases before : i < n
    · rw [Array.getElem_push_lt (by simpa [le_size] using before)]
      exact ih before
    · simp [Array.getElem_push,le_size,show i = n by omega]

private theorem index_eq {i j : Fin 65536} (h : le 4 i.val = le 4 j.val) : i = j := by
  have same (k : ℕ) (hk : k < 4) :
      (i.val >>> (8*k)).toUInt8 = (j.val >>> (8*k)).toUInt8 := by
    rw [← octet 4 i.val k hk,← octet 4 j.val k hk]
    simp only [h]
  have lo := congrArg UInt8.toNat (same 0 (by decide))
  have hi := congrArg UInt8.toNat (same 1 (by decide))
  change (i.val >>> 0) % 256 = (j.val >>> 0) % 256 at lo
  change (i.val >>> 8) % 256 = (j.val >>> 8) % 256 at hi
  rw [Nat.shiftRight_zero,Nat.shiftRight_zero] at lo
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at hi
  exact Fin.ext (by omega)

private theorem side_eq {a b : Bool} (h : le 1 a.toNat = le 1 b.toNat) : a = b := by
  have ne : le 1 0 ≠ le 1 1 := by decide +kernel
  cases a <;> cases b
  · rfl
  · exact False.elim (ne h)
  · exact False.elim (ne h.symm)
  · rfl

theorem signPlace_inj {d e : Digest64} {i j : Fin 262144}
    (h : signPlace d i = signPlace e j) : d = e ∧ i = j := by
  have bytes := congrArg Space.message h
  change put (put (put (put .empty d.toBytes) (le 1 (rightSide i).toNat))
      (le 4 (position i).val)) (le 4 (part i).val) =
    put (put (put (put .empty e.toBytes) (le 1 (rightSide j).toNat))
      (le 4 (position j).val)) (le 4 (part j).val) at bytes
  obtain ⟨a,last⟩ := put_inj bytes (.inr (by simp only [le_size]))
  obtain ⟨b,idx⟩ := put_inj a (.inr (by simp only [le_size]))
  obtain ⟨c,side⟩ := put_inj b (.inr (by simp only [le_size]))
  obtain ⟨_,seed⟩ := put_inj c (.inl rfl)
  refine ⟨Digest64.toBytes_injective seed,?_⟩
  have components : signIndex (rightSide i) (position i) (part i) =
      signIndex (rightSide j) (position j) (part j) := by
    rw [side_eq side,index_eq idx,LinkDigest.index_inj (n := 2) (by decide) last]
  exact (reconstruct i).symm.trans (components.trans (reconstruct j))

attribute [local irreducible] WideAir.hashParts LinkDigest.payload signPlace
  Cryptix.CertiBlake2b.hashWithPersonal Digest64.toBytes

theorem signPlace_hash (d : Digest64) (side : Bool) (i : Fin 65536) (b : Fin 2) :
    blake (signPlace d (signIndex side i b)) =
      toDigest (WideAir.hashParts "IX.Akita.LSign01"
        [d.toBytes,le 1 side.toNat,le 4 i.val,le 4 b.val]) := by
  rw [blake,signPlace_tag,signPlace_index]
  exact LinkDigest.concrete_eq "IX.Akita.LSign01"
    [d.toBytes,le 1 side.toNat,le 4 i.val,le 4 b.val]

attribute [local irreducible] blake signAt LinkWire.sign?

theorem signAt_blake (seed : P3.Digest64) (side : Bool) (i : Fin 65536) (k : Fin 704) :
    signAt (blake ∘ signPlace (toDigest seed)) side i k =
      (LinkWire.sign? seed side.toNat i.val k.val).getD false := by
  refine signAt_hash seed (blake ∘ signPlace (toDigest seed)) side i k ?_
  intro j
  have h := signPlace_hash (toDigest seed) side i j
  have same : (toDigest seed).toBytes = seed.toBytes :=
    Cryptix.CertiBlake2b.P3Bridge.toBytes_ofP3Digest seed
  rw [same] at h
  exact h

end Cryptix.CertiAkita.LinkCoin
