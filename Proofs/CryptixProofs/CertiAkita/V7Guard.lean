import Cryptix.CertiAkita.V7Guard
import Cryptix.CertiBlake2b.Proofs
import CryptixProofs.CertiFRI.P3.KeyCanonical
import CryptixProofs.CertiFRI.P3.WireRoundTrip

/-!
# Reading the actual aggregation-v7 shard count and activation bytes

A full successful batch decode fixes the first eight bytes. On a
one-shard batch it also fixes the activity vector beginning at byte 16.
The profile guard checks only the bytes it needs. These lemmas justify
the slices without an assumption that the rest of the witness was
serialized by a trusted prover.
-/

namespace Cryptix.CertiAkita.V7Guard

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire
open Decoder

variable {α : Type}

theorem full {d : Decoder α} {b : ByteArray} {x : α} (h : run d b = some x) :
    d b.data.toList = some (x,[]) := by
  unfold run runList at h
  split at h
  · next a ha => cases h;exact ha
  · cases h

theorem many_count {d : Decoder α} {bs tail : List UInt8} {xs : Array α} {n : ℕ}
    {start : Array α} (h : manyAux d n start bs = some (xs,tail)) :
    xs.size = start.size + n := by
  induction n generalizing bs start with
  | zero =>
    rw [manyAux] at h
    cases h
    rfl
  | succ n ih =>
    rw [manyAux] at h
    split at h
    · have e := ih h
      rw [e,Array.size_push]
      omega
    · cases h

theorem count_read {d : Decoder α} {b : ByteArray} {tail : List UInt8} {xs : Array α}
    (h : vec d b.data.toList = some (xs,tail)) :
    ∃ rest, u64 b.data.toList = some (xs.size,rest) ∧ many d xs.size rest = some (xs,tail) := by
  obtain ⟨n,rest,word,items⟩ := bind_eq_some_inv h
  have size : xs.size = n := by simpa only [Array.size_empty,Nat.zero_add] using many_count items
  rw [size]
  exact ⟨rest,word,items⟩

theorem count_iff {d : Decoder α} {b : ByteArray} {tail : List UInt8} {xs : Array α}
    (h : vec d b.data.toList = some (xs,tail)) :
    count b = true ↔ xs.size = 1 := by
  obtain ⟨rest,word,_⟩ := count_read h
  obtain ⟨lt,data⟩ := u64_reads word
  have slice : (b.extract 0 8).data.toList = encU64 xs.size := by
    rw [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,
      List.drop_zero,← data,show 8-0 = (encU64 xs.size).length from rfl,List.take_left]
  rw [count,beq_iff_eq]
  constructor
  · intro same
    rw [same,List.toList_toArray] at slice
    have e := u64_inverts _ lt []
    rw [← slice] at e
    exact (Prod.mk.inj (Option.some.inj (e.symm.trans (u64_inverts 1 (by decide) [])))).1
  · intro one
    apply Cryptix.CertiBlake2b.byteArray_ext_toList
    rw [slice,one,List.toList_toArray]

theorem first {d : Decoder α} {b : ByteArray} {tail : List UInt8} {x : α}
    (h : vec d b.data.toList = some (#[x],tail)) :
    ∃ rest, b.data.toList = encU64 1 ++ rest ∧ d rest = some (x,tail) := by
  obtain ⟨rest,word,items⟩ := count_read h
  refine ⟨rest,(u64_reads word).2.symm,?_⟩
  change manyAux d 1 #[] rest = some (#[x],tail) at items
  rw [manyAux] at items
  split at items
  · next a rem ha =>
    rw [manyAux] at items
    change some (#[a],rem) = some (#[x],tail) at items
    have eq := Prod.mk.inj (Option.some.inj items)
    have e : a = x := by simpa using eq.1
    rwa [←e,←eq.2]
  · cases items

def flag (b : Bool) : UInt8 := if b then 1 else 0

theorem bool_read : Reads bool (fun b => [flag b]) := by
  intro bs b rest h
  unfold Cryptix.CertiFRI.P3.Wire.bool at h
  obtain ⟨w,ys,read,tail⟩ := bind_eq_some_inv h
  have he := (u8_reads read).2
  split at tail
  · next e => subst w;cases tail;exact he
  · split at tail
    · next e => subst w;cases tail;exact he
    · cases tail

theorem mask_prefix {bs tail : List UInt8} {v : Array Bool}
    (h : vec bool bs = some (v,tail)) :
    bs = encU64 v.size ++ (v.toList.map flag ++ tail) := by
  obtain ⟨n,mid,word,entries⟩ := bind_eq_some_inv h
  obtain ⟨len,bytes⟩ := many_reads bool_read entries
  have mapped (xs : List Bool) : xs.flatMap (fun b => [flag b]) = xs.map flag := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.flatMap_cons,List.singleton_append,List.map_cons,ih]
  rw [len,← (u64_reads word).2,← bytes,encMany,mapped]

variable {F D : Type} {body : ByteArray} {v : Array Bool} {tail : List UInt8}

def Layout (body : ByteArray) (v : Array Bool) :=
  ∃ t, body.data.toList = encU64 1 ++ (encU64 v.size ++ (v.toList.map flag ++ t))

theorem layout {rest : List UInt8} (word : body.data.toList = encU64 1 ++ rest)
    (h : vec bool rest = some (v,tail)) : Layout body v :=
  ⟨tail,by rw [word,mask_prefix h]⟩

theorem Layout.length (h : Layout body v) :
    body.extract 8 16 = ByteArray.mk (encU64 v.size).toArray := by
  obtain ⟨t,data⟩ := h
  apply Cryptix.CertiBlake2b.byteArray_ext_toList
  rw [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,data,
    show 16-8 = (encU64 v.size).length from rfl,show 8 = (encU64 1).length from rfl,
    List.drop_left,List.take_left,List.toList_toArray]

theorem Layout.bit (h : Layout body v) (i : Nat) (hi : i < v.size) :
    active body i = v.getD i false := by
  obtain ⟨t,data⟩ := h
  have ea : (encU64 1).length = 8 := rfl
  have eb : (encU64 v.size).length = 8 := rfl
  rw [active,← Array.getElem?_toList,data,List.getElem?_append_right (by rw [ea];omega),
    ea,List.getElem?_append_right (by rw [eb];omega),eb,show 16+i-8-8 = i by omega,
    List.getElem?_append_left (by simpa only [List.length_map,Array.length_toList]),
    List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hi]
  rw [← Array.getElem_eq_getD (h := hi),Option.map_some]
  cases v[i] <;> rfl

theorem Layout.fixed (h : Layout body v) (sys : System F D)
    (n : v.size = sys.circuits.size) :
    mask sys.circuits.size (Admissible.hasFixed sys) body = true ↔
      ∀ i < sys.circuits.size, Admissible.hasFixed sys i = true → v.getD i false = true := by
  rw [mask,h.length,n,beq_self_eq_true,Bool.true_and]
  simp only [List.all_eq_true,List.mem_range]
  refine forall_congr' fun i => forall_congr' fun lt => ?_
  rw [h.bit i (lt.trans_eq n.symm)]
  cases Admissible.hasFixed sys i <;> simp

end Cryptix.CertiAkita.V7Guard
