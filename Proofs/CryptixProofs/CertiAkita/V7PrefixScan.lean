import CryptixProofs.CertiAkita.V7PrefixWire

/-!
# Exact byte offsets of the v7 preflight

The length-word scan never reads a proof or pin. Each step advances
past one correctly encoded vector and its fixed trailer. Its successful
result is both necessary and sufficient for the corresponding bounds
on that vector.
-/

namespace Cryptix.CertiAkita.V7.Prefix

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.Wire.Decoder

variable {α : Type} {raw : ByteArray} {tail : List UInt8}

theorem word_at {pos n : Nat} (lt : n < 2^64)
    (start : raw.data.toList.drop pos = encU64 n ++ tail) :
    word? raw pos = some n := by
  rw [word?,run,ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,start,
    show pos+8-pos = (encU64 n).length by rw [Nat.add_sub_cancel_left];rfl,List.take_left]
  exact runList_of (u64_inverts n lt [])

private theorem advance {pos n : Nat} {part : List UInt8}
    (start : raw.data.toList.drop pos = part ++ tail) (len : part.length = n) :
    raw.data.toList.drop (pos+n) = tail := by
  rw [← len,← List.drop_drop,start,List.drop_left]

theorem word_size (n : Nat) : (encU64 n).length = 8 := rfl

theorem many_size {enc : α → List UInt8} {n : Nat} (size : ∀ a, (enc a).length = n)
    (xs : Array α) : (encMany enc xs).length = n * xs.size := by
  have aux (l : List α) : (l.flatMap enc).length = n*l.length := by
    induction l with
    | nil => simp
    | cons a xs ih => rw [List.flatMap_cons,List.length_append,size,ih,List.length_cons,
        Nat.mul_succ,Nat.add_comm]
  simpa only [encMany,Array.length_toList] using aux xs.toList

private def Layout (width : α → Nat) (enc : α → List UInt8) (trailer : Nat) :=
  ∀ a, ∃ data, enc a = encU64 (width a) ++ data ∧ data.length = 8 * width a + trailer

private theorem rows_iff {width : α → Nat} {enc : α → List UInt8} {trailer : Nat}
    (layout : Layout width enc trailer) (xs : List α)
    (fits : ∀ x ∈ xs, width x < 2^64) {pos stop : Nat} (limit : Nat)
    (start : raw.data.toList.drop pos = xs.flatMap enc ++ tail) :
    rows? raw limit trailer xs.length pos = some stop ↔
      (∀ x ∈ xs, width x ≤ limit) ∧ stop = pos + (xs.flatMap enc).length := by
  induction xs generalizing pos with
  | nil => simp [rows?,eq_comm]
  | cons x xs ih =>
    obtain ⟨data,encoded,len⟩ := layout x
    have size : (enc x).length = 8 + 8 * width x + trailer := by
      rw [encoded,List.length_append,word_size,len,Nat.add_assoc]
    rw [List.flatMap_cons,List.append_assoc] at start
    have step := advance start size
    rw [encoded,List.append_assoc] at start
    have word := word_at (fits x List.mem_cons_self) start
    rw [List.length_cons,rows?,word]
    simp only [bind,Option.bind_some]
    by_cases small : width x ≤ limit
    · rw [ite_eq_left small,ih (fun a ha => fits a (List.mem_cons_of_mem _ ha)) step]
      simp [small,size,Nat.add_assoc]
    · simp [small]

private theorem vector_iff {width : α → Nat} {enc : α → List UInt8} {trailer : Nat}
    (layout : Layout width enc trailer) {xs : Array α}
    (fits : xs.size < 2^64 ∧ ∀ x ∈ xs, width x < 2^64)
    {pos stop : Nat} (count limit : Nat)
    (start : raw.data.toList.drop pos = encVec enc xs ++ tail) :
    rowsEnd? raw count limit trailer pos = some stop ↔
      xs.size ≤ count ∧ (∀ x ∈ xs, width x ≤ limit) ∧ stop = pos + (encVec enc xs).length := by
  rw [encVec,List.append_assoc] at start
  have word := word_at fits.1 start
  have step := advance start (word_size _)
  have inside := rows_iff (stop := stop) layout xs.toList
    (fun x hx => fits.2 x (Array.mem_toList_iff.mp hx)) limit step
  rw [Array.length_toList] at inside
  unfold rowsEnd?
  simp only [word,bind,Option.bind_some]
  by_cases size : xs.size ≤ count
  · rw [ite_eq_left size,inside]
    simp [size,encVec,encMany,word_size,Nat.add_assoc]
  · simp [size]

private theorem claim_layout : Layout Array.size (encVec encFelt) 0 := by
  intro c
  exact ⟨_,rfl,(many_size (n := 8) (enc := encFelt) (fun _ => rfl) c).trans (by simp)⟩

private theorem message_layout : Layout (fun m => m.args.size) encBatchMessage 8 := by
  intro m
  refine ⟨encMany encFelt m.args ++ encFelt m.multiplicity,?_,?_⟩
  · rw [encBatchMessage,encVec,List.append_assoc]
  · rw [List.length_append, many_size (n := 8) (enc := encFelt) (fun _ => rfl)]
    rfl

theorem claims_end {cs : Array (Array Goldilocks)} (fits : ClaimsWireOk cs)
    {pos stop : Nat} (B : BatchBounds) (start : raw.data.toList.drop pos = encClaims cs ++ tail) :
    rowsEnd? raw B.claims B.len 0 pos = some stop ↔
      cs.size ≤ B.claims ∧ (∀ c ∈ cs, c.size ≤ B.len) ∧ stop = pos + (encClaims cs).length :=
  vector_iff claim_layout fits _ _ start

theorem messages_end {ms : Messages} (fits : MessagesWireOk ms)
    {pos stop : Nat} (B : BatchBounds) (start : raw.data.toList.drop pos = encMessages ms ++ tail) :
    rowsEnd? raw B.messages B.len 8 pos = some stop ↔
      ms.size ≤ B.messages ∧ (∀ m ∈ ms, m.args.size ≤ B.len) ∧
        stop = pos + (encMessages ms).length :=
  vector_iff message_layout fits _ _ start

end Cryptix.CertiAkita.V7.Prefix
