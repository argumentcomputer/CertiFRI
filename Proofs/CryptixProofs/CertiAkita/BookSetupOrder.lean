import CryptixProofs.CertiAkita.BookSetupPage

/-!
# Page order and exact setup lengths

The public dimension determines the number of entire pages. The
concatenation below starts with page zero and retains the acceptance
order within each page.
-/

namespace Cryptix.CertiAkita.BookSetup

open BookWire (Profile)
open Fp128 (F)

attribute [local irreducible] page? accepted words

def pages (p : Profile) := size p / 4096

theorem aligned (p : Profile) : pages p * 4096 = size p := by cases p <;> decide

theorem enough (p : Profile) : 16 ≤ pages p := by cases p <;> decide

def Ready (n : Nat) := ∀ i, i < n → Full i

def fields (n : Nat) := (List.range n).flatMap words

theorem Ready.mono {n m : Nat} (h : Ready n) (le : m ≤ n) : Ready m :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi le)

theorem fields_length {n : Nat} (h : Ready n) : (fields n).length = n*4096 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (h.mono (Nat.le_succ _))
    unfold fields at prev ⊢
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,prev,
      (words_length_iff n).mpr (h n (Nat.lt_succ_self _)),Nat.succ_mul]

theorem fields_take {n m : Nat} (h : Ready n) (le : m ≤ n) :
    (fields n).take (m*4096) = fields m := by
  have before := fields_length (h.mono le)
  obtain ⟨k,rfl⟩ : ∃ k, n = m + k := ⟨n-m,(Nat.add_sub_of_le le).symm⟩
  rw [fields,List.range_add,List.flatMap_append]
  exact List.take_left' before

theorem fields_page {n i : Nat} (h : Ready n) (hi : i < n) :
    ((fields n).drop (i*4096)).take 4096 = words i := by
  have before := fields_length (h.mono (Nat.le_of_lt hi))
  have width := (words_length_iff i).mpr (h i hi)
  obtain ⟨k,rfl⟩ : ∃ k, n = i+1+k := ⟨n-(i+1),(Nat.add_sub_of_le hi).symm⟩
  unfold fields at before ⊢
  rw [List.range_add,List.range_succ,List.flatMap_append,List.flatMap_append,
    List.flatMap_singleton,List.append_assoc,← before,List.drop_append_length]
  exact List.take_left' width

private def addPage (i : Nat) (a : Array F) : Option (ForInStep (Array F)) := do
  let xs ← page? i
  return .yield (a ++ xs)

private theorem assemble (is : List Nat) (a out : Array F) :
    forIn is a addPage = some out ↔
      (∀ i ∈ is, Full i) ∧ out.toList = a.toList ++ is.flatMap words := by
  induction is generalizing a with
  | nil => simp [eq_comm]
  | cons i is ih =>
    rw [List.forIn_cons,List.forall_mem_cons]
    by_cases ok : Full i
    · have read := (page_iff i (words i).toArray).mpr ⟨ok,rfl⟩
      have step : addPage i a = some (.yield (a ++ (words i).toArray)) := by
        simp [addPage,read]
      rw [step,and_iff_right ok]
      change forIn is (a ++ (words i).toArray) addPage = some out ↔ _
      rw [ih,Array.toList_append,List.toList_toArray,List.flatMap_cons,List.append_assoc]
    · have fail : page? i = none := (page_none_iff i).mpr (Nat.lt_of_not_ge ok)
      have step : addPage i a = none := by simp [addPage,fail]
      rw [step]
      exact iff_of_false (by simp) (fun h => ok h.1.1)

private theorem derive_loop (p : Profile) :
    derive? p = finish? (size p) (forIn [:pages p] (Array.mkEmpty (size p)) addPage) := rfl

theorem derive_iff (p : Profile) (out : Array F) :
    derive? p = some out ↔ Ready (pages p) ∧ out.toList = fields (pages p) := by
  rw [derive_loop,finish_iff,range_loop,assemble]
  simp only [List.mem_range]
  change (Ready (pages p) ∧ out.toList = fields (pages p)) ∧ out.size = size p ↔ _
  refine and_iff_left_of_imp ?_
  rintro ⟨ok,order⟩
  rw [← Array.length_toList,order,fields_length ok,aligned]

theorem derive_size {p : Profile} {out : Array F} (h : derive? p = some out) :
    out.size = size p := by
  obtain ⟨ready,eq⟩ := (derive_iff ..).mp h
  rw [← Array.length_toList,eq,fields_length ready,aligned]

theorem derive_page {p : Profile} {out : Array F} (h : derive? p = some out)
    {i : Nat} (hi : i < pages p) :
    page? i = some (out.extract (i*4096) (i*4096+4096)) := by
  obtain ⟨ready,eq⟩ := (derive_iff ..).mp h
  refine (page_iff ..).mpr ⟨ready i hi,?_⟩
  rw [Array.toList_extract,List.extract_eq_take_drop,Nat.add_sub_cancel_left,eq,fields_page ready hi]

end Cryptix.CertiAkita.BookSetup
