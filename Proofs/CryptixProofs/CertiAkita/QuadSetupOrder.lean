import CryptixProofs.CertiAkita.QuadSetupPage

/-!
# Assembly and public prefix lengths

A successful request concatenates accepted pages in increasing
page order. The final page contributes exactly the remainder, even
when the requested count is not a multiple of 4096.
-/

namespace Cryptix.CertiAkita.QuadSetup

open QuadField (p F)


def Complete (xof : Xof) (n : Nat) : Prop :=
  n ≤ capacity ∧ ∀ i, i < pages n → Ready xof i (width n i)

def chunk (xof : Xof) (n i : Nat) := words xof i (width n i)

def fields (xof : Xof) (n k : Nat) := (List.range k).flatMap (chunk xof n)

theorem live_iff (n i : Nat) : i < pages n ↔ i * pageSize < n := by
  unfold pages pageSize
  omega

theorem offset_le (n : Nat) : n ≤ pages n * pageSize := by
  unfold pages pageSize
  omega

theorem width_le (n i : Nat) : width n i ≤ pageSize := Nat.min_le_left _ _

theorem width_pos {n i : Nat} (live : i < pages n) : 0 < width n i := by
  rw [live_iff] at live
  unfold width
  have : 0 < pageSize := by decide
  omega

theorem page_index {n i : Nat} (cap : n ≤ capacity) (live : i < pages n) : i < 2^64 := by
  unfold capacity at cap
  unfold pages pageSize at live
  omega

theorem boundary (n i : Nat) :
    min (i*pageSize) n + width n i = min ((i+1)*pageSize) n := by
  rw [width,Nat.succ_mul]
  omega

attribute [local irreducible] pageWith? words

private theorem assemble (xof : Xof) (n : Nat) (is : List Nat) (a out : Array F) :
    is.foldlM (addPage xof n) a = some out ↔
      (∀ i ∈ is, Ready xof i (width n i)) ∧
      out.toList = a.toList ++ is.flatMap (chunk xof n) := by
  induction is generalizing a with
  | nil =>
    rw [List.foldlM_nil]
    change some a = some out ↔ _
    simp [eq_comm]
  | cons i is ih =>
    rw [List.foldlM_cons,List.forall_mem_cons]
    by_cases ok : Ready xof i (width n i)
    · have step : addPage xof n a i = some (a ++ (chunk xof n i).toArray) := by
        simp only [addPage,ok.page,Option.bind_eq_bind,Option.bind_some,Option.pure_def,chunk]
      rw [step,and_iff_right ok]
      change is.foldlM _ (a ++ (chunk xof n i).toArray) = some out ↔ _
      rw [ih,Array.toList_append,List.toList_toArray,List.flatMap_cons,List.append_assoc]
    · have stop : addPage xof n a i = none := by
        simp only [addPage,(pageWith_none ..).mpr ok,Option.bind_eq_bind,Option.bind_none]
      rw [stop]
      exact iff_of_false (by simp) (fun h => ok h.1.1)

theorem deriveWith_iff (xof : Xof) (n : Nat) (out : Array F) :
    deriveWith? xof n = some out ↔ Complete xof n ∧ out.toList = fields xof n (pages n) := by
  rw [deriveWith?]
  split
  · rename_i cap
    rw [assemble,Complete,and_iff_right cap]
    simp only [List.mem_range,fields]
    rfl
  · rename_i outside
    exact iff_of_false (by simp) (fun h => outside h.1.1)

variable {xof : Xof} {n i : Nat} {out : Array F}

theorem Complete.length (ok : Complete xof n) (k : Nat) (le : k ≤ pages n) :
    (fields xof n k).length = min (k*pageSize) n := by
  induction k with
  | zero => simp [fields]
  | succ k ih =>
    have prev := ih (Nat.le_of_succ_le le)
    have page : (chunk xof n k).length = width n k := (ok.2 k le).length
    unfold fields at prev ⊢
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      prev,page,boundary]

theorem deriveWith_size (hit : deriveWith? xof n = some out) : out.size = n := by
  obtain ⟨ok,order⟩ := (deriveWith_iff ..).mp hit
  rw [← Array.length_toList,order,ok.length _ (Nat.le_refl _),Nat.min_eq_right (offset_le n)]

theorem Complete.parts (ok : Complete xof n) (live : i < pages n) :
    ∃ suffix, fields xof n (pages n) =
      fields xof n i ++ (chunk xof n i ++ suffix) ∧
      (fields xof n i).length = i*pageSize := by
  have len := ok.length i (Nat.le_of_lt live)
  rw [Nat.min_eq_left (Nat.le_of_lt ((live_iff n i).mp live))] at len
  obtain ⟨k,hk⟩ : ∃ k, pages n = i+1+k := ⟨pages n-(i+1),(Nat.add_sub_of_le live).symm⟩
  refine ⟨((List.range k).map (i+1+·)).flatMap (chunk xof n),?_,len⟩
  rw [hk,fields,List.range_add,List.range_succ,
    List.flatMap_append,List.flatMap_append,List.flatMap_singleton,List.append_assoc]
  rfl

theorem deriveWith_page (hit : deriveWith? xof n = some out) (live : i < pages n) :
    pageWith? xof i (width n i) =
      some (out.extract (i*pageSize) (i*pageSize + width n i)) := by
  obtain ⟨ok,order⟩ := (deriveWith_iff ..).mp hit
  obtain ⟨suffix,parts,len⟩ := ok.parts live
  have ready := ok.2 i live
  refine (pageWith_iff ..).mpr ⟨ready,?_⟩
  rw [Array.toList_extract,List.extract_eq_take_drop,Nat.add_sub_cancel_left,
    order,parts,← len,List.drop_append_length]
  exact List.take_left' ready.length

theorem derive_size (hit : derive? n = some out) : out.size = n :=
  deriveWith_size hit

theorem derive_over (xof : Xof) {n : Nat} (large : capacity < n) :
    deriveWith? xof n = none := by
  rw [deriveWith?,ite_eq_right (Nat.not_le_of_gt large)]

theorem derive_zero (xof : Xof) : deriveWith? xof 0 = some #[] := rfl

end Cryptix.CertiAkita.QuadSetup
