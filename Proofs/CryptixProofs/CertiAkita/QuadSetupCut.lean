import CryptixProofs.CertiAkita.QuadSetupOrder
import CryptixProofs.CertiAkita.QuadSetupShake

/-!
# Accepted prefixes within a page

Increasing a request by k fields extends the candidate window by
exactly k slots. At most k extra acceptances can occur. Thus if a
larger request succeeds, every shorter cut already contains enough
canonical words in its own smaller rejection budget.
-/

namespace Cryptix.CertiAkita.QuadSetup

open QuadField (p F)


variable {xof : Xof} {i j m n : Nat}

theorem Coherent.stream_prefix (h : Coherent xof) (i : Nat) (le : m ≤ n) :
    (stream xof i n).extract 0 (byteCount m) = stream xof i m :=
  h _ _ _ (Nat.mul_le_mul_left 16 (Nat.add_le_add_right le spare))

theorem Coherent.read_same (h : Coherent xof) (i : Nat) (le : m ≤ n)
    (live : j < m + spare) :
    candidate (stream xof i m) j = candidate (stream xof i n) j := by
  apply Option.ext
  intro x
  have fit : 16*j+16 ≤ byteCount m := by unfold byteCount; omega
  rw [candidate_iff,candidate_iff,← h.stream_prefix i le,ByteArray.extract_extract,
    Nat.zero_add,Nat.zero_add,Nat.min_eq_left fit]

private theorem same_filter {A : Type} (ks : List Nat) (f g : Nat → Option A)
    (eq : ∀ k ∈ ks, f k = g k) : ks.filterMap f = ks.filterMap g := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp eq
    rw [List.filterMap_cons,List.filterMap_cons,first,ih rest]

theorem Coherent.accepted_prefix (h : Coherent xof) (i : Nat) (le : m ≤ n) :
    ∃ tail, accepted (stream xof i n) n = accepted (stream xof i m) m ++ tail ∧
      tail.length ≤ n-m := by
  let extra := (List.range (n-m)).map (m+spare+·)
  have split : List.range (n+spare) = List.range (m+spare) ++ extra := by
    rw [show n+spare = (m+spare)+(n-m) by omega,List.range_add]
  refine ⟨extra.filterMap (candidate (stream xof i n)),?_,?_⟩
  · rw [accepted,accepted,split,List.filterMap_append]
    rw [same_filter (List.range (m+spare)) (candidate (stream xof i n))
        (candidate (stream xof i m)) (fun j mem => (h.read_same i le (List.mem_range.mp mem)).symm)]
  · have size : extra.length = n-m := by simp [extra]
    exact Nat.le_trans (List.length_filterMap_le _ extra) (Nat.le_of_eq size)

theorem Ready.prefix (ok : Ready xof i n) (h : Coherent xof) (le : m ≤ n) :
    Ready xof i m ∧ (words xof i n).take m = words xof i m := by
  obtain ⟨tail,append,size⟩ := h.accepted_prefix i le
  have enough := ok.2.2.2
  rw [append,List.length_append] at enough
  have valid : m ≤ (accepted (stream xof i m) m).length := by omega
  have width : byteCount m ≤ byteCount n :=
    Nat.mul_le_mul_left 16 (Nat.add_le_add_right le spare)
  refine ⟨⟨ok.1,Nat.le_trans le ok.2.1,?_,valid⟩,?_⟩
  · rw [← h.stream_prefix i le,ByteArray.size_extract,ok.2.2.1,Nat.min_eq_left width,
      Nat.sub_zero]
  · rw [words,words,List.take_take,Nat.min_eq_left le,append,List.take_append_of_le_length valid]

theorem width_mono (i : Nat) (le : m ≤ n) : width m i ≤ width n i := by
  unfold width
  omega

theorem Complete.prefix (ok : Complete xof n) (h : Coherent xof) (le : m ≤ n) :
    Complete xof m := by
  refine ⟨Nat.le_trans le ok.1,?_⟩
  intro i live
  have previous := (live_iff n i).mpr (Nat.lt_of_lt_of_le ((live_iff m i).mp live) le)
  exact ((ok.2 i previous).prefix h (width_mono i le)).1

end Cryptix.CertiAkita.QuadSetup
