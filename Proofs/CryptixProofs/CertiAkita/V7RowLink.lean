import CryptixProofs.CertiAkita.V7RowLinkRead

/-!
# Coverage of all commitments consulted by a recorded test

Each of the input roots belongs to the list extracted from a single
earlier parent. Each folding root occurs in its own commitment input.
The witness for membership is retained even if different positions
refer to the same root.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RowLink

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open DrawPins (Header Shard)
open WireHash (Table)
open Physical (Key)
open PrefixChain (Parent parent x₁ x₂ x₃ x₄)
open Recovery (Witness target)

variable {sys : System5} {extra : ℕ} {vk : Digest64} {b : BatchBounds}
  {outside : Table}

theorem initial {hdr : Header} {π : Shard} {one two three four five six : Parent sys extra}
    (a : hdr.stage1Commit ∈ refs sys extra vk one)
    (b : π.stage2Commit ∈ refs sys extra vk four)
    (c : π.quotientCommit ∈ refs sys extra vk five) :
    [hdr.stage1Commit,π.stage2Commit,π.quotientCommit] ++
        (Profile.capped sys).preprocessedCommit.toList ⊆
      [six,five,four,three,two,one].flatMap (refs sys extra vk) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact List.mem_flatMap.mpr ⟨one,by simp,a⟩
    · exact List.mem_flatMap.mpr ⟨four,by simp,b⟩
    · exact List.mem_flatMap.mpr ⟨five,by simp,c⟩
  · exact List.mem_flatMap.mpr ⟨one,by simp,fixed h⟩

theorem tensor {G : Recovery.Wide.Side sys extra}
    (u : Recovery.Wide.Witness sys extra b vk outside G) :
    RowLocal.history (Profile.capped sys) u.hdr u.π 0 ⊆
      u.log.flatMap (refs sys extra vk) := by
  rw [RowLocal.history,List.take_zero,List.append_nil,Recovery.Wide.Witness.log]
  refine initial ?_ ?_ ?_
  · exact first u.conditions.fixed u.loaded.valid u.hh u.loaded.toReady.first
  · exact second (u.loaded.fourth_key (by decide) (by decide))
  · exact quotient u.fifth

variable {k : Fin 33} {G : PrefixChain.Side sys extra (target k)}
  (u : Witness sys extra b vk outside k G)

theorem head :
    [u.hdr.stage1Commit,u.π.stage2Commit,u.π.quotientCommit] ++
        (Profile.capped sys).preprocessedCommit.toList ⊆ u.head.flatMap (refs sys extra vk) := by
  rw [Witness.head]
  refine initial ?_ ?_ ?_
  · exact first u.fixed u.load.valid u.load.head u.load.toReady.first
  · exact second (u.load.fourth_key Witness.ne2 Witness.ne3)
  · exact quotient u.fifth

theorem entries {i : ℕ} (hi : i < k.val) : u.entry i ∈ u.entries k.val := by
  rw [Witness.entries,List.mem_reverse]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem covered {n : ℕ} {ms : List (Parent sys extra)} (bound : n ≤ 33)
    (common : u.head ⊆ ms) (body : ∀ i < n, u.entry i ∈ ms) :
    RowLocal.history (Profile.capped sys) u.hdr u.π n ⊆ ms.flatMap (refs sys extra vk) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨m,hm,ref⟩ := List.mem_flatMap.mp (head u h)
    exact List.mem_flatMap.mpr ⟨m,common hm,ref⟩
  · obtain ⟨i,hi,eq⟩ := List.mem_take_iff_getElem.mp h
    have lt : i < n := hi.trans_le (Nat.min_le_left _ _)
    have len := hi.trans_le (Nat.min_le_right _ _)
    rw [Array.length_toList] at len
    refine List.mem_flatMap.mpr ⟨u.entry i,body i lt,?_⟩
    have small : i ≤ 32 := by omega
    have cm := commitment (vk := vk) small (u.at_index small)
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem len,Option.getD_some] at cm
    rw [←eq,Array.getElem_toList]
    exact cm

theorem terminal :
    RowLocal.history (Profile.capped sys) u.hdr u.π k.val ⊆
      u.log.flatMap (refs sys extra vk) := by
  refine covered u (by omega) ?_ ?_
  · intro m hm
    exact List.mem_cons_of_mem _ (List.mem_append_right _ hm)
  · intro i hi
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (entries u hi))

theorem fold :
    RowLocal.history (Profile.capped sys) u.hdr u.π (k.val+1) ⊆
      u.foldLog.flatMap (refs sys extra vk) := by
  refine covered u (by omega) ?_ ?_
  · intro m hm
    exact List.mem_cons_of_mem _ (List.mem_append_right _ hm)
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (entries u lt))
    · exact List.mem_cons_self ..

end Cryptix.CertiAkita.V7.RowLink
