import Cryptix.CertiAkita.QuadSetup

/-!
# Exact per-page acceptance

The filter keeps every consecutive canonical 16-byte little-endian
word until the requested length is reached. All rejection decisions
refer to actual byte slices of the supplied XOF response.
-/

namespace Cryptix.CertiAkita.QuadSetup

open QuadField (p F)


def words (xof : Xof) (i n : Nat) : List F :=
  (accepted (stream xof i n) n).take n

def Ready (xof : Xof) (i n : Nat) : Prop :=
  i < 2^64 ∧ n ≤ pageSize ∧ (stream xof i n).size = byteCount n ∧
    n ≤ (accepted (stream xof i n) n).length

def rejections (bytes : ByteArray) (n : Nat) :=
  (List.range (n+spare)).countP fun j => ¬ (candidate bytes j).isSome

theorem candidate_iff (bytes : ByteArray) (j : Nat) (x : F) :
    candidate bytes j = some x ↔
      bytes.extract (16*j) (16*j+16) = Fp128.le 16 x.val :=
  Fp128.readBounded_iff (by decide) _ _ _

theorem reject_iff (bytes : ByteArray) (j : Nat) :
    candidate bytes j = none ↔
      ∀ x : F, bytes.extract (16*j) (16*j+16) ≠ Fp128.le 16 x.val := by
  simp only [Option.eq_none_iff_forall_ne_some,ne_eq,candidate_iff]

theorem budget_iff (bytes : ByteArray) (n : Nat) :
    n ≤ (accepted bytes n).length ↔ rejections bytes n ≤ spare := by
  have both := List.length_eq_countP_add_countP
    (fun j => (candidate bytes j).isSome) (l := List.range (n+spare))
  rw [List.length_range] at both
  rw [accepted,List.length_filterMap_eq_countP,rejections]
  omega

theorem sample_iff (bytes : ByteArray) (n : Nat) (xs : Array F) :
    sample? bytes n = some xs ↔
      bytes.size = byteCount n ∧ n ≤ (accepted bytes n).length ∧
      xs.toList = (accepted bytes n).take n := by
  rw [sample?]
  split
  · rename_i len
    dsimp only
    split
    · rename_i enough
      rw [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨len,enough,List.toList_toArray⟩
      · intro h
        exact Array.toList_inj.mp (List.toList_toArray.trans h.2.2.symm)
    · rename_i few
      exact iff_of_false (by simp) (fun h => few h.2.1)
  · rename_i wrong
    exact iff_of_false (by simp) (fun h => wrong h.1)

variable {xof : Xof} {i n : Nat} {xs : Array F}

theorem pageWith_iff (xof : Xof) (i n : Nat) (xs : Array F) :
    pageWith? xof i n = some xs ↔ Ready xof i n ∧ xs.toList = words xof i n := by
  rw [pageWith?]
  split
  · rename_i ok
    rw [sample_iff]
    exact ⟨fun h => ⟨⟨ok.1,ok.2,h.1,h.2.1⟩,h.2.2⟩,
      fun h => ⟨h.1.2.2.1,h.1.2.2.2,h.2⟩⟩
  · rename_i invalid
    exact iff_of_false (by simp) (fun h => invalid ⟨h.1.1,h.1.2.1⟩)

theorem Ready.length (ok : Ready xof i n) : (words xof i n).length = n := by
  rw [words,List.length_take,Nat.min_eq_left ok.2.2.2]

theorem Ready.page (ok : Ready xof i n) :
    pageWith? xof i n = some (words xof i n).toArray :=
  (pageWith_iff ..).mpr ⟨ok,List.toList_toArray⟩

theorem pageWith_size (h : pageWith? xof i n = some xs) : xs.size = n := by
  obtain ⟨ok,same⟩ := (pageWith_iff ..).mp h
  rw [← Array.length_toList,same,ok.length]

theorem page_size (h : page? i = some xs) : xs.size = 4096 :=
  pageWith_size h

theorem pageWith_none (xof : Xof) (i n : Nat) :
    pageWith? xof i n = none ↔ ¬ Ready xof i n := by
  constructor
  · intro fail ok
    rw [ok.page] at fail
    contradiction
  · intro fail
    exact Option.eq_none_iff_forall_ne_some.mpr fun _ h => fail ((pageWith_iff ..).mp h).1

end Cryptix.CertiAkita.QuadSetup
