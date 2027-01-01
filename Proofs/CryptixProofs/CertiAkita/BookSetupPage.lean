import CryptixProofs.CertiAkita.BookSetupSampler
import Cryptix.CertiAkita.Fp128Codec

/-!
# A page of the public fp128 stream

Each page is addressed independently by its index and the fixed setup
seed. The filter accepts a candidate only when its exact 16-byte window
is the little-endian encoding of a canonical scalar. The 64 spare
candidates are part of the same stream.
-/

namespace Cryptix.CertiAkita.BookSetup

open Fp128 (F)

def stream (i : Nat) : ByteArray :=
  Sha3.shake256 (Fp128.pageInput Fp128.seed i) (16 * (4096 + 64))

def candidate (i j : Nat) := Fp128.readScalar? (stream i) (16*j)

def accepted (i : Nat) := (List.range (4096+64)).filterMap (candidate i)

def words (i : Nat) := (accepted i).take 4096

def Full (i : Nat) := 4096 ≤ (accepted i).length

theorem candidate_iff (i j : Nat) (x : F) :
    candidate i j = some x ↔
      (stream i).extract (16*j) (16*j+16) = Fp128.le 16 x.val :=
  Fp128.readScalar?_iff ..

theorem reject_iff (i j : Nat) :
    candidate i j = none ↔
      ∀ x : F, (stream i).extract (16*j) (16*j+16) ≠ Fp128.le 16 x.val := by
  simp only [Option.eq_none_iff_forall_ne_some,ne_eq,candidate_iff]

theorem words_length_iff (i : Nat) : (words i).length = 4096 ↔ Full i := by
  rw [words,List.length_take,Full]
  omega

def finish? (n : Nat) (c : Option (Array F)) : Option (Array F) := do
  let out ← c
  guard (out.size == n)
  return out

theorem finish_iff (n : Nat) (c : Option (Array F)) (xs : Array F) :
    finish? n c = some xs ↔ c = some xs ∧ xs.size = n := by
  constructor
  · intro h
    obtain ⟨out,read,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj eq
    refine ⟨read,?_⟩
    simp only [guard,beq_iff_eq] at ok
    split at ok
    · assumption
    · cases ok
  · rintro ⟨rfl,len⟩
    simp [finish?,guard,len]

private theorem read_loop (bytes : ByteArray) (limit count : Nat) :
    pageFrom? bytes limit count =
      finish? limit (fresh (fun j => Fp128.readScalar? bytes (16*j)) limit count) := by
  rw [fresh_loop]
  rfl

private theorem page_loop (i : Nat) :
    page? i = finish? 4096 (fresh (candidate i) 4096 (4096+64)) :=
  read_loop (stream i) 4096 (4096+64)

private theorem fresh_page (i : Nat) :
    fresh (candidate i) 4096 (4096+64) = some (words i).toArray :=
  (sample (candidate i) 4096 (4096+64) #[] (by decide)).1

theorem counted_page (i : Nat) (out : Array F) :
    counted (candidate i) 4096 (4096+64) out =
      some (out ++ (words i).toArray,(words i).length) :=
  (sample (candidate i) 4096 (4096+64) out (by decide)).2

attribute [local irreducible] words accepted

theorem page_iff (i : Nat) (xs : Array F) :
    page? i = some xs ↔ Full i ∧ xs.toList = words i := by
  rw [page_loop,finish_iff,fresh_page,Option.some.injEq]
  constructor
  · rintro ⟨rfl,h⟩
    rw [List.size_toArray] at h
    exact ⟨(words_length_iff i).mp h,rfl⟩
  · rintro ⟨ok,eq⟩
    exact ⟨Array.toList_inj.mp eq.symm,by
      rw [← Array.length_toList,eq]
      exact (words_length_iff i).mpr ok⟩

theorem page_none_iff (i : Nat) :
    page? i = none ↔ (accepted i).length < 4096 := by
  constructor
  · intro fail
    apply Nat.lt_of_not_ge
    intro enough
    have ok := (page_iff i (words i).toArray).mpr ⟨enough,rfl⟩
    rw [fail] at ok
    contradiction
  · intro few
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro xs h
    exact Nat.not_le_of_lt few ((page_iff ..).mp h).1

end Cryptix.CertiAkita.BookSetup
