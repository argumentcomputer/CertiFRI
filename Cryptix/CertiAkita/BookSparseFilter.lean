import Cryptix.CertiAkita.BookSparseNorm

/-!
# D64 selective-L2 draw

For a filtered draw every candidate gets 42 sign bits and 89 rank
bits. The decoder skips out-of-range ranks and candidates outside
the strict fixed-point predicate. It returns the first requested
number in tape order and fails if the entire pool is insufficient.
The last word's spare bits play no role in this decision.
-/

namespace Cryptix.CertiAkita.BookSparse

def poolBytes (pool : Nat) := ((pool*131+63)/64)*8

def slot131 (bs : ByteArray) (i : Nat) : Nat :=
  let bit := 131*i
  let off := bit % 8
  let raw := Fp128.Sparse.word bs (bit/8) ((off+138)/8)
  (raw >>> off) % 2^131

theorem fits131 {pool i : Nat} (hi : i < pool) :
    (131*i)/8 + (131*i%8+138)/8 ≤ poolBytes pool := by
  unfold poolBytes
  omega

def accept131? (x : Nat) : Option Challenge :=
  if x / 2^42 < Mixed.rankSpace 11 then
    if strict64 (candidate131 x) then some (candidate131 x) else none
  else none

theorem accept131_iff (x : Nat) (c : Challenge) :
    accept131? x = some c ↔
      x / 2^42 < Mixed.rankSpace 11 ∧ candidate131 x = c ∧ strict64 c = true := by
  constructor
  · intro h
    unfold accept131? at h
    split at h
    · next hr =>
      split at h
      · next ha =>
        have he := Option.some.inj h
        exact ⟨hr,he,he ▸ ha⟩
      · contradiction
    · contradiction
  · rintro ⟨hr,rfl,ha⟩
    simp [accept131?,hr,ha]

/-- The unoptimized specification enumerates the complete pool. -/
def survivors (read : Nat → Option Challenge) : Nat → Nat → List Challenge
  | 0,_ => []
  | k+1,i =>
    match read i with
    | none => survivors read k (i+1)
    | some c => c :: survivors read k (i+1)

/-- The executable stops once enough accepted challenges are present. -/
def collect? (read : Nat → Option Challenge) : Nat → Nat → Nat → Option (List Challenge)
  | _,0,_ => some []
  | 0,_+1,_ => none
  | k+1,w+1,i =>
    match read i with
    | none => collect? read k (w+1) (i+1)
    | some c => (collect? read k w (i+1)).map (c :: ·)

theorem collect_spec (read : Nat → Option Challenge) (pool w i : Nat) :
    collect? read pool w i =
      let xs := survivors read pool i
      if w ≤ xs.length then some (xs.take w) else none := by
  induction pool generalizing w i with
  | zero => cases w <;> simp [collect?,survivors]
  | succ k ih =>
    cases w with
    | zero => simp [collect?]
    | succ w =>
      cases h : read i with
      | none => simp [collect?,survivors,h,ih]
      | some c =>
        simp only [collect?,survivors,h,ih,List.length_cons,Nat.succ_le_succ_iff,
          List.take_succ_cons]
        split <;> rfl

def filtered? (bytes : ByteArray) (pool count : Nat) : Option (Array Challenge) :=
  if bytes.size = poolBytes pool then
    (collect? (fun i => accept131? (slot131 bytes i)) pool count 0).map List.toArray
  else none

theorem filtered_spec (bytes : ByteArray) (pool count : Nat) :
    filtered? bytes pool count =
      let xs := survivors (fun i => accept131? (slot131 bytes i)) pool 0
      if bytes.size = poolBytes pool ∧ count ≤ xs.length then some (xs.take count).toArray
      else none := by
  simp only [filtered?,collect_spec]
  by_cases h : bytes.size = poolBytes pool
  · simp only [ite_eq_left h, and_iff_right h]
    split <;> rfl
  · simp [h]

end Cryptix.CertiAkita.BookSparse
