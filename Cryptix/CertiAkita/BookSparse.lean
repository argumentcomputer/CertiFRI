import Cryptix.CertiAkita.BookSparseChallenge

/-!
# Decode fp128_dense single-claim root challenge groups

These three pinned rows use subring coefficient packing with unfiltered
challenges. There is no acceptance predicate on operator norms at this
site. Every correctly sized tape decodes to a vector of the fixed count.
The results concern deterministic codec behavior. They assume no law
for the byte source and assert no lattice hardness or QROM bound.
-/

namespace Cryptix.CertiAkita.BookSparse

def decode? (n : Nat) (bytes : ByteArray) : Option (Array Challenge) :=
  if n = 30 ∧ bytes.size = 16512 then
    some (Array.ofFn (n := 1024) fun i => candidate30 bytes i.val)
  else if n = 28 ∧ bytes.size = 8192 then
    some (Array.ofFn (n := 512) fun i => candidate28 bytes i.val)
  else if n = 32 ∧ bytes.size = 33024 then
    some (Array.ofFn (n := 2048) fun i => candidate30 bytes i.val)
  else none

theorem accepted (n : Nat) (bytes : ByteArray) :
    (decode? n bytes).isSome = true ↔
      (n = 30 ∧ bytes.size = 16512) ∨ (n = 28 ∧ bytes.size = 8192) ∨
        (n = 32 ∧ bytes.size = 33024) := by
  unfold decode?
  split
  · next h => exact ⟨fun _ => Or.inl h,fun _ => rfl⟩
  · next h =>
    split
    · next e => exact ⟨fun _ => Or.inr (Or.inl e),fun _ => rfl⟩
    · next e =>
      split
      · next f => exact ⟨fun _ => Or.inr (Or.inr f),fun _ => rfl⟩
      · next f =>
        constructor
        · intro impossible
          contradiction
        · rintro (a | a | a)
          · exact (h a).elim
          · exact (e a).elim
          · exact (f a).elim

theorem valid_array {g : Geometry} (f : Nat → Challenge)
    (hf : ∀ i, (f i).Valid g) {cs : Array Challenge}
    (ok : some (Array.ofFn (n := g.count) fun i => f i.val) = some cs) :
    cs.size = g.count ∧ ∀ i (h : i < cs.size), (cs[i]'h).Valid g := by
  rw [← Option.some.inj ok]
  refine ⟨Array.size_ofFn,?_⟩
  intro i hi
  rw [Array.getElem_ofFn]
  exact hf _

theorem decode_spec {n : Nat} {bytes : ByteArray} {cs : Array Challenge}
    (ok : decode? n bytes = some cs) :
    ∃ g, geometry? n = some g ∧ bytes.size = g.tapeBytes ∧ cs.size = g.count ∧
      ∀ i (h : i < cs.size), (cs[i]'h).Valid g := by
  unfold decode? at ok
  split at ok
  · next h =>
    exact ⟨nv30,by simp [geometry?,h.1],h.2,
      valid_array (candidate30 bytes) (candidate30_valid bytes) ok⟩
  · split at ok
    · next h =>
      exact ⟨nv28,by simp [geometry?,h.1],h.2,
        valid_array (candidate28 bytes) (candidate28_valid bytes) ok⟩
    · split at ok
      · next h =>
        exact ⟨nv32,by simp [geometry?,h.1],h.2,
          valid_array (candidate30 bytes) (candidate32_valid bytes) ok⟩
      · contradiction

end Cryptix.CertiAkita.BookSparse
