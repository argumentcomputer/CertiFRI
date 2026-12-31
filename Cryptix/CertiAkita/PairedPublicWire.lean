import Cryptix.CertiAkita.PairedPublicKey

/-!
# Public AFQ2 envelope

The local APQ2 header precedes the 64-byte claim and 256-byte
commitment. The remainder is the unchanged AFQ2 input. Enforce the
exclusive decimal byte ceiling before any field decoding or slicing.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.Public

open Cryptix.CertiBlake2b

def header := "APQ2".toUTF8

theorem header_size : header.size = 4 := by decide +kernel

theorem separate : header ≠ Paired.header ∧ header ≠ FirstFold.header := by decide +kernel

def readCommitment? (b : ByteArray) : Option Commitment :=
  if b.size != 256 then none else
  if h : ∀ i : Fin 16, (Fp128.readScalar? b (16*i.val)).isSome = true then
    let cm := Vector.ofFn (fun i => (Fp128.readScalar? b (16*i.val)).get (h i))
    if Fp128.encode cm = b then some cm else none
  else none

theorem read_commitment_iff (b : ByteArray) (cm : Commitment) :
    readCommitment? b = some cm ↔ Fp128.encode cm = b := by
  constructor
  · unfold readCommitment?
    split
    · intro impossible;cases impossible
    split
    · dsimp only
      split
      · intro eq;cases eq;assumption
      · intro impossible;cases impossible
    · intro impossible;cases impossible
  · rintro rfl
    have h (i : Fin 16) : (Fp128.readScalar? (Fp128.encode cm) (16*i.val)).isSome = true := by
      rw [Fp128.readScalar?_encode];rfl
    have same : Vector.ofFn (fun i => (Fp128.readScalar? (Fp128.encode cm) (16*i.val)).get
        (h i)) = cm := by
      apply Vector.ext
      intro i hi
      let j : Fin 16 := ⟨i,hi⟩
      change (Vector.ofFn _).get j = cm.get j
      rw [Fp128.get_ofFn]
      simp [Fp128.readScalar?_encode]
    simp only [readCommitment?,Fp128.encode_size,ne_eq,bne_iff_ne,
      not_true_eq_false,ite_false,dite_eq_left h,same,ite_true]

private theorem split (b : ByteArray) (n : Nat) :
    b.extract 0 n ++ b.extract n b.size = b := by
  rw [ByteArray.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
    ByteArray.extract_zero_max_size]

def readScope? (b : ByteArray) : Option Statement := do
  let claim ← Digest64.ofBytes? (b.extract 0 64)
  let cm ← readCommitment? (b.extract 64 b.size)
  return ⟨claim,cm⟩

theorem scope_iff (b : ByteArray) (st : Statement) :
    readScope? b = some st ↔ scopeBytes st = b := by
  constructor
  · intro h
    unfold readScope? at h
    obtain ⟨claim,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cm,hm,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [scopeBytes]
    dsimp only
    rw [← (Digest64.ofBytes?_some_iff ..).mp hc,(read_commitment_iff ..).mp hm,split]
  · rintro rfl
    unfold readScope? scopeBytes
    have cut := st.claim.toBytes_size.symm
    simp only [ByteArray.extract_append_eq_left cut,
      ByteArray.extract_append_eq_right cut ByteArray.size_append,
      Digest64.ofBytes?_toBytes,(read_commitment_iff _ st.cm).mpr rfl,
      bind,Option.bind_some,pure]

def encode (st : Statement) (b : ByteArray) := header ++ (scopeBytes st ++ b)

def parse? (bs : ByteArray) : Option (Statement × ByteArray) := do
  if bs.size ≥ 100000 then return ← none
  if bs.extract 0 4 != header then return ← none
  let rest := bs.extract 4 bs.size
  let st ← readScope? (rest.extract 0 320)
  return (st,rest.extract 320 rest.size)

theorem encoded_size (st : Statement) (b : ByteArray) :
    (encode st b).size = 324 + b.size := by
  rw [encode,ByteArray.size_append,ByteArray.size_append,header_size,scope_size]
  omega

theorem parse_iff (bs : ByteArray) (st : Statement) (b : ByteArray) :
    parse? bs = some (st,b) ↔ bs.size < 100000 ∧ encode st b = bs := by
  constructor
  · intro h
    unfold parse? at h
    split at h
    · cases h
    next size =>
      split at h
      · cases h
      next hdr =>
        have head := Decidable.byContradiction (show ¬bs.extract 0 4 ≠ header by
          simpa only [bne_iff_ne] using hdr)
        obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        refine ⟨Nat.lt_of_not_ge size,?_⟩
        rw [encode,(scope_iff ..).mp hx,split,←head,split]
  · rintro ⟨size,rfl⟩
    have cut := header_size.symm
    have cut' := (scope_size st).symm
    have short : ¬(header ++ (scopeBytes st ++ b)).size ≥ 100000 := Nat.not_le_of_lt size
    simp only [parse?,encode,short,ite_false,ByteArray.extract_append_eq_left cut,
      bne_iff_ne,ne_eq,not_true_eq_false,ByteArray.extract_append_eq_right cut ByteArray.size_append,
      ByteArray.extract_append_eq_left cut',ByteArray.extract_append_eq_right cut' ByteArray.size_append,
      (scope_iff _ st).mpr rfl,bind,Option.bind_some,pure]

end Cryptix.CertiAkita.OuterAir.Paired.Public
