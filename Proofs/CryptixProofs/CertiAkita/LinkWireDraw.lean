import CryptixProofs.CertiAkita.LinkWireRead

/-!
# Rejection draws and sign bit order

Every successful sampler selects the first canonical candidate,
with a strict budget of sixteen trials. A row of the sign matrix
contains the low 704 bits of two consecutive indexed hash inputs.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkWire

open Cryptix.CertiFRI.P3 (Digest64 Goldilocks)
open Fp128 (F readScalar? le)
open WideAir (hashParts)


def Earliest {A : Type} (f : ℕ → Option A) (v : A) : Prop :=
  ∃ trial, trial < 16 ∧ f trial = some v ∧ ∀ k, k < trial → f k = none

theorem earliest {A : Type} {f : ℕ → Option A} {v : A}
    (h : (List.range 16).findSome? f = some v) : Earliest f v := by
  obtain ⟨pre,trial,post,splitAt,hit,skip⟩ := List.findSome?_eq_some_iff.mp h
  have len := congrArg List.length splitAt
  rw [List.length_range,List.length_append,List.length_cons] at len
  have get (i : ℕ) (hi : i < 16) : (List.range 16)[i]? = some i := by
    rw [List.getElem?_eq_getElem (by rwa [List.length_range]),List.getElem_range]
  have atTrial := get pre.length (by omega)
  rw [splitAt,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at atTrial
  have eq : trial = pre.length := Option.some.inj atTrial
  refine ⟨trial,by omega,hit,?_⟩
  intro k hk
  have atEarlier := get k (by omega)
  rw [splitAt,List.getElem?_append_left (by omega)] at atEarlier
  exact skip k (List.mem_of_getElem? atEarlier)

def goldTrial (seed : Digest64) (idx trial : ℕ) : Option Goldilocks :=
  let d := hashParts "IX.Akita.LGold01" [seed.toBytes,le 4 idx,le 4 trial]
  Goldilocks.ofCanonical? d.w0

def fieldTrial (state : Digest64) (idx trial : ℕ) : Option F :=
  let d := hashParts "IX.Akita.LDraw01" [state.toBytes,le 4 idx,le 4 trial]
  readScalar? d.toBytes 0

theorem gold_first {seed : Digest64} {idx : ℕ} {v : Goldilocks}
    (h : gold? seed idx = some v) : Earliest (goldTrial seed idx) v :=
  earliest h

theorem draw_first {state : Digest64} {idx : ℕ} {v : F}
    (h : draw? state idx = some v) : Earliest (fieldTrial state idx) v :=
  earliest h

theorem signBytes_size (seed : Digest64) {side index : ℕ}
    (valid : side < 2 ∧ index < 2^32) :
    (signBytes seed side index).size = 88 := by
  simp only [signBytes,ite_eq_left valid,ByteArray.size_append,ByteArray.size_extract,
    Digest64.toBytes_size]
  decide

theorem sign_at (seed : Digest64) {side index probe : ℕ}
    (valid : side < 2 ∧ index < 2^32) (hi : probe < 704) :
    sign? seed side index probe =
      some (((signBytes seed side index)[probe/8]'(by
        rw [signBytes_size seed valid]; omega)).toNat.testBit (probe%8)) := by
  rw [sign?,getElem?_pos _ _ (by rw [signBytes_size seed valid]; omega)]
  rfl

end Cryptix.CertiAkita.LinkWire
