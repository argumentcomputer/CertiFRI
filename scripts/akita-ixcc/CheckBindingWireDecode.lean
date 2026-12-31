import CheckBindingWireRange

/-!
# The executed claims decoder accepts only canonical encodings

The library already proves that the decoder reads back encoded
claims. For the reverse implication, recover every consumed byte
from successful decoding, including both vector length words and
the unreduced words of every canonical Goldilocks element.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimWire

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterBlake Cryptix.CertiBlake2b
open Fp128 (F q)
open ClaimTrace (zero)
open scoped Fin.CommRing

open Cryptix.CertiFRI.P3 (Goldilocks)
open Cryptix.CertiFRI.P3.Wire

private def Exact {α : Type} (parser : Decoder α) (enc : α → List UInt8) : Prop :=
  ∀ bs x rest, parser bs = some (x,rest) → bs = enc x ++ rest

private theorem exact_le (k : ℕ) : Exact (uLE k) (encLE k) := by
  unfold Exact uLE
  induction k with
  | zero =>
    intro bs x rest h
    rw [uLEAux] at h
    cases h
    rfl
  | succ k ih =>
    rintro (_ | ⟨b,bs⟩) x rest h
    · cases h
    rw [uLEAux] at h
    cases e : uLEAux k bs with
    | none => rw [e] at h; cases h
    | some p =>
      obtain ⟨n,r⟩ := p
      rw [e] at h
      cases h
      have low : UInt8.ofNat (b.toNat+256*n) = b := by
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_ofNat']
        have := b.toNat_lt
        omega
      have high : (b.toNat+256*n)/256 = n := by have := b.toNat_lt;omega
      rw [encLE,low,high,ih _ _ _ e,List.cons_append]

private theorem exact_felt : Exact felt encFelt := by
  intro bs x rest h
  rw [felt,bind_apply] at h
  cases e : u64 bs with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨n,r⟩ := p
    rw [e] at h
    dsimp only at h
    cases a : feltOfNat? n with
    | none => rw [a] at h; cases h
    | some g =>
      rw [a] at h
      cases h
      have valid : x.val.toNat = n := by
        unfold feltOfNat? Goldilocks.ofCanonical? at a
        split at a
        · next lt =>
          split at a
          · cases a
            exact Nat.mod_eq_of_lt (lt.trans (by decide : Goldilocks.order < 2^64))
          · cases a
        · cases a
      rw [encFelt,valid]
      exact exact_le 8 bs n _ e

private theorem exact_many {α : Type} {p : Decoder α} {enc : α → List UInt8}
    (single : Exact p enc) (n : ℕ) (acc : Array α) (bs : List UInt8)
    (out : Array α) (rest : List UInt8) (h : manyAux p n acc bs = some (out,rest)) :
    out.size = acc.size + n ∧ encMany enc acc ++ bs = encMany enc out ++ rest := by
  induction n generalizing acc bs with
  | zero =>
    rw [manyAux] at h
    cases h
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [manyAux] at h
    cases e : p bs with
    | none => rw [e] at h; cases h
    | some z =>
      obtain ⟨x,tail⟩ := z
      rw [e] at h
      obtain ⟨sz,eq⟩ := ih (acc.push x) tail h
      rw [Array.size_push] at sz
      refine ⟨by omega,?_⟩
      rw [←eq,single _ _ _ e]
      simp [encMany,List.append_assoc]

private theorem exact_vec {α : Type} {p : Decoder α} {enc : α → List UInt8}
    (single : Exact p enc) : Exact (vec p) (encVec enc) := by
  intro bs out rest h
  rw [vec,bind_apply] at h
  cases e : u64 bs with
  | none => rw [e] at h;cases h
  | some z =>
    obtain ⟨n,tail⟩ := z
    rw [e] at h
    obtain ⟨sz,body⟩ := exact_many single n #[] tail out rest h
    simp only [Array.size_empty,Nat.zero_add] at sz
    simp [encMany] at body
    rw [exact_le 8 bs n tail e,encVec,sz,List.append_assoc,body]
    rfl

theorem encoded_of_decode {b : ByteArray} {cs : ClaimHash.Words}
    (h : decodeClaims b = some cs) : b = encodeClaims cs := by
  unfold decodeClaims Decoder.run Decoder.runList at h
  split at h
  · next data parsed =>
    cases h
    have e := exact_vec (exact_vec exact_felt) _ _ _ parsed
    rw [List.append_nil] at e
    exact byteArray_ext_toList (by rw [e]; simp [encodeClaims,encClaims])
  · cases h

end Ix.Cert.Akita.Binding.QromBridge.ClaimWire
