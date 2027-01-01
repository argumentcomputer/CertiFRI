import CryptixProofs.CertiAkita.LinkCoinSignsBits

/-!
# Uniform projection onto 704 sign pairs

The projection first expands each complete digest, then takes distinct
coordinates and orders them by probe. Discarded high-axis positions
and unused bits in each second digest remain free. The counting result
concerns a uniformly sampled row and a fixed matrix.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiFRI.Oracle

private abbrev Position := Fin 262144 × Bit
private abbrev Request (n : ℕ) := Fin 704 × Bool × Fin n

private def allBits (v : SignRow) (p : Position) : Bool := unpackBits (v p.1) p.2

private theorem allBits_balanced : Balanced allBits :=
  (Balanced.of_equiv (Equiv.curry (Fin 262144) Bit Bool).symm).comp
    (Balanced.postcomp (ι := Fin 262144) unpackBits_balanced)

private def location {n : ℕ} (size : n ≤ 65536) (x : Request n) : Position :=
  (signIndex x.2.1 (Fin.castLE size x.2.2) (block x.1),within x.1)

private theorem location_injective {n : ℕ} (size : n ≤ 65536) :
    Function.Injective (location size) := by
  rintro ⟨k,s,i⟩ ⟨l,t,j⟩ h
  simp only [location,Prod.mk.injEq] at h
  obtain ⟨side,index,digest⟩ := signIndex_inj h.1
  have same := probe_inj digest h.2
  have axis := Fin.castLE_injective size index
  subst l t j
  rfl

private def regroup (n : ℕ) :
    (Request n → Bool) ≃ LinkSign.Signs (Fin n) (Fin n) where
  toFun f k := (fun i => f (k,false,i),fun i => f (k,true,i))
  invFun f p := if p.2.1 then (f p.1).2 p.2.2 else (f p.1).1 p.2.2
  left_inv f := by
    funext x
    rcases x with ⟨k,s,i⟩
    cases s <;> rfl
  right_inv f := by
    funext k
    rfl

theorem signs_balanced {n : ℕ} (size : n ≤ 65536) : Balanced (signs size) := by
  have project : Balanced (fun f : Position → Bool => f ∘ location size) :=
    Balanced.precomp_injective (location_injective size)
  exact (Balanced.of_equiv (regroup n)).comp (project.comp allBits_balanced)

theorem sign_rate {n : ℕ} (size : n ≤ 65536) (X : Fin n → Fin n → LinkSign.K) :
    FractionLE (fun v : SignRow => LinkSign.Bad X ∧
      ∀ j, LinkSign.Good X (signs size v j)) (1/2^290) :=
  FractionLE.comap (signs_balanced size) (LinkSign.false_accept_704 X)

end Cryptix.CertiAkita.LinkCoin
