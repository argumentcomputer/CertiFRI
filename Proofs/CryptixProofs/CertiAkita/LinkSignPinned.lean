import CryptixProofs.CertiAkita.LinkSignJoint

/-!
# Base and quadratic field bounds for the 704-probe test

The error includes the power-batching term in the actual challenge
field. Here the signs and power challenge are independent and uniform.
These are counting statements, with no transcript or computational
assumption and no identification of a hash output with a uniform draw.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkSign


open Cryptix.CertiFRI.Oracle

abbrev K2 := Fp128.Ext.K

def lift : K →+* K2 := algebraMap K K2

variable {I J : Type} [Fintype I] [Fintype J]

theorem probe_rate_sq (X : I → J → K) (draws : Signs I J) (reports : Fin 704 → ℤ)
    (c d : K2) (wrong : Wrong X draws reports) :
    FractionLE (fun w => mix c (lift ∘ claimed reports) w =
      mix d (lift ∘ observed X draws) w) (704 / (Fp128.q : ℝ)^2) := by
  have card : Fintype.card K2 = Fp128.q^2 := Fp128.Ext.card_K
  simpa only [card,Nat.cast_pow] using probe_extension_rate lift X draws reports c d wrong

variable [DecidableEq I] [DecidableEq J]

theorem joint_rate_fp128 (X : I → J → K) (report : Signs I J → Fin 704 → ℤ)
    (c d : Signs I J → K) :
    FractionLE (fun u : Signs I J × K =>
      Bad X ∧ (∀ i, (report u.1 i).natAbs ≤ 2^83) ∧
      mix (c u.1) (claimed (report u.1)) u.2 = mix (d u.1) (observed X u.1) u.2)
      (1/2^290 + 704 / (Fp128.q : ℝ)) := by
  have h := joint_rate (RingHom.id K) X report c d
  have card : Fintype.card K = Fp128.q := ZMod.card _
  rw [card] at h
  exact h

theorem joint_rate_fp128_sq (X : I → J → K) (report : Signs I J → Fin 704 → ℤ)
    (c d : Signs I J → K2) :
    FractionLE (Miss lift X report c d) (1/2^290 + 704 / (Fp128.q : ℝ)^2) := by
  have card : Fintype.card K2 = Fp128.q^2 := Fp128.Ext.card_K
  simpa only [card,Nat.cast_pow] using joint_rate lift X report c d

end Cryptix.CertiAkita.LinkSign
