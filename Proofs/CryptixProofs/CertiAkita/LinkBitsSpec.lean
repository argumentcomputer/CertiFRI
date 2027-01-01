import CryptixProofs.CertiAkita.LinkBitsState
import CryptixProofs.CertiAkita.LinkCombinedMarginal

/-!
# Public marginal obligations

The limb evaluations and sign probes use the same vector of fp128
equality weights. Their exact shapes exclude all default reads in the
final contraction.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkKernel

open Cryptix.CertiFRI.P3 (Fp5Model)
open Fp128.Ext (scalar)
open LinkLift (K)

variable {I : Type} [Fintype I]

def Coefficients (p : Partial) (z : I → K) (A : I → Fp5Model) (r : K) : Prop :=
  p.coeffs.size = 5 ∧ ∀ a : Fin 5,
    scalar (p.coeffs.getD a.val 0) = LinkCombined.linear z A r a

def Signs (p : Partial) (z : I → K) (d : Fin 704 → I → Bool) : Prop :=
  p.signs.size = 704 ∧ ∀ k : Fin 704,
    scalar (p.signs.getD k.val 0) = LinkCombined.signAxis z d k

end Cryptix.CertiAkita.LinkKernel
