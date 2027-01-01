import CryptixProofs.CertiAkita.LinkBitsMarginal
import CryptixProofs.CertiAkita.LinkBitsWeighted
import CryptixProofs.CertiAkita.BookScanWeightsTable

/-!
# The byte-table evaluation of the public link kernel

An axis at a Boolean equality table gives the prescribed five linear
forms. The final kernel evaluation is a double sum over the public
weight once the two sign histograms satisfy their own specifications.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkKernel

open Cryptix.CertiFRI.P3 (Digest64 GoldilocksExt5 Fp5Model)
open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K)

theorem marginal_eqs {seed : Digest64} {side n : ℕ} {r : F} {point : Array F}
    {axis : Array GoldilocksExt5} (dim : axis.size = n) (cube : 2^point.size = n) :
    Coefficients (marginal seed side (byteValues r) (BookScan.eqs point) axis)
      (fun i : Fin n => BookRhs.basis point i.val)
      (fun i : Fin n => (axis.getD i.val GoldilocksExt5.zero).toModel) (scalar r) := by
  refine marginal_coeffs dim ?_ (fun _ => rfl)
  intro i
  exact BookScan.Model.scalar_eqs point i.val (by rw [cube]; exact i.isLt)

variable {I J : Type} [Fintype I] [Fintype J]

theorem weighted_public {s w : F} {r : K} {l h : Partial} {u : I → K} {v : J → K}
    {A : I → Fp5Model} {B : J → Fp5Model} {draws : LinkSign.Signs I J}
    (cl : Coefficients l u A r) (ch : Coefficients h v B r)
    (sl : Signs l u (fun k => (draws k).1)) (sh : Signs h v (fun k => (draws k).2)) :
    scalar (weighted s w l h) =
      ∑ i, ∑ j, u i * v j *
        LinkCombined.publicWeight A B draws r (scalar s) (scalar w) i j :=
  (weighted_eq (s := s) (w := w) (draws := draws) cl ch sl sh).trans
    (LinkCombined.contract_eq ..)

end Cryptix.CertiAkita.LinkKernel
