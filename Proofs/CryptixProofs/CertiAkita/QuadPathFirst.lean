import CryptixProofs.CertiAkita.QuadPathPostView
import CryptixProofs.CertiAkita.LinkCoinSelect

/-!
# First challenge row of the quadratic link

The start address is shared with the original link. Only the seed
field of the selected packet occurs in this bound. The projection
supplies a well-sized tail for the earlier input type, without making
any equality claim for the subsequent binding or step addresses.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)
open LinkDigest (Seed Space)
open Qrom (Prover probability xor)
open Qrom.Chain (price)
open scoped Classical

private def asLink (p : Input) : LinkPath.Input where
  seed := p.seed
  reports := p.reports.extract 0 17904
  size := by
    rw [ByteArray.size_extract]
    have := p.size
    omega
  coeffs _ := (0,0)

private theorem asLink_seed (p : Input) : (asLink p).seed = p.seed := rfl

private theorem asLink_d0 (p : Input) (H : LinkPath.Hash) :
    LinkCoin.d0 H (asLink p) = d0 H p := rfl

theorem first_bound {k : ℕ} {W : Type} [Fintype W]
    (s : LinkCoin.Stream k) (test : Seed → Qrom.Chain.Row k → Prop) (pick : W → Input)
    (C : Prover Space Digest64 W) (Q : ℕ) {ε : ℝ}
    (pos : 0 ≤ ε) (rare : ∀ a, FractionLE (test a) ε) :
    probability C xor Q (fun w H => test (pick w).seed (s.view H (d0 H (pick w)))) ≤
      price Q 2 ε := by
  have bound := LinkCoin.first_bound s test (asLink ∘ pick) C Q pos rare
  simpa only [Function.comp_apply,asLink_seed,asLink_d0] using bound

end Cryptix.CertiAkita.QuadPath
