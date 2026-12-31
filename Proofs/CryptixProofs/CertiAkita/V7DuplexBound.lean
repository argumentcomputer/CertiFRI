import CryptixProofs.CertiAkita.V7DuplexPack
import CryptixProofs.CertiAkita.V7DuplexRecode
import CryptixProofs.CertiAkita.V7Scalar

/-!
# Pinned batch bound for the consecutive-word layout

Allow a field count chosen separately at each logical key before
the experiment. One physical indexed call is simulated by one whole
bank call and then two calls for the key-dependent permutation. The
logical verifier cost is unchanged. Distinct logical keys still have
independent uniform banks. This theorem does not model address sharing
between distinct sponge keys in a byte-level implementation.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7Duplex.Pack

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Qrom
open V7 V7.Sponge
open scoped Classical

def padded (p : FriParams) (n : ℕ) : Equiv.Perm (Pool.Bank p) :=
  let e := Equiv.arrowProdEquivProdArrow (Fin (Pool.length p))
    (fun _ => Digest64) (fun _ => Fp5Model)
  e.trans ((Equiv.prodCongr (repack p n) (Equiv.refl _)).trans e.symm)

theorem padded_real (p : FriParams) (n : ℕ) (v : Pool.Bank p) :
    Pool.real p (padded p n v) = repack p n (Pool.real p v) := rfl

variable {sys : System5} {b : BatchBounds} {s : Schedule} {W : Type} [Fintype W]

/-- Lane zero holds the state digest. The other lanes form one
consecutive squeeze tape for this logical key. -/
def blocks (counts : X sys b → ℕ) (H : Scalar sys b → Digest64) (x : X sys b) :=
  Pool.raw sys.fri (repack sys.fri (counts x) (Function.curry H x))

theorem scalar_bound (counts : X sys b → ℕ) (init : Digest64) (attempt : W → Attempt)
    (Q Nv : ℕ) (ad : s.Admits sys.fri) (degree : sys.maxLogDegree ≤ s.maximum)
    (budget : Budget.check sys b = true) (key : FixedKey.check sys b = true)
    (cost : calls sys b ≤ Nv) (range : 2*Q+1+Nv ≤ 2^128)
    (A : Qrom.Prover (Scalar sys b) Digest64 W) (op : Digest64 → Equiv.Perm Digest64) :
    Qrom.probability A op Q (fun w H => forged sys b init (attempt w) (blocks counts H)) ≤
      194/256 * (((2*Q+Nv+1:ℕ):ℝ)/2^128)^2 := by
  let pad : Fp5Model → Equiv.Perm Fp5Model := fun u => Equiv.addLeft u
  let E := fun w (H : X sys b → Pool.Blocks sys.fri) =>
    forged sys b init (attempt w) (fun x => Pool.raw sys.fri (repack sys.fri (counts x) (H x)))
  let B := Qrom.VectorSingle.simulator (Qrom.ProductPad.simulator (Z := Fp5Model) A)
  let op' := Qrom.VectorOracle.operation (k := Pool.length sys.fri) (Qrom.ProductPad.operation op pad)
  let zero : Pool.Bank sys.fri := fun _ => (default,0)
  let perm := fun x => padded sys.fri (counts x)
  let parse := fun a : Fin (Pool.length sys.fri) × Pool.Lane × W => attempt a.2.2
  let event := fun w H => forged sys b init (parse w) (rawOracle sys b H)
  have sim := Recode.probability_eq perm op' zero B Q event
  have h := bank_bound init (fun w => parse w.2) (2*Q) Nv ad degree budget key cost range
    (Recode.simulator perm op' zero B) (Recode.ask zero) zero (Recode.ask_blank zero)
  exact (Qrom.ProductPad.vector_eq A op pad Q E).trans_le (sim.trans_le h)

end Cryptix.CertiAkita.V7Duplex.Pack
