import Cryptix.CertiAkita.QuadKernel
import CryptixProofs.CertiAkita.QuadCubeData
import CryptixProofs.CertiAkita.LinkLiftEval

/-!
# Public weight matrix of the candidate quadratic link

The bit convolution uses the five canonical Goldilocks coefficients.
Probe k has coefficient w^(k+1). A missing sign byte gives zero bits,
matching the executable's default even for arbitrary oracle channels.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadWeight

open Cryptix.CertiFRI.P3 (Digest64 Fp5Model GoldilocksExt5)
open QuadWire (Channel Header)
open QuadField (E L model)
open QuadCube (Index)
open LinkAxis (Axes)

def flag (H : Channel) (seed : Digest64) (side i : ℕ) (k : Fin 704) : Bool :=
  ((H.signs seed side i)[k.val/8]?.getD 0).toNat.testBit (k.val%8)

def sign (b : Bool) : L := if b then 1 else -1

def view (n : ℕ) (xs : Array GoldilocksExt5) (i : Index n) : Fp5Model :=
  (xs.getD i.val GoldilocksExt5.zero).toModel

def kernel (H : Channel) (h : Header) (a : Axes) : QuadCube.Matrix h.nv :=
  fun i j =>
    4 * LinkLift.evalAt (LinkLift.kernel (view h.nv a.a i) (view h.nv a.b j))
      (model h.r) (model h.s) +
    ∑ k : Fin 704, model h.w ^ (k.val+1) *
      (sign (flag H h.seed 0 i.val k) * sign (flag H h.seed 1 j.val k))

variable {I J : Type} [Fintype I] [Fintype J]

def linear (u : I → L) (A : I → Fp5Model) (r : L) (a : Fin 5) : L :=
  ∑ i, u i * LinkLift.left (A i) r a

def signAxis (u : I → L) (d : I → Fin 704 → Bool) (k : Fin 704) : L :=
  ∑ i, u i * sign (d i k)

def contract (u : I → L) (v : J → L) (A : I → Fp5Model) (B : J → Fp5Model)
    (d : I → Fin 704 → Bool) (e : J → Fin 704 → Bool) (r s w : L) : L :=
  4 * (∑ a, ∑ b, (LinkLift.factor a b : L) *
    (linear u A r a * linear v B r b) * s^(LinkLift.slot a b).val) +
  ∑ k : Fin 704, w^(k.val+1) * (signAxis u d k * signAxis v e k)

structure Marginal (m : QuadKernel.Marginal) (u : I → L) (A : I → Fp5Model)
    (d : I → Fin 704 → Bool) (r : L) : Prop where
  limbs : ∀ j : Fin 5, model (m.limbs.getD j.val 0) = linear u A r j
  signs : ∀ k : Fin 704, model (m.signs.getD k.val 0) = signAxis u d k

end Cryptix.CertiAkita.QuadWeight
