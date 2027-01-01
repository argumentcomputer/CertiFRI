import CryptixProofs.CertiAkita.DirectSignedCarrier
import CryptixProofs.CertiAkita.QuadPartialResponseRing

/-!
# Carrier contraction after a stride-four challenge

The inner source position and low two bits contribute their usual
multilinear weights. Multiplication by the lifted challenge preserves
each of the four residue classes. Hence the same result is obtained
by multiplying the four weighted partial evaluations in dimension
256, for any number of blocks and any collection of challenges.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction (Claims Header)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate pathFold pathMain)

open QuadTrace (convolution convolutionTerm)
open QuadPartial (liftCarrier)
open Reduction.Projection (scalar ones)
open DigitCheck (Shape shape)

open QuadMatrixCommit (slot slots digits digits_recompose)
open QuadPartial (iota coefficient carrier_mul convolution_sum weighted_convolution)
open QuadCube (basis)

def carrierCells (m : ℕ) (cells : Array F) (b : ℕ) (pos : Fin m) (k : Fin 1024) : K :=
  QuadField.scalar (cells.getD ((b*m+pos.val)*1024+k.val) 0)

def carrierFold (m : ℕ) {n : ℕ} (cells : Array F) (ch : Fin n → Fin 256 → K)
    (pos : Fin m) (k : Fin 1024) :=
  ∑ b : Fin n, convolution (iota (ch b)) (carrierCells m cells b.val pos) k

def carrierWeight (xs : List L) (d : ℕ) (pos : ℕ) (a : Fin 4) :=
  QuadCube.basis (xs.take 2) a.val * QuadCube.basis ((xs.drop 10).take d) pos

def carrierContract {m : ℕ} (xs : List L) (d : ℕ) (z : Fin m → Fin 1024 → K) (j : Fin 256) :=
  ∑ pos : Fin m, ∑ a : Fin 4, carrierWeight xs d pos.val a *
    algebraMap K L (z pos (coefficient j a))

theorem carrierContract_basis {m : ℕ} (xs : List E) (d : ℕ)
    (len : 10+d ≤ xs.length) (width : 2^d = m)
    (z : Fin m → Fin 1024 → K) (j : Fin 256) :
    responseContract (fun i => (eqTable ((xs.drop 10).take d))[i]!)
      (eqTable (xs.take 2)) (fun i k => algebraMap K L (z i k)) j =
      carrierContract (xs.map model) d z j := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  have lo : a.val < 2^(xs.take 2).length := by
    rw [List.length_take,Nat.min_eq_left (by omega)]
    exact a.isLt
  have hi : i.val < 2^((xs.drop 10).take d).length := by
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega),width]
    exact i.isLt
  rw [table_at _ lo,table_at _ hi,carrierWeight,List.map_take,List.map_take,List.map_drop]

private theorem carrier_mix {I : Type} [Fintype I] {n : ℕ}
    (w : I → L) (a : I → Fin 4) (ch : Fin n → Fin 256 → K)
    (f : Fin n → I → Fin 1024 → K) (j : Fin 256) :
    (∑ i, w i * algebraMap K L
      (∑ b, convolution (iota (ch b)) (f b i) (coefficient j (a i)))) =
    ∑ b, convolution (liftCarrier (ch b))
      (fun k => ∑ i, w i * algebraMap K L (f b i (coefficient k (a i)))) j := by
  simp only [map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [convolution_sum (liftCarrier (ch b))
    (fun i k => w i * algebraMap K L (f b i (coefficient k (a i))))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [carrier_mul,weighted_convolution]

theorem carrierContract_fold (m : ℕ) {n : ℕ} (cells : Array F) (ch : Fin n → Fin 256 → K)
    (xs : List L) (d : ℕ) (j : Fin 256) :
    carrierContract xs d (carrierFold m cells ch) j =
      ∑ b, convolution (liftCarrier (ch b))
        (carrierContract xs d (carrierCells m cells b.val)) j := by
  have h := carrier_mix (fun p : Fin m × Fin 4 => carrierWeight xs d p.1.val p.2)
    Prod.snd ch (fun b p => carrierCells m cells b.val p.1) j
  simp only [Fintype.sum_prod_type] at h
  exact h

end Cryptix.CertiAkita.Direct.Product.Fold
