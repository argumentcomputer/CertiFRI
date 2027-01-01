import Cryptix.CertiAkita.QuadRoot
import CryptixProofs.CertiAkita.QuadDotMoment

/-!
# Direct partial openings for the p275 matrix profiles

Addresses are least-significant-bit first. From low to high the
axes have lengths 2, 8, log₂(width), log₂(width) in bits. The
partial holds one quadratic scalar for each block and carrier
coefficient. The source uses the same zero extension as commitment.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPartial

open QuadRoot (Profile)
open QuadField (F K L scalar)
open QuadCube (Index basis)

abbrev Partial (a : Profile) := Fin a.width → Fin 256 → L
abbrev Axes (a : Profile) := Fin a.width × Fin 256 × Fin a.width × Fin 4

def grid (a : Profile) (cells : Array F) : QuadDot.Base a.nv :=
  fun i j => scalar (cells.getD (QuadCube.address a.nv i j) 0)

def address (a : Profile) (b : Fin a.width) (j : Fin 256)
    (pos : Fin a.width) (low : Fin 4) : ℕ :=
  (b.val*a.width+pos.val)*1024+(4*j.val+low.val)

def e (a : Profile) (cells : Array F) (point : List L) : Partial a :=
  fun b j => ∑ pos : Fin a.width, ∑ low : Fin 4,
    basis (point.take 2) low.val * basis ((point.drop 10).take a.width.log2) pos.val *
      algebraMap K L (scalar (cells.getD (address a b j pos low) 0))

def recover (a : Profile) (point : List L) (T : Partial a) : L :=
  ∑ b : Fin a.width, ∑ j : Fin 256,
    basis (point.drop (10+a.width.log2)) b.val * basis ((point.drop 2).take 8) j.val * T b j

theorem dimensions (a : Profile) : a.nv = 10+a.width.log2+a.width.log2 ∧
    2^a.width.log2 = a.width := by
  cases a <;> decide +kernel

theorem capacity (a : Profile) :
    2^(a.nv/2) * 2^(a.nv/2) = a.width*a.width*1024 := by
  cases a <;> decide +kernel

def square (a : Profile) : Index a.nv × Index a.nv ≃ Fin (a.width*a.width*1024) :=
  ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr (capacity a))

theorem square_val (a : Profile) (i j : Index a.nv) :
    (square a (i,j)).val = QuadCube.address a.nv i j := rfl

private def order (a : Profile) :
    Axes a ≃ (Fin a.width × Fin a.width) × (Fin 256 × Fin 4) where
  toFun x := ((x.1,x.2.2.1),(x.2.1,x.2.2.2))
  invFun x := (x.1.1,x.2.1,x.1.2,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def layout (a : Profile) : Axes a ≃ Fin (a.width*a.width*1024) :=
  ((order a).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)).trans finProdFinEquiv

theorem layout_val (a : Profile) (b : Fin a.width) (j : Fin 256)
    (pos : Fin a.width) (low : Fin 4) :
    (layout a (b,j,pos,low)).val = address a b j pos low := by
  change low.val+4*j.val+1024*(pos.val+a.width*b.val) = _
  rw [address,Nat.add_comm low.val,Nat.mul_comm a.width b.val,Nat.add_comm pos.val,
    Nat.mul_comm 1024,Nat.add_comm]

theorem sum_layout (a : Profile) (f : ℕ → L) :
    (∑ i : Index a.nv, ∑ j : Index a.nv, f (QuadCube.address a.nv i j)) =
      ∑ b : Fin a.width, ∑ j : Fin 256, ∑ pos : Fin a.width, ∑ low : Fin 4,
        f (address a b j pos low) := by
  calc
    _ = ∑ ij : Index a.nv × Index a.nv, f (square a ij).val := by
      simp only [Fintype.sum_prod_type,square_val]
    _ = ∑ u : Fin (a.width*a.width*1024), f u.val :=
      Equiv.sum_comp (square a) (fun u => f u.val)
    _ = ∑ x : Axes a, f (layout a x).val :=
      (Equiv.sum_comp (layout a) (fun u => f u.val)).symm
    _ = _ := by simp only [Fintype.sum_prod_type,layout_val]

end Cryptix.CertiAkita.QuadPartial
