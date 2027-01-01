import CryptixProofs.CertiAkita.DirectProductResponse

/-!
# The transposed B/D rows and the four lifted slices

Bound the two matrix views and all carrier shifts uniformly in the
number of blocks. The row numbers are the actual exponents of the
executable batching challenge, including the offset of the second
compression path.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open Reduction.Projection (rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

variable {t q r n : ℕ} {a : E → E}
open Reduction (Header)

variable {l low high : E → Array E}

def outerTerms (setup : Array F) (d startT startE countT countE : ℕ)
    (low high l : Array E) :=
  let w := rotate l d fun i => low[i]!
  sum countT fun i =>
    let f := high[startT+i]!
    let h := if i < countE then high[startE+i]! * l[304]! else 0
    (f+h)*rowDot setup (d*i) w

theorem outer_degree (setup : Array F) {d : ℕ} (dim : d ≤ 256) (startT startE countT countE : ℕ)
    (power : Geometric t l) (lo : Entries q low) (hi : Entries r high) :
    Degree (1888*t+(q+r)) (fun x => outerTerms setup d startT startE countT countE
      (low x) (high x) (l x)) := by
  have small : d < 1894 := by omega
  have rot := power.rot (v:=fun x i => (low x)[i]!) small (fun i _ => lo i)
  have bound := Nat.mul_le_mul_right t (show d-1 ≤ 255 by omega)
  unfold outerTerms
  dsimp only
  apply Degree.sum
  intro i _
  have a := (hi (startT+i)).mono (Nat.le_add_right r (304*t))
  have b := Degree.branch (i < countE) ((hi (startE+i)).mul (power.slot 304)) (fixed _ 0)
  have w := row_degree rot (fun x => power.length small _ x) setup (d*i)
  exact ((a.add b).mul w).mono (by omega)

def slices (d e : ℕ) (l low : Array E) :=
  (Array.range 4).map fun j => rotate l d fun i => if i/e = j then low[i%e]! else 0

theorem slice_at (d e : ℕ) (l low : Array E) {j : ℕ} (hj : j < 4) :
    (slices d e l low)[j]! = rotate l d (fun i => if i/e = j then low[i%e]! else 0) := by
  rw [slices,getElem!_pos _ _ (by simpa using hj),Array.getElem_map,Array.getElem_range]

theorem slice_degree {d : ℕ} (dim : d < 1894) (e : ℕ) {j : ℕ} (hj : j < 4)
    (power : Geometric t l) (lo : Entries q low) :
    Entries ((d-1)*t+q) (fun x => (slices d e (l x) (low x))[j]!) := by
  simp only [slice_at _ _ _ _ hj]
  exact power.rot dim (fun i _ => Degree.branch (i/e=j) (lo (i%e)) (fixed _ 0))

def shiftedTerms (d e count digits startT startE : ℕ)
    (direct blocks radix : Array E) (ch : ℕ → QuadShell.Challenge) (low high l : Array E) :=
  let y := l[608]! * sum e fun j => direct[j]! * low[j]!
  let h := rotate l e fun j => low[j]!
  let f := slices d e l low
  let row := fun i => sum digits fun j => radix[j]! * high[i+j]!
  sum count fun b =>
    let v := ch b
    let ep := l[1633]! * sum e fun j => scale v[j]! h[j]!
    let i := startE + 2*digits*b
    let partials := (y*blocks[b]! - ep) * (row i + QuadField.u * row (i+digits))
    let images := sum 4 fun k =>
      let tp := sum e fun j => scale v[j]! (f[k]!)[4*j]!
      tp * row (startT+4*digits*b+digits*k)
    partials - l[609]! * images

private theorem carrier_degree {e : ℕ} (dim : e ≤ 256) (direct blocks : Array E)
    (v : QuadShell.Challenge) (b : ℕ) (power : Geometric t l) (lo : Entries q low) :
    Degree (1888*t+q) (fun x =>
      ((l x)[608]! * sum e fun j => direct[j]! * (low x)[j]!) * blocks[b]! -
      (l x)[1633]! * sum e fun j => scale v[j]! (rotate (l x) e fun k => (low x)[k]!)[j]!) := by
  have small : e < 1894 := by omega
  have r := power.rot (v:=fun x i => (low x)[i]!) small (fun i _ => lo i)
  have y : Degree q (fun x => sum e fun j => direct[j]! * (low x)[j]!) := by
    apply Degree.sum
    intro j _
    exact Degree.byConst _ (lo j)
  have h : Degree ((e-1)*t+q) (fun x =>
      sum e fun j => scale v[j]! (rotate (l x) e fun k => (low x)[k]!)[j]!) := by
    apply Degree.sum
    intro j _
    exact Degree.scaled _ (r j)
  have bound := Nat.mul_le_mul_right t (show e-1 ≤ 255 by omega)
  exact ((((power.slot 608).mul y).times (blocks[b]!)).mono (by omega)).sub
    (((power.slot 1633).mul h).mono (by omega))

theorem shifted_degree {d e : ℕ} (dim : d ≤ 1024) (short : e ≤ 256)
    (count digits startT startE : ℕ) (direct blocks radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (power : Geometric t l)
    (lo : Entries q low) (hi : Entries r high) :
    Degree (1888*t+(q+r)) (fun x => shiftedTerms d e count digits startT startE
      direct blocks radix ch (low x) (high x) (l x)) := by
  let row := fun x i => sum digits fun j => radix[j]! * (high x)[i+j]!
  have rwgt (i) : Degree r (fun x => row x i) := weighted_digits radix hi i digits
  have small : d < 1894 := by omega
  unfold shiftedTerms
  dsimp only
  apply Degree.sum
  intro b _
  have bnd := Nat.mul_le_mul_right t (show d-1 ≤ 1023 by omega)
  apply Degree.sub
  · have v := carrier_degree short direct blocks (ch b) b power lo
    exact (v.mul ((rwgt _).add (Degree.byConst _ (rwgt _)))).mono (by omega)
  · refine ((power.slot 609).mul (Degree.sum (n:=(d-1)*t+q+r) 4 ?_)).mono (by omega)
    intro j hj
    have sk := slice_degree small e hj power lo
    apply Degree.mul (n:=r) (m:=(d-1)*t+q)
    · apply Degree.sum
      intro i _
      exact Degree.scaled _ (sk (4*i))
    · exact rwgt _

end Cryptix.CertiAkita.Direct.Product
