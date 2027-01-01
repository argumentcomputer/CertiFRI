import CryptixProofs.CertiAkita.DirectProductMatrix
import CryptixProofs.CertiAkita.DirectRangeShape

/-!
# Isolating the five digit evaluations from the physical projection

Every occurrence of powers 1,889 through 1,893 is factored into the
two terms `reported` and `checkWeight`. The lower part uses the actual
optimized matrix implementation. The bounds are uniform in the setup,
original point, carried images and shell inputs.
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

open Reduction (Header)
open Reduction.Projection (suffix main)
open DigitCheck (Shape shape)

def bit (xs : List E) (count i : ℕ) :=
  (eqTable (xs.take 2))[i%4]! * (grid (xs.drop 2)).get (count+i/4)

def agree (xs rho : List E) (count : ℕ) :=
  let rest := xs.drop 2
  Reduction.weight (rest.take 8) (rho.take 8) *
    sum (count/256) fun i => (grid rest).hi[i]! * (grid rho).hi[i]!

def laneWeight (l : Array E) (xs : List E) :=
  sum 4 fun j => (eqTable (xs.take 2))[j]! * l[1890+j]!

def checkWeight (l : Array E) (c : Claims) (xs : List E) (count : ℕ) :=
  laneWeight l xs * agree xs c.point count +
    l[1889]! * sum 73728 (fun i => bit xs count i * (grid c.point).get (count+i))

def reported (l : Array E) (c : Claims) :=
  sum 5 fun i => l[1889+i]! * c.values (Fin.ofNat 5 i)

def leading (l : Array E) (y : E) (cm op : Image) :=
  l[608]! * y + sum 16 fun i => scale cm[i]! l[288+i]! + scale op[i]! l[592+i]!

def target₁ (pub : Reduction.Projection.Public) :=
  let w := pub.h.x.profile
  let offset := main pub (Reduction.Projection.ones w)
    (Array.replicate 1024 1) (Array.replicate (24*w.width) 1)
  leading pub.l pub.h.q.value pub.h.cm pub.h.opening - Reduction.Projection.scalar 2184 * offset

def target₂ (pub : Second.Public) :=
  leading pub.l pub.h.previous.value pub.h.previous.cm pub.h.opening

def matrix₁ (pub : Reduction.Projection.Public) (xs : List E) :=
  let low := eqTable (xs.take 2)
  let rest := xs.drop 2
  let mult := sum 4 fun j => low[j]! * Reduction.Projection.scalar (16^j)
  mult * main pub (grid rest) (eqTable (rest.take 10)) (eqTable (rest.drop 10)) +
    suffix pub.l pub.setup (bit xs (36864*pub.h.x.profile.width))

variable {κ : Type} [ShellTape κ]

def evalSecond (c : Second.Public) (xs : List E) :=
  let count := Second.mainCount c.h.a / 4
  let atBit := bit xs count
  let rho := grid c.claims.point
  let bitEval := sum 73728 fun i => atBit i * rho.get (count+i)
  Second.response c xs + imageTerms c xs - laneWeight c.l xs * agree xs c.claims.point count +
    suffix c.l c.setup atBit - c.l[1889]! * bitEval

def matrix₂ (pub : Second.Public) (xs : List E) :=
  Second.response pub xs + imageTerms pub xs +
    suffix pub.l pub.setup (bit xs (Second.mainCount pub.h.a / 4))

private theorem rearrange (a b c d : E) : a-b+c-d = (a+c)-(b+d) := by
  apply QuadField.model_injective
  simp only [QuadField.model_sub,QuadField.model_add]
  ring

theorem split_first (pub : Reduction.Projection.Public) (xs : List E) :
    Reduction.Projection.evaluate pub xs =
      matrix₁ pub xs - checkWeight pub.l pub.claims xs (36864*pub.h.x.profile.width) :=
  rearrange _ _ _ _

theorem split_second (pub : Second.Public) (xs : List E) :
    evalSecond pub xs =
      matrix₂ pub xs - checkWeight pub.l pub.claims xs (Second.mainCount pub.h.a / 4) :=
  rearrange _ _ _ _

variable {t n : ℕ} {a : E → E} {xs : E → List E} {l : E → Array E}

theorem Path.grid_degree (pt : Path n xs) (i : ℕ) :
    Degree n (fun x => (grid (xs x)).get i) := by
  obtain ⟨q,r,eq,lo,hi⟩ := pt.cut 8
  rw [← eq]
  exact (lo.entries (i%256)).mul (hi.entries (i/256))

theorem Path.bit_degree (pt : Path n xs) (count i : ℕ) :
    Degree n (fun x => bit (xs x) count i) := by
  obtain ⟨q,r,eq,lo,hi⟩ := pt.cut 2
  rw [← eq]
  exact (lo.entries (i%4)).mul (hi.grid_degree (count+i/4))

theorem leading_degree (power : Geometric t l) (y : E) (cm op : Image) :
    Degree (1888*t) (fun x => leading (l x) y cm op) := by
  unfold leading
  apply Degree.add
  · exact (power.limit (by decide : 608 ≤ 1888)).times y
  · apply Degree.sum
    intro i hi
    exact (Degree.scaled _ (power.limit (i:=288+i) (j:=1888) (by omega))).add
      (Degree.scaled _ (power.limit (i:=592+i) (j:=1888) (by omega)))

theorem target_first (h : Header) (c : Claims) (s : Array F) (alpha : Degree t a) :
    Degree (1888*t) (fun x => target₁ (first h c s (a x))) :=
  (leading_degree alpha.bank h.q.value h.cm h.opening).sub
    (Degree.byConst _ (offset_degree h c s alpha))

theorem target_second (h : Second.Header) (c : Claims) (s : Array F) (alpha : Degree t a) :
    Degree (1888*t) (fun x => target₂ (second h c s (a x))) :=
  leading_degree alpha.bank h.previous.value h.previous.cm h.opening

theorem weights_first (h : Header) (c : Claims) (s : Array F)
    (alpha : Degree t a) (pt : Path n xs) :
    Degree (1888*t+n) (fun x => matrix₁ (first h c s (a x)) (xs x)) := by
  obtain ⟨i,j,eq,lo,hi⟩ := pt.cut 2
  have mult : Degree i (fun x => sum 4 fun k =>
      (eqTable ((xs x).take 2))[k]! * Reduction.Projection.scalar (16^k)) := by
    apply Degree.sum
    intro k _
    exact (lo.entries k).times _
  have mat := first_matrix h c s alpha hi
  have bits := suffix_degree s (chi:= fun x => bit (xs x) (36864*h.x.profile.width))
    alpha.bank (pt.bit_degree _)
  exact ((mult.mul mat).mono (by omega : i+(1888*t+j) ≤ 1888*t+n)).add bits

theorem weights_second (h : Second.Header) (c : Claims) (s : Array F)
    (alpha : Degree t a) (pt : Path n xs) :
    Degree (1888*t+n) (fun x => matrix₂ (second h c s (a x)) (xs x)) :=
  ((response_second h c s alpha pt).add (image_second h c s alpha pt)).add
    (suffix_degree s (chi:= fun x => bit (xs x) (Second.mainCount h.a/4))
      alpha.bank (pt.bit_degree _))

theorem agree_degree (rho : List E) (count : ℕ) (pt : Path n xs) :
    Degree n (fun x => Reduction.weight ((xs x).take 8) (rho.take 8) *
      sum (count/256) fun i => (grid (xs x)).hi[i]! * (grid rho).hi[i]!) := by
  obtain ⟨i,j,eq,lo,hi⟩ := pt.cut 8
  rw [← eq]
  apply Degree.mul (m:=i) (n:=j)
  · exact lo.weight _
  · apply Degree.sum
    intro k _
    exact (hi.entries k).times _

theorem check_degree (bank : Array E) (c : Claims) (count : ℕ) (pt : Path n xs) :
    Degree n (fun x => checkWeight bank c (xs x) count) := by
  obtain ⟨i,j,eq,lo,hi⟩ := pt.cut 2
  have mix : Degree i (fun x => laneWeight bank (xs x)) := by
    unfold laneWeight
    apply Degree.sum
    intro k _
    exact (lo.entries k).times _
  have front := (mix.mul (agree_degree c.point count hi)).mono eq.le
  have tail (n' : ℕ) : Degree n (fun x =>
      sum n' fun k => bit (xs x) count k * (grid c.point).get (count+k)) := by
    apply Degree.sum
    intro k _
    exact (pt.bit_degree count k).times _
  exact front.add (Degree.byConst _ (tail 73728))

end Cryptix.CertiAkita.Direct.Product
