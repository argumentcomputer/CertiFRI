import CryptixProofs.CertiAkita.DirectTailDegreeResponse

/-!
# Degree of the mixed-radix tail images

The real and imaginary partials each use eight radix-65536 rows.
The four image quarters each use 32 radix-16 rows. Sharing the
signed lane preserves the degree bound because that lane is fixed
before the batching challenge and product point are sampled.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F)
open Reduction.Projection (eqTable grid Grid powers rotate rowDot scalar scale suffix sum)

open Product (Degree Geometric Entries Path bank)

variable {t n q r : ℕ} {l low high : E → Array E} {xs : E → List E}

def mixedTerms (d e count startT startE : ℕ) (direct byBlock baseE baseT : Array E)
    (ch : ℕ → QuadShell.Challenge) (low high l : Array E) :=
  let y := l[608]! * sum e fun j => direct[j]! * low[j]!
  let weights := rotate l e fun j => low[j]!
  let slices := Product.slices d e l low
  let rowE := fun i => sum 8 fun j => baseE[j]! * high[i+j]!
  let rowT := fun i => sum 32 fun j => baseT[j]! * high[i+j]!
  sum count fun b =>
    let v := ch b
    let ep := l[1633]! * sum e fun j => scale v[j]! weights[j]!
    let i := startE + 16*b
    let partials := (y * byBlock[b]! - ep) * (rowE i + QuadField.u * rowE (i+8))
    let images := sum 4 fun k =>
      let tp := sum e fun j => scale v[j]! (slices[k]!)[4*j]!
      tp * rowT (startT+128*b+32*k)
    partials - l[609]! * images

private theorem partial_degree {e : ℕ} (dim : e ≤ 256) (direct byBlock : Array E)
    (v : QuadShell.Challenge) (b : ℕ) (power : Geometric t l) (lo : Entries q low) :
    Degree (1888*t+q) (fun x =>
      ((l x)[608]! * sum e fun j => direct[j]! * (low x)[j]!) * byBlock[b]! -
      (l x)[1633]! * sum e fun j => scale v[j]! (rotate (l x) e fun k => (low x)[k]!)[j]!) := by
  have small : e < 1894 := by omega
  have rot := power.rot (v:=fun x i => (low x)[i]!) small (fun i _ => lo i)
  have y : Degree q (fun x => sum e fun j => direct[j]! * (low x)[j]!) :=
    Degree.sum e fun j _ => Degree.byConst (direct[j]!) (lo j)
  have ep : Degree ((e-1)*t+q) (fun x =>
      sum e fun j => scale v[j]! (rotate (l x) e fun k => (low x)[k]!)[j]!) :=
    Degree.sum e fun j _ => Degree.scaled v[j]! (rot j)
  have bound := Nat.mul_le_mul_right t (show e-1 ≤ 255 by omega)
  exact ((((power.slot 608).mul y).times byBlock[b]!).mono (by omega)).sub
    (((power.slot 1633).mul ep).mono (by omega))

theorem mixed_degree {d e : ℕ} (dim : d ≤ 1024) (short : e ≤ 256)
    (count startT startE : ℕ) (direct byBlock baseE baseT : Array E)
    (ch : ℕ → QuadShell.Challenge) (power : Geometric t l)
    (lo : Entries q low) (hi : Entries r high) :
    Degree (1888*t+(q+r)) (fun x => mixedTerms d e count startT startE
      direct byBlock baseE baseT ch (low x) (high x) (l x)) := by
  have small : d < 1894 := by omega
  unfold mixedTerms
  dsimp only
  apply Degree.sum
  intro b _
  have bnd := Nat.mul_le_mul_right t (show d-1 ≤ 1023 by omega)
  apply Degree.sub
  · have v := partial_degree short direct byBlock (ch b) b power lo
    have re := Product.weighted_digits baseE hi (startE+16*b) 8
    have im := Product.weighted_digits baseE hi (startE+16*b+8) 8
    exact (v.mul (re.add (Degree.byConst QuadField.u im))).mono (by omega)
  · refine ((power.slot 609).mul (Degree.sum (n:=(d-1)*t+q+r) 4 ?_)).mono (by omega)
    intro k hk
    have sk := Product.slice_degree small e hk power lo
    apply Degree.mul (n:=r) (m:=(d-1)*t+q)
    · apply Degree.sum
      intro i _
      exact Degree.scaled _ (sk (4*i))
    · exact Product.weighted_digits baseT hi (startT+128*b+32*k) 32

theorem imageTerms_eq (h : Header) (setup : Array F) (ch : ℕ → QuadShell.Challenge)
    (l : Array E) (g : Grid) :
    imageTerms h setup ch l g =
      mixedTerms 1024 256 (blocks h.a) (1024+16*blocks h.a) 1024
        (basisWeights h.prev) (eqTable (h.prev.point.drop 16))
        (powers (scalar 65536) 8) (powers (scalar 16) 32) ch g.lo g.hi l -
      Product.outerTerms setup 256 (1024+16*blocks h.a) 1024 (128*blocks h.a) (16*blocks h.a)
        g.lo g.hi l := by
  simp only [imageTerms,mixedTerms,Product.slices,Product.outerTerms]

private theorem combined_degree {d e : ℕ} (dim : d ≤ 1024) (short : e ≤ 256)
    (count startT startE : ℕ) (setup : Array F) (direct byBlock baseE baseT : Array E)
    (ch : ℕ → QuadShell.Challenge) (power : Geometric t l)
    (lo : Entries q low) (hi : Entries r high) :
    Degree (1888*t+(q+r)) (fun x => mixedTerms d e count startT startE
      direct byBlock baseE baseT ch (low x) (high x) (l x) -
      Product.outerTerms setup e startT startE (128*count) (16*count) (low x) (high x) (l x)) :=
  (mixed_degree dim short count startT startE direct byBlock baseE baseT ch power lo hi).sub
    (Product.outer_degree setup short startT startE (128*count) (16*count) power lo hi)

theorem imageTerms_degree (h : Header) (setup : Array F) (ch : ℕ → QuadShell.Challenge)
    (power : Geometric t l) (pt : Path n xs) :
    Degree (1888*t+n) (fun x => imageTerms h setup ch (l x) (grid (xs x))) := by
  obtain ⟨q,r,cut,left,right⟩ := pt.cut 8
  rw [← cut]
  simp only [imageTerms_eq,grid]
  exact combined_degree (le_refl 1024) (le_refl 256) (blocks h.a) (1024+16*blocks h.a) 1024
    setup (basisWeights h.prev) (eqTable (h.prev.point.drop 16))
    (powers (scalar 65536) 8) (powers (scalar 16) 32) ch power left.entries right.entries

end Cryptix.CertiAkita.Direct.Tail
