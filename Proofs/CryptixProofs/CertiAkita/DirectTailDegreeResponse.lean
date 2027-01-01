import Cryptix.CertiAkita.DirectTailWeights
import CryptixProofs.CertiAkita.DirectProductWeights

/-!
# The single signed response plane in the tail projection

The low ten bits select a coefficient. The high bits select its
position. There is no radix weight on this plane. The largest
batching exponent comes from the last contracted coefficient.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F)
open Reduction.Projection (eqTable grid Grid powers rotate rowDot scalar scale suffix sum)

open Product (Degree Geometric Entries Path bank)

variable {t n q r : ℕ} {l low high : E → Array E} {xs : E → List E}

private theorem contract_degree {d : ℕ} (dim : d ≤ 1024) (source : Array E)
    (power : Geometric t l) (lo : Entries q low) :
    Degree (1888*t+q) (fun x => sum d fun k =>
      (low x)[k]! * source[k%4]! * (l x)[1633+k/4]!) := by
  apply Degree.sum
  intro k hk
  have slot := power.limit (i:=1633+k/4) (j:=1888) (by omega)
  exact (((lo k).times (source[k%4]!)).mul slot).mono (Nat.add_comm ..).le

def responseRows (d count : ℕ) (setup : Array F) (pos source low high l : Array E) :=
  let shifted := rotate l d fun k => low[k]!
  let contract := sum d fun k => low[k]! * source[k%4]! * l[1633+k/4]!
  sum count fun i =>
    let image := l[609]! * rowDot setup (d*i) shifted
    (image + pos[i]! * contract) * high[i]!

theorem responseRows_degree {d : ℕ} (dim : d ≤ 1024) (count : ℕ) (setup : Array F)
    (pos source : Array E) (power : Geometric t l) (lo : Entries q low) (hi : Entries r high) :
    Degree (1888*t+(q+r)) (fun x => responseRows d count setup pos source
      (low x) (high x) (l x)) := by
  have small : d < 1894 := by omega
  have rot := power.rot (v:=fun x i => (low x)[i]!) small (fun i _ => lo i)
  have contract := contract_degree dim source power lo
  unfold responseRows
  dsimp only
  apply Degree.sum
  intro i _
  have row := Product.row_degree rot (fun x => power.length small _ x) setup (d*i)
  have bnd := Nat.mul_le_mul_right t (show d-1 ≤ 1023 by omega)
  have image := ((power.slot 609).mul row).mono
    (by omega : 609*t+((d-1)*t+q) ≤ 1888*t+q)
  exact ((image.add (Degree.byConst (pos[i]!) contract)).mul (hi i)).mono
    (Nat.add_assoc (1888*t) q r).le

theorem response_degree (h : Header) (setup : Array F)
    (power : Geometric t l) (pt : Path n xs) :
    Degree (1888*t+n) (fun x => response h setup (l x) (xs x)) := by
  obtain ⟨q,r,cut,left,right⟩ := pt.cut 10
  rw [← cut]
  exact responseRows_degree (le_refl 1024) 256 setup (eqTable ((h.prev.point.drop 8).take 8))
    (eqTable (h.prev.point.take 2)) power left.entries right.entries

end Cryptix.CertiAkita.Direct.Tail
