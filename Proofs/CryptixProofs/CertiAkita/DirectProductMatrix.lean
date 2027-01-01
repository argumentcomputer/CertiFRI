import CryptixProofs.CertiAkita.DirectProductPaths

/-!
# Both matrix layouts in the concrete batched polynomial

The direct layout has eight base planes per image, the second
layout has thirty-two. The binary compression paths occupy the
same two families of rows in either case.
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

open Reduction.Projection (Public suffix main pathFold pathMain publicData)

variable {κ : Type} [ShellTape κ]

def imageTerms (c : Second.Public) (point : List E) :=
  let b := Second.blocks c.h.a
  let e0 := 5*1024*4
  let t0 := e0+64*b
  let g := grid point
  let dir := eqTable ((c.h.previous.point.drop 2).take 8)
  let blocks := eqTable (c.h.previous.point.drop 20)
  shiftedTerms 1024 256 b 32 t0 e0 dir blocks c.radix (readLane .second (Second.seed c.h))
    g.lo g.hi c.l - outerTerms c.setup 256 t0 e0 (128*b) (64*b) g.lo g.hi c.l

theorem fold_first (h : Header) (c : Claims) (s : Array F)
    (alpha : Degree t a) (lo : Entries q low) (hi : Entries r high) :
    Degree (1888*t+(q+r)) (fun x => pathFold (first h c s (a x)) ⟨low x, high x⟩) := by
  let w := h.x.profile.width
  let dir := eqTable ((h.q.point.drop 2).take 8)
  let blocks := eqTable (h.q.point.drop (10+w.log2))
  let rad := powers (Reduction.Projection.scalar 65536) 8
  let bank := (Array.range w).map (readLane .first (seed h.x h.q h.opening))
  exact shifted_degree (le_refl 1024) (le_refl 256) w 8 (112*w) (96*w)
    dir blocks rad (fun i => bank[i]!) alpha.bank lo hi

theorem outer_first (h : Header) (c : Claims) (s : Array F)
    (alpha : Degree t a) (lo : Entries q low) (hi : Entries r high) :
    Degree (1888*t+(q+r)) (fun x => pathMain (first h c s (a x)) ⟨low x, high x⟩) := by
  let w := h.x.profile.width
  exact outer_degree s (le_refl 256) (112*w) (96*w) (32*w) (16*w) alpha.bank lo hi

theorem image_second (h : Second.Header) (c : Claims) (s : Array F)
    {xs : E → List E} (alpha : Degree t a) (pt : Path n xs) :
    Degree (1888*t+n) (fun x => imageTerms (second h c s (a x)) (xs x)) := by
  obtain ⟨i,j,eq,left,right⟩ := pt.cut 8
  let b := Second.blocks h.a
  let e0 := 5*1024*4
  let t0 := e0+64*b
  let dir := eqTable ((h.previous.point.drop 2).take 8)
  let blocks := eqTable (h.previous.point.drop 20)
  let rad := powers (Reduction.Projection.scalar 16) 32
  have folded := shifted_degree (le_refl 1024) (le_refl 256) b 32 t0 e0
    dir blocks rad (readLane .second (Second.seed h)) alpha.bank left.entries right.entries
  have paths := outer_degree s (le_refl 256) t0 e0 (128*b) (64*b) alpha.bank left.entries right.entries
  rw [← eq]
  exact folded.sub paths

theorem first_matrix (h : Header) (c : Claims) (s : Array F)
    {xs : E → List E} (alpha : Degree t a) (pt : Path n xs) :
    Degree (1888*t+n) (fun x => main (first h c s (a x)) (grid (xs x))
      (eqTable ((xs x).take 10)) (eqTable ((xs x).drop 10))) := by
  obtain ⟨i,j,eq,left,right⟩ := pt.cut 8
  obtain ⟨u,v,cut,lo,hi⟩ := pt.cut 10
  have az := response_first h c s alpha lo.entries hi.entries
  have t1 := fold_first h c s alpha left.entries right.entries
  have t2 := outer_first h c s alpha left.entries right.entries
  rw [cut] at az
  rw [eq] at t1 t2
  exact (az.add t1).sub t2

theorem offset_degree (h : Header) (c : Claims) (s : Array F) (alpha : Degree t a) :
    Degree (1888*t) (fun x => main (first h c s (a x)) (Reduction.Projection.ones h.x.profile)
      (Array.replicate 1024 1) (Array.replicate (24*h.x.profile.width) 1)) := by
  have one (v : Array E) : Entries 0 (fun _ => v) := fun i => fixed _ _
  let ones := Reduction.Projection.ones h.x.profile
  have az := response_first h c s alpha (one (Array.replicate 1024 1))
    (one (Array.replicate (24*h.x.profile.width) 1))
  have t1 := fold_first h c s alpha (one ones.lo) (one ones.hi)
  have t2 := outer_first h c s alpha (one ones.lo) (one ones.hi)
  exact (az.add t1).sub t2

def binaryTerms (d count off : ℕ) (l : Array E) (setup : Array F) (chi : ℕ → E) :=
  let binary := powers (Reduction.Projection.scalar 2) 128
  sum count fun i =>
    let j := d*i
    let a := rotate l d fun k => QuadField.embed setup[j+k]!
    sum d fun k =>
      let slot := j+k
      let raw := if d = 32 then
          l[slot%256]! * binary[slot/256]! - l[256]! * a[k]!
        else
          l[256+slot%32]! * binary[slot/32]! + l[288]! * a[k]!
      raw * (chi (off+slot) + l[304]! * chi (off+count*d+slot))

theorem binary_degree (setup : Array F) {d : ℕ} (dim : d ≤ 32) (count off : ℕ)
    {chi : E → ℕ → E} (power : Geometric t l)
    (g : ∀ i, Degree n (fun x => chi x i)) :
    Degree (1888*t+n) (fun x => binaryTerms d count off (l x) setup (chi x)) := by
  let binary := powers (Reduction.Projection.scalar 2) 128
  have small : d < 1894 := by omega
  unfold binaryTerms
  dsimp only
  apply Degree.sum
  intro i _
  let j := d*i
  have rot := power.rot (n:=0) (v:=fun _ k => QuadField.embed setup[j+k]!) small (fun _ _ => fixed _ _)
  have bound := Nat.mul_le_mul_right t (show d-1 ≤ 31 by omega)
  apply Degree.sum
  intro k _
  let slot := j+k
  have a := (power.limit (i:=slot%256) (j:=319) (by omega)).times binary[slot/256]!
  have b := (power.limit (i:=256+slot%32) (j:=319) (by omega)).times binary[slot/32]!
  have aa := a.sub (((power.slot 256).mul (rot k)).mono (by omega))
  have bb := b.add (((power.slot 288).mul (rot k)).mono (by omega))
  have rest := ((g (off+slot)).mono (Nat.le_add_left n (304*t))).add
    ((power.slot 304).mul (g (off+count*d+slot)))
  exact ((Degree.branch (d=32) aa bb).mul rest).mono (by omega)

theorem suffix_degree (setup : Array F) {chi : E → ℕ → E} (power : Geometric t l)
    (g : ∀ i, Degree n (fun x => chi x i)) :
    Degree (1888*t+n) (fun x => suffix (l x) setup (chi x)) :=
  (binary_degree setup (le_refl 32) 1024 0 power g).add
    (binary_degree setup (by decide : 16 ≤ 32) 256 65536 power g)

end Cryptix.CertiAkita.Direct.Product
