import CryptixProofs.CertiAkita.DirectFoldImagesFold

/-!
# The two direct public image projections under a coefficient probe

The first fold uses 8 planes and the second 32. The same
transposition lemma unbatches both rectangular grids.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F L model)
open Reduction (Claims Header)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate pathFold pathMain)

def foldImages₁ (w : ℕ → L) (h : Header) (g : Grid) :=
  let m := h.x.profile.width
  let dir := eqTable ((h.q.point.drop 2).take 8)
  let blocks := eqTable (h.q.point.drop (10+m.log2))
  let rad := powers (Reduction.Projection.scalar 65536) 8
  let lanes := (Array.range m).map (readLane .first (seed h.x h.q h.opening))
  foldedImage w (by decide : 4*256 ≤ 1024) m 8 (112*m) (96*m)
    dir blocks rad (fun i => lanes[i]!) g.lo g.hi

def foldImages₂ (w : ℕ → L) (h : Second.Header) (g : Grid) :=
  let b := Second.blocks h.a
  let e0 := 5*1024*4
  let t0 := e0+64*b
  let dir := eqTable ((h.previous.point.drop 2).take 8)
  let blocks := eqTable (h.previous.point.drop 20)
  let rad := powers (Reduction.Projection.scalar 16) 32
  foldedImage w (by decide : 4*256 ≤ 1024) b 32 t0 e0
    dir blocks rad (readLane .second (Second.seed h)) g.lo g.hi

theorem pick_pathFold (w : ℕ → L) (h : Header) (c : Claims) (s : Array F) (g : Grid) :
    Pick w 0 (fun a => pathFold (first h c s a) g) (foldImages₁ w h g) := by
  let m := h.x.profile.width
  let dir := eqTable ((h.q.point.drop 2).take 8)
  let blocks := eqTable (h.q.point.drop (10+m.log2))
  let rad := powers (Reduction.Projection.scalar 65536) 8
  let lanes := (Array.range m).map (readLane .first (seed h.x h.q h.opening))
  exact pick_shiftedTerms w (by decide : 4*256 ≤ 1024) (le_refl 1024) (le_refl 256)
    m 8 (112*m) (96*m) dir blocks rad (fun i => lanes[i]!) g.lo g.hi

theorem pick_imageTerms (w : ℕ → L) (h : Second.Header) (c : Claims) (s : Array F) (xs : List E) :
    Pick w 0 (fun a => imageTerms (second h c s a) xs)
      (foldImages₂ w h (grid xs) - outerImages₂ w h s (grid xs)) := by
  let b := Second.blocks h.a
  let e0 := 5*1024*4
  let t0 := e0+64*b
  let dir := eqTable ((h.previous.point.drop 2).take 8)
  let blocks := eqTable (h.previous.point.drop 20)
  let rad := powers (Reduction.Projection.scalar 16) 32
  let g := grid xs
  have folded := pick_shiftedTerms w (by decide : 4*256 ≤ 1024) (le_refl 1024) (le_refl 256)
    b 32 t0 e0 dir blocks rad (readLane .second (Second.seed h)) g.lo g.hi
  have paths := pick_outerTerms w s (le_refl 256) t0 e0 (128*b) (64*b) g.lo g.hi
  exact folded.sub paths

end Cryptix.CertiAkita.Direct.Product.Fold
