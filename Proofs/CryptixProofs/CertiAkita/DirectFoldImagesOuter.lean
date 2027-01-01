import CryptixProofs.CertiAkita.DirectFoldShift

/-!
# Unbatching the two image paths at the shared setup

The low quarter weights pair with the negacyclic columns. The
second row starts at exponent 304, and only its live input
positions contribute.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F L model)
open Reduction (Claims Header)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate pathFold pathMain)

def outerImage (w : ℕ → L) (setup : Array F) (d startT startE countT countE : ℕ)
    (low high : Array E) :=
  ∑ i : Fin countT,
    (model high[startT+i.val]! * dot w 0 d setup (d*i.val) (fun k => low[k]!) +
    if i.val < countE then
      model high[startE+i.val]! * dot w 304 d setup (d*i.val) (fun k => low[k]!)
    else 0)

private theorem distribute (x y a b : E) :
    x*b + y*(a*b) = (x+y*a)*b := by
  apply QuadField.model_injective
  simp only [QuadField.model_add,QuadField.model_mul]
  ring

private theorem addzero (x a : E) : x*a = (x+0)*a := by
  apply QuadField.model_injective
  simp only [QuadField.model_add,QuadField.model_mul,QuadField.model_zero,add_zero]

private theorem pick_outer_slot (w : ℕ → L) (setup : Array F) {d : ℕ} (small : d ≤ 256)
    (startT startE countE i : ℕ) (low high : Array E) :
    Pick w 0 (fun a =>
      (high[startT+i]! + (if i < countE then high[startE+i]! * (bank a)[304]! else 0)) *
      rowDot setup (d*i) (rotate (bank a) d fun j => low[j]!))
      (model high[startT+i]! * dot w 0 d setup (d*i) (fun k => low[k]!) +
       if i < countE then
         model high[startE+i]! * dot w 304 d setup (d*i) (fun k => low[k]!)
       else 0) := by
  have x := Pick.byConst high[startT+i]!
    (Pick.dot (w:=w) (o:=0) (d:=d) (by omega) setup (d*i) (fun k => low[k]!))
  by_cases live : i < countE
  · simp only [ite_eq_left live]
    have y := Pick.byConst high[startE+i]!
      (Pick.shift (o:=0) (j:=304) (by decide)
        (Pick.dot (w:=w) (d:=d) (by omega) setup (d*i) (fun k => low[k]!)))
    exact (x.add y).change fun _ => distribute ..
  · simp only [ite_eq_right live,add_zero]
    exact x.change fun _ => addzero ..

theorem pick_outerTerms (w : ℕ → L) (setup : Array F) {d : ℕ} (small : d ≤ 256)
    (startT startE countT countE : ℕ) (low high : Array E) :
    Pick w 0 (fun a => outerTerms setup d startT startE countT countE low high (bank a))
      (outerImage w setup d startT startE countT countE low high) := by
  unfold outerTerms outerImage
  dsimp only
  apply Pick.sum
  intro i
  exact pick_outer_slot w setup small startT startE countE i.val low high

def outerImages₁ (w : ℕ → L) (h : Header) (s : Array F) (g : Grid) :=
  let m := h.x.profile.width
  outerImage w s 256 (112*m) (96*m) (32*m) (16*m) g.lo g.hi

def outerImages₂ (w : ℕ → L) (h : Second.Header) (s : Array F) (g : Grid) :=
  let b := Second.blocks h.a
  let e0 := 5*1024*4
  outerImage w s 256 (e0+64*b) e0 (128*b) (64*b) g.lo g.hi

theorem pick_pathMain (w : ℕ → L) (h : Header) (c : Claims) (s : Array F) (g : Grid) :
    Pick w 0 (fun a => pathMain (first h c s a) g) (outerImages₁ w h s g) := by
  let m := h.x.profile.width
  exact pick_outerTerms w s (le_refl 256) (112*m) (96*m) (32*m) (16*m) g.lo g.hi

end Cryptix.CertiAkita.Direct.Product.Fold
