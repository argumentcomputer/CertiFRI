import CryptixProofs.CertiAkita.DirectFoldShift

/-!
# Unbatching the signed response in both direct folds

The first 1024 response weights read the image rows beginning at
609. The last 256 collect the four low coefficients at each carrier
position beginning at 1633. Neither group contributes elsewhere.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)
open Reduction (Claims Header)


variable {w : ℕ → L}

def responseRow (w : ℕ → L) (setup : Array F) (d m limbs : ℕ) (factor : ℕ → E)
    (source radix low high : Array E) :=
  let contract := ∑ k : Fin d, model (low[k.val]! * source[k.val%4]!) * w (1633+k.val/4)
  ∑ i : Fin m,
    let image := dot w 609 d setup (d*i.val) (fun k => low[k]!)
    let weight := sum limbs fun j => radix[j]! * high[limbs*i.val+j]!
    (image + model (factor i.val)*contract)*model weight

private theorem Pick.control (d base : ℕ) (l : E → Array E)
    (read : ∀ k : Fin d, Pick w 0 (fun a => (l a)[base+k.val/4]!) (w (base+k.val/4)))
    (source low : Array E) :
    Pick w 0
      (fun a => Reduction.Projection.sum d fun k =>
        low[k]! * source[k%4]! * (l a)[base+k/4]!)
      (∑ k : Fin d, model (low[k.val]! * source[k.val%4]!) * w (base+k.val/4)) := by
  apply Pick.sum
  intro k
  exact Pick.byConst _ (read k)

private theorem Pick.slot_zero {j : ℕ} (h : j < 1889) :
    Pick w 0 (fun a => (bank a)[j]!) (w j) := by
  intro p
  have room : 0+j < 1889 := by rwa [Nat.zero_add]
  exact (Pick.slot room p).trans (congrArg w (Nat.zero_add j))

theorem Pick.response (setup : Array F) {d : ℕ} (dim : d ≤ 1024) (m limbs : ℕ)
    (factor : ℕ → E) (source radix low high : Array E) :
    Pick w 0 (fun a => responseTerms setup d m limbs factor source radix low high (bank a))
      (responseRow w setup d m limbs factor source radix low high) := by
  have contract := Pick.control (w := w) d 1633 bank (fun k => Pick.slot_zero (by omega)) source low
  unfold responseTerms responseRow
  dsimp only
  apply Pick.sum
  intro i
  apply Pick.times
  apply Pick.add
  · apply Pick.shift (by decide : 609 < 1894)
    exact Pick.dot (by omega : (0+609)+d ≤ 1889) _ _ _
  · exact Pick.byConst (factor i.val) contract

def response₁ (w : ℕ → L) (h : Header) (setup : Array F) (low high : Array E) :=
  let xs := h.q.point
  let rad := powers (Reduction.Projection.scalar 65536) 8
  let pos := eqTable ((xs.drop 10).take h.x.profile.width.log2)
  responseRow w setup 1024 (8*h.x.profile.width) 3 (fun i => pos[i/8]! * rad[i%8]!)
    (eqTable (xs.take 2)) rad low high

def response₂ (w : ℕ → L) (h : Second.Header) (setup : Array F) (xs : List E) :=
  let p := h.previous.point
  let pos := eqTable ((p.drop 10).take 10)
  responseRow w setup 1024 1024 5 (fun i => pos[i]!) (eqTable (p.take 2))
    (powers (Reduction.Projection.scalar 16) 32) (eqTable (xs.take 10)) (eqTable (xs.drop 10))

theorem Pick.response_first (h : Header) (c : Claims) (setup : Array F) (low high : Array E) :
    Pick w 0 (fun a => Reduction.Projection.response (first h c setup a) low high)
      (response₁ w h setup low high) := by
  let xs := h.q.point
  let rad := powers (Reduction.Projection.scalar 65536) 8
  let pos := eqTable ((xs.drop 10).take h.x.profile.width.log2)
  exact Pick.response setup (le_refl 1024) (8*h.x.profile.width) 3
    (fun i => pos[i/8]! * rad[i%8]!) (eqTable (xs.take 2)) rad low high

theorem Pick.response_second (h : Second.Header) (c : Claims) (setup : Array F) (xs : List E) :
    Pick w 0 (fun a => Second.response (second h c setup a) xs)
      (response₂ w h setup xs) := by
  let p := h.previous.point
  let pos := eqTable ((p.drop 10).take 10)
  exact Pick.response setup (le_refl 1024) 1024 5 (fun i => pos[i]!) (eqTable (p.take 2))
    (powers (Reduction.Projection.scalar 16) 32) (eqTable (xs.take 10)) (eqTable (xs.drop 10))

end Cryptix.CertiAkita.Direct.Product.Fold
