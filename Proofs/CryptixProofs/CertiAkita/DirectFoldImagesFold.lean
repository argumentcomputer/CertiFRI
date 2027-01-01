import CryptixProofs.CertiAkita.DirectFoldImagesOuter

/-!
# Folded carrier projection and the lifted image terms

The scalar evaluation row has exponent 608. The 1,024 image
equations start at 609, with one twist per quarter. The 256
partial-evaluation equations start at 1,633 and use the original
signed shell. The lift sends coefficient j to coefficient 4j.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F L model)
open Reduction (Claims Header)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate pathFold pathMain)

def rowWeight (digits : ℕ) (radix high : Array E) (i : ℕ) :=
  sum digits fun j => radix[j]! * high[i+j]!

def carried (w : ℕ → L) (e : ℕ) (v : QuadShell.Challenge) (low : Array E) :=
  ∑ j : Fin e, twist w 1633 (fun k => low[k]!) j * model (QuadField.embed v[j.val]!)

def liftIndex {d e : ℕ} (fit : 4*e ≤ d) (j : Fin e) : Fin d := ⟨4*j.val,by omega⟩

def lifted (w : ℕ → L) {d e : ℕ} (fit : 4*e ≤ d) (v : QuadShell.Challenge)
    (low : Array E) (k : Fin 4) :=
  ∑ j : Fin e, twist w 609 (fun i => if i/e = k.val then low[i%e]! else 0) (liftIndex fit j) *
    model (QuadField.embed v[j.val]!)

def foldedImage (w : ℕ → L) {d e : ℕ} (fit : 4*e ≤ d) (count digits startT startE : ℕ)
    (direct blocks radix : Array E) (ch : ℕ → QuadShell.Challenge) (low high : Array E) :=
  let y := w 608 * model (sum e fun j => direct[j]! * low[j]!)
  let row := rowWeight digits radix high
  ∑ b : Fin count,
    let v := ch b.val
    let i := startE + 2*digits*b.val
    let partials := (y*model blocks[b.val]! - carried w e v low) *
      model (row i + QuadField.u * row (i+digits))
    let images := ∑ k : Fin 4,
      lifted w fit v low k * model (row (startT+4*digits*b.val+digits*k.val))
    partials - images

theorem pick_carried (w : ℕ → L) {e : ℕ} (short : e ≤ 256)
    (v : QuadShell.Challenge) (low : Array E) :
    Pick w 1633 (fun a => sum e fun j => scale v[j]! (rotate (bank a) e fun k => low[k]!)[j]!)
      (carried w e v low) := by
  unfold carried
  apply Pick.sum
  intro j
  exact Pick.scaled _ (Pick.rot (by omega : 1633+e ≤ 1889) (fun k => low[k]!) j)

theorem pick_lifted (w : ℕ → L) {d e : ℕ} (fit : 4*e ≤ d) (dim : d ≤ 1024)
    (v : QuadShell.Challenge) (low : Array E) (k : Fin 4) :
    Pick w 609 (fun a => sum e fun j => scale v[j]! ((slices d e (bank a) low)[k.val]!)[4*j]!)
      (lifted w fit v low k) := by
  unfold lifted
  apply Pick.sum
  intro j
  apply Pick.scaled
  simp only [slice_at _ _ _ _ k.isLt]
  exact Pick.rot (by omega : 609+d ≤ 1889)
    (fun i => if i/e = k.val then low[i%e]! else 0) (liftIndex fit j)

private theorem shifted0 {w : ℕ → L} {j : ℕ} {f : E → E} {z : L}
    (room : j < 1894) (h : Pick w j f z) :
    Pick w 0 (fun a => (bank a)[j]! * f a) z :=
  Pick.shift room (by rwa [Nat.zero_add])

private theorem slot0 {w : ℕ → L} {j : ℕ} (room : j < 1889) :
    Pick w 0 (fun a => (bank a)[j]!) (w j) := by
  have h := Pick.slot (w:=w) (o:=0) (j:=j) (by omega)
  rwa [Nat.zero_add] at h

private theorem pick_ep {w : ℕ → L} {f g : E → E} {z y : L}
    (ev block partialWeight : E) (h : Pick w 0 f z) (j : Pick w 0 g y) :
    Pick w 0 (fun a => (f a * ev * block - g a) * partialWeight)
      ((z * model ev * model block - y) * model partialWeight) :=
  (((h.times ev).times block).sub j).times partialWeight

private theorem pick_tp (w : ℕ → L) {d e : ℕ} (fit : 4*e ≤ d) (dim : d ≤ 1024)
    (v : QuadShell.Challenge) (low : Array E) (row : ℕ → E) :
    Pick w 0 (fun a => (bank a)[609]! * sum 4 fun k =>
      (sum e fun j => scale v[j]! ((slices d e (bank a) low)[k]!)[4*j]!) * row k)
      (∑ k : Fin 4, lifted w fit v low k * model (row k.val)) := by
  apply shifted0 (j:=609) (by decide)
  apply Pick.sum
  intro k
  exact (pick_lifted w fit dim v low k).times (row k.val)

private theorem ep_term (w : ℕ → L) {e : ℕ} (short : e ≤ 256)
    (v : QuadShell.Challenge) (low : Array E) :
    Pick w 0 (fun a => (bank a)[1633]! *
       sum e fun j => scale v[j]! (rotate (bank a) e fun k => low[k]!)[j]!)
      (carried w e v low) := by
  apply shifted0 (j:=1633) (by decide)
  exact pick_carried w short v low

private theorem shift_general (w : ℕ → L) {d e : ℕ} (fit : 4*e ≤ d)
    (count digits startT startE : ℕ) (direct blocks radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (low high : Array E) (l : E → Array E)
    (linear : Pick w 0 (fun a => (l a)[608]!) (w 608))
    (evaluation : ∀ v : QuadShell.Challenge, Pick w 0 (fun a => (l a)[1633]! *
       sum e fun j => scale v[j]! (rotate (l a) e fun k => low[k]!)[j]!)
      (carried w e v low))
    (image : ∀ (v : QuadShell.Challenge) (row : ℕ → E),
      Pick w 0 (fun a => (l a)[609]! * sum 4 fun k =>
        (sum e fun j => scale v[j]! ((slices d e (l a) low)[k]!)[4*j]!) * row k)
        (∑ k : Fin 4, lifted w fit v low k * model (row k.val))) :
    Pick w 0 (fun a => shiftedTerms d e count digits startT startE
      direct blocks radix ch low high (l a))
      (foldedImage w fit count digits startT startE direct blocks radix ch low high) := by
  let eval := sum e fun j => direct[j]! * low[j]!
  let row := rowWeight digits radix high
  unfold shiftedTerms foldedImage
  dsimp only
  apply Pick.sum
  intro b
  let i := startE + 2*digits*b.val
  exact (pick_ep eval blocks[b.val]! (row i + QuadField.u * row (i+digits)) linear
    (evaluation (ch b.val))).sub
    (image (ch b.val) (fun k => row (startT+4*digits*b.val+digits*k)))

theorem pick_shiftedTerms (w : ℕ → L) {d e : ℕ} (fit : 4*e ≤ d)
    (dim : d ≤ 1024) (short : e ≤ 256)
    (count digits startT startE : ℕ) (direct blocks radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (low high : Array E) :
    Pick w 0 (fun a => shiftedTerms d e count digits startT startE
      direct blocks radix ch low high (bank a))
      (foldedImage w fit count digits startT startE direct blocks radix ch low high) :=
  shift_general w fit count digits startT startE direct blocks radix ch low high bank
    (slot0 (j:=608) (by decide)) (fun v => ep_term w short v low)
    (fun v => pick_tp w fit dim v low)

end Cryptix.CertiAkita.Direct.Product.Fold
