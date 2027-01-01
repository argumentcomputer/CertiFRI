import CryptixProofs.CertiAkita.DirectTailDegreeImages
import CryptixProofs.CertiAkita.DirectFoldImagesBlocks

/-!
# Projection of the mixed-radix folded rows

The scalar contribution occupies position 608. The shifted images
use 32 planes per quarter and the two partial components each use
eight planes. Their offsets in the batching polynomial are the
same as in the earlier direct folds.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (Grid grid eqTable powers scalar rotate sum scale)
open Product (bank slices sum_model)
open Product.Fold

def projected (w : ℕ → L) {d e : ℕ} (fit : 4*e ≤ d) (count startT startE : ℕ)
    (direct byBlock baseE baseT : Array E) (ch : ℕ → QuadShell.Challenge)
    (low high : Array E) : L :=
  let y := w 608 * model (sum e fun j => direct[j]! * low[j]!)
  let rowE := rowWeight 8 baseE high
  let rowT := rowWeight 32 baseT high
  ∑ b : Fin count,
    let v := ch b.val
    let i := startE+16*b.val
    let partials := (y * model byBlock[b.val]! - carried w e v low) *
      model (rowE i + QuadField.u * rowE (i+8))
    let images := ∑ k : Fin 4,
      lifted w fit v low k * model (rowT (startT+128*b.val+32*k.val))
    partials - images

private theorem select_direct (w : ℕ → L) :
    Pick w 0 (fun a => (bank a)[608]!) (w 608) := by
  have h := Pick.slot (w:=w) (o:=0) (j:=608) (by decide)
  rwa [Nat.zero_add] at h

private theorem select_carrier (w : ℕ → L) {e : ℕ} (short : e ≤ 256)
    (v : QuadShell.Challenge) (low : Array E) :
    Pick w 0 (fun a => (bank a)[1633]! *
      sum e fun j => scale v[j]! (rotate (bank a) e fun i => low[i]!)[j]!)
      (carried w e v low) := by
  apply Pick.shift (j:=1633) (by decide)
  rw [Nat.zero_add]
  exact pick_carried w short v low

private theorem select_image (w : ℕ → L) {d e : ℕ} (fit : 4*e ≤ d)
    (dim : d ≤ 1024) (v : QuadShell.Challenge) (low : Array E) (row : ℕ → E) :
    Pick w 0 (fun a => (bank a)[609]! * sum 4 fun k =>
      (sum e fun j => scale v[j]! ((slices d e (bank a) low)[k]!)[4*j]!) * row k)
      (∑ k : Fin 4, lifted w fit v low k * model (row k.val)) := by
  apply Pick.shift (j:=609) (by decide)
  rw [Nat.zero_add]
  apply Pick.sum
  intro k
  exact (pick_lifted w fit dim v low k).times (row k.val)

private theorem projected_general (w : ℕ → L) {d e : ℕ} (fit : 4*e ≤ d)
    (count startT startE : ℕ) (direct byBlock baseE baseT : Array E)
    (ch : ℕ → QuadShell.Challenge) (low high : Array E) (l : E → Array E)
    (point : Pick w 0 (fun a => (l a)[608]!) (w 608))
    (carrier : ∀ v : QuadShell.Challenge, Pick w 0 (fun a => (l a)[1633]! *
      sum e fun j => scale v[j]! (rotate (l a) e fun i => low[i]!)[j]!)
      (carried w e v low))
    (image : ∀ (v : QuadShell.Challenge) (row : ℕ → E),
      Pick w 0 (fun a => (l a)[609]! * sum 4 fun k =>
        (sum e fun j => scale v[j]! ((slices d e (l a) low)[k]!)[4*j]!) * row k)
        (∑ k : Fin 4, lifted w fit v low k * model (row k.val))) :
    Pick w 0 (fun a => mixedTerms d e count startT startE
      direct byBlock baseE baseT ch low high (l a))
      (projected w fit count startT startE direct byBlock baseE baseT ch low high) := by
  let eval := sum e fun j => direct[j]! * low[j]!
  let rowE := rowWeight 8 baseE high
  let rowT := rowWeight 32 baseT high
  unfold mixedTerms projected
  dsimp only
  apply Pick.sum
  intro b
  let i := startE+16*b.val
  have value := ((point.times eval).times byBlock[b.val]!).sub (carrier (ch b.val))
  exact (value.times (rowE i + QuadField.u * rowE (i+8))).sub
    (image (ch b.val) (fun k => rowT (startT+128*b.val+32*k)))

theorem pick_projected (w : ℕ → L) {d e : ℕ} (fit : 4*e ≤ d)
    (dim : d ≤ 1024) (short : e ≤ 256)
    (count startT startE : ℕ) (direct byBlock baseE baseT : Array E)
    (ch : ℕ → QuadShell.Challenge) (low high : Array E) :
    Pick w 0 (fun a => mixedTerms d e count startT startE
      direct byBlock baseE baseT ch low high (bank a))
      (projected w fit count startT startE direct byBlock baseE baseT ch low high) :=
  projected_general w fit count startT startE direct byBlock baseE baseT ch low high bank
    (select_direct w) (fun v => select_carrier w short v low)
    (fun v => select_image w fit dim v low)

end Cryptix.CertiAkita.Direct.Tail.Rows
