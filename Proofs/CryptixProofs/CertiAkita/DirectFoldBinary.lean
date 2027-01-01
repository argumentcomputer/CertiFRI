import CryptixProofs.CertiAkita.DirectFoldShift

/-!
# Separating the two binary compression paths

The shift by 304 applies to the complete second copy, including the
rotated setup term. The two levels use opposite signs on that term.
The input to `binaryAt` is in the model field so that the same
coefficients can be applied to physical cells after summing the cube.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F L model)
open Reduction.Projection (powers rotate suffix)

def binarySlot (w : ℕ → L) (setup : Array F) (o d j : ℕ) (k : Fin d) : L :=
  let slot := j+k.val
  let radix := powers (Reduction.Projection.scalar 2) 128
  let v := fun i => QuadField.embed setup[j+i]!
  if d = 32 then
    w (o+slot%256) * model radix[slot/256]! - twist w (o+256) v k
  else
    w (o+(256+slot%32)) * model radix[slot/32]! + twist w (o+288) v k

def binaryLevel (w : ℕ → L) (setup : Array F) (d count off : ℕ) (chi : ℕ → L) :=
  ∑ i : Fin count, ∑ k : Fin d,
    let j := d*i.val
    let slot := j+k.val
    binarySlot w setup 0 d j k * chi (off+slot) +
      binarySlot w setup 304 d j k * chi (off+count*d+slot)

def binaryAt (w : ℕ → L) (setup : Array F) (chi : ℕ → L) :=
  binaryLevel w setup 32 1024 0 chi + binaryLevel w setup 16 256 65536 chi

def binary (w : ℕ → L) (setup : Array F) (chi : ℕ → E) :=
  binaryAt w setup (fun i => model (chi i))

private theorem pickBranch {w : ℕ → L} {o : ℕ} {f g : E → E} {z y : L} (p : Prop)
    [Decidable p] (left : Pick w o f z) (right : Pick w o g y) :
    Pick w o (fun a => if p then f a else g a) (if p then z else y) := by
  split <;> rename_i h
  · simpa only [ite_eq_left h] using left
  · simpa only [ite_eq_right h] using right

private theorem pick_digit_source (w : ℕ → L) {o i : ℕ} (l : E → Array E)
    (pick : Pick w o (fun a => (l a)[i]!) (w (o+i))) (x : E) :
    Pick w o (fun a => (l a)[i]! * x) (w (o+i)*model x) :=
  pick.times x

private theorem pick_digit (w : ℕ → L) {o i : ℕ} (room : o+i < 1889) (x : E) :
    Pick w o (fun a => (bank a)[i]! * x) (w (o+i)*model x) :=
  pick_digit_source w bank (Pick.slot room) x

private theorem pick_setup (w : ℕ → L) {o i d : ℕ} (coord : i < 1894)
    (room : o+i+d ≤ 1889) (k : Fin d) (v : ℕ → E) :
    Pick w o (fun a => (bank a)[i]! * (rotate (bank a) d v)[k.val]!) (twist w (o+i) v k) :=
  Pick.shift coord (Pick.rot room v k)

private theorem pick_lo (w : ℕ → L) {o d : ℕ} (copy : o ≤ 304)
    (dim : d ≤ 32) (slot : ℕ) (k : Fin d) (v : ℕ → E) (x : E) :
    Pick w o (fun a =>
      (bank a)[slot%256]! * x - (bank a)[256]! * (rotate (bank a) d v)[k.val]!)
      (w (o+slot%256) * model x - twist w (o+256) v k) := by
  apply Pick.sub
  · exact pick_digit w (i:=slot%256) (by omega) x
  · exact pick_setup w (i:=256) (by decide) (by omega) k v

private theorem pick_hi (w : ℕ → L) {o d : ℕ} (copy : o ≤ 304)
    (dim : d ≤ 32) (slot : ℕ) (k : Fin d) (v : ℕ → E) (y : E) :
    Pick w o (fun a =>
      (bank a)[256+slot%32]! * y + (bank a)[288]! * (rotate (bank a) d v)[k.val]!)
      (w (o+(256+slot%32)) * model y + twist w (o+288) v k) := by
  apply Pick.add
  · exact pick_digit w (i:=256+slot%32) (by omega) y
  · exact pick_setup w (i:=288) (by decide) (by omega) k v

private theorem pick_raw (w : ℕ → L) {o d : ℕ} (copy : o ≤ 304)
    (dim : d ≤ 32) (slot : ℕ) (k : Fin d) (v : ℕ → E) (x y : E) :
    Pick w o (fun a => if d = 32 then
      (bank a)[slot%256]! * x - (bank a)[256]! * (rotate (bank a) d v)[k.val]!
    else
      (bank a)[256+slot%32]! * y + (bank a)[288]! * (rotate (bank a) d v)[k.val]!)
    (if d = 32 then w (o+slot%256) * model x - twist w (o+256) v k
    else w (o+(256+slot%32)) * model y + twist w (o+288) v k) := by
  exact pickBranch (d=32) (pick_lo w copy dim slot k v x) (pick_hi w copy dim slot k v y)

private theorem distribute (a b x y : E) : a*x+a*b*y = a*(x+b*y) := by
  apply QuadField.model_injective
  simp only [QuadField.model_add,QuadField.model_mul,mul_add,mul_assoc]

private theorem pick_pair {w : ℕ → L} {f : E → E} {s t : L} (x y : E)
    (fst : Pick w 0 f s) (snd : Pick w (0+304) f t) :
    Pick w 0 (fun a => f a * (x + (bank a)[304]! * y)) (s * model x + t * model y) := by
  have right := (Pick.shiftRight (o:=0) (j:=304) (by decide) snd).times y
  exact ((fst.times x).add right).change fun _ => distribute ..

theorem Pick.binaryLevel (w : ℕ → L) (setup : Array F) {d : ℕ}
    (dim : d ≤ 32) (count off : ℕ) (chi : ℕ → E) :
    Pick w 0 (fun a => binaryTerms d count off (bank a) setup chi)
      (Fold.binaryLevel w setup d count off (fun i => model (chi i))) := by
  unfold binaryTerms Fold.binaryLevel
  dsimp only
  apply Pick.sum
  intro i
  apply Pick.sum
  intro k
  let slot := d*i.val+k.val
  let radix := powers (Reduction.Projection.scalar 2) 128
  let v := fun n => QuadField.embed setup[d*i.val+n]!
  exact pick_pair (chi (off+slot)) (chi (off+count*d+slot))
    (pick_raw w (o:=0) (by decide) dim slot k v radix[slot/256]! radix[slot/32]!)
    (pick_raw w (o:=0+304) (by decide) dim slot k v radix[slot/256]! radix[slot/32]!)

theorem Pick.binary (w : ℕ → L) (setup : Array F) (chi : ℕ → E) :
    Pick w 0 (fun a => suffix (bank a) setup chi) (Fold.binary w setup chi) :=
  (Pick.binaryLevel w setup (le_refl 32) 1024 0 chi).add
    (Pick.binaryLevel w setup (by decide : 16 ≤ 32) 256 65536 chi)

end Cryptix.CertiAkita.Direct.Product.Fold
