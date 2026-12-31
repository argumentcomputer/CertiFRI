import CryptixProofs.CertiAkita.MatrixWitness
import CryptixProofs.CertiAkita.MeterBits

/-!
# Bit layout of the bounded signed matrix output

The three header bits are presence and a little-endian stage number.
Each live coefficient stores the unsigned value obtained by adding
the stage limit. Bits are least significant first, inside coefficients
ordered by column and then by polynomial index. Unused bits are zero.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits

open Fp128.CommitBinding (Stage)
open Meter (Word)

def width : Stage → ℕ
  | .a => 20
  | .b => 4
  | .first | .last => 2

def active (t : Stage) := t.width * t.dimension * width t

abbrev capacity := 532480

theorem fits (t : Stage) : active t ≤ capacity ∧ 2 * limit t < 2 ^ width t := by
  cases t <;> decide

def scalar (t : Stage) (x : ℤ) : Word (width t) :=
  fun i => (BitVec.ofNat (width t) (x + limit t).toNat).getLsbD i.val

theorem scalar_inj {t : Stage} {x y : ℤ} (hx : x.natAbs ≤ limit t)
    (hy : y.natAbs ≤ limit t) (h : scalar t x = scalar t y) : x = y := by
  have bits : BitVec.ofNat (width t) (x + limit t).toNat =
      BitVec.ofNat (width t) (y + limit t).toNat :=
    BitVec.eq_of_getLsbD_eq fun i hi => congrFun h ⟨i,hi⟩
  have e := congrArg BitVec.toNat bits
  have cap := (fits t).2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at e
  omega

def slot (t : Stage) :
    (Fin t.width × Fin t.dimension) × Fin (width t) ≃ Fin (active t) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

def body (w : Witness) : Word capacity := fun i =>
  if h : i.val < active w.stage then
    let p := (slot w.stage).symm ⟨i.val,h⟩
    scalar w.stage (w.coeff p.1.1 p.1.2) p.2
  else false

theorem read (w : Witness) (j : Fin w.stage.width) (k : Fin w.stage.dimension)
    (b : Fin (width w.stage)) :
    body w (Fin.castLE (fits w.stage).1 (slot w.stage ((j,k),b))) =
      scalar w.stage (w.coeff j k) b := by
  simp [body]

def header : Stage → Word 3
  | .a => ![true,false,false]
  | .b => ![true,true,false]
  | .first => ![true,false,true]
  | .last => ![true,true,true]

theorem present (t : Stage) : header t 0 = true := by cases t <;> rfl

theorem header_inj : Function.Injective header := by
  intro t u h
  have a := congrFun h 1
  have b := congrFun h 2
  cases t <;> cases u <;> first | rfl | contradiction

def word (w : Witness) : Word (3 + capacity) := Fin.append (header w.stage) (body w)

def Valid (w : Witness) := ∀ j k, (w.coeff j k).natAbs ≤ limit w.stage

theorem word_inj {u v : Witness} (hu : Valid u) (hv : Valid v) (eq : word u = word v) :
    u = v := by
  have same : u.stage = v.stage := by
    apply header_inj
    funext i
    have h := congrFun eq (Fin.castAdd capacity i)
    rwa [word,word,Fin.append_left,Fin.append_left] at h
  obtain ⟨t,x⟩ := u
  obtain ⟨r,y⟩ := v
  change t = r at same
  subst r
  have bodies : body ⟨t,x⟩ = body ⟨t,y⟩ := by
    funext i
    have h := congrFun eq (Fin.natAdd 3 i)
    rwa [word,word,Fin.append_right,Fin.append_right] at h
  apply congrArg (Witness.mk t)
  funext j k
  apply scalar_inj (hu j k) (hv j k)
  funext b
  exact (read ⟨t,x⟩ j k b).symm.trans
    ((congrFun bodies _).trans (read ⟨t,y⟩ j k b))

end Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits
