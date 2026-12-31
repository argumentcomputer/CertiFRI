import CryptixProofs.CertiAkita.V7Tape
import CryptixProofs.CertiAkita.V7SampleFill
import CryptixProofs.CertiAkita.V7SampleBits
import CryptixProofs.CertiAkita.V7Sponge

/-!
# A concrete independent-block realization of the finite sponge answer

One lane provides the digest. The remaining lanes hold the field and
bit tapes. Auxiliary values are used only on rejection. Erasing them
from an actually successful set of reads preserves all returned coins.
This finite ideal layout does not model physical duplex buffering.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Pool

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open V7Sample (Source fill pad32 extModel)
open scoped Classical

abbrev Lane := Digest64 × Fp5Model

variable (p : FriParams)

abbrev length := Tape.lanes (Tape.groups p) + 1
abbrev Bank := Fin (length p) → Lane
abbrev Blocks := Fin (length p) → Digest64

def real (a : Bank p) : Blocks p := fun j => (a j).1
def split (ds : Blocks p) := Tape.split (Tape.groups p) (fun j => ds j.succ)
def aux (a : Bank p) (i : Fin 32) :=
  (a (Fin.castLE (show 32 ≤ Tape.lanes (Tape.groups p) by unfold Tape.lanes;omega) i).succ).2

def bit (ds : Blocks p) (i : Fin (p.numQueries+1)) :=
  pad32 ((split p ds).2 (Fin.castLE (Tape.padded p).1 i))

def fields (a : Bank p) (i : Fin 32) : Source := ((split p (real p a)).1 i,aux p a i)

def coin (a : Bank p) : Coins 32 (p.numQueries+1) 32 :=
  (fun i => fill (fields p a i), bit p (real p a))

def digest (a : Bank p) := (a 0).1

theorem digest_balanced : Balanced (digest p) :=
  Balanced.fst.comp (Balanced.eval (0 : Fin (length p)))

private theorem low : Balanced pad32 :=
  (Balanced.finMod (w := 64) (b := 32) (by decide)).comp (Balanced.of_equiv uint64EquivFin)

private theorem combine (U V Z : Type) :
    Balanced (fun x : ((Fin 32 → U) × Z) × (Fin 32 → V) =>
      (fun i => (x.1.1 i,x.2 i),x.1.2)) := by
  let e : ((Fin 32 → U) × Z) × (Fin 32 → V) ≃ (Fin 32 → U × V) × Z := {
    toFun x := (fun i => (x.1.1 i,x.2 i),x.1.2)
    invFun y := ((fun i => (y.1 i).1,y.2),fun i => (y.1 i).2)
    left_inv _ := rfl
    right_inv _ := rfl }
  exact Balanced.of_equiv e

theorem coin_balanced : Balanced (coin p) := by
  let g := Tape.groups p
  let n := Tape.lanes g
  let m : 32 ≤ n := by unfold n Tape.lanes;omega
  have separate : Balanced (fun x : Fin n → Lane =>
      (fun i => (x i).1,fun i => (x i).2)) :=
    Balanced.of_equiv (Equiv.arrowProdEquivProdArrow (Fin n)
      (fun _ => Digest64) (fun _ => Fp5Model))
  have tail : Balanced (fun x : Bank p => fun i : Fin n => x i.succ) :=
    Balanced.precomp_injective (Fin.succ_injective n)
  have keep : Balanced (fun v : Fin n → Fp5Model => fun i => v (Fin.castLE m i)) :=
    Balanced.precomp_injective (Fin.castLE_injective m)
  have group := ((Balanced.of_equiv (Tape.split g)).prodMap keep).comp (separate.comp tail)
  have read := (combine _ _ _).comp group
  have slots : Balanced (fun v : Fin (g*8) → UInt64 => fun i =>
      pad32 (v (Fin.castLE (Tape.padded p).1 i))) :=
    low.postcomp.comp (Balanced.precomp_injective (Fin.castLE_injective (Tape.padded p).1))
  have h := ((V7Sample.fill_product (Fin 32)).prodMap slots).comp read
  exact h.congr fun _ => rfl

theorem on_success (a : Bank p) (i : Fin 32) {z : Fp5Model}
    (h : extModel ((split p (real p a)).1 i) = some z) : (coin p a).1 i = z :=
  V7Sample.on_success h _

theorem bit_value (a : Bank p) (i : Fin (p.numQueries+1)) {n : ℕ} (small : n ≤ 32) :
    ((coin p a).2 i).val % 2^n =
      ((split p (real p a)).2 (Fin.castLE (Tape.padded p).1 i)).toNat % 2^n :=
  V7Sample.pad_mod _ small

end Cryptix.CertiAkita.V7.Pool
