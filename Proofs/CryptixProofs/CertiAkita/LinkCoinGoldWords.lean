import CryptixProofs.CertiAkita.LinkCoinGoldData
import CryptixProofs.CertiAkita.LinkLiftData

/-!
# Five distinct low words selected from the mixer tape

For each fixed tuple of trial indices the projection to the five low
words is balanced. A successful draw of a particular quintic value
forces one of these projections to its exact canonical words.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 Fp5Model)
open Cryptix.CertiFRI.Oracle (Balanced)
open Qrom (words unpack)

abbrev GoldChoice := Fin 5 → Fin 16
abbrev GoldWords := Fin 5 → Fin (2^64)

def goldWords (z : Fp5Model) : GoldWords := fun i =>
  ⟨(LinkLift.component z i).val,(LinkLift.component z i).val_lt.trans
    (by unfold Goldilocks.order; decide)⟩

def pickedWords (p : GoldChoice) (v : GoldRow) : GoldWords :=
  fun i => (v (goldIndex i (p i))).w0.toFin

theorem goldIndex_injective (p : GoldChoice) :
    Function.Injective (fun i => goldIndex i (p i)) := by
  intro i j eq
  have same : 16*i.val + (p i).val = 16*j.val + (p j).val := congrArg Fin.val eq
  apply Fin.ext
  omega

theorem lowWord_balanced :
    Balanced (fun d : Digest64 => (d.w0.toFin : Fin (2^64))) := by
  have lo : Balanced (fun d : Digest64 => (unpack d).1) :=
    Balanced.fst.comp (Balanced.of_equiv words)
  refine ((Balanced.finMod (w := 128) (b := 64) (by decide)).comp lo).congr ?_
  intro d
  apply Fin.ext
  change (d.w0.toNat + 2^64 * d.w1.toNat) % 2^64 = d.w0.toNat
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show d.w0.toNat < 2^64 from d.w0.toNat_lt)]

theorem picked_balanced (p : GoldChoice) : Balanced (pickedWords p) :=
  (Balanced.postcomp (ι := Fin 5) lowWord_balanced).comp
    (Balanced.precomp_injective (goldIndex_injective p))

theorem gold_hit {v : GoldRow} {i : Fin 5} {x : Goldilocks} (h : gold v i = some x) :
    ∃ k : Fin 16, (v (goldIndex i k)).w0 = x.val := by
  obtain ⟨k,live,ok,_⟩ := LinkWire.earliest h
  rw [goldTrial,dite_eq_left live,Goldilocks.ofCanonical?] at ok
  split at ok
  · obtain rfl := Option.some.inj ok
    exact ⟨⟨k,live⟩,rfl⟩
  · contradiction

theorem goldWords_component (g : Array Goldilocks) (i : Fin 5) :
    (goldWords (GoldilocksExt5.ofBasis g).toModel i).val =
      (g[i.val]?.getD Goldilocks.zero).toNat := by
  have component : LinkLift.component (GoldilocksExt5.ofBasis g).toModel i =
      (g[i.val]?.getD Goldilocks.zero).toZMod := by
    fin_cases i <;> rfl
  change (LinkLift.component (GoldilocksExt5.ofBasis g).toModel i).val = _
  rw [component]
  exact ZMod.val_natCast_of_lt (Goldilocks.toNat_lt_order _)

theorem golds_picked {v : GoldRow} {g : Array Goldilocks} (ok : golds v = some g) :
    ∃ p : GoldChoice, pickedWords p v = goldWords (GoldilocksExt5.ofBasis g).toModel := by
  have each (i : Fin 5) : ∃ k : Fin 16, (v (goldIndex i k)).w0.toFin =
      goldWords (GoldilocksExt5.ofBasis g).toModel i := by
    obtain ⟨k,hit⟩ := gold_hit (golds_at ok i)
    refine ⟨k,Fin.ext ?_⟩
    rw [goldWords_component,Array.getElem?_eq_getElem (i.isLt.trans_eq (golds_size ok).symm),
      Option.getD_some,hit]
    rfl
  choose p hp using each
  exact ⟨p,funext hp⟩

end Cryptix.CertiAkita.LinkCoin
