import CryptixProofs.CertiAkita.LinkDigestRate
import CryptixProofs.CertiAkita.LinkCombined

/-!
# Post-report streams and their concrete specialization

Three disjoint windows of sixteen candidate digests are read in
r,s,w order. The bijection between one 48-slot row and three rows
is exact and does not condition on success of any rejection sampler.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open Cryptix.CertiFRI.Oracle
open Fp128 (F le)
open Fp128.Ext (scalar)
open LinkDigest (Row toDigest)


abbrev PostRow := Qrom.Chain.Row 47

def postIndex (j : Fin 3) (i : Fin 16) : Fin 48 := ⟨j.val*16+i.val,by omega⟩

def window (v : PostRow) (j : Fin 3) : Row := fun i => v (postIndex j i)

def post (v : PostRow) (j : Fin 3) : Option F := LinkDigest.read (window v j)

def splitPost (v : PostRow) : (Row × Row) × Row := ((window v 0,window v 1),window v 2)

def mergePost (u : (Row × Row) × Row) : PostRow := fun i =>
  if a : i.val < 16 then u.1.1 ⟨i.val,a⟩
  else if b : i.val < 32 then u.1.2 ⟨i.val-16,by omega⟩
  else u.2 ⟨i.val-32,by omega⟩

theorem merge_split (v : PostRow) : mergePost (splitPost v) = v := by
  funext i
  simp only [mergePost,splitPost,window]
  split
  · apply congrArg v
    exact Fin.ext (by simp [postIndex])
  · split
    · apply congrArg v
      exact Fin.ext (by simp only [postIndex,Fin.val_one]; omega)
    · apply congrArg v
      exact Fin.ext (by simp only [postIndex,show (2 : Fin 3).val = 2 from rfl]; omega)

theorem split_merge (u : (Row × Row) × Row) : splitPost (mergePost u) = u := by
  apply Prod.ext
  · apply Prod.ext
    · funext i
      simp only [splitPost,window,mergePost,postIndex,Fin.val_zero,Nat.zero_mul,Nat.zero_add,
        dite_eq_left i.isLt]
    · funext i
      simp only [splitPost,window,mergePost,postIndex,Fin.val_one,Nat.one_mul,
        dite_eq_right (show ¬ 16+i.val < 16 by omega),
        dite_eq_left (show 16+i.val < 32 by omega)]
      apply congrArg u.1.2
      exact Fin.ext (by dsimp only; omega)
  · funext i
    simp only [splitPost,window,mergePost,postIndex,show (2 : Fin 3).val = 2 from rfl,
      dite_eq_right (show ¬ 2*16+i.val < 16 by omega),
      dite_eq_right (show ¬ 2*16+i.val < 32 by omega)]
    apply congrArg u.2
    exact Fin.ext (by dsimp only; omega)

def splitEquiv : PostRow ≃ (Row × Row) × Row := ⟨splitPost,mergePost,merge_split,split_merge⟩

private theorem first_same (xs : List ℕ) (f g : ℕ → Option F)
    (agree : ∀ i ∈ xs, f i = g i) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have tail := ih (fun j h => agree j (List.mem_cons_of_mem _ h))
    rw [List.findSome?,List.findSome?,agree i (List.mem_cons_self ..),tail]

attribute [local irreducible] List.findSome? Fp128.readScalar? WideAir.hashParts

theorem post_concrete (v : PostRow) (d : P3.Digest64) (j : Fin 3)
    (agree : ∀ i, v (postIndex j i) = toDigest (WideAir.hashParts "IX.Akita.LDraw01"
      [d.toBytes,le 4 j.val,le 4 i.val])) :
    post v j = LinkWire.draw? d j.val := by
  unfold post LinkDigest.read LinkWire.draw?
  apply first_same
  intro n mem
  have live := List.mem_range.mp mem
  rw [LinkDigest.trial,dite_eq_left live,window,agree]
  exact congrArg (fun b => Fp128.readScalar? b 0)
    (Cryptix.CertiBlake2b.P3Bridge.toBytes_ofP3Digest _)

end Cryptix.CertiAkita.LinkCoin
