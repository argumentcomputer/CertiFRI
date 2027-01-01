import CryptixProofs.CertiAkita.BookTerminalRows
import Cryptix.CertiAkita.RingLaws

/-!
# Six-block terminal equations

The first five terms are computed over transmitted rings. Recovery checks
the sixth product against the residual. The equation below ranges over
all six blocks in one completed array with the actual block stride.
-/

namespace Cryptix.CertiAkita.BookTerminal

open BookSparse (Challenge)
open BookRing (poly)
open Fp128 (F q)

def challenge (cs : Array Challenge) (i : Nat) : Array F :=
  ((cs[i]?).map Challenge.row).getD #[]

def term (cs : Array Challenge) (v : Array F) (width row i : Nat) : Poly q 64 :=
  Poly.mul (poly 64 (challenge cs i)) (poly 64 (ring v (i*width+row)))

def folded (cs : Array Challenge) (v : Array F) (width row : Nat) : Poly q 64 :=
  fun k => Poly.sum 6 fun i => term cs v width row i k

theorem poly_ofFn (x : Poly q 64) : poly 64 (Array.ofFn x) = x := by
  funext k
  simp only [poly,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left k.isLt,
    Option.getD_some]

theorem poly_add (x y : Array F) (k : Fin 64) :
    poly 64 (BookRing.add x y) k = poly 64 x k + poly 64 y k := by
  rw [BookRing.add,BookRing.table,poly_ofFn]
  rfl

theorem poly_inverse {c inv : Array F} (ok : BookRing.inverse? c = some inv) :
    inv.size = 64 ∧ Poly.mul (poly 64 c) (poly 64 inv) = Poly.one := by
  obtain ⟨_,len,eq⟩ := BookRing.inverse_spec ok
  have h := congrArg (poly 64) eq
  rw [poly_ofFn,BookRing.one,BookRing.table,poly_ofFn] at h
  exact ⟨len,h⟩

private def addTerm (cs : Array Challenge) (v : Array F) (width row : Nat)
    (acc : Array F) (i : Nat) : Array F :=
  BookRing.add acc (BookRing.mul 64 (challenge cs i) (ring v (i*width+row)))

theorem partial_eq (cs : Array Challenge) (v : Array F) (width row : Nat) (k : Fin 64) :
    poly 64 (partialSum cs v width row) k =
      Poly.sum 5 (fun i => term cs v width row i k) := by
  have aux (n : Nat) :
      poly 64 ((List.range n).foldl (addTerm cs v width row) (Array.replicate 64 0)) k =
        Poly.sum n (fun i => term cs v width row i k) := by
    induction n with
    | zero => simp [poly,Poly.sum,k.isLt]
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
        addTerm,poly_add,ih,BookRing.mul_eq,poly_ofFn,Poly.sum]
      rfl
  exact aux 5

private theorem appendTerm {n : Nat} (a b : Nat → F) (x : F)
    (same : ∀ i, i < n → a i = b i) (last : a n = x) :
    Poly.sum (n+1) a = Poly.sum n b + x := by
  rw [Poly.sum,Poly.sum_congr n same,last]

attribute [local irreducible] BookRing.recover? partialSum Poly.sum Poly.mul

theorem complete {cs : Array Challenge} {v tail cInv target x : Array F}
    {width row : Nat} {c : Challenge}
    (size : v.size = 5*width*64) (idx : row < width) (pick : cs[5]? = some c)
    (read : BookRing.recover? c.row cInv (partialSum cs v width row) target = some x)
    (slice : ring tail row = x) :
    folded cs (v ++ tail) width row = poly 64 target := by
  funext k
  have h := congrArg (fun a => poly 64 a k) (BookRing.recover_spec read).2
  rw [poly_add,partial_eq,poly_ofFn] at h
  rw [← h,folded]
  refine appendTerm (n := 5) (fun i => term cs (v ++ tail) width row i k)
    (fun i => term cs v width row i k) (Poly.mul (poly 64 c.row) (poly 64 x) k) ?_ ?_
  · intro i hi
    have small := Nat.mul_le_mul_right width (show i+1 ≤ 5 from hi)
    rw [Nat.succ_mul] at small
    rw [term,term,ring_left _ _ _ (by omega)]
  · have last : challenge cs 5 = c.row := by simp [challenge,pick]
    rw [term,last,ring_right _ _ _ _ size,slice]

end Cryptix.CertiAkita.BookTerminal
