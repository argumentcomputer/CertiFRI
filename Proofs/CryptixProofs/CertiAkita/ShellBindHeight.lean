import CryptixProofs.CertiAkita.ShellBindRecovered
import Cryptix.CertiAkita.QuadraticResponseBounds

/-!
# Honest height of a signed-unit response

For each output coefficient a challenge term contributes to either
the ordinary sum or the wrapped sum, never both. A nonzero unit
costs at most the source height. Selection of a coefficient strand
removes the stride, so the bound uses the profile weight, fold arity
and digit radius without a carrier-dimension factor.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell.Bind

open QuadraticResponse (Within within_zero within_add within_neg)
open scoped Fin.CommRing

variable {d n h m r radius weight : ℕ}

private def cost (radius : ℕ) (xs : List F) :=
  (xs.filter Sparse.isUnit).length * radius

private theorem term {a x : F} (valid : UnitShell.allowed a = true) (small : Within radius x) :
    Within (cost radius [a]) (a*x) := by
  simp only [UnitShell.allowed,Sparse.isUnit,Bool.or_eq_true,beq_iff_eq] at valid
  rcases valid with rfl | rfl | rfl
  · rw [zero_mul]; exact within_zero _
  · rw [one_mul]
    simpa only [cost,show ([(1 : F)].filter Sparse.isUnit).length = 1 by decide,one_mul]
  · rw [neg_one_mul]
    simpa only [cost,show ([(-1 : F)].filter Sparse.isUnit).length = 1 by decide,one_mul]
      using within_neg small

private theorem accumulate (v : Vector F d) (f : ℕ → F)
    (small : ∀ i : Fin d, Within (cost radius [v.get i]) (f i.val))
    (k : ℕ) (hk : k ≤ d) :
    Within (cost radius (v.toList.take k)) (Poly.sum k f) := by
  induction k with
  | zero => exact within_zero _
  | succ k ih =>
    rw [Poly.sum,List.take_succ_eq_append_getElem (by simp;omega),Vector.getElem_toList,
      cost,List.filter_append,List.length_append,Nat.add_mul]
    exact within_add (ih (by omega)) (small ⟨k,hk⟩)

private theorem subtract_sums (a b : ℕ → F) (length : ℕ) :
    Poly.sum length a - Poly.sum length b = Poly.sum length (fun j => a j - b j) := by
  induction length with
  | zero => rw [Poly.sum,Poly.sum,Poly.sum,sub_self]
  | succ k ih => rw [Poly.sum,Poly.sum,Poly.sum,←ih];ring

theorem unit_product (v : Vector F d) (valid : Valid weight v) (x : Poly q d)
    (small : ∀ j, Within radius (x j)) (k : Fin d) :
    Within (weight*radius) (Poly.mul v.get x k) := by
  have total : cost radius (v.toList.take d) = weight*radius := by
    rw [List.take_of_length_le (by simp),cost,valid.1]
  have entry (i : ℕ) : Within radius (Poly.read x i) := by
    rw [Poly.read]
    split
    · exact small _
    · exact within_zero _
  rw [←total,Poly.mul,Poly.conv,Poly.conv,subtract_sums]
  refine accumulate v _ (fun i => ?_) d le_rfl
  have ok := List.all_eq_true.mp valid.2 _
    (List.getElem_mem (l := v.toList) (n := i.val) (by simp))
  rw [Vector.getElem_toList] at ok
  rw [show Poly.read v.get i.val = v.get i by simp [Poly.read],
    ite_eq_left (show i.val ≤ d+k.val by omega)]
  by_cases low : i.val ≤ k.val
  · have high : Poly.read x (d+k.val-i.val) = 0 := by rw [Poly.read,dite_eq_right (by omega)]
    rw [ite_eq_left low,high,mul_zero,sub_zero]
    exact term ok (entry _)
  · rw [ite_eq_right low,zero_sub]
    exact within_neg (term ok (entry _))

theorem embedded_product (positive : 0 < h) (v : Vector F d) (valid : Valid weight v)
    (x : Poly q (h*d)) (small : ∀ j, Within radius (x j)) (k : Fin (h*d)) :
    Within (weight*radius) (Poly.mul (Poly.embed h v.get) x k) := by
  let u : Fin h := ⟨k.val%h,Nat.mod_lt _ positive⟩
  let j : Fin d := ⟨k.val/h,Nat.div_lt_of_lt_mul k.isLt⟩
  have hx := unit_product v valid (Poly.select u x) (fun _ => small _) j
  rw [←Poly.select_mul_embed,Poly.select] at hx
  have pos : (⟨h*j.val+u.val,Poly.index_lt j.isLt u.isLt⟩ : Fin (h*d)) = k :=
    Fin.ext (Nat.div_add_mod _ _)
  rwa [pos] at hx

private theorem terms {limit : ℕ} (f : ℕ → F) (k : ℕ)
    (small : ∀ i, i < k → Within limit (f i)) : Within (k*limit) (Poly.sum k f) := by
  induction k with
  | zero => exact within_zero _
  | succ k ih =>
    rw [Nat.succ_mul,Poly.sum]
    exact within_add (ih (fun i hi => small i (by omega))) (small k (by omega))

variable {p : Profile} {xs : Vector (Packed (h*p.d) n) m}

theorem fold_height (positive : 0 < h) (small : ∀ i, Height radius (xs.get i))
    (ds : Recover.Digests m) :
    Height (foldHeight p m radius) (Recover.fold p h ds xs) := by
  intro j k
  rw [Recover.read_fold,Recover.combine,Poly.addRows,foldHeight,Nat.mul_assoc]
  apply terms
  intro i hi
  simp only [Poly.column,hi,↓reduceDIte,Recover.read_challenge]
  exact embedded_product positive _ (draw_valid p _) _ (small _ j) k

theorem honest_bounded (positive : 0 < h) (room : 2*radius < q)
    (small : ∀ i, Digits radius (xs.get i)) (A : RingMatrix q (h*p.d) r n)
    (ds : Recover.Digests m) :
    boundedCheck p h (foldHeight p m radius) A (Recover.publicImages A xs)
      ds (Recover.fold p h ds xs) = true := by
  rw [boundedCheck,Bool.and_eq_true,fits_iff]
  exact ⟨fold_height positive (fun i => digits_height room (small i)) ds,Recover.honest_rows ..⟩

end Cryptix.CertiAkita.Fp128.UnitShell.Bind
