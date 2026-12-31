import Cryptix.CertiAkita.QuadraticResponse

/-!
# Honest coefficient bounds for the 52-column quadratic response

Selecting a coefficient strand reduces the dimension-512 product to
a dimension-64 negacyclic product. For each output position a challenge
coefficient contributes to exactly one of the ordinary and wrapped
parts. Count the 31 unit and 10 double positions once.
-/

namespace Cryptix.CertiAkita.Fp128.QuadraticResponse

open OuterAir

theorem within_zero (n : Nat) : Within n 0 := Or.inl (Nat.zero_le _)

theorem within_add {a b : Nat} {x y : F} (hx : Within a x) (hy : Within b y) :
    Within (a+b) (x+y) := by
  simp only [Within, Fin.val_add] at *
  unfold q at *
  omega

theorem within_neg {a : Nat} {x : F} (hx : Within a x) : Within a (-x) := by
  unfold Within at *
  rw [Fin.val_neg]
  split <;> omega

/-- All signed base-1024 digits lie in [-512,511]. -/
theorem digit_bound (g : Grid) (i : Fin 8) (j : Fin 52) (k : Fin 512) :
    Within 512 (innerDigits g i j k) := by
  unfold innerDigits
  obtain ⟨u,hu,h⟩ := Gadget.balanced_mem 512 13
    (g.get ⟨(i.val*4 + j.val/13)*512 + k.val, by omega⟩) (j.val%13) (by decide)
  rw [h, Within, Fin.val_sub, Fin.val_ofNat, Fin.val_ofNat]
  unfold q
  omega

private def cost (xs : List F) :=
  (xs.filter Sparse.isUnit).length * 512 + (xs.filter Sparse.isDouble).length * 1024

private theorem cost_append (xs ys : List F) : cost (xs ++ ys) = cost xs + cost ys := by
  simp only [cost, List.filter_append, List.length_append]
  omega

private theorem term_bound {a x : F} (ha : Sparse.allowed a = true) (hx : Within 512 x) :
    Within (cost [a]) (a*x) := by
  simp only [Sparse.allowed, Sparse.isUnit, Sparse.isDouble, Bool.or_eq_true, beq_iff_eq] at ha
  rcases ha with ((rfl | rfl | rfl) | rfl | rfl)
  · rw [Fin.zero_mul]; exact within_zero _
  · rw [Fin.one_mul]; exact hx
  · rw [show -(1 : F)*x = -x by grind only]
    exact within_neg hx
  · rw [show (2 : F)*x = x+x by grind only]
    exact within_add (a := 512) (b := 512) hx hx
  · rw [show -(2 : F)*x = -(x+x) by grind only]
    exact within_neg (within_add (a := 512) (b := 512) hx hx)

private theorem sparse_sum (v : Vector F 64) (f : Nat → F)
    (h : ∀ i : Fin 64, Within (cost [v.get i]) (f i.val)) (n : Nat) (hn : n ≤ 64) :
    Within (cost (v.toList.take n)) (Poly.sum n f) := by
  induction n with
  | zero => exact within_zero _
  | succ n ih =>
    rw [Poly.sum, List.take_succ_eq_append_getElem (by simp; omega), cost_append, Vector.getElem_toList]
    exact within_add (ih (by omega)) (h ⟨n,hn⟩)

private theorem sub_sum (n : Nat) (x y : Nat → F) :
    Poly.sum n x - Poly.sum n y = Poly.sum n (fun i => x i - y i) := by
  induction n with
  | zero => rw [Poly.sum,Poly.sum,Poly.sum]; grind only
  | succ n ih => rw [Poly.sum,Poly.sum,Poly.sum,← ih]; grind only

theorem sparse_product (v : Vector F 64) (hv : Sparse.Valid v) (x : Poly q 64)
    (hx : ∀ k, Within 512 (x k)) (k : Fin 64) :
    Within (51*512) (Poly.mul v.get x k) := by
  have full : cost (v.toList.take 64) = 51*512 := by
    rw [List.take_of_length_le (by simp), cost, hv.1, hv.2.1]
  have val (i : Nat) : Within 512 (Poly.read x i) := by
    rw [Poly.read]
    split
    · exact hx _
    · exact within_zero _
  rw [← full, Poly.mul, Poly.conv, Poly.conv, sub_sum]
  apply sparse_sum v _ _ 64 (Nat.le_refl _)
  intro i
  have allowed : Sparse.allowed (v.get i) = true := by
    have h := List.all_eq_true.mp hv.2.2 _ (List.getElem_mem
      (l := v.toList) (n := i.val) (by simp))
    rw [Vector.getElem_toList] at h
    exact h
  rw [show Poly.read v.get i.val = v.get i by simp [Poly.read]]
  rw [ite_eq_left (show i.val ≤ 64 + k.val by omega)]
  by_cases hi : i.val ≤ k.val
  · rw [ite_eq_left hi, show Poly.read x (64+k.val-i.val) = 0 by rw [Poly.read, dite_eq_right (by omega)], Fin.mul_zero]
    rw [show ∀ a : F, a - 0 = a by intro; grind only]
    exact term_bound allowed (val _)
  · rw [ite_eq_right hi, show ∀ a : F, 0 - a = -a by intro; grind only]
    exact within_neg (term_bound allowed (val _))

private theorem embedded_product (v : Vector F 64) (hv : Sparse.Valid v) (x : Poly q 512)
    (hx : ∀ k, Within 512 (x k)) (k : Fin 512) :
    Within (51*512) (Poly.mul (Poly.embed 8 v.get) x k) := by
  let u : Fin 8 := ⟨k.val % 8, by omega⟩
  let j : Fin 64 := ⟨k.val / 8, by omega⟩
  have h := sparse_product v hv (Poly.select (d := 64) u x) (fun _ => hx _) j
  rw [← Poly.select_mul_embed, Poly.select] at h
  simpa only [show (⟨8*j.val+u.val, Poly.index_lt j.isLt u.isLt⟩ : Fin (8*64)) = k
    by exact Fin.ext (Nat.div_add_mod _ _)] using h

private theorem blocks_bound (f : Nat → F) (hf : ∀ i, i < 8 → Within (51*512) (f i))
    (n : Nat) (hn : n ≤ 8) : Within (n*(51*512)) (Poly.sum n f) := by
  induction n with
  | zero => exact within_zero _
  | succ n ih =>
    rw [Nat.succ_mul, Poly.sum]
    exact within_add (ih (by omega)) (hf n hn)

theorem response_bound (g : Grid) (c : Challenges) (hc : ∀ i, Sparse.Valid (c.get i)) :
    Bounded (response g c) := by
  intro j k
  change Within (8*(51*512)) (((packedResponse g (polys c)).get j).get k)
  have h := congrFun (congrFun (packedResponse_correct g (polys c)) j) k
  rw [h, Fp128.response, Poly.addRows]
  apply blocks_bound _ _ _ (Nat.le_refl _)
  intro i hi
  simp only [Poly.column, sourceBlock, hi, ↓reduceDIte, polys]
  exact embedded_product _ (hc _) _ (digit_bound g _ _) _

theorem response_checked {b : ByteArray} {c : Challenges} (h : challenges? b = some c)
    (g : Grid) : check (response g c) = true :=
  (check_iff _).mpr (response_bound g c (challenges_valid h))

end Cryptix.CertiAkita.Fp128.QuadraticResponse
