import Cryptix.CertiAkita.OuterLogUp
import CryptixProofs.CertiAkita.Fp128Ext
import Mathlib.Algebra.BigOperators.Fin

/-!
# Rational invariant for the executable outer LogUp tree

The root denominator is the product of all leaf denominators. When it is
nonzero, division in the quadratic field gives the sum of the leaf ratios.
The final checker theorem includes all nonzero tests and the signed public
contribution. It makes no assumptions about the tree's gate equations.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterLogUp

open Fp128 Fp128.Ext

theorem toK_nonzero (x : Ext) : toK x ≠ 0 ↔ x ≠ 0 := by
  rw [← toK_zero, toK_injective.ne_iff]

private theorem embed_nat (n : ℕ) : toK (Ext.embed (Fin.ofNat q n)) = (n : K) := by
  rw [toK_embed, show scalar (Fin.ofNat q n) = n from rfl, map_natCast]

theorem signed_eq (m : ℤ) : toK (signed m) = (m : K) := by
  cases m with
  | ofNat n => rw [signed, embed_nat]; exact (Int.cast_natCast n).symm
  | negSucc n => rw [signed, toK_neg, embed_nat, Int.cast_negSucc]

def value (a : Node) : K := toK a.num / toK a.den

theorem binary_nonzero (a b : Node) :
    (binary a b).den ≠ 0 ↔ a.den ≠ 0 ∧ b.den ≠ 0 := by
  rw [← toK_nonzero, binary, toK_mul, mul_ne_zero_iff, toK_nonzero, toK_nonzero]

theorem binary_value (a b : Node) (ha : a.den ≠ 0) (hb : b.den ≠ 0) :
    value (binary a b) = value a + value b := by
  simp only [binary, value, toK_add, toK_mul]
  rw [div_add_div _ _ ((toK_nonzero _).mpr ha) ((toK_nonzero _).mpr hb),
    mul_comm (toK b.num) (toK a.den)]

theorem quad_value (a b c d : Node) (ha : a.den ≠ 0) (hb : b.den ≠ 0)
    (hc : c.den ≠ 0) (hd : d.den ≠ 0) :
    value (quad a b c d) = value a + value b + value c + value d := by
  rw [quad, binary_value _ _ ((binary_nonzero ..).mpr ⟨ha, hb⟩)
      ((binary_nonzero ..).mpr ⟨hc, hd⟩),
    binary_value a b ha hb, binary_value c d hc hd, add_assoc (value a + value b)]

theorem gate2_eq (a b : Node) (lam : Ext) :
    toK (gate2 a b lam) =
      (toK a.num * toK b.den + toK b.num * toK a.den) +
        toK lam * (toK a.den * toK b.den) := by
  simp only [gate2, mix, binary, toK_add, toK_mul]

theorem gate4_eq (a b c d : Node) (lam : Ext) :
    toK (gate4 a b c d lam) =
      (toK a.num * toK b.den + toK b.num * toK a.den) * (toK c.den * toK d.den) +
      (toK c.num * toK d.den + toK d.num * toK c.den) * (toK a.den * toK b.den) +
      toK lam * ((toK a.den * toK b.den) * (toK c.den * toK d.den)) := by
  simp only [gate4, mix, quad, binary, toK_add, toK_mul]

private def childEquiv (d : ℕ) : Fin (2^d) × Fin 4 ≃ Fin (2^(d+2)) where
  toFun x := child d x.1 x.2
  invFun t := (⟨t.val/4, (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr
      (t.isLt.trans_eq (by rw [Nat.pow_add]))⟩,
    ⟨t.val%4, Nat.mod_lt _ (by decide)⟩)
  left_inv := by
    intro ⟨i,j⟩
    apply Prod.ext <;> apply Fin.ext <;> simp only [child] <;> omega
  right_inv := by intro t; apply Fin.ext; exact Nat.div_add_mod t.val 4

theorem layer_get (d : ℕ) (xs : Vector Node (2^(d+2))) (i : Fin (2^d)) :
    (layer d xs).get i = quad (xs.get (child d i 0)) (xs.get (child d i 1))
      (xs.get (child d i 2)) (xs.get (child d i 3)) := by
  change (layer d xs)[i.val] = _
  rw [layer, Vector.getElem_ofFn]

/-- This product equality also holds in the rejected zero case. -/
theorem root_product (bits : ℕ) (xs : Vector Node (2^bits)) :
    toK (build bits xs).root.den = ∏ i, toK (xs.get i).den := by
  induction bits, xs using build.induct with
  | case1 xs =>
    change _ = ∏ i : Fin 1, _
    rw [Fin.prod_univ_one]
    rfl
  | case2 xs =>
    change _ = ∏ i : Fin 2, _
    rw [Fin.prod_univ_two]
    exact toK_mul _ _
  | case3 d xs ih =>
    rw [build]
    dsimp only
    rw [ih, ← Equiv.prod_comp (childEquiv d) (fun i => toK (xs.get i).den),
      Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [layer_get, Fin.prod_univ_four]
    simp only [quad, binary, toK_mul, childEquiv, Equiv.coe_fn_mk, mul_assoc]

theorem root_nonzero (bits : ℕ) (xs : Vector Node (2^bits)) :
    (build bits xs).root.den ≠ 0 ↔ ∀ i, (xs.get i).den ≠ 0 := by
  rw [← toK_nonzero, root_product]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, toK_nonzero]

/-- Both the binary top layer and all four-way layers preserve the
rational sum. Every required division is justified by a nonzero leaf. -/
theorem root_value (bits : ℕ) (xs : Vector Node (2^bits))
    (hn : (build bits xs).root.den ≠ 0) :
    value (build bits xs).root = ∑ i, value (xs.get i) := by
  have leaves := (root_nonzero ..).mp hn
  induction bits, xs using build.induct with
  | case1 xs =>
    change _ = ∑ i : Fin 1, _
    rw [Fin.sum_univ_one]
    rfl
  | case2 xs =>
    change _ = ∑ i : Fin 2, _
    rw [Fin.sum_univ_two]
    exact binary_value _ _ (leaves 0) (leaves 1)
  | case3 d xs ih =>
    rw [build] at hn ⊢
    dsimp only at hn ⊢
    rw [ih hn ((root_nonzero ..).mp hn), ← Equiv.sum_comp (childEquiv d) (fun i => value (xs.get i)),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [layer_get, Fin.sum_univ_four]
    exact quad_value _ _ _ _ (leaves _) (leaves _) (leaves _) (leaves _)

/-! ## Bus semantics -/

variable (alpha beta : Ext)

/-- The signed bus polynomial evaluated in the mathematical field. -/
def denominator (e : Entry) : K :=
  toK alpha - ((e.tag : K) + toK beta *
    e.vals.foldr (fun v z => toK v + toK beta * z) 0)

def product (es : List Entry) : K := (es.map (denominator alpha beta)).prod

def total (es : List Entry) : K :=
  (es.map (fun e => (e.mult : K) / denominator alpha beta e)).sum

def Clear (es : List Entry) : Prop := ∀ e ∈ es, denominator alpha beta e ≠ 0

def PublicClear (es : List Entry) : Prop :=
  ∀ e ∈ es, e.mult ≠ 0 → denominator alpha beta e ≠ 0

theorem product_ne_zero (es : List Entry) :
    product alpha beta es ≠ 0 ↔ Clear alpha beta es := by
  simp [product, Clear, Ne, List.prod_eq_zero_iff]

theorem leaf_den (e : Entry) : toK (leaf alpha beta e).den = denominator alpha beta e := by
  have horner (vs : List Ext) :
      toK (vs.foldr (fun v acc => v + beta * acc) 0) =
        vs.foldr (fun v z => toK v + toK beta * z) 0 := by
    induction vs with
    | nil => exact toK_zero
    | cons v vs ih => rw [List.foldr_cons, List.foldr_cons, toK_add, toK_mul, ih]
  simp only [leaf, fingerprint, denominator, toK_sub, toK_add, embed_nat, toK_mul, horner]

theorem leaf_value (e : Entry) :
    value (leaf alpha beta e) = (e.mult : K) / denominator alpha beta e := by
  rw [value, leaf_den]
  exact congrArg (· / denominator alpha beta e) (signed_eq e.mult)

private def accumulate (a : Node) (es : List Entry) : Node :=
  es.foldl (fun v e => binary v (leaf alpha beta e)) a

private theorem accumulate_product (a : Node) (es : List Entry) :
    toK (accumulate alpha beta a es).den = toK a.den * product alpha beta es := by
  induction es generalizing a with
  | nil => exact (mul_one _).symm
  | cons e es ih =>
    change toK (accumulate alpha beta (binary a (leaf alpha beta e)) es).den = _
    rw [ih]
    change toK (a.den * (leaf alpha beta e).den) * _ = _
    rw [toK_mul, leaf_den, mul_assoc]
    simp only [product, List.map_cons, List.prod_cons]

private theorem accumulate_sum (a : Node) (es : List Entry)
    (ha : a.den ≠ 0) (hc : Clear alpha beta es) :
    value (accumulate alpha beta a es) = value a + total alpha beta es := by
  induction es generalizing a with
  | nil => exact (add_zero _).symm
  | cons e es ih =>
    have he : (leaf alpha beta e).den ≠ 0 :=
      (toK_nonzero _).mp (by rw [leaf_den]; exact hc e List.mem_cons_self)
    change value (accumulate alpha beta (binary a (leaf alpha beta e)) es) = _
    rw [ih _ ((binary_nonzero ..).mpr ⟨ha,he⟩)
      (fun el hel => hc el (List.mem_cons_of_mem _ hel)),
      binary_value _ _ ha he, leaf_value, add_assoc]
    simp only [total, List.map_cons, List.sum_cons]

theorem group_product (es : List Entry) :
    toK (group alpha beta es).den = product alpha beta es := by
  exact (accumulate_product alpha beta emptyLeaf es).trans
    (by rw [emptyLeaf, toK_one, one_mul])

theorem group_nonzero (es : List Entry) :
    (group alpha beta es).den ≠ 0 ↔ Clear alpha beta es := by
  rw [← toK_nonzero, group_product, product_ne_zero]

theorem group_value (es : List Entry) (hc : Clear alpha beta es) :
    value (group alpha beta es) = total alpha beta es := by
  have hz : value emptyLeaf = 0 := by simp [value, emptyLeaf]
  exact (accumulate_sum alpha beta emptyLeaf es one_ne_zero hc).trans
    (by rw [hz, zero_add])

private theorem filtered_clear (es : List Entry) :
    Clear alpha beta (es.filter fun e => e.mult != 0) ↔ PublicClear alpha beta es := by
  simp [Clear, PublicClear]

private theorem filtered_total (es : List Entry) :
    total alpha beta (es.filter fun e => e.mult != 0) = total alpha beta es := by
  unfold total
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases hz : e.mult = 0 <;> simp [hz, ih]

/-- Skipped public entries have exactly zero integer weight. All active
denominators must be nonzero even when their signed terms cancel. -/
theorem publicRat_spec (es : List Entry) (r : Ext) :
    publicRat? alpha beta es = some r ↔
      PublicClear alpha beta es ∧ toK r = total alpha beta es := by
  simp only [publicRat?, activeWeight_eq]
  let active := es.filter fun e => e.mult != 0
  let b := group alpha beta active
  have h : b.den ≠ 0 ↔ PublicClear alpha beta es :=
    (group_nonzero alpha beta active).trans (filtered_clear alpha beta es)
  change (if b.den = 0 then none else some (b.num / b.den)) = some r ↔ _
  by_cases hc : PublicClear alpha beta es
  · have hv : value b = total alpha beta es :=
      (group_value alpha beta active ((filtered_clear ..).mpr hc)).trans (filtered_total ..)
    rw [ite_eq_right (h.mpr hc), Option.some.injEq, ← hv, and_iff_right hc, value,
      ← toK_div, toK_eq_iff, eq_comm]
  · have z : b.den = 0 := by_contra fun nz => hc (h.mp nz)
    simp [z, hc]

theorem checkRoot_iff (es : List Entry) (den : Ext) (actual : Node) :
    checkRoot alpha beta es den actual = true ↔
      actual.den = den ∧ actual.den ≠ 0 ∧ PublicClear alpha beta es ∧
      value actual = total alpha beta es := by
  rw [checkRoot, decide_eq_true_iff, boundary?]
  by_cases zero : den = 0
  · simp [zero]; exact fun h hn => (hn h).elim
  · simp only [zero, ↓reduceIte, Option.bind_eq_bind]
    constructor
    · intro h
      obtain ⟨r, hr, he⟩ := Option.bind_eq_some_iff.mp h
      cases he
      have ⟨hc, hv⟩ := (publicRat_spec alpha beta es r).mp hr
      exact ⟨rfl, zero, hc, by
        simp only [value, toK_mul, ← hv]
        exact mul_div_cancel_right₀ _ ((toK_nonzero _).mpr zero)⟩
    · rintro ⟨rfl, hden, hc, hv⟩
      have hr := (publicRat_spec alpha beta es (actual.num / actual.den)).mpr
        ⟨hc, by rw [toK_div]; exact hv⟩
      rw [hr, Option.bind_some]
      simp [div_mul_cancel₀ _ hden]

/-! ## Full table check -/

variable (bits : ℕ) (groups : Array (List Entry))

private def leaves (hs : groups.size = 2^bits) : Vector Node (2^bits) :=
  ⟨groups.map (group alpha beta), by simp [hs]⟩

private theorem leaves_list (hs : groups.size = 2^bits) (f : Node → K) :
    List.ofFn (fun i => f ((leaves alpha beta bits groups hs).get i)) =
      groups.toList.map (fun es => f (group alpha beta es)) := by
  let xs := leaves alpha beta bits groups hs
  have he : List.ofFn xs.get = xs.toArray.toList := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_ofFn, Array.getElem_toList]
    rfl
  change List.ofFn (f ∘ xs.get) = _
  rw [← List.map_ofFn, he]
  change (groups.map (group alpha beta)).toList.map f = _
  rw [Array.toList_map, List.map_map]
  rfl

private theorem reduce_spec (hs : groups.size = 2^bits) :
    let xs := leaves alpha beta bits groups hs
    let r := (build bits xs).root
    let all := groups.toList.flatten
    toK r.den = product alpha beta all ∧
      (r.den ≠ 0 ↔ Clear alpha beta all) ∧
      (r.den ≠ 0 → value r = total alpha beta all) := by
  intro xs r all
  have hp : toK r.den = product alpha beta all := by
    unfold r xs
    rw [root_product, ← List.prod_ofFn, leaves_list alpha beta bits groups hs (fun t => toK t.den)]
    simp only [group_product, product, all, List.map_flatten, List.prod_flatten,
      List.map_map, Function.comp_def]
  have hn : r.den ≠ 0 ↔ Clear alpha beta all := by
    rw [← toK_nonzero, hp, product_ne_zero]
  refine ⟨hp, hn, ?_⟩
  intro h
  have each (es : List Entry) (mem : es ∈ groups.toList) :
      value (group alpha beta es) = total alpha beta es :=
    group_value alpha beta es fun e he => (hn.mp h) e (List.mem_flatten.mpr ⟨es,mem,he⟩)
  unfold r xs
  rw [root_value _ _ h, ← List.sum_ofFn, leaves_list alpha beta bits groups hs value,
    List.map_congr_left each]
  simp only [total, all, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  rfl

/-- The prover returns a tree exactly for the prescribed geometry and
nonvanishing denominators of *all* trace interactions. -/
theorem prove_success :
    (prove? alpha beta bits groups).isSome = true ↔
      groups.size = 2^bits ∧ Clear alpha beta groups.toList.flatten := by
  unfold prove?
  split
  · next hs =>
    have h := (reduce_spec alpha beta bits groups hs).2.1
    change (if (build bits (leaves alpha beta bits groups hs)).root.den = 0 then none
      else some (build bits (leaves alpha beta bits groups hs))).isSome = true ↔ _
    rw [← h]
    split <;> simp_all
  · next hn => simp [hn]

theorem prove_correct {t : Tree} (h : prove? alpha beta bits groups = some t) :
    groups.size = 2^bits ∧ t.children.toList.map Array.size = layerWidths bits ∧
    t.root.den ≠ 0 ∧ Clear alpha beta groups.toList.flatten ∧
    toK t.root.den = product alpha beta groups.toList.flatten ∧
    value t.root = total alpha beta groups.toList.flatten := by
  unfold prove? at h
  split at h <;> try contradiction
  next hs =>
    dsimp only at h
    split at h <;> try contradiction
    next hn =>
      cases h
      have ⟨prodEq, clear, valEq⟩ := reduce_spec alpha beta bits groups hs
      exact ⟨hs, build_widths bits _, hn, clear.mp hn, prodEq, valEq hn⟩

/-- Exact acceptance criterion, without an assumed gate equation, supplied
tree or validity premise. Repetition of equal entries is retained by
the list sum. A zero public multiplicity is skipped in the pole test. -/
theorem verify_iff (publicEntries : List Entry) (den : Ext) :
    verify alpha beta bits groups publicEntries den = true ↔
      groups.size = 2^bits ∧ Clear alpha beta groups.toList.flatten ∧
      PublicClear alpha beta publicEntries ∧
      toK den = product alpha beta groups.toList.flatten ∧
      total alpha beta groups.toList.flatten = total alpha beta publicEntries := by
  unfold verify
  cases he : prove? alpha beta bits groups with
  | none =>
    have h := prove_success alpha beta bits groups
    rw [he] at h
    exact iff_of_false (by simp) (fun h' => by
      have := h.mpr ⟨h'.1,h'.2.1⟩
      contradiction)
  | some t =>
    obtain ⟨hs, _, hn, hc, hp, hv⟩ := prove_correct alpha beta bits groups he
    have hd : t.root.den = den ↔ toK den = product alpha beta groups.toList.flatten := by
      rw [← hp, toK_eq_iff, eq_comm]
    rw [Option.any_some, checkRoot_iff, hd, hv]
    exact ⟨fun h => ⟨hs, hc, h.2.2.1, h.1, h.2.2.2⟩,
      fun h => ⟨h.2.2.2.1, hn, h.2.2.1, h.2.2.2.2⟩⟩

end Cryptix.CertiAkita.OuterLogUp
