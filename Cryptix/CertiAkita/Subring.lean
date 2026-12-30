import Cryptix.CertiAkita.RingLaws

/-!
# Subring challenges and direct packing

For a positive stride h and carrier dimension d, substituting Y = X^h
defines the embedding in (38). Extracting the coefficients at indices
h·j + u commutes with multiplication by an embedded challenge. The
weighted contraction used in (61) follows by linearity.
-/

namespace Cryptix.CertiAkita.Poly

variable {q d h : Nat} [NeZero q]

/-- The base-field coefficient embedding Y ↦ X^h. -/
def embed (h : Nat) (x : Poly q d) : Poly q (h*d) :=
  fun k => if k.val % h = 0 then read x (k.val / h) else 0

theorem embed_zero (h : Nat) :
    embed h (fun _ : Fin d => (0 : Fin q)) = fun _ => 0 := by
  funext k
  simp [embed, read]

theorem embed_add (h : Nat) (x y : Poly q d) :
    embed h (add x y) = add (embed h x) (embed h y) := by
  funext k
  simp only [embed, read_add, add]
  split <;> simp

theorem index_lt {i j : Nat} (hi : i < d) (hj : j < h) :
    h*i+j < h*d := by
  have hl := Nat.mul_le_mul_left h hi
  rw [Nat.mul_succ] at hl
  omega

private theorem div_stride (hh : 0 < h) (k : Fin (h*d)) : k.val / h < d :=
  (Nat.div_lt_iff_lt_mul hh).mpr (by rw [Nat.mul_comm d h]; exact k.isLt)

/-- Read one coefficient of the embedding at a multiple of the stride. -/
theorem embed_at (hh : 0 < h) (x : Poly q d) (k : Fin d) :
    embed h x ⟨h*k.val, Nat.mul_lt_mul_of_pos_left k.isLt hh⟩ = x k := by
  simp [embed, Nat.mul_div_cancel_left _ hh, read, k.isLt]

theorem embed_injective (hh : 0 < h) {x y : Poly q d}
    (he : embed h x = embed h y) : x = y := by
  funext k
  rw [← embed_at hh x k, he, embed_at hh]

theorem embed_mono (hh : 0 < h) (i : Nat) (a : Fin q) :
    embed h (mono (d := d) i a) = mono (h*i) a := by
  funext k
  by_cases he : k.val = h*i
  · simp [embed, read, mono, he, Nat.mul_div_cancel_left _ hh,
      show i < d from (Nat.mul_lt_mul_left hh).mp (he ▸ k.isLt)]
  · simp only [embed, read, mono, div_stride hh k, ↓reduceDIte, he, ite_false]
    split
    · next hmod =>
      have hne : k.val / h ≠ i := by
        intro hi
        have hd := Nat.mod_add_div k.val h
        rw [hmod, hi, Nat.zero_add] at hd
        exact he hd.symm
      rw [ite_eq_right hne]
    · rfl

theorem embed_one (hh : 0 < h) : embed h (one : Poly q d) = one := by
  unfold one
  rw [embed_mono hh, Nat.mul_zero]

/-- Substitution preserves multiplication including the negacyclic wrap. -/
theorem embed_mul (hh : 0 < h) (x y : Poly q d) :
    embed h (mul x y) = mul (embed h x) (embed h y) := by
  refine mono_induction (fun z => embed h (mul z y) = mul (embed h z) (embed h y)) ?_ ?_ ?_ x
  · rw [zero_mul, embed_zero, zero_mul]
  · intro a b ha hb
    rw [add_mul, embed_add, ha, hb, embed_add, add_mul]
  · intro i hi a
    let u := mono (d := d) i a
    refine mono_induction (fun z => embed h (mul u z) = mul (embed h u) (embed h z)) ?_ ?_ ?_ y
    · rw [mul_zero, embed_zero, mul_zero]
    · intro v w hv hw
      rw [mul_add, embed_add, hv, hw, embed_add, mul_add]
    · intro j hj b
      unfold u
      rw [mul_mono hi hj, embed_mono hh, embed_mono hh,
        mul_mono (Nat.mul_lt_mul_of_pos_left hi hh) (Nat.mul_lt_mul_of_pos_left hj hh),
        ← Nat.mul_add]
      by_cases he : i+j < d
      · rw [ite_eq_left he, ite_eq_left (Nat.mul_lt_mul_of_pos_left he hh), embed_mono hh]
      · have hge := Nat.mul_le_mul_left h (Nat.le_of_not_gt he)
        rw [ite_eq_right he, ite_eq_right (Nat.not_lt.mpr hge), embed_mono hh, Nat.mul_sub]

/-- Low index u is fixed, and the high coefficient index is retained. -/
def select (u : Fin h) (x : Poly q (h*d)) : Poly q d :=
  fun k => x ⟨h*k.val+u.val, index_lt k.isLt u.isLt⟩

omit [NeZero q] in
theorem select_add (u : Fin h) (x y : Poly q (h*d)) :
    select u (add x y) = add (select u x) (select u y) := rfl

private theorem stride_eq (u v : Fin h) (i j : Nat) :
    h*i+u.val = h*j+v.val ↔ i = j ∧ u = v := by
  constructor
  · intro he
    have hij : i = j := by
      by_cases hlt : i < j
      · have := index_lt hlt u.isLt
        omega
      by_cases hgt : j < i
      · have := index_lt hgt v.isLt
        omega
      omega
    subst j
    exact ⟨rfl, Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem select_mono (u v : Fin h) (j : Nat) (b : Fin q) :
    select (d := d) u (mono (h*j+v.val) b) =
      if u = v then mono j b else fun _ => 0 := by
  funext k
  simp only [select, mono, stride_eq]
  by_cases he : u = v <;> simp [he, mono]

private theorem select_mul_mono (u v : Fin h) {i j : Nat}
    (hi : i < d) (hj : j < d) (a b : Fin q) :
    select (d := d) u (mul (embed h (mono i a)) (mono (h*j+v.val) b)) =
    mul (mono i a) (select u (mono (h*j+v.val) b)) := by
  have hh : 0 < h := Nat.zero_lt_of_lt u.isLt
  rw [embed_mono hh, mul_mono (Nat.mul_lt_mul_of_pos_left hi hh) (index_lt hj v.isLt),
    ← Nat.add_assoc, ← Nat.mul_add, select_mono u v j]
  by_cases hw : i+j < d
  · rw [ite_eq_left (index_lt hw v.isLt), select_mono]
    split
    · rw [mul_mono hi hj, ite_eq_left hw]
    · rw [mul_zero]
  · have hge := Nat.mul_le_mul_left h (Nat.le_of_not_gt hw)
    rw [ite_eq_right (show ¬ h*(i+j)+v.val < h*d by omega),
      show h*(i+j)+v.val-h*d = h*(i+j-d)+v.val by rw [Nat.mul_sub]; omega, select_mono]
    split
    · rw [mul_mono hi hj, ite_eq_right hw]
    · rw [mul_zero]

/-- A coefficient strand is linear over the embedded challenge ring (61). -/
theorem select_mul_embed (u : Fin h) (c : Poly q d) (x : Poly q (h*d)) :
    select u (mul (embed h c) x) = mul c (select u x) := by
  refine mono_induction (fun z => select u (mul (embed h z) x) = mul z (select u x))
    ?_ ?_ ?_ c
  · rw [embed_zero, zero_mul, zero_mul]; rfl
  · intro a b ha hb
    rw [embed_add, add_mul, select_add, ha, hb, add_mul]
  · intro i hi a
    let w := mono (d := d) i a
    refine mono_induction (fun z => select u (mul (embed h w) z) = mul w (select u z))
      ?_ ?_ ?_ x
    · rw [mul_zero]
      exact (mul_zero _).symm
    · intro p r hp hr
      rw [mul_add, select_add, hp, hr, select_add, mul_add]
    · intro k hk b
      have hh : 0 < h := Nat.zero_lt_of_lt u.isLt
      let v : Fin h := ⟨k%h, Nat.mod_lt _ hh⟩
      have he : h*(k/h)+v.val = k := Nat.div_add_mod k h
      have hs := select_mul_mono u v hi (div_stride hh ⟨k,hk⟩) a b
      dsimp only at hs
      rw [he] at hs
      exact hs

/-- Contract the low coefficient index against a public row. -/
def contract (h : Nat) (w : Nat → Fin q) (x : Poly q (h*d)) : Poly q d :=
  fun k => sum h (fun u => w u * read x (h*k.val+u))

private theorem contract_as_sum (w : Nat → Fin q) (x : Poly q (h*d)) :
    contract h w x = addRows h (fun u => if hu : u < h then
      mix (w u) (select ⟨u,hu⟩ x) (fun _ => 0) else fun _ => 0) := by
  funext k
  apply sum_congr
  intro u hu
  simp only [hu, ↓reduceDIte, read, index_lt k.isLt hu, select, mix, Fin.add_zero]

theorem contract_mul_embed (w : Nat → Fin q) (c : Poly q d) (x : Poly q (h*d)) :
    contract h w (mul (embed h c) x) = mul c (contract h w x) := by
  rw [contract_as_sum, contract_as_sum, mul_addRows]
  funext k
  apply sum_congr
  intro u hu
  simp only [hu, ↓reduceDIte, select_mul_embed, mul_mix, mul_zero]

theorem contract_addRows (w : Nat → Fin q) (n : Nat) (x : Nat → Poly q (h*d)) :
    contract h w (addRows n x) = addRows n (fun i => contract h w (x i)) := by
  funext k
  change sum h _ = sum n (fun i => sum h (fun u => w u * read (x i) (h*k.val+u)))
  rw [sum_swap n h (fun i u => w u * read (x i) (h*k.val+u))]
  apply sum_congr
  intro u hu
  simp only [read, index_lt k.isLt hu, ↓reduceDIte, addRows, sum_scale]

/-- The base-field partial (57) for m positions and h low coefficients.
Use the product of position and low-coefficient equality weights for w. -/
def project (h m : Nat) (w : Nat → Nat → Fin q) (x : Nat → Poly q (h*d)) : Poly q d :=
  addRows m (fun j => contract h (w j) (x j))

/-- One subring challenge tuple suffices for both sides of the packing
relation (63). The same block count b is used before and after folding. -/
theorem project_fold (m b : Nat) (w : Nat → Nat → Fin q) (c : Nat → Poly q d)
    (s : Nat → Nat → Poly q (h*d)) :
    project h m w (fun j => addRows b (fun i => mul (embed h (c i)) (s i j))) =
    addRows b (fun i => mul (c i) (project h m w (s i))) := by
  funext k
  simp only [project, contract_addRows, contract_mul_embed, mul_addRows, addRows]
  exact sum_swap m b (fun j i => mul (c i) (contract h (w j) (s i j)) k)

end Cryptix.CertiAkita.Poly
