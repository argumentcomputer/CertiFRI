import Cryptix.CertiAkita.Fold

/-!
# Reading the honest successor witness

Prove that indexing the flat table used in the sum-check reconstructs each
component of the fold. In particular, the outer and opening rows read the
same digit planes used to form the two incoming payloads.
-/

namespace Cryptix.CertiAkita.Params

variable {q : Nat} [NeZero q] (p : Params q)
  (f : Nat → Fin q) (r : Point q) (c : Nat → R q)

private theorem readFour_eq (h : p.Covers) (j : Nat) (hj : j < p.aux + 12)
    (hb : p.layout.isBin j = false) :
    p.readFour (p.witness f r c) j = p.values f r c j := by
  refine Eq.trans (R.decode_congr 4 p.n ?_) (R.decode_four _ _ h.1)
  intro i hi
  exact p.layout.get_base4 _ _ _ hj hb hi

omit [NeZero q] in
private theorem not_binary (j : Nat) (hj : j < p.aux + 4) : p.layout.isBin j = false := by
  simp [Layout.isBin, layout]
  omega

theorem read_z (h : p.Covers) (j : Nat) (hj : j < p.width) :
    p.readFour (p.witness f r c) j = p.response f c j := by
  rw [p.readFour_eq f r c h j (by unfold aux; omega) (p.not_binary _ (by unfold aux; omega))]
  simp [values, hj]

private theorem e_index (j : Nat) (hj : j < p.count) :
    p.values f r c (p.width + j) = p.partials f r j := by
  simp [values, hj, show ¬p.width+j < p.width by omega]

private theorem t_index (j : Nat) (hj : j < p.count) :
    p.values f r c (p.width + p.count + j) = p.inner f j := by
  have ht : p.width + p.count + j < p.aux := by unfold aux; omega
  simp [values, ht, show ¬p.width+p.count+j < p.width by omega,
    show ¬p.width+p.count+j < p.width+p.count by omega]

theorem read_e (h : p.Covers) (j : Nat) (hj : j < p.count) :
    p.readFour (p.witness f r c) (p.width + j) = p.partials f r j := by
  rw [p.readFour_eq f r c h _ (by unfold aux; omega) (p.not_binary _ (by unfold aux; omega))]
  exact p.e_index f r c j hj

theorem read_t (h : p.Covers) (j : Nat) (hj : j < p.count) :
    p.readFour (p.witness f r c) (p.width + p.count + j) = p.inner f j := by
  rw [p.readFour_eq f r c h _ (by unfold aux; omega) (p.not_binary _ (by unfold aux; omega))]
  exact p.t_index f r c j hj

omit [NeZero q] in
private theorem digit_index (i : Nat) (hi : i < p.count * p.n) :
    i / p.n < p.count ∧ i % p.n < p.n := by
  have hp : 0 < p.n := Nat.pos_of_ne_zero (fun he => by simp [he] at hi)
  exact ⟨(Nat.div_lt_iff_lt_mul hp).mpr hi, Nat.mod_lt _ hp⟩

theorem digits_e (i : Nat) (hi : i < p.count * p.n) :
    p.layout.get (p.witness f r c) (p.width + i/p.n) (i%p.n) = p.planes (p.partials f r) i := by
  obtain ⟨hj, hk⟩ := p.digit_index i hi
  rw [witness, p.layout.get_base4 _ _ _ (by unfold layout aux; dsimp; omega)
    (p.not_binary _ (by unfold aux; omega)) hk, p.e_index f r c _ hj]
  rfl

theorem digits_t (i : Nat) (hi : i < p.count * p.n) :
    p.layout.get (p.witness f r c) (p.width + p.count + i/p.n) (i%p.n) =
      p.planes (p.inner f) i := by
  obtain ⟨hj, hk⟩ := p.digit_index i hi
  rw [witness, p.layout.get_base4 _ _ _ (by unfold layout aux; dsimp; omega)
    (p.not_binary _ (by unfold aux; omega)) hk, p.t_index f r c _ hj]
  rfl

private theorem suffix_index (i : Nat) :
    p.values f r c (p.aux + i) = p.suffix f r c i := by
  simp [values, show ¬p.aux+i < p.aux by omega, show ¬p.aux + i < p.width by unfold aux; omega,
    show ¬p.aux + i < p.width + p.count by unfold aux; omega]

theorem digits_bits (j : Nat) (hj : j = 4 ∨ j = 5 ∨ j = 8 ∨ j = 9) (i : Nat) (hi : i < p.m) :
    p.layout.get (p.witness f r c) (p.aux+j) i = R.bits p.m (p.suffix f r c j) i := by
  have hb : p.layout.isBin (p.aux+j) = true := by simp [Layout.isBin, layout]; omega
  rw [witness, p.layout.get_binary _ _ _ (by simp [layout]; omega) hb hi, p.suffix_index]
  rfl

theorem read_bits (h : p.Covers) (j : Nat) (hj : j = 4 ∨ j = 5 ∨ j = 8 ∨ j = 9) :
    p.readBits (p.witness f r c) j = p.suffix f r c j := by
  refine Eq.trans (R.decode_congr 2 p.m ?_) (R.decode_bits _ _ h.2)
  exact p.digits_bits f r c j hj

theorem read_quotient (h : p.Covers) (j : Nat) (hj : j < 8) :
    p.readFour (p.witness f r c) (p.aux + qPos j) = ⟨p.quotient f r c j, 0⟩ := by
  have hb : p.layout.isBin (p.aux + qPos j) = false := by
    simp [Layout.isBin, layout, qPos]
    split <;> (try split) <;> omega
  rw [p.readFour_eq f r c h _ (by unfold qPos; split <;> (try split) <;> omega) hb, p.suffix_index]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl

end Cryptix.CertiAkita.Params
