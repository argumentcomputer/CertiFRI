import Cryptix.CertiAkita.QuadraticResponseCodec
import Cryptix.CertiAkita.QuadraticResponseBounds
import Cryptix.CertiAkita.AirDisclosure

/-!
# The public multiplication grid uses at most eight response columns

The unsigned 16-bit input lift only changes the first two radix-1024
digits of the balanced zero encoding. Every higher source digit vanishes.
The challenge products act within each digit column, so all 44 remaining
columns must be zero independently of the challenge support.
-/

namespace Cryptix.CertiAkita.Fp128.QuadraticResponse

open OuterAir

private abbrev gap : Nat := (1024^13-1)/1023

private theorem balanced_formula (x : F) (n : Nat) : Gadget.balanced 512 13 x n =
    if n < 13 then
      (1 : F) * Fin.ofNat q ((if x.val ≤ min (511*gap) (q/2) then x.val + 512*gap
        else x.val+512*gap-q)/1024^n % 1024) - Fin.ofNat q 512
    else 0 := by rfl

private theorem offset :
    ∀ i : Fin 13, 2 ≤ i.val →
      let d := 1024^i.val
      (512*gap)/d = (65535+512*gap)/d ∧ (512*gap)/d % 1024 = 512 := by decide +kernel

theorem balanced_high (x : F) (small : x.val < 65536) (n : Nat) (high : 2 ≤ n) :
    Gadget.balanced 512 13 x n = 0 := by
  by_cases live : n < 13
  · have ⟨same,digit⟩ := offset ⟨n,live⟩ high
    have le : x.val ≤ 65535 := by omega
    have lower := Nat.div_le_div_right (c := 1024^n) (Nat.le_add_left (512*gap) x.val)
    have upper := Nat.div_le_div_right (c := 1024^n) (Nat.add_le_add_right le (512*gap))
    have eq := Nat.le_antisymm (Nat.le_trans upper (Nat.le_of_eq same.symm)) lower
    rw [balanced_formula, ite_eq_left live, ite_eq_left (Nat.le_trans le (by decide)),
      eq, digit, Fin.one_mul, Fin.sub_self]
  · exact Gadget.balanced_past _ _ _ _ (Nat.not_lt.mp live)

theorem high_zero (g : Grid) (small : Disclosure.Small g) (c : Challenges) (j : Fin 52)
    (high : 2 ≤ j.val % 13) : (response g c).get j = zero := by
  have hz (i : Fin 8) : innerDigits g i j = fun _ => 0 := by
    funext k
    exact balanced_high _ (small _) _ high
  have hv := congrFun (packedResponse_correct g (polys c)) j
  apply Vector.ext
  intro k hk
  change ((packedResponse g (polys c)).get j).get ⟨k,hk⟩ = _
  rw [hv, Fp128.response, Poly.addRows, zero, Vector.getElem_replicate]
  apply Poly.sum_zero
  intro i hi
  simp only [sourceBlock, hi, ↓reduceDIte, hz, Poly.mul_zero]

private theorem columns (z : Response) :
    z.toList = (List.finRange 52).map z.get := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp
  rfl

private theorem filter_bound (a b : Fin 52 → Bool) (h : ∀ j, a j = true → b j = true)
    (xs : List (Fin 52)) : (xs.filter a).length ≤ (xs.filter b).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons j xs ih =>
    have := h j
    cases ha : a j <;> cases hb : b j <;> simp [ha,hb] at * <;> omega

theorem active_small (g : Grid) (small : Disclosure.Small g) (c : Challenges) :
    active (response g c) ≤ 8 := by
  rw [active, columns, List.filter_map, List.length_map]
  refine Nat.le_trans (filter_bound _ (fun j => decide (j.val % 13 < 2)) ?_ _)
    (by decide +kernel)
  intro j nz
  by_cases high : 2 ≤ j.val % 13
  · simp only [Function.comp_apply, high_zero g small c j high, (empty_iff zero).mpr rfl,
      Bool.not_true, Bool.false_eq_true] at nz
  · exact decide_eq_true (Nat.lt_of_not_ge high)

theorem sparse_small (g : Grid) (small : Disclosure.Small g) (c : Challenges) :
    (sparseEncode (response g c)).size ≤ 9780 := by
  rw [sparse_size]
  have := active_small g small c
  unfold columnSize
  omega

end Cryptix.CertiAkita.Fp128.QuadraticResponse
