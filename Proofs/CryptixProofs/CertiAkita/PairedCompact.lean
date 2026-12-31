import CryptixProofs.CertiAkita.PairedRate
import CryptixProofs.CertiAkita.AirMle

/-!
# Separation on the compact partial format

A differing 64-entry constant block has some projected component with
a common nonzero difference. Multiplication by 1 − X turns that vector
into a constant polynomial with twice the difference as coefficient.
The example's eight-row period makes its honest partials compact for
every opening point.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired

open Fp128
open Fp128.QuadraticRoot (Partials Point Side)

private theorem shift_conv (a : F) (j : ℕ) :
    Poly.conv (d := 64) (Poly.mono 1 (-1)) (fun _ => a) j =
      if 1 ≤ j ∧ j ≤ 64 then -a else 0 := by
  rw [Poly.conv, Poly.sum_single _ (show 1 < 64 by decide)]
  · by_cases lo : 1 ≤ j
    · by_cases hi : j ≤ 64
      · simp [lo,hi,Poly.read,Poly.mono,show j-1 < 64 by omega]
      · simp [lo,hi,Poly.read,Poly.mono,show ¬j-1 < 64 by omega]
    · simp [lo]
  · intro k hk ne
    simp [Poly.read,Poly.mono,hk,ne]

private def delta : Poly q 64 := Poly.add Poly.one (Poly.mono 1 (-1))

private theorem delta_mul (a : F) :
    Poly.mul (fun _ => a) delta = Poly.mix (2*a) Poly.one (fun _ => 0) := by
  rw [Poly.mul_comm, delta, Poly.add_mul, Poly.one_mul]
  funext k
  rw [Poly.add, Poly.mul, shift_conv, shift_conv, Poly.mix, Poly.one, Poly.mono]
  by_cases zero : k.val = 0
  · simp [zero]
    grind only
  · simp [zero, show 1 ≤ k.val by omega,show k.val ≤ 64 by omega,
      show ¬64+k.val ≤ 64 by omega]

private theorem cancel_constant (a : F) (ne : a ≠ 0) {x y : Poly q 64}
    (eq : Poly.mul x (fun _ => a) = Poly.mul y (fun _ => a)) : x = y := by
  have twice : (2:F)*a ≠ 0 := by
    intro h
    exact ne ((Fp128.mul_eq_zero _ _ h).resolve_left (by decide))
  have h := congrArg (fun r => Poly.mul r delta) eq
  simp only [Poly.mul_assoc, delta_mul, Poly.mul_mix, Poly.mul_one, Poly.mul_zero] at h
  funext k
  have hk := congrFun h k
  simp only [Poly.mix, add_zero] at hk
  have z : (2:F)*a * (x k - y k) = 0 := by rw [mul_sub,hk,sub_self]
  exact sub_eq_zero.mp ((Fp128.mul_eq_zero _ _ z).resolve_left twice)

private theorem compact_component (a : Partials) (h : FirstFold.compact a = true)
    (side : Side) (i : Fin 8) :
    component a side i = fun _ => side.pick ((FirstFold.heads a).get i) := by
  conv => lhs; rw [← (FirstFold.compact_iff _).mp h]
  funext k
  simp only [component, FirstFold.repeatHeads, get_ofFn,
    show (i.val*64 + k.val)/64 = i.val by omega]

private theorem heads_differ (a b : Partials)
    (ha : FirstFold.compact a = true) (hb : FirstFold.compact b = true) (ne : a ≠ b) :
    ∃ side : Side, ∃ i : Fin 8,
      side.pick ((FirstFold.heads a).get i) ≠ side.pick ((FirstFold.heads b).get i) := by
  by_contra! same
  have eq : FirstFold.heads a = FirstFold.heads b := by
    apply Vector.ext
    intro i hi
    exact Ext.ext (same .real ⟨i,hi⟩) (same .imag ⟨i,hi⟩)
  apply ne
  rw [← (FirstFold.compact_iff _).mp ha, ← (FirstFold.compact_iff _).mp hb, eq]

theorem compact_separates (g : Grid) (p : Point) (es : Partials)
    (ha : FirstFold.compact (QuadraticRoot.partials g p) = true)
    (hb : FirstFold.compact es = true) (ne : QuadraticRoot.partials g p ≠ es) :
    Separates (QuadraticRoot.partials g p) es := by
  obtain ⟨side,i,diff⟩ := heads_differ _ _ ha hb ne
  refine ⟨side,i,?_⟩
  intro u v eq
  let a := side.pick ((FirstFold.heads (QuadraticRoot.partials g p)).get i)
  let b := side.pick ((FirstFold.heads es).get i)
  have nz : -b + a ≠ 0 := by
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_ne_zero.mpr diff
  have e : gap (QuadraticRoot.partials g p) es side i = (fun _ => -b + a) := by
    rw [gap,compact_component _ ha,compact_component _ hb]
    funext j
    simp [Poly.mix,a,b]
  dsimp only at eq
  rw [e] at eq
  have same := cancel_constant _ nz eq
  have words : Sparse.candidate u.val = Sparse.candidate v.val :=
    Vector.ext (fun k hk => congrFun same ⟨k,hk⟩)
  have h := congrArg Sparse.encodeCandidate words
  rw [Sparse.encode_candidate _ u.isLt, Sparse.encode_candidate _ v.isLt] at h
  exact Fin.ext h

private theorem example_period (k u : ℕ) :
    Example.record (8*k+u) = Example.record u := by
  have h : Example.operands (8*k+u) = Example.operands u := by
    rw [Example.operands,Example.operands, Nat.mul_add_mod]
  simp only [Example.record,h]

private theorem example_partial (p : Point) (b k : ℕ) (hb : b < 8) (hk : k < 64) :
    QuadraticRoot.partialAt (grid Example.rows) p b k =
      QuadraticRoot.partialAt (grid Example.rows) p b 0 := by
  apply eval_congr
  intro j hj
  apply eval_congr
  intro u hu
  simp only [Point.pos_length,Point.pack_length] at hj hu
  have col : 4*b+j < 32 := by omega
  rw [grid_cell _ _ _ col (by omega), grid_cell _ _ _ col (by omega)]
  simp only [Example.rows, get_ofFn, example_period, Nat.mul_zero,Nat.zero_add]

theorem reference_compact (p : Point) :
    FirstFold.compact (QuadraticRoot.partials (grid Example.rows) p) = true := by
  rw [FirstFold.compact_iff]
  apply Vector.ext
  intro j hj
  simp only [FirstFold.repeatHeads,FirstFold.heads,QuadraticRoot.partials,
    Vector.getElem_ofFn, get_ofFn,show 64*(j/64)/64=j/64 by omega,show 64*(j/64)%64=0 by omega]
  exact (example_partial p (j/64) (j%64) (by omega) (by omega)).symm

end Cryptix.CertiAkita.OuterAir.Paired
