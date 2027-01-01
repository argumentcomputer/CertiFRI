import CryptixProofs.CertiAkita.DirectFoldImages
import CryptixProofs.CertiAkita.DirectFoldOrder

/-!
# Isolate the direct evaluation at coefficient 608

The two compression paths live strictly below 608, and the two
negacyclic actions start strictly above it. Only the two-coordinate
partial evaluations contribute to this position.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

open QuadField (E F L model)
open Reduction (Claims Header)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate pathFold pathMain)

open QuadSuccessor.Radix16.Fusion (transpose)
open QuadTrace (shifted)

theorem twist_spike_out {i o d : ℕ} (v : ℕ → E) (j : Fin d)
    (outside : i < o ∨ o+d ≤ i) : twist (spike i) o v j = 0 := by
  unfold twist transpose
  refine Finset.sum_eq_zero fun k _ => ?_
  have any (a : Fin d) : spike i (o+a.val) = 0 := ite_eq_right (by omega)
  rw [shifted]
  split
  · rw [any,zero_mul]
  · rw [any,neg_zero,zero_mul]

theorem dot_spike_out {i o d : ℕ} (setup : Array F) (start : ℕ) (v : ℕ → E)
    (outside : i < o ∨ o+d ≤ i) : dot (spike i) o d setup start v = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [twist_spike_out _ _ outside,zero_mul]

theorem outerImage_zero (setup : Array F) {d : ℕ}
    (startT startE countT countE : ℕ) (low high : Array E) {k : ℕ}
    (away : d ≤ k) (away' : k < 304 ∨ 304+d ≤ k) :
    outerImage (spike k) setup d startT startE countT countE low high = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [dot_spike_out (o:=0) (d:=d) _ _ _ (.inr (by omega)),mul_zero,zero_add]
  split
  · rw [dot_spike_out _ _ _ away',mul_zero]
  · rfl

theorem outerImages₁_zero (h : Header) (s : Array F) (g : Grid)
    {k : ℕ} (outside : 608 ≤ k) : outerImages₁ (spike k) h s g = 0 :=
  outerImage_zero (k:=k) (d:=256) s _ _ _ _ _ _ (by omega) (by omega)

theorem outerImages₂_zero (h : Second.Header) (s : Array F) (g : Grid)
    {k : ℕ} (outside : 608 ≤ k) : outerImages₂ (spike k) h s g = 0 :=
  outerImage_zero (k:=k) (d:=256) s _ _ _ _ _ _ (by omega) (by omega)

def slotSum (radix high : Array E) (digits start : ℕ) :=
  ∑ j : Fin digits, model radix[j.val]! * model high[start+j.val]!

def evaluationImage (e count digits startE : ℕ) (direct blocks radix low high : Array E) :=
  let y := ∑ j : Fin e, model direct[j.val]! * model low[j.val]!
  ∑ b : Fin count,
    let i := startE + 2*digits*b.val
    y * model blocks[b.val]! *
      (slotSum radix high digits i + model QuadField.u * slotSum radix high digits (i+digits))

theorem carried_out {i e : ℕ} (v : QuadShell.Challenge) (low : Array E)
    (outside : i < 1633 ∨ 1633+e ≤ i) : carried (spike i) e v low = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [twist_spike_out _ _ outside,zero_mul]

theorem lifted_out {d e i : ℕ} (fit : 4*e ≤ d) (v : QuadShell.Challenge) (low : Array E)
    (k : Fin 4) (outside : i < 609 ∨ 609+d ≤ i) :
    lifted (spike i) fit v low k = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [twist_spike_out _ _ outside,zero_mul]

theorem foldedImage_eval {d e : ℕ} (fit : 4*e ≤ d)
    (count digits startT startE : ℕ) (direct blocks radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (low high : Array E) :
    foldedImage (spike 608) fit count digits startT startE direct blocks radix ch low high =
      evaluationImage e count digits startE direct blocks radix low high := by
  unfold foldedImage evaluationImage
  dsimp only
  refine Finset.sum_congr rfl fun b _ => ?_
  have l (k : Fin 4) := lifted_out (i:=608) fit (ch b.val) low k (.inl (by decide))
  have c := carried_out (i:=608) (e:=e) (ch b.val) low (.inl (by decide))
  simp only [c,l,zero_mul,Finset.sum_const_zero,sub_zero,spike,ite_true,one_mul,
    rowWeight,slotSum,sum_model,QuadField.model_mul,QuadField.model_add]

theorem foldedImage_zero {d e : ℕ} (fit : 4*e ≤ d)
    (count digits startT startE : ℕ) (direct blocks radix : Array E)
    (ch : ℕ → QuadShell.Challenge) (low high : Array E)
    {i : ℕ} (outside : i < 608) :
    foldedImage (spike i) fit count digits startT startE direct blocks radix ch low high = 0 := by
  unfold foldedImage
  dsimp only
  refine Finset.sum_eq_zero fun b _ => ?_
  have l (k : Fin 4) := lifted_out (i:=i) fit (ch b.val) low k (.inl (by omega))
  have c := carried_out (i:=i) (e:=e) (ch b.val) low (.inl (by omega))
  have skip : spike i 608 = 0 := ite_eq_right (by omega)
  simp only [skip,c,l,zero_mul,Finset.sum_const_zero,sub_zero]

theorem foldImages₁_zero (h : Header) (g : Grid) {k : ℕ} (outside : k < 608) :
    foldImages₁ (spike k) h g = 0 := by
  unfold foldImages₁
  exact foldedImage_zero _ _ _ _ _ _ _ _ _ _ _ outside

theorem foldImages₂_zero (h : Second.Header) (g : Grid) {k : ℕ} (outside : k < 608) :
    foldImages₂ (spike k) h g = 0 := by
  unfold foldImages₂
  exact foldedImage_zero _ _ _ _ _ _ _ _ _ _ _ outside

def evalImages₁ (h : Header) (g : Grid) :=
  let m := h.x.profile.width
  let dir := eqTable ((h.q.point.drop 2).take 8)
  let blocks := eqTable (h.q.point.drop (10+m.log2))
  let rad := powers (Reduction.Projection.scalar 65536) 8
  evaluationImage 256 m 8 (96*m) dir blocks rad g.lo g.hi

def evalImages₂ (h : Second.Header) (g : Grid) :=
  let dir := eqTable ((h.previous.point.drop 2).take 8)
  let blocks := eqTable (h.previous.point.drop 20)
  let rad := powers (Reduction.Projection.scalar 16) 32
  evaluationImage 256 (Second.blocks h.a) 32 (5*1024*4) dir blocks rad g.lo g.hi

theorem foldImages₁_eval (h : Header) (g : Grid) :
    foldImages₁ (spike 608) h g = evalImages₁ h g := by
  unfold foldImages₁ evalImages₁
  exact foldedImage_eval _ _ _ _ _ _ _ _ _ _ _

theorem foldImages₂_eval (h : Second.Header) (g : Grid) :
    foldImages₂ (spike 608) h g = evalImages₂ h g := by
  unfold foldImages₂ evalImages₂
  exact foldedImage_eval _ _ _ _ _ _ _ _ _ _ _

end Cryptix.CertiAkita.Direct.Product.Fold
