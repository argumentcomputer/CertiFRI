import CryptixProofs.CertiAkita.DirectProductBatch

/-!
# Reading individual unbatched rows

A probe is a linear combination of challenge evaluations prescribing
the contribution of every power in the lower part of the argument.
Offsets carry the physical starts of each block, including the second
copy of a binary path. The pointwise operations track these offsets
without multiplying two unknown polynomial expressions.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

structure Probe (w : ℕ → L) where
  read : (E → L) →ₗ[L] L
  monomial : ∀ i : ℕ, i < 1889 → read (fun a => model a ^ i) = w i

def Pick (w : ℕ → L) (off : ℕ) (f : E → E) (z : L) :=
  ∀ p : Probe w, p.read (fun a => model a ^ off * model (f a)) = z

variable {w : ℕ → L} {o : ℕ} {f g : E → E} {z y : L}

theorem Probe.total {ι : Type} [Fintype ι] (p : Probe w) (u : E → ι → L) :
    p.read (fun a => ∑ i, u a i) = ∑ i, p.read (fun a => u a i) := by
  rw [← map_sum]
  congr 1
  funext a
  exact (Finset.sum_apply a Finset.univ (fun i a => u a i)).symm

theorem Probe.times (p : Probe w) (f : E → L) (b : L) :
    p.read (fun a => f a * b) = p.read f * b := by
  have eq : (fun a => f a * b) = b • f := funext fun a => mul_comm _ _
  rw [eq,map_smul,smul_eq_mul,mul_comm]

theorem Pick.change (h : Pick w o f z) (e : ∀ a, f a = g a) : Pick w o g z :=
  funext e ▸ h

theorem Pick.add (h : Pick w o f z) (k : Pick w o g y) :
    Pick w o (fun a => f a + g a) (z+y) := by
  intro p
  simp only [QuadField.model_add,mul_add]
  rw [← h p,← k p,← map_add]
  rfl

theorem Pick.sub (h : Pick w o f z) (k : Pick w o g y) :
    Pick w o (fun a => f a - g a) (z-y) := by
  intro p
  simp only [QuadField.model_sub,mul_sub]
  rw [← h p,← k p,← map_sub]
  rfl

theorem Pick.times (h : Pick w o f z) (b : E) :
    Pick w o (fun a => f a * b) (z*model b) := by
  intro p
  simp only [QuadField.model_mul,← mul_assoc]
  rw [Probe.times,h p]

theorem Pick.byConst (b : E) (h : Pick w o f z) :
    Pick w o (fun a => b * f a) (model b*z) := by
  intro p
  simp only [QuadField.model_mul,mul_comm (model b),← mul_assoc]
  rw [Probe.times,h p]

theorem Pick.scaled (b : F) (h : Pick w o f z) :
    Pick w o (fun a => scale b (f a)) (z*model (QuadField.embed b)) := by
  intro p
  simp only [scale_model,← mul_assoc]
  rw [Probe.times,h p]

theorem Pick.sum {n : ℕ} {t : E → ℕ → E} {v : Fin n → L}
    (h : ∀ i : Fin n, Pick w o (fun a => t a i.val) (v i)) :
    Pick w o (fun a => Reduction.Projection.sum n (t a)) (∑ i, v i) := by
  intro p
  simp only [sum_model,Finset.mul_sum]
  rw [Probe.total]
  exact Finset.sum_congr rfl fun i _ => h i p

theorem Pick.slot {j : ℕ} (room : o+j < 1889) :
    Pick w o (fun a => (bank a)[j]!) (w (o+j)) := by
  intro p
  simp only [bank,power_at _ (show j < 1894 by omega),← pow_add]
  exact p.monomial _ room

theorem Pick.shift {j : ℕ} (room : j < 1894) (h : Pick w (o+j) f z) :
    Pick w o (fun a => (bank a)[j]! * f a) z := by
  intro p
  simp only [QuadField.model_mul,bank,power_at _ room,← mul_assoc,← pow_add]
  exact h p

theorem Pick.shiftRight {j : ℕ} (room : j < 1894) (h : Pick w (o+j) f z) :
    Pick w o (fun a => f a * (bank a)[j]!) z := by
  intro p
  simp only [QuadField.model_mul,mul_comm (model (f _)),bank,power_at _ room,← mul_assoc,← pow_add]
  exact h p

theorem Pick.read (h : Pick w 0 f z) (p : Probe w) :
    p.read (fun a => model (f a)) = z := by simpa only [pow_zero,one_mul] using h p

end Cryptix.CertiAkita.Direct.Product.Fold
