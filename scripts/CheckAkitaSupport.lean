import CryptixProofs.CertiAkita

/-!
# Matched starts when only a bounded set of addresses can accept

This client uses the two physical responses at the same time slot.
It bounds the recording loss directly in terms of their joint success
and the number of eligible addresses. The eligible set may vary with
the sampled oracle. For a fixed accepted address it has size one.
-/

noncomputable section
namespace CertiAkitaSupportCheck

open Cryptix.CertiAkita Cryptix.CertiAkita.Shallow
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle.Program
open Qrom.Reprogram (Slot)
open Quantum.DistinctProbe
open ShellTicket ShellCost
open scoped Classical

private theorem avg_square {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (avg f)^2 ≤ avg fun i => (f i)^2 := by
  have count : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at cs
  rw [avg,avg,div_pow,sq (Fintype.card X : ℝ),← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ count).mpr cs) count.le

private theorem supported {X : Type} [Fintype X] (D : Finset X) (n : ℕ) (size : D.card ≤ n)
    (f g : X → ℝ) (outside : ∀ x, x ∉ D → f x = 0)
    (cost : ∀ x, (f x)^2 ≤ g x) :
    (∑ x, f x)^2 ≤ n * ∑ x, g x := by
  have ss : (∑ x ∈ D, f x) = ∑ x, f x :=
    Finset.sum_subset (Finset.subset_univ _) (fun x _ => outside x)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,ss] at cs
  have s := Finset.sum_nonneg (s := D) (fun x _ => sq_nonneg (f x))
  refine cs.trans (mul_le_mul (Nat.cast_le.mpr size) ?_ s (by positivity))
  exact (Finset.sum_le_sum (fun x _ => cost x)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => (sq_nonneg _).trans (cost x)))

private theorem sub_avg {X : Type} [Fintype X] (f g : X → ℝ) :
    avg f - avg g = avg fun x => f x - g x := by
  rw [avg,avg,avg,← sub_div,Finset.sum_sub_distrib]

variable {p : Plan} {B W : Type} [Fintype W]
  (packet : W → B) (choose : B → Lane p) (test : B → ScalarProgram p Bool)
  {R : Lane p → Type} [∀ x, Fintype (R x)] [∀ x, Nonempty (R x)]
  (out : ∀ x, B → R x) (A : Qrom.Prover (Lane p) Digest64 W)
  (Q Nv : ℕ)

def Eligible (H : ShellTicket.Table p) (x : Lane p) :=
  ∃ d b, pass p choose (predicate test) H x d b

theorem slot_bound (budget : ∀ b, (test b).QueryBound Nv) (H : ShellTicket.Table p)
    (j : Slot Q) {n : ℕ} (small : ∃ D : Finset (Lane p), D.card ≤ n ∧
      ∀ x, Eligible choose test H x → x ∈ D) :
    (atSlot p packet choose A Q H j (shot p choose (predicate test)) -
      atSlot p packet choose A Q H j (largest p choose (predicate test) out))^2 ≤
    n * ∑ x, repeated packet choose test out A Q Nv H j x := by
  obtain ⟨D,size,cover⟩ := small
  rw [atSlot,atSlot,← Finset.sum_sub_distrib]
  refine supported D n size _ _ ?_ ?_
  · intro x absent
    let U := continuation p packet A Q H j x
    let ψ := start p packet choose A Q H j x
    let V := pass p choose (predicate test) H x
    have reject (d : Digest64) (b : B) : ¬ V d b := fun ok => absent (cover x ⟨d,b,ok⟩)
    have a : shot p choose (predicate test) H x U ψ = 0 := by
      change avg (fun d => ‖U.accept V d ψ‖^2) = 0
      simp only [Quantum.Strategy.accept_sq,ite_eq_right (reject _ _),Finset.sum_const_zero,avg_zero]
    have b : largest p choose (predicate test) out H x U ψ = 0 := by
      change peak U V (out x) ψ = 0
      simp only [peak,Quantum.Strategy.accept_sq,Quantum.DistinctProbe.clipped,reject,
        false_and,ite_false,Finset.sum_const_zero,avg_zero]
    rw [a,b,mul_zero,sub_self]
  · intro x
    rw [← mul_sub,mul_pow,repeated_eq packet choose test out A Q Nv H j x budget]
    exact mul_le_mul_of_nonneg_left (loss_sq _ _ _ _) (sq_nonneg _)

theorem loss (budget : ∀ b, (test b).QueryBound Nv) {n : ℕ}
    (small : ∀ H, ∃ D : Finset (Lane p), D.card ≤ n ∧ ∀ x, Eligible choose test H x → x ∈ D) :
    (mean p packet choose A Q (shot p choose (predicate test)) -
      mean p packet choose A Q (largest p choose (predicate test) out))^2 ≤
      n * matched packet choose test out A Q Nv := by
  rw [mean,mean,sub_avg,matched,← avg_scale]
  refine (avg_square _).trans (avg_mono fun H => ?_)
  rw [sub_avg,← avg_scale]
  exact (avg_square _).trans (avg_mono fun j =>
    slot_bound packet choose test out A Q Nv budget H j (small H))

private theorem extract_limit {t u e g : ℝ} (nu : 0 ≤ u) (ng : 0 ≤ g)
    (support : ∀ r, 0 ≤ r → (4*r*t - r^2 - 2*r*u)*t - 2*r*t^2 ≤ e)
    (small : e ≤ g^3) : t ≤ u+g := by
  by_cases h : u ≤ t
  · have a : t * (t-u)^2 ≤ e := by linarith only [support _ (sub_nonneg.mpr h)]
    have b : (t-u)^3 ≤ g^3 := by
      rw [show (t-u)^3 = (t-u) * (t-u)^2 by ring]
      exact (mul_le_mul_of_nonneg_right (sub_le_self t nu) (sq_nonneg _)).trans (a.trans small)
    linarith only [(Odd.strictMono_pow (show Odd 3 by decide)).le_iff_le.mp b]
  · exact (le_of_not_ge h).trans (le_add_of_nonneg_right ng)

theorem transfer (budget : ∀ b, (test b).QueryBound Nv) {n : ℕ}
    (small : ∀ H, ∃ D : Finset (Lane p), D.card ≤ n ∧ ∀ x, Eligible choose test H x → x ∈ D)
    {η g : ℝ} (nη : 0 ≤ η) (ng : 0 ≤ g)
    (paid : n * matched packet choose test out A Q Nv ≤ η^2)
    (recover : mean p packet choose A Q (answers p choose (predicate test) out) ≤ g^3) :
    Qrom.probability A Qrom.xor Q (event p packet (predicate test)) ≤
      factor Q * (rate + g + η) := by
  have h := (loss packet choose test out A Q Nv budget small).trans paid
  have delta : |mean p packet choose A Q (shot p choose (predicate test)) -
      mean p packet choose A Q (largest p choose (predicate test) out)| ≤ η :=
    (sq_le_sq₀ (abs_nonneg _) nη).mp (by rw [sq_abs];exact h)
  have high := extract_limit (t := mean p packet choose A Q (largest p choose (predicate test) out))
    (u := rate) (by unfold rate; positivity) ng
    (fun _ hr => largest_lower p packet choose (predicate test) A Q out hr _) recover
  refine (one_shot p packet choose (predicate test) A Q).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans delta)).trans (add_le_add high le_rfl)

section Packed

open Fp128.UnitShell

variable (rows : ∀ v, Rows (atSite p v)) (limits : Site p → ℕ)
  (extra : B → ScalarProgram p Bool) (value : ∀ x : Lane p, B → (rows x.1).Value)
  (restore : Bool) {η g : ℝ}

theorem unknown (budget : ∀ b, (rowCheck p rows limits choose extra value b).QueryBound Nv)
    {n : ℕ} (small : ∀ H, ∃ D : Finset (Lane p), D.card ≤ n ∧
      ∀ x, Eligible choose (rowCheck p rows limits choose extra value) H x → x ∈ D)
    (nη : 0 ≤ η) (ng : 0 ≤ g)
    (paid : n * evidence p rows limits choose extra value packet A Q Nv ≤ η^2)
    (block : trials p rows limits choose extra value packet A Q Nv restore ≤ g^3) :
    Qrom.probability A Qrom.xor Q
      (event p packet (predicate (rowCheck p rows limits choose extra value))) ≤
      factor Q * (rate + g + η) := by
  let _ : ∀ x : Lane p, Nonempty (rows x.1).Value := fun _ => ⟨Bind.zeros _ _⟩
  rw [evidence_eq p rows limits choose extra value packet A Q Nv budget] at paid
  rw [trials,success_eq packet choose _ value A Q Nv budget] at block
  exact transfer packet choose _ value A Q Nv budget small nη ng paid block

theorem fixed (budget : ∀ b, (rowCheck p rows limits choose extra value b).QueryBound Nv)
    (x : Lane p) (fixedLane : ∀ b, choose b = x)
    (nη : 0 ≤ η) (ng : 0 ≤ g)
    (paid : evidence p rows limits choose extra value packet A Q Nv ≤ η^2)
    (block : trials p rows limits choose extra value packet A Q Nv restore ≤ g^3) :
    Qrom.probability A Qrom.xor Q
      (event p packet (predicate (rowCheck p rows limits choose extra value))) ≤
      factor Q * (rate + g + η) := by
  refine unknown packet choose A Q Nv rows limits extra value restore budget
    (n := 1) ?_ nη ng ?_ block
  · intro H
    refine ⟨{x},by simp,?_⟩
    rintro y ⟨d,b,eq,_⟩
    exact Finset.mem_singleton.mpr (eq.symm.trans (fixedLane b))
  · simpa only [Nat.cast_one,one_mul] using paid

end Packed

#print axioms slot_bound
#print axioms loss
#print axioms transfer
#print axioms unknown
#print axioms fixed

end CertiAkitaSupportCheck
