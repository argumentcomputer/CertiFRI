import CryptixProofs.CertiAkita.ShellTrace
import CryptixProofs.CertiAkita.ReprogramStrategyScale

/-!
# One measured scalar lane of a shallow shell transcript

An arbitrary final packet selects a level, transcript digest and
coordinate. The interactive trial fixes the original oracle, measured
lane and measurement slot before supplying one new digest. The packet
predicate sees the whole refreshed scalar oracle, and the final packet
must select the same lane. The response state carries its actual Born
weight, including at the final-output slot.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellTicket

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram
open scoped Classical

abbrev Table (p : Plan) := Lane p → Digest64
abbrev Oracle (p : Plan) := Key p → Digest64
abbrev Register (p : Plan) (W : Type) := Space (Lane p) Digest64 W
abbrev Statistic (p : Plan) (B W : Type) [Fintype W] :=
  Table p → Lane p → Quantum.Strategy (Register p W) Digest64 B →
    Quantum.State (Register p W) → ℝ

variable {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → Oracle p → Prop)

def keys (H : Table p) : Oracle p := H ∘ (address p).symm

def refresh (H : Table p) (x : Lane p) (d : Digest64) : Oracle p :=
  Function.update (keys p H) (address p x) d

theorem at_lane (H : Table p) (x : Lane p) :
    keys p H (address p x) = H x :=
  congrArg H ((address p).symm_apply_apply x)

attribute [local irreducible] blake

theorem at_blake : keys p (blake p ∘ address p) = blake p := by
  funext k
  simp only [keys,Function.comp_apply,Equiv.apply_symm_apply]

theorem at_selected (H : Table p) (x : Lane p) (d : Digest64) :
    refresh p H x d (address p x) = d := Function.update_self ..

theorem at_other (H : Table p) (x : Lane p) (d : Digest64)
    {v : Lane p} (ne : v ≠ x) :
    refresh p H x d (address p v) = H v := by
  rw [refresh, Function.update_of_ne (fun e => ne ((address p).injective e)), at_lane]

theorem keys_update (H : Table p) (x : Lane p) (d : Digest64) :
    keys p (Function.update H x d) = refresh p H x d := by
  funext k
  obtain ⟨v,rfl⟩ := (address p).surjective k
  rw [at_lane]
  by_cases e : v = x
  · rw [e, Function.update_self, at_selected]
  · rw [Function.update_of_ne e, at_other p H x d e]

def event (w : W) (H : Table p) := P (packet w) (keys p H)

/-- The equality is part of the success predicate, even when the
measurement happened before the packet was produced. -/
def pass (H : Table p) (x : Lane p) (d : Digest64) (b : B) :=
  choose b = x ∧ P b (refresh p H x d)

theorem accept_eq (H : Table p) (x : Lane p) (d : Digest64) :
    accept (choose ∘ packet) (event p packet P) x (Function.update H x d) =
      fun t => pass p choose P H x d (packet t.2.2) := by
  funext t
  rw [Qrom.Reprogram.accept, event, keys_update]
  rfl

variable [Fintype W] (A : Qrom.Prover (Lane p) Digest64 W) (Q : ℕ)
  (H : Table p) (j : Slot Q) (x : Lane p)

def weight := mass A Qrom.xor Q (choose ∘ packet) H j x

def start := normalized A Qrom.xor Q (choose ∘ packet) H j x

def continuation : Quantum.Strategy (Register p W) Digest64 B :=
  strategy A Qrom.xor Q H j x id (fun _ t => packet t.2.2)

theorem start_unit : ‖start p packet choose A Q H j x‖ ^ 2 = 1 := normalized_unit ..

theorem read_packet (d : Digest64) (t : Register p W) :
    (continuation p packet A Q H j x).read d t = packet t.2.2 := rfl

theorem weight_nonneg : 0 ≤ weight p packet choose A Q H j x := by
  rcases j with _|⟨_,_⟩
  · exact measProb_nonneg ..
  · exact sqNorm_nonneg _

theorem weight_total : ∑ z, weight p packet choose A Q H j z = 1 := total ..

/-- A measured prefix and its one continuation together use Q calls. -/
theorem calls_exact : Qrom.Reprogram.calls Q j = Q := Qrom.Reprogram.calls_exact Q j

def shot (T : Table p) (v : Lane p) (U : Quantum.Strategy (Register p W) Digest64 B)
    (ψ : Quantum.State (Register p W)) :=
  avg fun d => ‖U.accept (pass p choose P T v) d ψ‖ ^ 2

def atSlot (f : Statistic p B W) :=
  ∑ v, weight p packet choose A Q H j v *
    f H v (continuation p packet A Q H j v) (start p packet choose A Q H j v)

def mean (f : Statistic p B W) :=
  avg fun T => avg fun i => atSlot p packet choose A Q T i f

theorem branch_eq (d : Digest64) :
    measProb (accept (choose ∘ packet) (event p packet P) x (Function.update H x d))
        (trial A Qrom.xor Q H x d j) =
      weight p packet choose A Q H j x *
        ‖(continuation p packet A Q H j x).accept (pass p choose P H x) d
          (start p packet choose A Q H j x)‖ ^ 2 := by
  rw [trial_accept_eq A Qrom.xor Q (choose ∘ packet) (event p packet P) H j x]
  unfold continuation start weight
  rw [← scaled_accept, strategy_accept_sq, accept_eq]
  rfl

private theorem avg_sum {S T : Type} [Fintype S] [Fintype T] (f : S → T → ℝ) :
    avg (fun a => ∑ b, f a b) = ∑ b, avg (fun a => f a b) := by
  rw [avg,Finset.sum_comm,Finset.sum_div]
  rfl

theorem avg_scale {S : Type} [Fintype S] (a : ℝ) (f : S → ℝ) :
    avg (fun s => a * f s) = a * avg f := by
  rw [avg,avg,← Finset.mul_sum,mul_div_assoc]

theorem slot_eq :
    avg (fun d => outcome A Qrom.xor Q (choose ∘ packet) (event p packet P) H d j) =
      atSlot p packet choose A Q H j (shot p choose P) := by
  unfold outcome atSlot
  rw [avg_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [branch_eq,avg_scale,shot]

private theorem swap_avg {S T : Type} [Fintype S] [Fintype T] (f : S → T → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm,mul_comm]

theorem game_eq :
    game A Qrom.xor Q (choose ∘ packet) (event p packet P) =
      mean p packet choose A Q (shot p choose P) := by
  unfold game mean
  apply congrArg avg
  funext T
  rw [swap_avg]
  exact congrArg avg (funext (slot_eq p packet choose P A Q T))

/-- The one-register reduction uses Q scalar queries to the original
site and coordinate domain throughout the experiment. -/
theorem one_shot :
    Qrom.probability A Qrom.xor Q (event p packet P) ≤
      ((2*Q+1:ℕ):ℝ)^2 * mean p packet choose A Q (shot p choose P) := by
  rw [← game_eq]
  exact Qrom.Reprogram.bound A Qrom.xor Q (choose ∘ packet) _

theorem shot_bounds :
    0 ≤ mean p packet choose A Q (shot p choose P) ∧
      mean p packet choose A Q (shot p choose P) ≤ 1 := by
  rw [← game_eq]
  exact game_bounds ..

variable (f g : Statistic p B W)

theorem mean_const (a : ℝ) : mean p packet choose A Q (fun _ _ _ _ => a) = a := by
  simp only [mean,atSlot,← Finset.sum_mul,weight_total,one_mul,avg_const]

theorem mean_mono (le : ∀ T v U ψ, ‖ψ‖^2 = 1 → f T v U ψ ≤ g T v U ψ) :
    mean p packet choose A Q f ≤ mean p packet choose A Q g := by
  refine avg_mono fun T => avg_mono fun i => Finset.sum_le_sum fun v _ => ?_
  exact mul_le_mul_of_nonneg_left (le T v _ _ (start_unit ..)) (weight_nonneg ..)

theorem mean_add :
    mean p packet choose A Q (fun T v U ψ => f T v U ψ + g T v U ψ) =
      mean p packet choose A Q f + mean p packet choose A Q g := by
  simp only [mean,atSlot,mul_add,Finset.sum_add_distrib,avg_add]

theorem mean_scale (a : ℝ) :
    mean p packet choose A Q (fun T v U ψ => a * f T v U ψ) =
      a * mean p packet choose A Q f := by
  have scale (T : Table p) (i : Slot Q) :
      atSlot p packet choose A Q T i (fun G v U ψ => a * f G v U ψ) =
      a * atSlot p packet choose A Q T i f := by
    rw [atSlot,atSlot,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  simp only [mean,scale,avg_scale a]

theorem mean_bounds (h : ∀ T v U ψ, ‖ψ‖^2 = 1 → 0 ≤ f T v U ψ ∧ f T v U ψ ≤ 1) :
    0 ≤ mean p packet choose A Q f ∧ mean p packet choose A Q f ≤ 1 :=
  ⟨(mean_const p packet choose A Q 0).symm.le.trans
      (mean_mono p packet choose A Q _ f fun T v U ψ u => (h T v U ψ u).1),
    (mean_mono p packet choose A Q f (fun _ _ _ _ => 1)
      fun T v U ψ u => (h T v U ψ u).2).trans_eq (mean_const p packet choose A Q 1)⟩

/-- Transfer a bound proved at each fixed ticket and unit state. -/
theorem of_linear (a b : ℝ)
    (le : ∀ T v U ψ, ‖ψ‖^2 = 1 → shot p choose P T v U ψ ≤ a * f T v U ψ + b) :
    Qrom.probability A Qrom.xor Q (event p packet P) ≤
      ((2*Q+1:ℕ):ℝ)^2 * (a * mean p packet choose A Q f + b) := by
  refine (one_shot p packet choose P A Q).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine (mean_mono p packet choose A Q (shot p choose P)
    (fun T v U ψ => a * f T v U ψ + b) le).trans_eq ?_
  rw [mean_add,mean_scale,mean_const]

end Cryptix.CertiAkita.Shallow.ShellTicket
