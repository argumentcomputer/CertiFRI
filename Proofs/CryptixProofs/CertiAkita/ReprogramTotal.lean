import CryptixProofs.CertiAkita.ReprogramShot
import CryptixProofs.CertiAkita.CoordinateAdaptiveAverage

/-!
# One-shot response probability after the APQ2 reduction

Average over a uniform prefix oracle, the remaining oracle, a uniformly
chosen slot and the actual Born distribution of the selected ticket.
The measured branch starts before the fresh answer is supplied. The
distribution of unseen digest bits is the exact paid distribution.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public.FS

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram OuterGkr
open FirstFold (Setup)
open Quantum.Track (Seed)
open scoped Classical

abbrev Statistic (W : Type) [Fintype W] :=
  Address → Quantum.Strategy (Register W) Seed Reply → Quantum.State (Register W) → ℝ

variable {W : Type} [Fintype W]
  (s : Setup) (context : Digest64 → Context) (frame : W → ByteArray)
  (extra : W → Hash → Prop)

def shotStat : Statistic W := fun x => Quantum.Track.Adaptive.oneShot s x.2

def atSlot (V : Qrom.Prover Address Answers (Memory W)) (n : ℕ) (H : Front)
    (G : Table) (slot : Slot n) (f : Statistic W) :=
  ∑ x, weight context frame V n H G slot x *
    avg fun u : Paid => f x (responder frame V n G slot x (embed u))
      (startState context frame V n H G slot x)

private theorem average_sum {S T : Type} [Fintype S] [Fintype T] (f : S → T → ℝ) :
    avg (fun a => ∑ b, f a b) = ∑ b, avg (fun a => f a b) := by
  rw [avg,Finset.sum_comm,Finset.sum_div]
  rfl

theorem slot_bound (V : Qrom.Prover Address Answers (Memory W)) (n : ℕ)
    (H : Front) (G : Table) (slot : Slot n) :
    avg (fun h => outcome V operation n (selectKey context frame H)
      (predicate s context frame extra H) G h slot) ≤
      1/(2:ℝ)^18 * atSlot context frame V n H G slot (shotStat s) := by
  rw [atSlot,Finset.mul_sum]
  unfold outcome
  rw [average_sum]
  exact Finset.sum_le_sum fun x _ => paid_bound s context frame extra V n H G slot x

variable (A : Qrom.Prover Domain Digest64 W) (Q : ℕ)

def mean (f : Statistic W) :=
  avg fun H : Front => avg fun G : Table => avg fun slot : Step Q =>
    atSlot context frame (continuation A Q H) (Indexed.calls Q) H G slot f

private theorem pull {S : Type} [Fintype S] {f g : S → ℝ} {c : ℝ}
    (h : ∀ x, f x ≤ c * g x) : avg f ≤ c * avg g :=
  (avg_mono h).trans_eq (scaled_average c g)

theorem measured_bound :
    measured s context frame extra A Q ≤
      1/(2:ℝ)^18 * mean context frame A Q (shotStat s) := by
  refine pull fun H => pull fun G => ?_
  rw [avg_comm]
  exact pull (slot_bound s context frame extra (continuation A Q H) _ H G)

def loss (Q : ℕ) : ℝ := ((8*Q+1:ℕ):ℝ)^2 / 2^18

theorem one_shot :
    Qrom.probability A Qrom.xor Q (success s context frame extra) ≤
      loss Q * mean context frame A Q (shotStat s) := by
  refine (reduction s context frame extra A Q).trans ?_
  refine (mul_le_mul_of_nonneg_left (measured_bound s context frame extra A Q)
    (sq_nonneg _)).trans_eq ?_
  rw [loss,←mul_assoc,←mul_div_assoc,mul_one]

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
