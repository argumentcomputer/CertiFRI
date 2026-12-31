import CryptixProofs.CertiAkita.ReprogramCube

/-!
# Charging only measured addresses for the intended public statement

A prover can query many other labels in superposition. The output
predicate may require any fixed property of the parsed statement. Each
charged ticket must satisfy this property and have the same commitment
in both parts of its address. The restriction is a joint event, with
no renormalization after discarding a ticket.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public.FS

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram OuterGkr
open FirstFold (Setup)
open scoped Classical

variable {W : Type} [Fintype W] (scope : Public.Statement → Prop)

def eligible (x : Address) := scope x.1 ∧ x.1.cm = x.2.1.cm

def restrict (f : Statistic W) : Statistic W :=
  fun x U ψ => if eligible scope x then f x U ψ else 0

variable (s : Setup) (context : Digest64 → Context) (frame : W → ByteArray)
  (extra : W → Hash → Prop)
  (target : ∀ w H, extra w H → scope (label (frame w)))
  (V : Qrom.Prover Address Answers (Memory W)) (n : ℕ)
  (H : Front) (G : Table) (slot : Slot n) (x : Address)

include target in
theorem off_scope (out : ¬eligible scope x) (h : Answers) :
    observed s context frame extra V n H G slot x h = 0 := by
  unfold observed measProb sqNorm
  refine Finset.sum_eq_zero fun t _ => ?_
  have off : ¬accept (selectKey context frame H) (predicate s context frame extra H)
      x (Function.update G x h) t := by
    intro hit
    have choice : choose context H (frame (Indexed.read t.2.2)) = x := hit.1
    have checked := at_query (s := s) (G := G) (h := h) choice hit.2.1
    apply out
    refine ⟨?_,checked.1⟩
    rw [←choice]
    exact target _ (Indexed.join H (Function.update G x h)) hit.2.2
  simp only [proj,ite_eq_right off,norm_zero,zero_pow two_ne_zero]

include target in
theorem scoped_slot :
    avg (fun h => outcome V operation n (selectKey context frame H)
      (predicate s context frame extra H) G h slot) ≤
      1/(2:ℝ)^18 * atSlot context frame V n H G slot (restrict scope (shotStat s)) := by
  rw [atSlot,Finset.mul_sum]
  change avg (fun h => ∑ t, observed s context frame extra V n H G slot t h) ≤ _
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_le_sum
  intro t _
  by_cases pass : eligible scope t
  · simp only [restrict,ite_eq_left pass]
    exact paid_bound s context frame extra V n H G slot t
  · simp only [restrict,ite_eq_right pass,
      off_scope scope s context frame extra target V n H G slot t pass,
      Finset.sum_const_zero,zero_div,mul_zero,le_refl]

variable (A : Qrom.Prover Domain Digest64 W) (Q : ℕ)

private theorem scale {S : Type} [Fintype S] {f g : S → ℝ} {c : ℝ}
    (h : ∀ x, f x ≤ c * g x) : avg f ≤ c * avg g :=
  (avg_mono h).trans_eq (scaled_average c g)

include target in
theorem scoped_shot :
    Qrom.probability A Qrom.xor Q (success s context frame extra) ≤
      loss Q * mean context frame A Q (restrict scope (shotStat s)) := by
  have m : measured s context frame extra A Q ≤
      1/(2:ℝ)^18 * mean context frame A Q (restrict scope (shotStat s)) := by
    refine scale fun h => scale fun g => ?_
    rw [avg_comm]
    exact scale (scoped_slot scope s context frame extra target (continuation A Q h) _ h g)
  refine (reduction s context frame extra A Q).trans
    ((mul_le_mul_of_nonneg_left m (sq_nonneg _)).trans_eq ?_)
  rw [loss,←mul_assoc,←mul_div_assoc,mul_one]

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
