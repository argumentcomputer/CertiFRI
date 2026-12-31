import CryptixProofs.CertiAkita.ShellJointSitesAudit
import CryptixProofs.CertiAkita.ShellJointAudit

/-!
# Joint opening evidence and the cost of repetition

The two-site theorem fixes a public pair of eligible parents before
the oracle and lets the measured packet select either one. The bound
also exposes the repetition count required by this specific proof
when the sampling term is charged to the query curve. It gives no
lower bound on a different extraction method.
-/

set_option autoImplicit false

noncomputable section
namespace CertiAkitaJointCheck

open Cryptix.CertiAkita Cryptix.CertiAkita.Shallow
open ShellTicket (factor rate)
open ShellJoint (Family Layout)

variable {Q k R : ℕ} {g η : ℝ}

private theorem charge (Q : ℕ) (live : 0 < k) (ng : 0 ≤ g) (nh : 0 < η) :
    ((Q+1:ℕ):ℝ)^2 * g ≤ k * (factor Q * (rate + g + η)) := by
  have r : 0 ≤ rate := by unfold rate;positivity
  have one : (1:ℝ) ≤ k := by exact_mod_cast live
  have a : ((Q+1:ℕ):ℝ)^2 ≤ factor Q := by
    unfold factor
    exact_mod_cast Nat.pow_le_pow_left (show Q+1 ≤ 2*Q+1 by omega) 2
  refine (mul_le_mul a (show g ≤ rate+g+η by linarith) ng
    (by unfold factor;positivity)).trans ?_
  exact le_mul_of_one_le_left (by unfold factor;positivity) one

private theorem threshold (live : 0 < k) (ng : 0 ≤ g) (nh : 0 < η)
    (paid : k * (factor Q * (rate + g + η)) ≤ (((Q+1:ℕ):ℝ)/2^128)^2) :
    g ≤ 1/2^256 := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ((Q+1:ℕ):ℝ)^2)
  exact ((charge Q live ng nh).trans paid).trans_eq (by ring)

private theorem trials (d : ℕ) (live : 0 < k) (ng : 0 ≤ g)
    (tiny : g ≤ 1 / 2^d) (enough : 2*k ≤ (R:ℝ)*g^3) :
    2^(3*d+1) ≤ R := by
  have lo : (2:ℝ) ≤ 2*k := by exact_mod_cast (by omega : 2 ≤ 2*k)
  have hi : (R:ℝ)*g^3 ≤ R * (1 / (2:ℝ)^d)^3 := by gcongr
  have bound := (lo.trans enough).trans hi
  rw [div_pow,one_pow,←pow_mul,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at bound
  rw [Nat.mul_comm d 3,mul_comm,←pow_succ] at bound
  exact_mod_cast bound

set_option exponentiation.threshold 769 in
theorem repetitions (live : 0 < k) (ng : 0 ≤ g) (nh : 0 < η)
    (enough : 2*k ≤ (R:ℝ)*g^3)
    (paid : k * (factor Q * (rate+g+η)) ≤ (((Q+1:ℕ):ℝ)/2^128)^2) :
    2^769 ≤ R :=
  trials 256 live ng (threshold live ng nh paid) enough

set_option exponentiation.threshold 385 in
theorem capped {N : ℕ} (live : 0 < k) (ng : 0 ≤ g) (nh : 0 < η)
    (enough : 2*k ≤ (R:ℝ)*g^3) (cap : N ≤ 2^64)
    (paid : k * (factor Q * (rate+g+η)) ≤ ((N:ℝ)/2^128)^2) :
    2^385 ≤ R := by
  have q : (1:ℝ) ≤ ((Q+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ Q+1)
  have n : (N:ℝ) ≤ 2^64 := by exact_mod_cast cap
  have tiny : g ≤ 1 / 2^128 := by
    calc
      _ ≤ ((Q+1:ℕ):ℝ)^2 * g := le_mul_of_one_le_left ng (one_le_pow₀ q)
      _ ≤ _ := (charge Q live ng nh).trans paid
      _ ≤ ((2:ℝ)^64/2^128)^2 := by gcongr
      _ = _ := by norm_num
  exact trials 128 live ng tiny enough

theorem two_sites {p : Plan} {B W : Type} [Fintype W] (F : Family p B W)
    (v w : Site p) (diff : v ≠ w)
    (L : ∀ j : ({v,w} : Finset (Site p)), Layout (F.rows j.val))
    (budget : (F.restrict {v,w}).indexed.Budget)
    (first : 0 < (F.rows v).m) (second : 0 < (F.rows w).m)
    (size : max (F.rows v).m (F.rows w).m ≤ k)
    (pos : 0 < η) (ng : 0 ≤ g) (sg : g ≤ 1) (enough : 2*k ≤ (R:ℝ)*g^3) :
    let G := F.restrict {v,w}
    G.success ≤ 2 * (k * (factor F.Q * (rate + g + η)) +
      G.matched {v,w} / η^2 + 2 * G.outputs {v,w} L R) ∧
    (k * (factor F.Q * (rate + g + η)) ≤ (((F.Q+1:ℕ):ℝ)/2^128)^2 → 2^769 ≤ R) := by
  exact ⟨F.two_bound R v w diff L budget first second size pos ng sg enough,
    repetitions (first.trans_le ((le_max_left ..).trans size)) ng pos enough⟩

#print axioms repetitions
#print axioms capped
#print axioms two_sites
#print axioms ShellJoint.Machine.multiple
#print axioms ShellJoint.Family.cost_per_guess

end CertiAkitaJointCheck
