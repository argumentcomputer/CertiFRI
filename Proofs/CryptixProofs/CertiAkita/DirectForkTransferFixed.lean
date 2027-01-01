import CryptixProofs.CertiAkita.DirectForkTransferRetain

/-!
# Fixed-seed missing-event bound

The anchor contributes its ordinary marked acceptance probability.
Each coordinate contributes at most the same marginal probability
plus its occupied-fiber allowance. Failed preparations do not
multiply this bound by the number of retries.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count timeMass waitMass within exposure)
open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_zero)
open Qrom (Prover probability xor)
open scoped Classical

open Shallow.ShellJoint (fiber)
open Shallow.ShellAdvantage.Shared
  (occupation average_fiber spent spent_geometric exchange_sum unrestricted delay_nonneg)
open Shallow.ShellTicket (avg_scale)
open Extract.Tree (spent_nn limited lost_mass usable)
open Extract (anchor acceptAt)

namespace Transfer

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (d : Digest64) (P bad : W → Hash → Prop) (H : Hash)

def stopped (R : ℕ) (i : Index a) :=
  let q := chance A Q a d P H i
  let v := chance A Q a d (clean P bad) H i
  (q-v) * spent R q

def payment (R : ℕ) (i : Index a) :=
  avg (fun G => acceptAt A Q P G * stopped A Q a d P bad G R i)

theorem lane (R : ℕ) (i : Index a) :
    payment A Q a d P bad R i ≤ probability A xor Q (marked P bad) +
      Extract.loss * avg (occupation (acceptAt A Q P) (addr d i)) := by
  rw [← Extract.average_accept]
  refine swap_bound (acceptAt A Q P) (acceptAt A Q (marked P bad))
    (fun G => stopped A Q a d P bad G R i) (addr d i) Extract.loss
    (fun G => (Extract.bounds A Q P G).1)
    (fun G => (Extract.bounds A Q (marked P bad) G).1) ?_ ?_
  · intro G
    exact stop_le R (chance_bounds A Q a d (clean P bad) G i).1 (chance_bounds A Q a d P G i).2
  · intro G
    exact stop_scaled R (chance_bounds A Q a d (clean P bad) G i).1
      (chance_good_le A Q a d P bad G i) (chance_bounds A Q a d P G i).2
      Extract.loss_pos.le (chance_diff A Q a d P bad G i) (discard A Q a d P G i)

theorem total (R : ℕ) :
    neighbors A Q a d P R ≤ kept A Q a d P bad R +
      (probability A xor Q (marked P bad) + ∑ i, payment A Q a d P bad R i) := by
  unfold neighbors kept payment
  rw [← Extract.average_accept,← exchange_sum,← avg_add,← avg_add]
  refine avg_mono fun G => ?_
  exact stopped_loss (chance A Q a d P G) (chance A Q a d (clean P bad) G) R
    (fun i => (chance_bounds A Q a d (clean P bad) G i).1)
    (chance_good_le A Q a d P bad G) (fun i => (chance_bounds A Q a d P G i).2)
    (Extract.bounds ..).1 (Extract.bounds ..).1 (accept_partition A Q P bad G)

theorem sum_bound (R : ℕ) :
    (∑ i, payment A Q a d P bad R i) ≤
      width a * probability A xor Q (marked P bad) + Extract.loss * occupied A Q a d P := by
  have upper := Finset.sum_le_sum (s := Finset.univ) fun i _ => lane A Q a d P bad R i
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at upper
  exact upper

end Transfer

open Transfer (marked)

theorem transfer_fixed {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (d : Digest64) (P : W → Hash → Prop) (R : ℕ) (bad : W → Hash → Prop) :
    mass A Q a d P R (anyBad bad d) ≤
      ((width a : ℝ)+1) * probability A xor Q (marked P bad) + Extract.loss * occupied A Q a d P := by
  have h := Transfer.total A Q a d P bad R
  rw [← Transfer.partition,add_comm _ (Transfer.kept ..)] at h
  have paid := (le_of_add_le_add_left h).trans
    (add_le_add le_rfl (Transfer.sum_bound A Q a d P bad R))
  rw [add_mul,one_mul,add_comm _ (probability A xor Q (marked P bad)),add_assoc]
  exact paid

end Cryptix.CertiAkita.Direct.Fork.Tail
