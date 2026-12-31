import CryptixProofs.CertiAkita.ReprogramPublic
import CryptixProofs.CertiAkita.ReprogramWork

/-!
# From the measured 17-lane answer to eight independent challenge words

The continuation sees a fresh complete answer table. Fixing all lanes
except the eight challenge words defines an interactive strategy. Its
accepted replies include the eight B inputs selected by the prover.
Branches of mass zero contribute zero to the sum. The work predicate
on the final lane contributes the exact factor 2⁻¹⁸.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public.FS

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram OuterGkr
open FirstFold (Setup)
open Quantum.Track (Seed)
open scoped Classical

variable {W : Type} [Fintype W]
  (s : Setup) (context : Digest64 → Context) (frame : W → ByteArray)
  (extra : W → Hash → Prop)
  (V : Qrom.Prover Address Answers (Memory W)) (Q : ℕ)
  (H : Front) (G : Table) (slot : Slot Q) (x : Address)

def weight := mass V operation Q (selectKey context frame H) G slot x

def startState : Quantum.State (Register W) :=
  normalized V operation Q (selectKey context frame H) G slot x

def responder (u : Rest) : Quantum.Strategy (Register W) Seed Reply :=
  strategy V operation Q G slot x (fill u) (result frame false)

def shot (u : Rest) : ℝ :=
  Quantum.Track.Adaptive.oneShot s x.2 (responder frame V Q G slot x u)
    (startState context frame V Q H G slot x)

def observed (h : Answers) : ℝ :=
  measProb (accept (selectKey context frame H) (predicate s context frame extra H)
    x (Function.update G x h)) (trial V operation Q G x h slot)

theorem seeded (u : Rest) (c : Seed) :
    observed s context frame extra V Q H G slot x (fill u c) ≤
      weight context frame V Q H G slot x *
        ‖(responder frame V Q G slot x u).accept (Quantum.Track.Adaptive.check s x.2)
          c (startState context frame V Q H G slot x)‖ ^ 2 :=
  trial_le_scaled V operation Q (selectKey context frame H) (predicate s context frame extra H)
    G slot x (fill u) (result frame false) (Quantum.Track.Adaptive.check s x.2) c
      (fun t e => (covers s context frame extra H G x u c t e).2)

theorem unpaid (u : Rest) (h : work (u.2 8) ≠ true) (c : Seed) :
    observed s context frame extra V Q H G slot x (fill u c) = 0 := by
  unfold observed measProb sqNorm
  refine Finset.sum_eq_zero fun t _ => ?_
  have off : ¬accept (selectKey context frame H) (predicate s context frame extra H)
      x (Function.update G x (fill u c)) t :=
    fun hit => h (covers s context frame extra H G x u c t hit).1
  simp only [proj,ite_eq_right off,norm_zero,zero_pow two_ne_zero]

theorem scaled_average {D : Type} [Fintype D] (k : ℝ) (f : D → ℝ) :
    avg (fun d => k * f d) = k * avg f := by
  rw [avg,avg,←Finset.mul_sum,mul_div_assoc]

theorem gate (u : Rest) :
    avg (fun c => observed s context frame extra V Q H G slot x (fill u c)) ≤
      if work (u.2 8) then
        weight context frame V Q H G slot x * shot s context frame V Q H G slot x u
      else 0 := by
  split
  · exact (avg_mono (seeded s context frame extra V Q H G slot x u)).trans_eq
      (scaled_average ..)
  · next h => simp only [unpaid s context frame extra V Q H G slot x u h,avg_zero,le_refl]

theorem paid_bound :
    avg (observed s context frame extra V Q H G slot x) ≤
      1/(2:ℝ)^18 * (weight context frame V Q H G slot x *
        avg (fun u : Paid => shot s context frame V Q H G slot x (embed u))) := by
  rw [lanes_average]
  refine (avg_mono (gate s context frame extra V Q H G slot x)).trans_eq ?_
  rw [work_average (fun u => weight context frame V Q H G slot x *
    shot s context frame V Q H G slot x u),scaled_average]

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
