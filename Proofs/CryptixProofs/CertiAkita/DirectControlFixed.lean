import CryptixProofs.CertiAkita.DirectControlCoins
import CryptixProofs.CertiAkita.DirectControlLoopProgram

/-!
# Running the adaptive retry loop with a fixed coin tape

The circuit at a given tape has no step for preparing a uniform
digest. Its next site depends on the retained replies. The average
over tapes reproduces the waiting loop at every fixed oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical

open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_prod)

def meanStep {I Y : Type} (S : Law (I × Digest64) Y) : Law I Y :=
  fun i H f => avg fun y => S (i,y) H f

namespace Loop

variable {I Y : Type} {m q : ℕ}
    (S : Law ((I × Fin (m+1)) × Digest64) (Option Y))

def fixed : (R : ℕ) → Law ((I × List Y) × Coins R) (List Y)
  | 0 => pureLaw (fun i => i.1.2)
  | R+1 => fun st H f =>
    S ((st.1.1,position m st.1.2),st.2 0) H fun reply =>
      fixed R ((st.1.1,update m st.1.2 reply),rest st.2) H f

theorem can_fixed (has : Can q S) (R : ℕ) : Can (R*q) (fixed S R) := by
  induction R with
  | zero => exact pure_can _ _
  | succ R ih =>
    have one := has.map (fun t : (I × List Y) × Coins (R+1) =>
      ((t.1.1,position m t.1.2),t.2 0)) (fun _ y => y)
    have next := ih.map (fun t : ((I × List Y) × Coins (R+1)) × Option Y =>
      ((t.1.1.1,update m t.1.1.2 t.2),rest t.1.2)) (fun _ y => y)
    rw [Nat.succ_mul,Nat.add_comm (R*q) q]
    exact one.thenDo next

theorem fixed_avg (has : Can q S) (R : ℕ) (i : I) (H : Hash) (f : List Y → ℝ)
    (acc : List Y) :
    avg (fun t => fixed S R ((i,acc),t) H f) = run (meanStep S) R (i,acc) H f := by
  induction R generalizing acc with
  | zero => exact avg_const _
  | succ R ih =>
    let follow := fun t : Coins R => fun reply =>
      fixed S R ((i,update m acc reply),t) H f
    refine Eq.trans (average_head fun y t => S ((i,position m acc),y) H (follow t)) ?_
    change _ = avg (fun y => S ((i,position m acc),y) H
      (fun z => run (meanStep S) R (i,update m acc z) H f))
    refine congrArg avg (funext fun y => ?_)
    rw [← has.average ((i,position m acc),y) H follow]
    exact congrArg (S ((i,position m acc),y) H) (funext fun z => ih (update m acc z))

def withCoins (R : ℕ) : Law (I × Coins R) (Option (Fin (m+1) → Y)) :=
  fun it H f => fixed S R ((it.1,[]),it.2) H (f ∘ finish (m+1))

theorem withCoins_can (has : Can q S) (R : ℕ) :
    Can (R*q) (withCoins S R) :=
  (can_fixed S has R).map (fun it : I × Coins R => ((it.1,[]),it.2)) (fun _ => finish (m+1))

theorem withCoins_avg (has : Can q S) (R : ℕ) (i : I) (H : Hash)
    (f : Option (Fin (m+1) → Y) → ℝ) :
    avg (fun t => withCoins S R (i,t) H f) = program (meanStep S) R i H f :=
  fixed_avg S has R i H _ []

end Loop

end Cryptix.CertiAkita.Direct.Control
