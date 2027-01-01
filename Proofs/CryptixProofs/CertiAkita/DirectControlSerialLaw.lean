import CryptixProofs.CertiAkita.DirectControlSerial
import CryptixProofs.CertiAkita.DirectControlProgram

/-!
# Output amplitudes of two successive measured programs

The second circuit is selected by the retained first work word.
The amplitude of a pair factors, with the full first basis label
still present. Squared norms therefore give the usual conditional
expectation, including branches of zero probability.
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

namespace Serial

variable {U V : Type}
variable [Fintype U] [Fintype V] (A : Strategy U) (B : U → Strategy V) (q : ℕ)

variable (H : Hash)

theorem right_zero (u : Reg U) (v : Reg V) :
    after (serial A B q) H A.calls (second.symm (u,v)) =
      after A H A.calls u * after (B u.2.2) H 0 v := by
  rw [after,join_block,Meter.Block.append,Meter.Block.append,permutation_run,endBlock,slices_run]
  exact amplify _ _ _ _ (switched A B _ _ (left_final A B q H) u) _

theorem right_after (u : Reg U) (k : ℕ) (fit : k ≤ q) (v : Reg V) :
    after (serial A B q) H (A.calls+k) (second.symm (u,v)) =
      after A H A.calls u * after (B u.2.2) H k v := by
  induction k generalizing v with
  | zero => exact right_zero A B q H u v
  | succ k ih =>
    rw [← Nat.add_assoc,after_succ,after_block A B q fit,endBlock,slices_run,after_succ (B u.2.2)]
    refine amplify _ _ _ _ ?_ v
    exact fun i => ih (by omega) ((stdOraclePerm xor H).symm i)

theorem output (calls : ∀ w, (B w).calls = q) (u : Reg U) (v : Reg V) :
    after (serial A B q) H (serial A B q).calls (second.symm (u,v)) =
      after A H A.calls u * after (B u.2.2) H (B u.2.2).calls v := by
  rw [calls]
  exact right_after A B q H u q le_rfl v

theorem expectation (calls : ∀ w, (B w).calls = q) (f : U → V → ℝ) :
    expect (serial A B q) H (fun w => f w.1.2.2 w.2) =
      expect A H (fun w => expect (B w) H (f w)) := by
  unfold expect
  rw [← Equiv.sum_comp second.symm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [output A B q H calls u v,norm_mul,mul_pow,mul_assoc]
  rfl

end Serial

variable {I α β : Type} {n m : ℕ} {P : Law I α} {T : Law (I × α) β}

def thenLaw (P : Law I α) (T : Law (I × α) β) : Law I β :=
  fun i H f => P i H fun a => T (i,a) H f

theorem Can.thenDo (p : Can n P) (t : Can m T) : Can (n+m) (thenLaw P T) := by
  obtain ⟨A,rfl⟩ := p
  obtain ⟨B,rfl⟩ := t
  let next := fun i w => B.circuit (i,A.read i w)
  refine ⟨⟨Serial.Work A.mem B.mem,inferInstance,
    fun i => Serial.serial (A.circuit i) (next i) m,
    fun i => congrArg (· + m) (A.calls i),
    fun i z => B.read (i,A.read i z.1.2.2) z.2⟩,?_⟩
  funext i H f
  exact Serial.expectation (A.circuit i) (next i) m H
    (fun w => B.calls (i,A.read i w)) (fun w v => f (B.read (i,A.read i w) v))

end Cryptix.CertiAkita.Direct.Control
