import CryptixProofs.CertiAkita.DirectControlArrange
import CryptixProofs.CertiAkita.DirectControlGates

/-!
# Serial compilation with an adaptive second stage

The last left gate block and the first right block share one
boundary. The resulting circuit makes exactly the sum of the two
query counts, including when either stage has no calls.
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

def beginBlock (k : ℕ) : List (Gate (Reg (Work U V))) :=
  slices first fun _ => A.block k

def endBlock (k : ℕ) : List (Gate (Reg (Work U V))) :=
  slices second fun i => (B i.2.2).block k

def code (k : ℕ) : List (Gate (Reg (Work U V))) :=
  if k < A.calls then beginBlock (V:=V) A k
  else if k = A.calls then
    beginBlock (V:=V) A k ++ permutation (switch A B) ++ endBlock B 0
  else endBlock B (k-A.calls)

def serial : Strategy (Work U V) where
  initial := start A B
  calls := A.calls + q
  blocks i := code A B i.val

theorem circuit_block {k : ℕ} (fit : k ≤ A.calls+q) :
    (serial A B q).block k = code A B k := by
  rw [Circuit.block,dite_eq_left (show k < (serial A B q).calls+1 from Nat.lt_succ_of_le fit)]
  rfl

theorem before_block {k : ℕ} (lt : k < A.calls) :
    (serial A B q).block k = beginBlock (V:=V) A k := by
  rw [circuit_block A B q (by omega),code,ite_eq_left lt]

theorem join_block :
    (serial A B q).block A.calls =
      beginBlock (V:=V) A A.calls ++ permutation (switch A B) ++ endBlock B 0 := by
  rw [circuit_block A B q (by omega),code,ite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl]

theorem after_block {k : ℕ} (lt : k < q) :
    (serial A B q).block (A.calls+k+1) = endBlock B (k+1) := by
  rw [circuit_block A B q (by omega),code,ite_eq_right (by omega),ite_eq_right (by omega),
    show A.calls+k+1-A.calls = k+1 by omega]

theorem amplify (ops : List (Gate (Reg U))) (k : ℂ)
    (ψ φ : QState (Reg U)) (agree : ∀ i, ψ i = k * φ i) (i : Reg U) :
    Meter.Block.run ops ψ i = k * Meter.Block.run ops φ i := by
  have eq : ψ = k • φ := funext agree
  rw [eq,(Meter.Block.unitary ops).map_smul]
  rfl

variable (H : Hash)

theorem start_amplitude (v : Reg V) (u : Reg U) :
    (serial A B q).init (first.symm (v,u)) =
      (if v = blank A B then (1:ℂ) else 0) * A.init u := by
  have key : (serial A B q).initial = first.symm (blank A B,A.initial) := rfl
  simp only [Circuit.init,key,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  split_ifs <;> simp_all

theorem left_before (v : Reg V) (k : ℕ) (fit : k ≤ A.calls) (u : Reg U) :
    before (serial A B q) H k (first.symm (v,u)) =
      (if v = blank A B then (1:ℂ) else 0) * before A H k u := by
  induction k generalizing u with
  | zero => exact start_amplitude A B q v u
  | succ k ih =>
    rw [before_succ,before_succ]
    let t : Reg U := (stdOraclePerm xor H).symm u
    change after (serial A B q) H k (first.symm (v,t)) = _ * after A H k t
    rw [after,after,before_block A B q fit,beginBlock,slices_run]
    exact amplify _ _ _ _ (ih (by omega)) _

theorem left_final (v : Reg V) (u : Reg U) :
    Meter.Block.run (beginBlock (V:=V) A A.calls)
      (before (serial A B q) H A.calls) (first.symm (v,u)) =
    if v = blank A B then after A H A.calls u else 0 := by
  rw [beginBlock,slices_run]
  have eq := amplify (A.block A.calls) _ _ _ (left_before A B q H v A.calls le_rfl) u
  rw [eq,ite_mul,one_mul,zero_mul]
  rfl

end Serial

end Cryptix.CertiAkita.Direct.Control
