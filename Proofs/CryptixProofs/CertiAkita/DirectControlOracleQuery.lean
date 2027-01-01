import CryptixProofs.CertiAkita.DirectControlProgram
import CryptixProofs.CertiAkita.DirectControlGatesSwap

/-!
# A single classical query in the reversible circuit model

Initialize the physical answer and work digest to all zero bits.
After one ordinary XOR query, exchange the two registers using
addressed swaps. The final work label is exactly the oracle reply.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState permUnitary stdOraclePerm permUnitary_comp)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Meter (Circuit)
open Qrom (xor)
open scoped Classical

def answerSwap : Equiv.Perm (Reg Digest64) where
  toFun z := (z.1,z.2.2,z.2.1)
  invFun z := (z.1,z.2.2,z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def queryCircuit (key : Space) : Strategy Digest64 where
  initial := (key,Digest64.zero,Digest64.zero)
  calls := 1
  blocks i := if i.val = 0 then [] else permutation answerSwap

theorem query_first (key : Space) : (queryCircuit key).block 0 = [] := by
  rw [Circuit.block,dite_eq_left (show 0 < (queryCircuit key).calls + 1 by omega)]
  rfl

theorem query_last (key : Space) : (queryCircuit key).block 1 = permutation answerSwap := by
  rw [Circuit.block,dite_eq_left (show 1 < (queryCircuit key).calls + 1 from Nat.lt_succ_self _)]
  rfl

theorem query_tape (key : Space) :
    (queryCircuit key).tape.length = 1 + (permutation answerSwap).length := by
  rw [Circuit.tape_length,show (queryCircuit key).calls = 1 from rfl,Finset.sum_range_succ,
    Finset.sum_range_one,query_first,query_last,List.length_nil,Nat.zero_add]

theorem query_after (key : Space) (H : Hash) :
    after (queryCircuit key) H 1 =
      fun z => if z = (key,Digest64.zero,H key) then 1 else 0 := by
  have clear : after (queryCircuit key) H 0 = (queryCircuit key).init := by
    rw [after,query_first,before_zero]
    rfl
  rw [after_succ,query_last,permutation_run,clear,permUnitary_comp]
  funext z
  simp only [permUnitary,Circuit.init,Equiv.symm_apply_eq,Equiv.trans_apply]
  change (if z = (key,Digest64.zero,xor (H key) Digest64.zero) then 1 else 0) = _
  rw [Qrom.xor_blank]

theorem query_expect (key : Space) (H : Hash) (f : Digest64 → ℝ) :
    expect (queryCircuit key) H f = f (H key) := by
  rw [expect,show (queryCircuit key).calls = 1 from rfl,query_after]
  rw [Finset.sum_eq_single_of_mem (key,Digest64.zero,H key) (Finset.mem_univ _)]
  · simp
  · intro z _ ne
    simp [ne]

theorem can_query {I : Type} (key : I → Space) :
    Can 1 (fun i H f => f (H (key i))) := by
  have prepared := Can.strategy (fun i => queryCircuit (key i)) (q:=1) (fun _ => rfl)
  exact prepared.congr fun i H f => query_expect (key i) H f

end Cryptix.CertiAkita.Direct.Control
