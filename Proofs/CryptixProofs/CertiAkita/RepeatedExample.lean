import Cryptix.CertiAkita.TerminalProver
import CryptixProofs.CertiAkita.DirectExtraction
import CryptixProofs.CertiAkita.RepeatedSuccessor
import CryptixProofs.CertiAkita.SolverExample

/-!
# Instantiating both reference paths on the same disclosure

The all-zero example is accepted by the direct solver. For every
additional oracle, augmentation succeeds at any repetition count.
The quantitative theorem uses two uniformly sampled domains and a
quantum prover with access to both. It is independent of this example
of a successful run.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged.Example

open TerminalBatch
open scoped Classical
set_option exponentiation.threshold 512

theorem direct_accepts : verifySolved params oracle 0 point 0 bytes = true := by
  obtain ⟨o,ho,_⟩ := solve_example
  exact (solved_iff ..).mpr ⟨opening,encoded,typed,Option.isSome_iff_exists.mpr ⟨o,ho⟩⟩

private theorem zero_cap {q : ℕ} [NeZero q] (t : TerminalExtract.Statement q)
    (u : TerminalBatch.Word) (cap : ℕ) :
    Terminal.inBound cap (slotProof t (fun _ => 0) u) = true := by
  have h : (List.range (2^t.r.blocks.length)).map (fun _ => (0 : R q)) =
      List.replicate (2^t.r.blocks.length) 0 := by simp
  let c := FoldExtract.coeff t.params (fun i => sign u i.val)
  have val : Terminal.weighted c
      ((List.range (2^t.r.blocks.length)).map (fun _ => (0 : R q))) = 0 := by
    rw [h,weighted_null]
  have z0 : (slotProof t (fun _ => 0) u).z0 = 0 := val
  have z1 : (slotProof t (fun _ => 0) u).z1 = 0 := val
  simp [Terminal.inBound,z0,z1,Terminal.magnitude]

theorem augment_any (k : ℕ) (G : TerminalBatch.Second params 1 k) :
    ∃ out, augment? params oracle 0 point 0 k G bytes witness.table = some out ∧
      verifyPacket params oracle 0 point 0 k G out = true ∧
      TerminalPacket.prefix params 1 out = bytes := by
  have width : 2^params.tail ≤ 256 := by rw [dimensions.1]; decide
  refine augment_complete params oracle 0 point 0 k G bytes witness.table opening
    terminal.r width decoded ((checkedPoint_iff ..).mpr ⟨typed,rfl⟩) ?_ ?_
  · exact ⟨witness_valid.1,witness_valid.2.1,witness_valid.2.2.1⟩
  · intro i
    rw [witness_table]
    exact zero_cap _ _ _

/-- A nonempty accepted language at the concrete repetition count. -/
theorem packet_nonvacuous (G : TerminalBatch.Second params 1 264) :
    ∃ out, augment? params oracle 0 point 0 264 G bytes witness.table = some out ∧
      verifyPacket params oracle 0 point 0 264 G out = true ∧
      TerminalPacket.prefix params 1 out = bytes ∧ out.size = 6415 := by
  obtain ⟨out,generated,valid,original⟩ := augment_any 264 G
  have h := (verified_prefix _ _ _ _ _ _ _ _ valid).1
  exact ⟨out,generated,valid,original,h.trans (by decide +kernel)⟩

variable {W : Type} [Fintype W] (frame : W → Qrom.Frame modulus)
  (A : Qrom.Joint (Tagged.Key params 1) (TerminalBatch.Key params 1 × Fin 264)
    TerminalBatch.Word W) (Q : ℕ)

private theorem width : 2^params.tail ≤ 256 := by rw [dimensions.1]; decide

private theorem empty_probability {X Z Y S : Type} [Fintype X] [Fintype Z] [Fintype Y]
    [Fintype S] [DecidableEq X] [DecidableEq Z] (a : Qrom.Joint X Z Y S)
    (action : Y → Equiv.Perm Y) (n : ℕ) :
    a.probability₂ action n (fun _ _ _ => False) = 0 := by
  simp [Qrom.Joint.probability₂,Qrom.probability,Cryptix.CertiFRI.Qrom.measProb,
    Cryptix.CertiFRI.Qrom.sqNorm,Cryptix.CertiFRI.Qrom.proj]

/-- The separating row removes the ambiguity probability. The earlier
algebraic checks retain their own error. -/
theorem packet_successor :
    A.probability₂ op Q (failedSuccessor params 1 264 frame) ≤
      (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 + algebraicError params Q := by
  have h := repeated_successor_bound params 1 264 frame A op blank self_inverse Q
    prime (by decide) width le_rfl initialKey
  have empty : conflict params 1 264 frame = fun _ _ _ => False := by
    funext w H G
    apply propext
    refine iff_false_intro ?_
    rintro ⟨_,_,a,_,amb⟩
    exact unique_images _ amb
  rwa [empty,empty_probability,add_zero] at h

theorem packet_extraction_128 :
    A.probability₂ op Q (solverFailure params 1 264 frame) ≤
      (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 :=
  solver_bound_128 params 1 264 frame A op blank self_inverse Q prime (by decide) width le_rfl

private theorem terminal_small (n : ℕ) (h : n ≤ 6) :
    (((n+1 : ℕ) : ℝ)/2^128)^2 / 2 ≤ 1/1000 := by
  have hn : ((n+1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (by omega : n+1 ≤ 7)
  calc
    _ ≤ ((7:ℝ)/2^128)^2 / 2 := by gcongr
    _ ≤ _ := by norm_num

/-- These two estimates concern the entire successor failure event,
including a missing weak opening. They are small-query checks only. -/
theorem packet_six_queries (hQ : Q ≤ 6) :
    A.probability₂ op Q (failedSuccessor params 1 264 frame) ≤ 999 / 1000 := by
  exact (packet_successor frame A Q).trans
    ((add_le_add (terminal_small Q hQ) (short_budget Q hQ)).trans (by norm_num))

theorem packet_one_query :
    A.probability₂ op 1 (failedSuccessor params 1 264 frame) ≤ 703 / 1000 := by
  exact (packet_successor frame A 1).trans
    ((add_le_add (terminal_small 1 (by decide)) one_budget).trans (by norm_num))

end Cryptix.CertiAkita.OracleReplay.Tagged.Example
