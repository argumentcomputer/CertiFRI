import CryptixProofs.CertiAkita.V7PhysicalState
import CryptixProofs.CertiAkita.V7DuplexReplay

/-!
# Actual lane queries for the contiguous v7 bank

The first lane holds the digest after the flush. Its query is absent
if there are no pending bytes. Each further lane derives the squeeze
address from that digest and the supplied counter. This is a local
simulation using at most two physical calls per lane. The same physical
address may occur at several typed keys.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air
open V7Duplex.Pack (tailSize)
open V7Sample (Boundary)
open Sponge

variable {p : FriParams} {c : V7Challenger}

/-- The hypothesis is the uint16 bound supplied by the v7 key decoder.
The FRI lower-bound check alone does not bound the query count above. -/
theorem capacity (small : p.numQueries < 65536) :
    tailSize p ≤ 9472 ∧ Pool.length p ≤ 9473 := by
  unfold tailSize Pool.length Tape.lanes Tape.groups
  omega

theorem squeeze_injective (c : V7Challenger) {n : ℕ} (small : n ≤ 2^64) :
    Function.Injective (fun i : Fin n => squeezeKey c i.val) := by
  intro i j eq
  change Key.squeeze _ _ _ = Key.squeeze _ _ _ at eq
  have right := (Key.squeeze.inj eq).2.2
  rw [UInt64.add_right_inj] at right
  have nat := congrArg UInt64.toNat right
  change i.val % 2^64 = j.val % 2^64 at nat
  rw [Nat.mod_eq_of_lt (i.isLt.trans_le small),Nat.mod_eq_of_lt (j.isLt.trans_le small)] at nat
  exact Fin.ext nat

theorem bank_injective (c : V7Challenger) (small : p.numQueries < 65536) :
    Function.Injective (fun i : Fin (tailSize p) => preimage (squeezeKey c i.val)) :=
  preimage_injective.comp (squeeze_injective c ((capacity small).1.trans (by decide)))

theorem reset (pending : c.pending.size ≠ 0) :
    c.flushIfPending.squeezeCtr = 0 ∧ c.flushIfPending.round = c.round + 1 := by
  simp only [V7Challenger.flushIfPending,beq_false_of_ne pending,Bool.false_eq_true,ite_false]
  exact ⟨trivial,trivial⟩

theorem reset_state (tags : Tagged c) (pending : c.pending.size ≠ 0) :
    c.flushIfPending.state = concrete (absorbKey c) := by
  rw [v7_flushIfPending_state_eq c pending,tags.1]
  rfl

/-- Even the increment following the final possible bank block is
strictly below the counter modulus after a nonempty flush. -/
theorem counter_exact (small : p.numQueries < 65536) (pending : c.pending.size ≠ 0)
    (i : Fin (tailSize p)) :
    (c.flushIfPending.squeezeCtr + i.val.toUInt64).toNat = i.val ∧
    (c.flushIfPending.squeezeCtr + i.val.toUInt64 + 1).toNat = i.val + 1 := by
  have bound := i.isLt.trans_le (capacity small).1
  rw [(reset pending).1,UInt64.zero_add,UInt64.toNat_add]
  change i.val % 2^64 = i.val ∧ (i.val % 2^64 + 1) % 2^64 = i.val + 1
  omega

/-- Exact criterion for two squeeze addresses to agree across freshly
flushed states. Distinct logical labels alone do not ensure separation. -/
theorem same_squeeze {d : V7Challenger} (small : p.numQueries < 65536)
    (pending : c.pending.size ≠ 0) (other : d.pending.size ≠ 0)
    (i j : Fin (tailSize p)) :
    squeezeKey c.flushIfPending i.val = squeezeKey d.flushIfPending j.val ↔
      c.flushIfPending.round = d.flushIfPending.round ∧
      c.flushIfPending.state = d.flushIfPending.state ∧ i = j := by
  rw [squeezeKey,squeezeKey,Key.squeeze.injEq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro e
    have nat := congrArg UInt64.toNat e
    rw [(counter_exact small pending i).1,(counter_exact small other j).1] at nat
    exact Fin.ext nat
  · rintro rfl
    rw [(reset pending).1,(reset other).1]

def lane (p : FriParams) (c : V7Challenger) (i : Fin (Pool.length p)) : Comp Digest64 :=
  (flush c).bind fun u =>
    Fin.cases (.pure u.state)
      (fun j : Fin (tailSize p) => query (squeezeKey u j.val)) i

variable (H : Hash)

theorem lane_zero (p : FriParams) (c : V7Challenger) :
    (lane p c 0).run H = ((flush c).run H).state := by
  rw [lane,run_bind,Fin.cases_zero,run_pure]

theorem lane_succ (p : FriParams) (c : V7Challenger) (j : Fin (tailSize p)) :
    (lane p c j.succ).run H = H (squeezeKey ((flush c).run H) j.val) := by
  rw [lane,run_bind,Fin.cases_succ,run_query]

theorem lane_bound (p : FriParams) (c : V7Challenger) (i : Fin (Pool.length p)) :
    (lane p c i).QueryBound 2 := by
  apply (flush_bound c).bind (m := 1)
  intro u
  cases i using Fin.cases with
  | zero => exact queryBound_pure _ _
  | succ j => exact queryBound_query _

theorem lane_trace (p : FriParams) (c : V7Challenger) (j : Fin (tailSize p)) :
    let key := squeezeKey ((flush c).run H) j.val
    OracleReplay.trace H (lane p c j.succ) =
      (if c.pending.size == 0 then [] else [(absorbKey c,H (absorbKey c))]) ++ [(key,H key)] := by
  rw [lane,OracleReplay.trace_bind,Fin.cases_succ,flush_trace]
  rfl

theorem lane_words (tags : Tagged c) (boundary : Boundary c)
    (j : Fin (tailSize p)) (i : Fin 8) :
    (digest64Words ((lane p c j.succ).run concrete)).getD i.val 0 =
      V7Sample.wordAt (8*j.val+i.val) c := by
  rw [lane_succ,flush_eq tags,block_eq tags.flush]
  exact (V7Sample.word_at_block boundary j.val i.isLt).symm

end Cryptix.CertiAkita.V7.Physical
