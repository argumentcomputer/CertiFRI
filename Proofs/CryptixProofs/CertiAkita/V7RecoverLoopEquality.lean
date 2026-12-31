import CryptixProofs.CertiAkita.V7RecoverLoop

/-!
# Recovering the FRI commitments and ordered beta array

A recorded absorption exposes its predecessor and the commitment
it actually contains. A fresh squeeze at the next digest determines
the corresponding challenge. Equality is proved from that concrete
data. No implication from equal hash outputs to equal inputs is used.
-/

namespace Cryptix.CertiAkita.V7.RecoverLoop

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Fri
open Cryptix.CertiBlake2b.P3Bridge
open Physical (State Hash Aborted challenger)
open LookupDraw (Phase streamAt)

attribute [local irreducible] Physical.challenger OpeningDraw.read

theorem round_val {i : ℕ} (small : i < 32) :
    (7+i : ℕ).toUInt64.toNat = 7+i := by
  rw [Nat.toUInt64_eq,UInt64.toNat_ofNat_of_lt' (by change 7+i < 2^64;omega)]

theorem round_injective {i j : ℕ} (hi : i < 32) (hj : j < 32)
    (eq : (7+i : ℕ).toUInt64 = (7+j : ℕ).toUInt64) : i = j := by
  have h := congrArg UInt64.toNat eq
  rw [round_val hi,round_val hj] at h
  exact Nat.add_left_cancel h

theorem state_witnesses (T : Hash) (d : Digest64) (cs : Array Digest64)
    (ws ws' : Array Goldilocks) (k : ℕ) : state T d cs ws k = state T d cs ws' k := by
  induction k with
  | zero => rfl
  | succ i ih => rw [state,state,ih,msg_witnesses cs ws ws']

theorem witness_invariant (T : Hash) (s : State) (cs : Array Digest64)
    (ws ws' : Array Goldilocks) (k : ℕ) :
    commitPhase (challenger T) 0 cs ws k s = commitPhase (challenger T) 0 cs ws' k s := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [commitPhase,commitPhase]
    dsimp only
    rw [ih,zero_pow,zero_pow]

variable {T U : Hash} {s s' : State} {d d' : Digest64}
  {cs cs' : Array Digest64} {ws ws' : Array Goldilocks} {k : ℕ}

theorem key_inj {i j : ℕ} (hi : i < 32) (hj : j < 32)
    (eq : key T d cs ws i = key U d' cs' ws' j) :
    i = j ∧ state T d cs ws i = state U d' cs' ws' j ∧
      cs.getD i default = cs'.getD j default := by
  obtain ⟨round,prev,body⟩ := Physical.Key.absorb.inj eq
  exact ⟨round_injective hi hj round,prev,msg_inj body⟩

theorem commitments_eq (left : cs.size = k) (right : cs'.size = k)
    (same : ∀ i < k, msg cs ws i = msg cs' ws' i) : cs = cs' := by
  apply Array.ext (left.trans right.symm)
  intro i hi hi'
  have words := msg_inj (same i (hi.trans_eq left))
  rwa [Array.getD_eq_getD_getElem?,Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hi',Option.getD_some,
    Option.getD_some] at words

/-- Replay uses the actual finite stream reader. Its fallback is
irrelevant after a successful draw. -/
def beta (T : Hash) (r : UInt64) (d : Digest64) :=
  ((OpeningDraw.read (streamAt T r d)).map V7Sample.model.symm).getD 0

def replay (T : Hash) (digests : ℕ → Digest64) (k : ℕ) :=
  Array.ofFn fun i : Fin k => beta T (7+i.val : ℕ).toUInt64 (digests (i.val+1))

variable (safe : ¬Aborted T) (start : Phase T s 6 d ByteArray.empty)

include safe start

theorem get (cs : Array Digest64) (ws : Array Goldilocks) (k : ℕ) {i : ℕ} (hi : i < k) :
    beta T (7+i:ℕ).toUInt64 (state T d cs ws (i+1)) =
      (commitPhase (challenger T) 0 cs ws k s).1.getD i 0 := by
  rw [beta,read safe start cs ws k hi]
  exact V7Sample.model.symm_apply_apply _

theorem replay_eq (cs : Array Digest64) (ws : Array Goldilocks) (k : ℕ) :
    replay T (state T d cs ws) k = (commitPhase (challenger T) 0 cs ws k s).1 := by
  rw [replay]
  apply Array.ext (Array.size_ofFn.trans (size cs ws T s k).symm)
  intro i hi hi'
  rw [Array.getElem_ofFn]
  have atI := get safe start cs ws k (i := i) (hi'.trans_eq (size cs ws T s k))
  rwa [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi',Option.getD_some] at atI

variable (safe' : ¬Aborted U) (start' : Phase U s' 6 d' ByteArray.empty)
include safe' start'

theorem betas_eq
    (same : ∀ i < k,
      streamAt T (7+i:ℕ).toUInt64 (state T d cs ws (i+1)) =
      streamAt U (7+i:ℕ).toUInt64 (state U d' cs' ws' (i+1))) :
    (commitPhase (challenger T) 0 cs ws k s).1 =
      (commitPhase (challenger U) 0 cs' ws' k s').1 := by
  rw [←replay_eq safe start cs ws k,←replay_eq safe' start' cs' ws' k]
  apply congrArg Array.ofFn
  funext i
  rw [beta,beta,same i.val i.isLt]

/-- The first 41 counter blocks at each matched post-absorption
digest suffice. No condition is imposed on the rest of the oracle. -/
theorem betas_of_counters
    (digests : ∀ i < k, state T d cs ws (i+1) = state U d' cs' ws' (i+1))
    (draws : ∀ i < k, ∀ j : Fin 41,
      T (.squeeze (7+i:ℕ).toUInt64 (state T d cs ws (i+1)) j.val.toUInt64) =
      U (.squeeze (7+i:ℕ).toUInt64 (state T d cs ws (i+1)) j.val.toUInt64)) :
    (commitPhase (challenger T) 0 cs ws k s).1 =
      (commitPhase (challenger U) 0 cs' ws' k s').1 := by
  rw [←replay_eq safe start cs ws k,←replay_eq safe' start' cs' ws' k]
  apply congrArg Array.ofFn
  funext i
  have short :
      OpeningDraw.short (streamAt T (7+i.val:ℕ).toUInt64 (state T d cs ws (i.val+1))) =
      OpeningDraw.short (streamAt U (7+i.val:ℕ).toUInt64 (state U d' cs' ws' (i.val+1))) := by
    funext j
    rw [OpeningDraw.short,OpeningDraw.short,streamAt,streamAt,
      toP3Digest_ofP3Digest,toP3Digest_ofP3Digest,←digests i.val i.isLt]
    exact draws i.val i.isLt j
  rw [beta,beta,OpeningDraw.read,OpeningDraw.read,short]

end Cryptix.CertiAkita.V7.RecoverLoop
