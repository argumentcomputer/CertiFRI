import CryptixProofs.CertiAkita.V7RecoverTensorStream

/-!
# One absorption for a complete tensor schedule

The first requested field consumes the pending message. Every
subsequent field, including the transition from column weights to
opening weights, preserves the round and chained digest. A positive
total count is needed only to conclude that the flush happened.
-/

namespace Cryptix.CertiAkita.V7.RecoverTensor

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Physical (Hash State Aborted Reachable)
open LookupDraw (Phase)
open HonestRunOracle

variable {H : Hash} {s : State} {r : UInt64} {d : Digest64} {m : ByteArray}

private def location (c : V7Challenger) := (c.round,c.state,c.pending)

private theorem word_location {c : V7Challenger} (clear : c.pending = ByteArray.empty) :
    location ((Physical.word c).run H).1 = location c := by
  have no : c.pending.size = 0 := by rw [clear,ByteArray.size_empty]
  rw [Physical.word,run_bind,Physical.clear_flush no,Physical.take]
  split <;> rfl

private theorem scan_location {c : V7Challenger} (clear : c.pending = ByteArray.empty)
    {α : Type} {n : ℕ} {reader : Rd (Option α)} (bound : V7Sample.Within n reader) :
    location ((Physical.scan reader c).run H).1 = location c := by
  induction bound generalizing c with
  | done => rfl
  | read k ih =>
    have eq := word_location (H := H) clear
    have next : ((Physical.word c).run H).1.pending = ByteArray.empty :=
      (congrArg (fun v => v.2.2) eq).trans clear
    rw [Physical.scan,run_bind]
    exact (ih _ next).trans eq

/-- A clear extension draw is silent on the absorption chain. This
identity also covers a failed draw or an already dead challenger. -/
theorem preserve (atRound : Phase H s r d ByteArray.empty) :
    Phase H ((Physical.challenger H).sampleExt s).2 r d ByteArray.empty := by
  have same : location ((Physical.challenger H).sampleExt s).2.inner = location s.inner := by
    simp only [Physical.challenger]
    split
    · rfl
    · have eq : location ((Physical.extensionCall s.inner).run H).1 = location s.inner :=
        scan_location atRound.message (V7Sample.extension_bound 64)
      generalize (Physical.extensionCall s.inner).run H = pair at *
      rcases pair with ⟨c,_|x⟩ <;> exact eq
  obtain ⟨round,rest⟩ := Prod.mk.inj same
  obtain ⟨digest,empty⟩ := Prod.mk.inj rest
  exact ⟨atRound.reached.field,round.trans atRound.current,digest.trans atRound.state,
    empty.trans atRound.message⟩

theorem preserve_many (atRound : Phase H s r d ByteArray.empty) (n : ℕ) :
    Phase H (sampleExtMany (Physical.challenger H) n s).2 r d ByteArray.empty := by
  induction n generalizing s with
  | zero => exact atRound
  | succ n ih => exact ih (preserve atRound)

theorem draws_state (atRound : Phase H s r d m) (safe : ¬ Aborted H) (full : m.size ≠ 0)
    {n : ℕ} (pos : 0 < n) :
    Phase H (sampleExtMany (Physical.challenger H) n s).2 (r+1)
      (H (.absorb (r+1) d m)) ByteArray.empty := by
  cases n with
  | zero => omega
  | succ n => exact preserve_many (atRound.sample full safe) n

theorem many_append (H : Hash) (s : State) (a b : ℕ) :
    (sampleExtMany (Physical.challenger H) (a+b) s).2 =
      (sampleExtMany (Physical.challenger H) b
        (sampleExtMany (Physical.challenger H) a s).2).2 := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih _

theorem tensor_state (atRound : Phase H s r d m) (safe : ¬ Aborted H)
    (full : m.size ≠ 0) {W M : ℕ} (pos : 0 < tensorNumChallenges W + tensorNumChallenges M) :
    Phase H (TensorSchedule.sample (Physical.challenger H) s W M).2 (r+1)
      (H (.absorb (r+1) d m)) ByteArray.empty := by
  have finish := draws_state atRound safe full pos
  rw [many_append] at finish
  exact finish

end Cryptix.CertiAkita.V7.RecoverTensor
