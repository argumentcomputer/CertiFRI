import CryptixProofs.CertiAkita.V7OpeningDraw
import CryptixProofs.CertiAkita.V7PhysicalWindowBatch
import CryptixProofs.CertiAkita.V7PhysicalSequence

/-!
# Stateful draw after a nonempty v7 observation

The round and state equations here hold pointwise for an arbitrary
physical oracle. The flush resets the counter and discards any old
buffer before the first read. After all reads the same round and
digest persist, with no pending bytes and the actual rejection cursor.
-/

namespace Cryptix.CertiAkita.V7.LookupDraw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark
open Cryptix.CertiBlake2b.P3Bridge
open Physical (Hash Sys State Key Reachable bytes Aborted challenger)
open V7Duplex (Attempt)
open HonestRunOracle

def streamAt (H : Hash) (r : UInt64) (d : Digest64) : OpeningDraw.Stream :=
  fun i => ofP3Digest (H (.squeeze r d i.val.toUInt64))

theorem stream_one (H : Hash) (d : Digest64) :
    streamAt H 1 d = OpeningDraw.stream H d := rfl

theorem stream_window (H : Hash) (r : UInt64) (d : Digest64) :
    Physical.gather 0 (OpeningDraw.short (streamAt H r d)) = Physical.window H r d 0 0 := by
  unfold Physical.window
  apply congrArg (Physical.gather 0)
  funext i
  rw [OpeningDraw.short,streamAt,toP3Digest_ofP3Digest,UInt64.zero_add]
  rfl

theorem bytes_nonempty {os : List Physical.Obs} (h : os ≠ []) :
    (bytes os).size ≠ 0 := by
  rcases os with _|⟨o,os⟩
  · contradiction
  rw [bytes,ByteArray.size_append]
  cases o with
  | base a =>
    simp only [Physical.observed,Goldilocks.pushBytes,ByteArray.size_push,
      ByteArray.size_empty]
    omega
  | ext a =>
    rw [Physical.observed,goldilocksExt5_pushBytes_size]
    omega
  | digest a =>
    rw [Physical.observed,pushDigest64_size]
    omega

structure Phase (H : Hash) (s : State) (round : UInt64) (digest : Digest64)
    (pending : ByteArray) : Prop where
  reached : Reachable H s
  current : s.inner.round = round
  state : s.inner.state = digest
  message : s.inner.pending = pending

variable {H : Hash} {s : State} {r : UInt64} {d : Digest64} {m : ByteArray}

theorem live (safe : ¬ Aborted H) (reached : Reachable H s) : s.ok = true :=
  Bool.eq_true_of_not_eq_false fun failed => safe ⟨s,reached,failed⟩

private theorem cursor_scan {α : Type} {f : Rd (Option α)} {n k : ℕ} {c : V7Challenger}
    (bound : V7Sample.Within n f) (start : Physical.Cursor H r d 0 k c) :
    Physical.Cursor H r d 0 (k + Physical.consumed H f c) ((Physical.scan f c).run H).1 := by
  induction bound generalizing c k with
  | done => exact start
  | read f ih =>
    rw [Physical.consumed,Physical.scan,run_bind]
    dsimp only
    rw [show ∀ v : ℕ, k+(v+1) = (k+1)+v by intro v;omega]
    exact ih _ start.next

theorem Phase.absorb (w : Phase H s r d m) :
    Physical.absorbKey s.inner = .absorb (r+1) d m := by
  rw [Physical.absorbKey,w.current,w.state,w.message]

theorem Phase.flush (w : Phase H s r d m) (full : m.size ≠ 0) :
    (Physical.flush s.inner).run H =
      {s.inner with
        state := H (.absorb (r+1) d m), round := r+1, pending := ByteArray.empty
        squeezeCtr := 0, outWords := #[], outPos := 8} := by
  have some : s.inner.pending.size ≠ 0 := by rwa [w.message]
  rw [Physical.flush,beq_false_of_ne some,ite_eq_right (by decide),run_queryBind,
    run_pure,w.absorb,w.current]

theorem Phase.cursor (w : Phase H s r d m) (full : m.size ≠ 0) :
    Physical.Cursor H (r+1) (H (.absorb (r+1) d m)) 0 0 ((Physical.flush s.inner).run H) := by
  rw [w.flush full]
  exact ⟨rfl,rfl,rfl,.inl ⟨Nat.zero_le 8,rfl,rfl⟩⟩

theorem Phase.tape (w : Phase H s r d m) (full : m.size ≠ 0) :
    Physical.input H 320 s.inner = Physical.window H (r+1) (H (.absorb (r+1) d m)) 0 0 := by
  funext k
  rw [Physical.input,←Physical.raw_flush H k.val,(w.cursor full).word_eq,Physical.window_word]
  rfl

/-- The returned state is the same stream at the precise number of
consumed words. This remains true if the rejection budget runs out. -/
theorem Phase.after_reads (w : Phase H s r d m) (full : m.size ≠ 0) :
    Physical.Cursor H (r+1) (H (.absorb (r+1) d m)) 0
      (Physical.consumed H (V7Sample.extension 64) s.inner)
      ((Physical.extensionCall s.inner).run H).1 := by
  obtain ⟨f,e⟩ : ∃ f, V7Sample.extension 64 = Rd.read f := by
    unfold V7Sample.extension
    rw [show (64:ℕ) = 63+1 from rfl,rejRd]
    exact ⟨_,rfl⟩
  have bound := V7Sample.extension_bound 64
  rw [e] at bound
  cases bound with
  | read rest =>
    rw [Physical.extensionCall,e,Physical.consumed,Physical.scan,run_bind]
    dsimp only
    have next := (w.cursor full).next
    rw [Physical.read_flushed] at next
    rw [Nat.add_comm _ 1]
    exact cursor_scan (rest _) next

theorem Phase.read (w : Phase H s r d m) (full : m.size ≠ 0) (safe : ¬ Aborted H) :
    OpeningDraw.read (streamAt H (r+1) (H (.absorb (r+1) d m))) =
      some ((challenger H).sampleExt s).1.toModel := by
  rw [OpeningDraw.read,OpeningDraw.read41,stream_window,←w.tape full,←Physical.extension_input]
  have ok := live safe w.reached
  have next := live safe w.reached.field
  simp only [Physical.challenger,ok,Bool.not_true,Bool.false_eq_true,ite_false] at next ⊢
  generalize (Physical.extensionCall s.inner).run H = t at *
  rcases t with ⟨c,_|x⟩
  · contradiction
  · rfl

theorem Phase.sample (w : Phase H s r d m) (full : m.size ≠ 0) (safe : ¬ Aborted H) :
    Phase H ((challenger H).sampleExt s).2 (r+1) (H (.absorb (r+1) d m)) ByteArray.empty := by
  have eq : ((challenger H).sampleExt s).2.inner = ((Physical.extensionCall s.inner).run H).1 := by
    simp only [Physical.challenger,live safe w.reached,Bool.not_true,Bool.false_eq_true,ite_false]
    generalize (Physical.extensionCall s.inner).run H = t
    rcases t with ⟨c,_|x⟩ <;> rfl
  have cursor := w.after_reads full
  refine ⟨w.reached.field,?_,?_,?_⟩ <;> rw [eq]
  · exact cursor.round
  · exact cursor.state
  · exact ByteArray.size_eq_zero_iff.mp cursor.pending

theorem Phase.observeAll (w : Phase H s r d m) (safe : ¬ Aborted H)
    (os : List Physical.Obs) :
    Phase H ((challenger H).observeAll s os) r d (m ++ bytes os) := by
  have eq := Physical.accumulated (live safe w.reached) os
  rw [←Physical.observations_eq H] at eq
  exact ⟨w.reached.observeAll os,eq.2.2.1.trans w.current,eq.2.1.trans w.state,
    eq.1.trans (congrArg (· ++ bytes os) w.message)⟩

theorem Phase.observe (w : Phase H s r d ByteArray.empty) (safe : ¬ Aborted H)
    (os : List Physical.Obs) :
    Phase H ((challenger H).observeAll s os) r d (bytes os) := by
  simpa only [ByteArray.empty_append] using w.observeAll safe os

end Cryptix.CertiAkita.V7.LookupDraw
