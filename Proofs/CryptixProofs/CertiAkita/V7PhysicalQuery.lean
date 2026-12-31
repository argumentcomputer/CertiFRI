import CryptixProofs.CertiAkita.V7PhysicalKey
import CryptixProofs.CertiAkita.OracleReplayTrace
import CryptixProofs.CertiAkita.V7SamplePhysical
import Cryptix.CertiWHIR.Hop3Air

/-!
# Physical v7 batch calls and the squeeze buffer

An empty flush and a read from the buffer issue no unnecessary calls.
A nonempty flush reads the actual complete pending bytes in one call.
A refill issues a single counter-mode query, returning eight little-
endian words. All address construction here is independent of the
oracle values, except for the state supplied by prior calls.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp
open Cryptix.CertiWHIR.Hop3Air

abbrev Hash := Key → Digest64
abbrev Comp (α : Type) := OracleComp (fun _ : Key => Digest64) α

def Tagged (c : V7Challenger) : Prop :=
  c.absorbDomain = .v7TranscriptAbsorbBatch ∧ c.squeezeDomain = .v7TranscriptSqueezeBatch

def seedCall (seed : ByteArray) : Comp V7Challenger :=
  .queryBind (initKey seed) fun d =>
    .pure ⟨.v7TranscriptAbsorbBatch,.v7TranscriptSqueezeBatch,d,0,ByteArray.empty,0,#[],8⟩

def flush (c : V7Challenger) : Comp V7Challenger :=
  if c.pending.size == 0 then .pure c
  else .queryBind (absorbKey c) fun d =>
    .pure { c with
      state := d, round := c.round+1, pending := ByteArray.empty
      squeezeCtr := 0, outWords := #[], outPos := 8 }

/-- Continue from an already flushed state. -/
def refill (c : V7Challenger) : Comp (V7Challenger × UInt64) :=
  .queryBind (squeezeKey c 0) fun d =>
    let ws := digest64Words d
    .pure ({ c with squeezeCtr := c.squeezeCtr+1, outWords := ws, outPos := 1 },
      ws.getD 0 0)

def take (c : V7Challenger) : Comp (V7Challenger × UInt64) :=
  if h : c.outPos < c.outWords.size then
    .pure ({ c with outPos := c.outPos+1 }, c.outWords[c.outPos])
  else refill c

def word (c : V7Challenger) : Comp (V7Challenger × UInt64) := (flush c).bind take

variable {c : V7Challenger} (H : Hash)

attribute [local irreducible] Blake2bDomain.hashBytes

theorem seedCall_eq (seed : ByteArray) :
    (seedCall seed).run concrete =
      V7Challenger.init seed .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch := rfl

theorem tagged_seedCall (seed : ByteArray) : Tagged ((seedCall seed).run H) := ⟨rfl,rfl⟩

theorem flush_eq (tags : Tagged c) : (flush c).run concrete = c.flushIfPending := by
  simp only [flush,V7Challenger.flushIfPending, tags.1]
  split <;> rfl

theorem Tagged.flush (tags : Tagged c) : Tagged c.flushIfPending := by
  simp only [Tagged, V7Challenger.flushIfPending]
  split <;> exact tags

theorem no_pending (c : V7Challenger) : c.flushIfPending.pending.size = 0 := by
  unfold V7Challenger.flushIfPending
  split
  · exact beq_iff_eq.mp ‹_›
  · rfl

theorem flush_idempotent (c : V7Challenger) :
    c.flushIfPending.flushIfPending = c.flushIfPending := by
  have clear := no_pending c
  generalize c.flushIfPending = u at *
  rw [V7Challenger.flushIfPending, clear]
  rfl

theorem block_eq (tags : Tagged c) (i : ℕ) :
    concrete (squeezeKey c i) = V7Sample.block c i := by
  rw [V7Sample.block,tags.2]
  rfl

theorem word_eq (tags : Tagged c) : (word c).run concrete = c.sampleU64 := by
  rw [word,run_bind,flush_eq tags,take,V7Challenger.sampleU64]
  dsimp only
  split
  · rfl
  · simp only [refill,run_queryBind,run_pure,block_eq tags.flush,
      V7Challenger.squeezeBlock,flush_idempotent,V7Sample.block,V7Sample.address,
      show (0:ℕ).toUInt64 = (0:UInt64) from rfl,UInt64.add_zero]
    rfl

theorem Tagged.word (tags : Tagged c) : Tagged c.sampleU64.1 := by
  rw [V7Challenger.sampleU64]
  dsimp only
  split
  · exact tags.flush
  · exact tags.flush.flush

theorem seedCall_bound (seed : ByteArray) : (seedCall seed).QueryBound 1 :=
  fun _ => trivial

theorem flush_bound (c : V7Challenger) : (flush c).QueryBound 1 := by
  unfold flush
  split
  · trivial
  · exact fun _ => trivial

theorem take_bound (c : V7Challenger) : (take c).QueryBound 1 := by
  unfold take
  split
  · trivial
  · exact fun _ => trivial

theorem word_bound (c : V7Challenger) : (word c).QueryBound 2 :=
  (flush_bound c).bind take_bound

theorem flush_trace (c : V7Challenger) :
    OracleReplay.trace H (flush c) =
      if c.pending.size == 0 then [] else [(absorbKey c,H (absorbKey c))] := by
  unfold flush
  split <;> rfl

theorem word_trace (c : V7Challenger) :
    let u := (flush c).run H
    let k := squeezeKey u 0
    OracleReplay.trace H (word c) =
      (if c.pending.size == 0 then [] else [(absorbKey c,H (absorbKey c))]) ++
      (if u.outPos < u.outWords.size then [] else [(k,H k)]) := by
  rw [word, OracleReplay.trace_bind,flush_trace]
  dsimp only [take]
  split_ifs <;> rfl

end Cryptix.CertiAkita.V7.Physical
