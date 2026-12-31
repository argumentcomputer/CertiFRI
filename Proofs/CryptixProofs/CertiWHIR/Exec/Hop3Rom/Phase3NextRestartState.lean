import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtDispatch

/-! # Batch challenger state between extension draws

The VM starts the next absorption as soon as it sees an observation.
The functional challenger keeps these bytes pending until the next
draw. The stored round is the one used for that absorption.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open private unchanged from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe

namespace NextRestart

abbrev Mem := Nat → GoldilocksExt5
abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat

variable {tape : VmTape} {c : V7Challenger} {seen more : List UInt8} {r : Nat}

def header (r : Nat) (c : V7Challenger) := Wire.encU64 r ++ c.state.toBytes.data.toList

theorem header_length (r : Nat) (c : V7Challenger) : (header r c).length = 72 := by
  rw [header,List.length_append,Digest64.toBytes_length]
  rfl

/-- State after a successful draw. The unused output words are still available. -/
structure AfterDraw (tape : VmTape) (m : Mem) (c : V7Challenger) (r : Nat) : Prop where
  absorb : m Ram.CH_ABS_DOM = cell 14
  squeeze : m Ram.CH_SQZ_DOM = cell 15
  state : tape.b2Table (m Ram.CH_STATE_H).c0.toNat = c.state
  round : m Ram.CH_ROUND_ID = cell r
  ctr : m Ram.CH_SQZ_CTR = cell c.squeezeCtr.toNat
  dirty : m Ram.CH_DIRTY = cell 0
  pending : m Ram.CH_PEND_LEN = cell 0
  index : m Ram.CH_OUT_POS = cell c.outPos
  words : ∀ i, i < 8 → m (Ram.CH_WORDS+i) = u64AsWordCell (c.outWords.getD i 0)
  pos_le : c.outPos ≤ 8
  full : c.outWords.size = 8
  empty : c.pending = ByteArray.empty
  absorbDomain : c.absorbDomain = .v7TranscriptAbsorbBatch
  squeezeDomain : c.squeezeDomain = .v7TranscriptSqueezeBatch
  round_eq : c.round = r.toUInt64

/-- The streaming state encodes the pending observations immediately after
the round number and the digest saved by the previous draw. -/
structure Collecting (tape : VmTape) (m : Mem) (c : V7Challenger) (r : Nat)
    (seen : List UInt8) : Prop where
  absorb : m Ram.CH_ABS_DOM = cell 14
  squeeze : m Ram.CH_SQZ_DOM = cell 15
  state : tape.b2Table (m Ram.CH_STATE_H).c0.toNat = c.state
  round : m Ram.CH_ROUND_ID = cell r
  ctr : m Ram.CH_SQZ_CTR = cell 0
  dirty : m Ram.CH_DIRTY = cell 1
  pending : m Ram.CH_PEND_LEN = cell 0
  index : m Ram.CH_OUT_POS = cell 8
  empty : c.pending = ByteArray.empty
  absorbDomain : c.absorbDomain = .v7TranscriptAbsorbBatch
  squeezeDomain : c.squeezeDomain = .v7TranscriptSqueezeBatch
  round_eq : c.round + 1 = r.toUInt64
  stream : B2StreamInv tape m 14 (header r c ++ seen)

/-- Instantiate the general predicate at the end of the pinned slice. -/
theorem of_second {m : Mem} (h : Restart.Collecting tape m c seen) :
    Collecting tape m c 2 seen :=
  ⟨h.absorb,h.squeeze,h.state,h.round,h.ctr,h.dirty,h.pending,h.index,h.empty,
    h.absorbDomain,h.squeezeDomain,by rw [h.round_one]; rfl,h.stream⟩

theorem change {m m' : Mem} (h : Collecting tape m c r seen)
    (same : ∀ a, 76 ≤ a → a ≤ 95 → m' a = m a)
    (stream : B2StreamInv tape m' 14 (header r c ++ more)) :
    Collecting tape m' c r more := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,h.empty,h.absorbDomain,h.squeezeDomain,h.round_eq,stream⟩
  all_goals rw [same _ (by decide) (by decide)]
  exact h.absorb
  exact h.squeeze
  exact h.state
  exact h.round
  exact h.ctr
  exact h.dirty
  exact h.pending
  exact h.index

theorem congr {m m' : Mem} (h : Collecting tape m c r seen)
    (same : ∀ a, 46 ≤ a → a ≤ 95 → m' a = m a) : Collecting tape m' c r seen :=
  change h (fun a lo hi => same a (by omega) hi)
    (unchanged h.stream (fun a lo hi => same a lo (by omega)))

theorem keep_draw {m u : Mem} (draw : AfterDraw tape m c r)
    (same : ∀ a, 76 ≤ a → a ≤ 95 → u a = m a) :
    AfterDraw tape u c r := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,draw.pos_le,draw.full,draw.empty,draw.absorbDomain,
    draw.squeezeDomain,draw.round_eq⟩
  · rw [same _ (by decide) (by decide),draw.absorb]
  · rw [same _ (by decide) (by decide),draw.squeeze]
  · rw [same _ (by decide) (by decide),draw.state]
  · rw [same _ (by decide) (by decide),draw.round]
  · rw [same _ (by decide) (by decide),draw.ctr]
  · rw [same _ (by decide) (by decide),draw.dirty]
  · rw [same _ (by decide) (by decide),draw.pending]
  · rw [same _ (by decide) (by decide),draw.index]
  · intro j hj
    rw [same _ (by unfold Ram.CH_WORDS; omega) (by unfold Ram.CH_WORDS; omega),draw.words j hj]

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.header_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms header_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.of_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_second

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms change

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms congr

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.keep_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keep_draw

end NextRestart
end Cryptix.CertiWHIR.Exec.Hop3Rom
