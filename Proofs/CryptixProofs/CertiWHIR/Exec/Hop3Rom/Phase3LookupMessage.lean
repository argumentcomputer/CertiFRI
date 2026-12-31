import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtPayload

/-! # Lookup challenges on the installed pinned transcript

Match the order of the verifier's pinned observations including their
effect on buffered squeeze words. Preserve the two distinct places at
which the bounded sampler can fail. -/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Hop3Air
open private sample_cases from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Ext

namespace LookupMessage

def payload (pins : Pins.Batch) :=
  (Pins.flat pins).toList.flatMap ExtSlow.bytes

def input (c : V7Challenger) (pins : Pins.Batch) : V7BatchChState :=
  v7BatchChallenger.observeAll ⟨c,true⟩
    (pinnedMessage (F := Goldilocks) (D := Digest64) pins)

/-- The one-element observation uses exactly the five words in the ROM. -/
theorem observe_one (c : V7Challenger) (x : GoldilocksExt5) :
    v7BatchChallenger.observe ⟨c,true⟩ (.ext x) =
      ⟨c.observeBytes ⟨(ExtSlow.bytes x).toArray⟩,true⟩ := by
  have bytes : x.pushBytes ByteArray.empty = ⟨(ExtSlow.bytes x).toArray⟩ := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [Pins.ext_bytes]
  change V7BatchChState.mk (c.observeBytes (x.pushBytes ByteArray.empty)) true = _
  rw [bytes]

private theorem after_head (c : V7Challenger) (p : List UInt8) (vs : List GoldilocksExt5) :
    v7BatchChallenger.observeAll ⟨c.observeBytes ⟨p.toArray⟩,true⟩ (vs.map .ext) =
      ⟨c.observeBytes ⟨(p ++ vs.flatMap ExtSlow.bytes).toArray⟩,true⟩ := by
  induction vs generalizing p with
  | nil => simp [Challenger.observeAll]
  | cons x xs ih =>
    have join : (c.observeBytes ⟨p.toArray⟩).observeBytes ⟨(ExtSlow.bytes x).toArray⟩ =
        c.observeBytes ⟨(p ++ ExtSlow.bytes x).toArray⟩ := by
      have h : (⟨p.toArray⟩ : ByteArray) ++ ⟨(ExtSlow.bytes x).toArray⟩ =
          ⟨(p ++ ExtSlow.bytes x).toArray⟩ := by
        apply ByteArray.ext
        apply Array.toList_inj.mp
        simp [ByteArray.data_append]
      simp only [V7Challenger.observeBytes,ByteArray.append_assoc,h]
    rw [List.map_cons, Challenger.observeAll,List.foldl_cons,observe_one,join,
      List.flatMap_cons,← List.append_assoc]
    exact ih _

/-- A nonempty message clears any unused squeeze words, even with a single pin. -/
theorem input_eq (c : V7Challenger) (pins : Pins.Batch) (pos : 0 < (Pins.flat pins).size) :
    input c pins = ⟨c.observeBytes ⟨(payload pins).toArray⟩,true⟩ := by
  rw [input,Pins.flat_message,payload]
  have len : 0 < (Pins.flat pins).toList.length := by rw [Array.length_toList]; exact pos
  generalize (Pins.flat pins).toList = vs at *
  cases vs with
  | nil => exact False.elim (Nat.not_lt_zero _ len)
  | cons x xs =>
    rw [List.map_cons,Challenger.observeAll,List.foldl_cons,observe_one,List.flatMap_cons]
    exact after_head c _ xs

/-- The physical fork precedes the final observation of γ. The installed
verifier observes γ in the state it passes to each shard. -/
def installed (c : V7Challenger) (pins : Pins.Batch) :=
  lookupChallenges v7BatchChallenger (input c pins)

/-- Exhaustion of the first lookup draw, or of the second after a successful first draw. -/
def Exhausted (c : V7Challenger) (pins : Pins.Batch) : Prop :=
  let b := input c pins
  ((b.inner.sampleExt5Aux 64).2 = none ∧ (v7BatchChallenger.sampleExt b).2.ok = false) ∨
  ∃ x next, b.inner.sampleExt5Aux 64 = (next,some x) ∧
    v7BatchChallenger.sampleExt b = (x,⟨next,true⟩) ∧
    let g := v7BatchChallenger.observe ⟨next,true⟩ (.ext x)
    (g.inner.sampleExt5Aux 64).2 = none ∧ (v7BatchChallenger.sampleExt g).2.ok = false

theorem draws (c : V7Challenger) (pins : Pins.Batch) (pos : 0 < (Pins.flat pins).size) :
    Exhausted c pins ∨
    ∃ b g x y,
      (c.observeBytes ⟨(payload pins).toArray⟩).sampleExt5Aux 64 = (b,some x) ∧
      (b.observeBytes ⟨(ExtSlow.bytes x).toArray⟩).sampleExt5Aux 64 = (g,some y) ∧
      installed c pins = (x,y,v7BatchChallenger.observe ⟨g,true⟩ (.ext y)) := by
  have good : (input c pins).ok = true := by rw [input_eq c pins pos]
  rcases sample_cases (input c pins) good with ⟨b,x,beta,hb⟩ | fail
  · have active : (v7BatchChallenger.observe ⟨b,true⟩ (.ext x)).ok = true := rfl
    rcases sample_cases _ active with ⟨g,y,gamma,hg⟩ | fail
    · rw [input_eq c pins pos] at beta
      rw [observe_one] at gamma
      refine .inr ⟨b,g,x,y,beta,gamma,?_⟩
      simp only [installed,lookupChallenges,hb,hg]
    · exact .inl (.inr ⟨x,b,beta,hb,fail⟩)
  · exact .inl (.inl fail)

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupMessage.observe_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observe_one

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupMessage.input_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms input_eq

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.LookupMessage.draws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms draws

end LookupMessage
end Cryptix.CertiWHIR.Exec.Hop3Rom
