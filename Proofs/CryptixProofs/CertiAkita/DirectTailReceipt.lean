import CryptixProofs.CertiAkita.DirectTailWireRoundtrip
import CryptixProofs.CertiAkita.DirectTraceReceipt

/-!
# Size of the accepted direct prefix through the packed tail

The byte totals use the measured arithmetic lengths from Direct.Budget.
They include both earlier folds, the line message, and the full new
tail proof. A successful tail still returns a pending evaluation.
The remaining bytes must cover that opening and any further framing.
-/

namespace Cryptix.CertiAkita.Direct.Tail

open Reduction (Pending)
open TraceLine (Claim)

def subtotal (a : Profile) := TraceLine.subtotal a + proofBytes a

theorem geometry (a : Profile) :
    ((a = .a26 ∨ a = .a27) ∧ pointSize a = 22 ∧ blocks a = 45 ∧ height a = 23040 ∧
      active a = 1994752 ∧ Tail.variables a = 21 ∧ maxEnergy a = 337069127835648 ∧
      proofBytes a = 1992) ∨
    (a = .c30 ∧ pointSize a = 23 ∧ blocks a = 69 ∧ height a = 35328 ∧
      active a = 2879488 ∧ Tail.variables a = 22 ∧ maxEnergy a = 630638782783488 ∧
      proofBytes a = 2060) := by
  cases a <;> decide +kernel

theorem measured : subtotal .a26 = 55785 ∧ subtotal .a27 = 55849 ∧ subtotal .c30 = 62784 ∧
    99999-subtotal .a26 = 44214 ∧ 99999-subtotal .a27 = 44150 ∧
    99999-subtotal .c30 = 37215 := by decide +kernel

theorem replay_parts {a : Profile} {prev : Claim} {proof : ByteArray} {out : Pending}
    (ok : replay? a prev proof = some out) :
    proof.size = proofBytes a ∧
    ∃ h s, header? a prev (proof.extract 0 headerBytes) = some h ∧
      QuadSetup.derive? a.capacity = some s ∧ run? h s proof = some out := by
  obtain ⟨_,checked,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨h,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,setup,run⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at checked
  split at checked
  · next len => exact ⟨len,h,s,read,setup,run⟩
  · cases checked

variable {front : Front} {x : Input} {cm ar first second line proof : ByteArray} {out : Pending}

theorem derive_parts (ok : derive? front x cm ar first second line proof = some out) :
    wholeSize x first second line proof < 100000 ∧ proof.size = proofBytes x.profile ∧
    ∃ prev, TraceLine.derive? front x cm ar first second line = some prev ∧
      replay? x.profile prev proof = some out := by
  obtain ⟨_,checked,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨prev,prefixOk,tailOk⟩ := Option.bind_eq_some_iff.mp ok
  unfold guard at checked
  split at checked
  · next size => exact ⟨size.1,size.2,prev,prefixOk,tailOk⟩
  · cases checked

theorem allowance {rest : ℕ} (len : x.arithmeticSize = Budget.arithmetic x.profile)
    (ok : derive? front x cm ar first second line proof = some out) :
    let used := cm.size + ar.size + first.size + second.size + x.profile.heights +
      line.size + proof.size
    used = subtotal x.profile ∧ (used + rest < 100000 ↔ rest ≤ 99999 - subtotal x.profile) := by
  obtain ⟨_,count,_,prefixOk,_⟩ := derive_parts ok
  have tally := (TraceLine.allowance (rest:=proof.size+rest) len prefixOk).1
  have fit : subtotal x.profile < 100000 := by cases x.profile <;> decide +kernel
  dsimp only [subtotal] at fit ⊢
  omega

end Cryptix.CertiAkita.Direct.Tail
