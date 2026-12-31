import CryptixProofs.CertiAkita.MeterGuardBody

/-!
# Compiling the complete outer rejection branch

The source body now only needs to handle an arbitrary 64-byte claim,
the pinned commitment and any inner string shorter than 99,676 bytes.
That includes malformed inner openings. The compiler handles the
outer length, tag and commitment checks, suppresses all calls on a
failed guard, and emits the absence code in that case.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Guard

open Compile Compile.APQ2 OuterAir OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable (B : Processor)

def Handles (s : FirstFold.Setup) (ctx : Digest64 → OuterGkr.Context) : Prop :=
  ∀ (d : Digest64) (b : ByteArray), b.size < 99676 → ∀ H : Public.Hash,
    let st : Public.Statement := ⟨d,Example.commitment⟩
    let c := Family.extract s (Public.contextOf ctx) PublicFixture.table st b
    ∃ u, B.exec (Public.encode st b) H = some u ∧ u.log = OracleReplay.trace H c ∧
      Ports.result.code (c.run H) = some (u.memory ∘ B.output)

def guardedProcessor := Front.prepend (extend B) (control B.width)

def charge (A : Strategy) : Cost :=
  ⟨A.tape.length + B.code.length + 2*sites B.code + 2*B.width + 56020187,
    2*B.width + 16979932,A.calls + 100⟩

theorem charge_eq (A : Strategy) : APQ2.cost (guardedProcessor B) A = charge B A := by
  refine (Front.charge_eq (extend B) (control B.width) A).trans ?_
  unfold Front.charge charge
  rw [(overhead B).2,(overhead B).1]
  have fixed : Ports.result.width = 532483 := rfl
  rw [fixed]
  apply congrArg₂ (fun time width => Cost.mk time width (A.calls+100)) <;> omega

attribute [local irreducible] Public.encode Public.parse? Example.pin?
  Example.commitment Family.extract Command.run Front.run

variable {B} {s : FirstFold.Setup} {ctx : Digest64 → OuterGkr.Context}

/-- The domain of the remaining implementation obligation is exactly
the image of the frames that pass the pinned outer check. -/
theorem pass_iff (pin : Example.pin? = some s) (bs : ByteArray) :
    Front.Pass s bs ↔ ∃ (d : Digest64) (b : ByteArray), b.size < 99676 ∧
      Public.encode ⟨d,Example.commitment⟩ b = bs := by
  constructor
  · rintro ⟨⟨d,c⟩,b,read,valid⟩
    have eq : c = Example.commitment := (Front.matches_iff pin _).mp valid
    subst c
    obtain ⟨short,bytes⟩ := (Public.parse_iff ..).mp read
    rw [←bytes,Public.encoded_size] at short
    exact ⟨d,b,by omega,bytes⟩
  · rintro ⟨d,b,small,rfl⟩
    exact ⟨⟨d,Example.commitment⟩,b,
      (Public.parse_iff ..).mpr ⟨by rw [Public.encoded_size];omega,rfl⟩,
      (Front.matches_iff pin _).mpr rfl⟩

theorem continues (works : Handles B s ctx) :
    Front.Continues (extend B) (control B.width) s ctx := by
  intro bs fit H
  constructor
  · exact inactive B bs H
  intro on st b fields cm
  have read := (APQ2.parse_iff (frame_memory B bs fit) st b).mpr fields
  obtain ⟨short,bytes⟩ := (Public.parse_iff ..).mp read
  rw [←bytes,Public.encoded_size] at short
  apply active B H on
  obtain ⟨d,c⟩ := st
  change c = Example.commitment at cm
  subst c
  rw [←bytes]
  exact works d b (by omega) H

def realization (pin : Example.pin? = some s) (works : Handles B s ctx) :
    Realization Ports (packet cap) (Public.extract s ctx PublicFixture.table) 100 :=
  implementation (guardedProcessor B) (Front.realizes pin (separate B) (continues works))

theorem cost_eq (pin : Example.pin? = some s) (works : Handles B s ctx) (A : Strategy) :
    (realization pin works).cost A = charge B A :=
  (APQ2.cost_eq (guardedProcessor B) A (Front.realizes pin (separate B) (continues works))).trans
    (charge_eq B A)

theorem at_64 (pin : Example.pin? = some s) (works : Handles B s PublicFixture.context)
    (A : Strategy) {ceiling : Cost} (fits : (charge B A).Fits ceiling)
    (range : A.calls + 101 ≤ 2^64)
    (paid : Matrix.Limit Ports s ceiling (235/256 * Pinned.target A.calls)) :
    A.probability Qrom.xor (PublicFixture.failure (packet cap) s) ≤ Pinned.target A.calls ∧
      Pinned.target A.calls ≤ 1/2^128 :=
  PublicFixture.conditional s (realization pin works) A pin
    ((cost_eq pin works A).symm ▸ fits) range paid

end Cryptix.CertiAkita.Meter.Guard
