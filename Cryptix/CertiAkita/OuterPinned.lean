import Cryptix.CertiAkita.OuterChain

/-!
# Pinned outer sum-check for the public product of fifth powers

An executable test of 22 genuine degree-five rounds. The statement is
the sum of ∏ (1+xᵢ)⁵ over the Boolean cube. The last evaluation is cheap
enough to check directly. There is no commitment, lookup table or Ix
statement here. The first 32 bytes are the claimed sum.
-/

namespace Cryptix.CertiAkita.OuterPinned

open Fp128 OuterRound Cryptix.CertiBlake2b

abbrev rounds := 22
abbrev bytes := 32 + rounds * Stage.air.size

def anchor := hashWithPersonal "Ix-Akita-Q2-KAT1".toUTF8 "prod(1+x)^5/22".toUTF8

def fifth (x : Ext) : Ext :=
  let a := 1 + x
  let b := a * a
  b * b * a

def table : List Ext → Ext
  | [] => 1
  | x :: xs => fifth x * table xs

def mass : Nat → Ext
  | 0 => 1
  | i+1 => Ext.embed 33 * mass i

def frame (b : ByteArray) : Claim :=
  ⟨anchor, (Ext.read? b 0).getD 0, b.extract 32 b.size⟩

def exactValue (out : Result) : Bool := out.value == table out.point

def verifyWith (H : Key .air rounds → Digest64) (b : ByteArray) : Bool :=
  if b.size != bytes then false
  else (Ext.read? b 0).isSome && (frame b).verifyWith H exactValue

def verify (b : ByteArray) : Bool := verifyWith Key.blake b

theorem acceptsWith {H : Key .air rounds → Digest64} {b : ByteArray}
    (ok : verifyWith H b = true) :
    b.size = 3640 ∧ b.extract 0 32 = (frame b).initial.encode ∧
      ∃ out, (frame b).replayWith H = some out ∧ out.value = table out.point := by
  unfold verifyWith at ok
  split at ok
  · contradiction
  next size =>
    obtain ⟨hs,hv⟩ := Bool.and_eq_true _ _ |>.mp ok
    obtain ⟨v,hv'⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨out,run,h⟩ := ((frame b).verify_iff H _).mp hv
    refine ⟨by simpa [bytes, rounds, Stage.size, Stage.degree] using size, ?_,
      out,run,beq_iff_eq.mp h⟩
    simp only [frame, hv', Option.getD_some]
    exact (Ext.read_iff b 0 v).mp hv'

/-- Statement for an executable-verifier artifact. The separate QROM
theorem instantiates the identical byte predicate with an ideal oracle. -/
theorem accepts (b : ByteArray) (ok : verify b = true) :
    b.size = 3640 ∧ b.extract 0 32 = (frame b).initial.encode ∧
      ∃ out, (frame b).replay .air rounds = some out ∧ out.value = table out.point :=
  acceptsWith ok

/-- The separable public polynomial avoids enumerating the 2²² cube. -/
def message (past : List Ext) (_claim : Ext) : Message :=
  let t := table past * mass (rounds - past.length - 1)
  ⟨t, [t * Ext.embed 10, t * Ext.embed 10, t * Ext.embed 5, t]⟩

def prove? (tries : Nat) : Option ByteArray := do
  let (c,_) ← OuterRound.prove? .air rounds tries anchor (mass rounds) message
  return c.initial.encode ++ c.proof

end Cryptix.CertiAkita.OuterPinned
