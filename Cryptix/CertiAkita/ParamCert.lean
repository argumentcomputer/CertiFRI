import Cryptix.CertiAkita.ParamCertTranscript

/-!
# Checked parameters for the compact AFQ2 verifier

The certificate selects one existing fixed statement. Its structural
checks, query ceiling, setup recomputation and acceptance predicate
are distinct. No claim about the probability of a matrix discrepancy
is made by any of these checks.
-/

namespace Cryptix.CertiAkita.ParamCert

open Cryptix.CertiBlake2b Fp128 OuterAir
open Fp128.CommitBinding (Stage)

open Fp128.QuadraticRoot (Point)

theorem framing :
    reference.wire.magic = "AFQ2".toUTF8 ∧ reference.wire.magic.size = 4 ∧
    reference.wire.nonceBytes = 4 ∧ reference.wire.airBytes = 11340 ∧
    reference.wire.lengthBytes = 2 ∧ reference.wire.compact = true ∧
    reference.wire.exclusiveCap = 100000 := by decide +kernel

/-- Exact byte acceptance under a successful local pin. Every
request uses the fixed context, bus and commitment, and both
response equations use the recovered setup. -/
def Accepted (c : Certificate) (s : Setup) (b : ByteArray) : Prop :=
  b.size < c.wire.exclusiveCap ∧ b.extract 0 4 = c.wire.magic ∧
    ∃ (o : Paired.Proof) (r : Request) (p : Point),
      Paired.Fits o ∧ Paired.encode o = b ∧
      FirstFold.compact o.first.partials = c.wire.compact ∧
      o.pre.size = c.wire.airBytes ∧ o.nonce.val.size = c.wire.nonceBytes ∧
      (Paired.lengthCode (QuadraticResponse.sparseEncode o.second).size).size = c.wire.lengthBytes ∧
      Work.request? c.shape.airVariables c.publicInput.context c.publicInput.commitment o.pre =
        some r ∧ r.point = p.coords ∧
      Paired.checkAt Paired.blake s c.publicInput.commitment r p o = true

variable {c : Certificate} {Q : Nat} {s : Setup} {b : ByteArray}

theorem accepts (pin : pin? c Q = some s) (ok : Paired.Pinned.verify b = true) :
    Accepted c s b := by
  have e := ((pin_iff ..).mp pin).1
  subst c
  obtain ⟨size,s',o,r,p,setup,fits,bytes,compact,request,point,checks⟩ :=
    Paired.Pinned.accepts b ok
  obtain rfl := setup_unique pin setup
  have header : b.extract 0 4 = Paired.header := by
    rw [← bytes]
    exact ByteArray.extract_append_eq_left framing.2.1.symm
  exact ⟨size,header,o,r,p,fits,bytes,compact,fits.1,o.nonce.property,rfl,
    request,point,checks⟩

attribute [local irreducible] Example.pin? Fp128.setup? Example.context Example.commitment
  Paired.decode? Paired.checkAt requestWith

theorem accepted_iff (pin : pin? c Q = some s) :
    Paired.Pinned.verify b = true ↔ Accepted c s b := by
  refine ⟨accepts pin,?_⟩
  obtain ⟨rfl,_,valid⟩ := (pin_iff ..).mp pin
  rintro ⟨size,_,o,r,p,fits,bytes,compact,_,_,_,request,point,checks⟩
  have read := (Paired.decode_iff b o).mpr ⟨fits,bytes⟩
  have short : ¬b.size ≥ 100000 := Nat.not_le_of_lt size
  have cc : Paired.Pinned.compactInput b = true :=
    (Paired.Pinned.compact_iff b).mpr ⟨o,read,compact⟩
  rw [Paired.Pinned.verify,cc,Bool.true_and,Paired.verify,ite_eq_right short,
    (Example.pin_iff s).mp valid |>.1]
  change Paired.verifyWith Work.challenge Paired.blake s Example.context Example.commitment b = true
  rw [Paired.verifyWith,read]
  change (Work.request? 9 Example.context Example.commitment o.pre).any _ = true
  change Work.request? 9 Example.context Example.commitment o.pre = some r at request
  rw [request]
  change (Point.ofCoords? r.point).any _ = true
  rw [(Point.ofCoords_iff ..).mpr point]
  exact checks

theorem no_oversize (pin : pin? c Q = some s) (size : c.wire.exclusiveCap ≤ b.size) :
    Paired.Pinned.verify b = false :=
  Bool.eq_false_iff.mpr fun yes => (Nat.not_lt_of_ge size) (accepts pin yes).1

theorem pinned_not_plan (ok : pinned c Q = true) (plan : Shallow.Plan) :
    matchesPlan c plan = false :=
  disjoint ((check_iff c).mpr ((pinned_iff c Q).mp ok).1) plan

end Cryptix.CertiAkita.ParamCert
