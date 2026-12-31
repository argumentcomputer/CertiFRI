import Cryptix.CertiAkita.ParamCert
import Cryptix.CertiAkita.PairedPublicFixture

/-!
# Local execution certificate for the APQ2 multiplication fixture

The APQ2 verifier binds the claim and commitment before each draw.
It accepts either canonical representation of the partials, subject
to its smaller inner byte ceiling. The public setup pin is a
closed value that native Lean can initialize once at startup. Each
call checks framing and authorization before using the pin. Neither
this arithmetic check nor a successful packet supplies a bound for
a matrix event.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.PublicCert

open Fp128 PublicFixture

/-- The allowance numerator and denominator describe the additive
information term in the tagged experiment. They are independent of
the wire format and any computational premise. -/
structure Accounting where
  airCalls : Nat
  foldCalls : Nat
  finalCalls : Nat
  numerator : Nat
  denominator : Nat
  ceiling : Nat
  deriving DecidableEq, Repr

def accounting : Accounting :=
  ⟨ParamCert.transcript.airQueries,ParamCert.transcript.foldQueries,1,21,256,
    ParamCert.transcript.ceiling⟩

def count (Q : Nat) :=
  Q + (accounting.airCalls + accounting.foldCalls + accounting.finalCalls)

theorem count_eq (Q : Nat) : count Q = Q + 101 := rfl

/-- A fresh envelope and a new transcript domain wrap the existing
paired packet. The byte caps are both exclusive. -/
structure Format where
  magic : ByteArray
  innerMagic : ByteArray
  domain : ByteArray
  claimBytes : Nat
  commitmentBytes : Nat
  compactOnly : Bool
  cap : Nat
  deriving DecidableEq

def format : Format :=
  ⟨Public.header,Paired.header,Public.freshDomain,expected.claim.toBytes.size,
    (Fp128.encode expected.cm).size,false,100000⟩

def Format.overhead (fmt : Format) :=
  fmt.magic.size + fmt.claimBytes + fmt.commitmentBytes

def Format.innerCap (fmt : Format) := fmt.cap - fmt.overhead

def checkFormat (fmt : Format) : Bool :=
  decide (fmt.magic = "APQ2".toUTF8 ∧ fmt.innerMagic = "AFQ2".toUTF8 ∧
    fmt.domain = "Ix-Akita-Q2-PU01".toUTF8 ∧ fmt.domain.size = 16 ∧
    fmt.claimBytes = 64 ∧ fmt.commitmentBytes = 256 ∧ fmt.overhead = 324 ∧
    fmt.compactOnly = false ∧ fmt.cap = 100000 ∧ fmt.innerCap = 99676)

/-- The common trace uses the same 14-variable commitment, 9-variable
AIR and the same four overlapping matrix prefixes. -/
def checkShared : Bool :=
  ParamCert.geometry.fits && decide (
    ParamCert.geometry.modulus = q ∧ ParamCert.geometry.extension = 2 ∧
    ParamCert.geometry.nonresidue = 7 ∧ ParamCert.geometry.airVariables = 9 ∧
    ParamCert.geometry.pcsVariables = 14 ∧ ParamCert.geometry.setupScalars = 65536 ∧
    ParamCert.geometry.commitment = [⟨52,512,512⟩,⟨344,64,4⟩,⟨2048,32,1⟩,⟨256,16,1⟩] ∧
    ParamCert.geometry.dLimb = [⟨344,64,4⟩,⟨256,32,1⟩,⟨256,16,1⟩] ∧
    ParamCert.paired = ⟨[⟨64,31,10,128⟩],none,2,8,208896⟩ ∧
    ParamCert.transcript.airWork = 12 ∧ ParamCert.transcript.extraWork = 3 ∧
    ParamCert.transcript.foldWork = 18 ∧ ParamCert.transcript.workLane = 16 ∧
    accounting = ⟨83,17,1,21,256,2^64⟩ ∧ expected.claim = Example.context.anchor ∧
    expected.cm = Example.commitment ∧ seed = Fp128.le 32 0xdeadbeefcafebabe)

def checkOK := checkFormat format && checkShared

theorem format_ok : checkFormat format = true := by
  have a : format.claimBytes = 64 := expected.claim.toBytes_size
  have b : format.commitmentBytes = 256 := Fp128.encode_size expected.cm
  rw [checkFormat,Format.innerCap,Format.overhead,a,b]
  decide +kernel

theorem check_ok : checkOK = true := by
  rw [checkOK,format_ok,Bool.true_and]
  decide +kernel

theorem inner_size (st : Public.Statement) (b : ByteArray) :
    (Public.encode st b).size < format.cap ↔ b.size < format.innerCap := by
  have cap : format.innerCap = 99676 := by
    simp only [Format.innerCap,Format.overhead,format,Fp128.encode_size,
      Cryptix.CertiBlake2b.Digest64.toBytes_size,Public.header_size]
  rw [Public.encoded_size,cap]
  change 324 + b.size < 100000 ↔ _
  omega

theorem trace_pin :
    context expected.claim = Example.context ∧ expected.cm = Example.commitment ∧
    ParamCert.paired.nonterminal = [ParamCert.sparse] ∧ ParamCert.sparse.Tight :=
  ⟨rfl,rfl,rfl,ParamCert.reference_draw.2.2⟩

def pin? : Option FirstFold.Setup := if checkOK then Example.pin? else none

theorem pin_eq : pin? = Example.pin? := by rw [pin?,ite_eq_left check_ok]

/-- Malformed and unauthorized frames return before consulting the pin. -/
def checked (bs : ByteArray) : Bool :=
  match Public.parse? bs with
  | none => false
  | some (st,b) =>
    if st = expected then
      pin?.any fun s => Paired.verifyWith (fun k => Work.filter k (Public.raw st k))
        (Public.fold st) s (context st.claim) st.cm b
    else false

attribute [local irreducible] Example.pin? setup? Example.context Example.commitment
  Public.parse? Paired.verifyWith expected

theorem checked_pin (bs : ByteArray) :
    checked bs = true ↔
      ∃ s, Example.pin? = some s ∧ Public.verifyFor expected s context bs = true := by
  rw [checked,pin_eq]
  unfold Public.verifyFor Public.verifyAuthorized
  cases h : Public.parse? bs with
  | none => simp
  | some p =>
    obtain ⟨st,b⟩ := p
    by_cases eq : st = expected
    · simp only [eq,ite_true,decide_true,Bool.true_and,Option.any_eq_true]
    · simp [eq]

theorem checked_iff (bs : ByteArray) :
    checked bs = true ↔ PublicFixture.verify bs = true ∧ ∃ s, Example.pin? = some s := by
  rw [checked_pin]
  constructor
  · rintro ⟨s,pin,yes⟩
    obtain ⟨_,b,read⟩ := (Public.verifyFor_iff ..).mp yes
    have small := ((Public.parse_iff ..).mp read).1
    refine ⟨?_,s,pin⟩
    rw [PublicFixture.verify,ite_eq_right (Nat.not_le_of_lt small),Option.any_eq_true]
    exact ⟨s,((Example.pin_iff s).mp pin).1,yes⟩
  · rintro ⟨ok,s,pin⟩
    obtain ⟨_,s',_,setup,yes,_⟩ := PublicFixture.accepts bs ok
    obtain rfl := Option.some.inj (((Example.pin_iff s).mp pin).1.symm.trans setup)
    exact ⟨s,pin,yes⟩

theorem oversize (bs : ByteArray) (large : 100000 ≤ bs.size) : checked bs = false := by
  have reject : Public.parse? bs = none := by rw [Public.parse?,ite_eq_left large]
  rw [checked,reject]

end Cryptix.CertiAkita.OuterAir.Paired.PublicCert
