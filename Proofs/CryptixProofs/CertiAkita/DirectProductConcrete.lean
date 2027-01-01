import CryptixProofs.CertiAkita.DirectProductReader

/-!
# Public pipeline equality on both successful and rejected inputs

The two product samplers are run at the previous range stage outputs.
At the BLAKE2b specialization this oracle program has exactly the
result of the executable, with no extra product inputs.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open DigitCheck (Shape shape lanes Opened)
open QuadCube (cube LowDegree)
open QuadRound (Wrong beginAt)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

open Fp128 (le le_size)
open DigitCheck (Edge Ready frame_size frame_nil frame_inj)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace)
open scoped Classical

open DigitCheck (Program andThen? run_next)

open Cryptix.CertiAkita.Direct.Sequential (Packet Surround Evaluation Book Record Ran select start middle last firstTicket
  secondTicket nextHeader lineTicket afterFirst afterSecond outside lookup enter)

variable {front : Front} {b : Packet} {H : Hash}

variable {κ : Type} [ShellTape κ] in
theorem issued_first {h : Reduction.Header}
    (ok : start (pipeline front) b H = some h) :
    h.x = b.x ∧ Ready (shape .first b.x.profile) h.rangeContext := by
  obtain ⟨_,_,head⟩ := Option.bind_eq_some_iff.mp ok
  have entry : enter front b = some h := head
  have ready := Sequential.enter_ready entry
  obtain ⟨_,_,entry⟩ := Option.bind_eq_some_iff.mp entry
  obtain ⟨_,_,entry⟩ := Option.bind_eq_some_iff.mp entry
  obtain ⟨_,_,entry⟩ := Option.bind_eq_some_iff.mp entry
  exact ⟨(Reduction.header_exact entry).2.1,ready⟩

theorem issued_second {h : Second.Header} {prev : Pending}
    (ok : nextHeader b prev = some h) :
    h.a = b.x.profile ∧ h.previous = prev ∧ Ready (shape .second b.x.profile) h.rangeContext := by
  have ready := Sequential.header_ready ok
  obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp ok
  have exactHeader := Second.header_exact parsed
  exact ⟨exactHeader.2.1,exactHeader.2.2.1,ready⟩

theorem measured_size {s : Shape} {h : Reduction.RangeContext} {bs : ByteArray} {c : Claims}
    (ok : (DigitCheck.run s h bs).run H = some c) :
    bs.size = Reduction.sumSize s.n := by
  unfold DigitCheck.run at ok
  split at ok
  · next guard => exact guard.2
  · cases ok

open scoped NativeTape

theorem entry_blake (front : Front) (b : Packet) :
    Sequential.first (pipeline front) b blake =
      Sequential.first (Sequential.concrete front) b blake := by
  rw [Sequential.first,Sequential.first]
  have same : start (Sequential.concrete front) b blake = start (pipeline front) b blake := rfl
  rw [same]
  cases source : start (pipeline front) b blake with
  | none => simp only [Option.bind_none]
  | some h =>
    obtain ⟨origin,shapeOk⟩ := issued_first source
    simp only [Option.bind_some,afterFirst,Option.bind_eq_bind]
    cases issued : (firstTicket b h).verify.run blake with
    | none => simp only [Option.bind_none]
    | some c =>
      have size : (b.first.extract b.i b.j).size =
          Reduction.sumSize (shape .first b.x.profile).n := measured_size issued
      have good := process₁_blake b h c (by rw [origin];exact shapeOk) (by rw [origin];exact size)
      simp only [Option.bind_some,pipeline,Sequential.concrete,good]

theorem both_blake (front : Front) (b : Packet) :
    Sequential.second (pipeline front) b blake =
      Sequential.second (Sequential.concrete front) b blake := by
  rw [Sequential.second,Sequential.second,Sequential.middle,Sequential.middle,entry_blake]
  cases src : Sequential.first (Sequential.concrete front) b blake with
  | none => simp only [Option.bind_none]
  | some prev =>
    simp only [Option.bind_some]
    cases parsed : nextHeader b prev with
    | none => simp only [Option.bind_none]
    | some h =>
      obtain ⟨ha,_,shapeOk⟩ := issued_second parsed
      simp only [Option.bind_some,afterSecond,Option.bind_eq_bind]
      cases issued : (secondTicket b h).verify.run blake with
      | none => simp only [Option.bind_none]
      | some c =>
        have size : (b.second.extract b.k b.l).size =
            Reduction.sumSize (shape .second b.x.profile).n := measured_size issued
        have good := process₂_blake b h c (by rw [ha];exact shapeOk) (by rw [ha];exact size)
        simp only [Option.bind_some,pipeline,Sequential.concrete,good]

theorem execute_blake (front : Front) (b : Packet) :
    Sequential.execute (pipeline front) b blake =
      TraceLine.derive? front b.x b.cm b.arithmetic b.first b.second b.line := by
  rw [← Sequential.execute_blake front b,Sequential.execute,Sequential.execute,last,last,both_blake]

theorem native_iff {v : Sequential.Public} {b : Packet} (pin : v.input = some b.x)
    (front : Front) (c : TraceLine.Claim) :
    v.native front b = some c ↔ ∃ r, Ran (pipeline front) b blake r ∧ r.output = c := by
  rw [← Sequential.ran_iff,execute_blake,← Sequential.native_blake pin,Sequential.execute_blake]

end Cryptix.CertiAkita.Direct.Product
