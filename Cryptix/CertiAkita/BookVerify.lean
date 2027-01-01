import Cryptix.CertiAkita.BookCheck
import Cryptix.CertiAkita.BookScan

/-!
# Direct singleton Akita verification for the pinned CPU route

The opening is checked against its public commitment, transcript,
public seed and row. There is no caller-selected weight function,
setup material or stage challenge. The public entry is restricted to
the 28- and 30-variable benchmark schedules. Its acceptance leaves
the cross-field binding of the AIR column targets to be proved.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Book

def close (c : Checked) : Bool :=
  let p := c.transcript.profile
  match BookSetup.derive? p with
  | none => false
  | some setup =>
    decide (BookSetup.small? setup = Fp128.setup? Fp128.seed) &&
      BookOracle.checkAll p c.transcript.equations (BookScan.weights? p setup)

/-- Only call on the result of the statement-bound frame parser. -/
def verifyFrame? (f : WideAir.Frame) := (checkpoint? f).filter close

def verifyOpening (x : WideAir.Public) (ctx pcs : ByteArray) : Bool :=
  match WideAir.shape? x ctx with
  | none => false
  | some s =>
    match WideAir.readFrame? s ctx pcs with
    | none => false
    | some p => (verifyFrame? p).isSome

/-- Run the two transcript checks on one and the same PCS root.
The returned quintic evaluations still need authentication as the
evaluations of the committed columns. -/
def reduceWith (H : Cryptix.CertiWHIR.WhirHashOracle) (x : WideAir.Public)
    (ctx pcs air : ByteArray) : Option WideAir.Obligations := do
  let o ← WideAir.prepareWith H x ctx pcs air
  guard (verifyFrame? o.pcs).isSome
  return o

theorem verifyFrame_iff (f : WideAir.Frame) (c : Checked) :
    verifyFrame? f = some c ↔ checkpoint? f = some c ∧ close c = true :=
  Option.filter_eq_some_iff

theorem reduce_iff (H : Cryptix.CertiWHIR.WhirHashOracle) (x : WideAir.Public)
    (ctx pcs air : ByteArray) (o : WideAir.Obligations) :
    reduceWith H x ctx pcs air = some o ↔
    WideAir.prepareWith H x ctx pcs air = some o ∧ ∃ c, verifyFrame? o.pcs = some c := by
  unfold reduceWith
  constructor
  · intro h
    obtain ⟨r,read,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,g,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    refine ⟨read,Option.isSome_iff_exists.mp ?_⟩
    unfold guard at g
    split at g
    · assumption
    · cases g
  · rintro ⟨read,c,ok⟩
    simp only [read,Option.bind_eq_bind,Option.bind_some,ok]
    rfl

theorem verifyOpening_iff (x : WideAir.Public) (ctx pcs : ByteArray) :
    verifyOpening x ctx pcs = true ↔
    ∃ s p c, WideAir.shape? x ctx = some s ∧ WideAir.readFrame? s ctx pcs = some p ∧
      verifyFrame? p = some c := by
  unfold verifyOpening
  cases h : WideAir.shape? x ctx with
  | none => simp
  | some s =>
    cases g : WideAir.readFrame? s ctx pcs with
    | none => simp [g]
    | some p => simp [g,Option.isSome_iff_exists]

theorem opened_same {H : Cryptix.CertiWHIR.WhirHashOracle} {x : WideAir.Public}
    {ctx pcs air : ByteArray} {o : WideAir.Obligations}
    (run : reduceWith H x ctx pcs air = some o) : verifyOpening x ctx pcs = true := by
  obtain ⟨h,c,close⟩ := (reduce_iff ..).mp run
  obtain ⟨s,f,_⟩ := (WideAir.prepare_iff H x ctx pcs air o.shape o.pcs o.air).mp h
  exact (verifyOpening_iff ..).mpr ⟨_,_,_,s,f,close⟩

end Cryptix.CertiAkita.Book
