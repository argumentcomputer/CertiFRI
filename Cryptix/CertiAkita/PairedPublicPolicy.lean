import Cryptix.CertiAkita.PairedPublic

/-!
# Caller authorization for public APQ2 statements

The application can authorize a family of claims or pin one entire
statement. A disallowed statement returns false immediately after
parsing, before the inner verifier or context callback runs.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.Public

open Cryptix.CertiBlake2b

def verifyAuthorized (permit : Statement → Bool) (s : FirstFold.Setup)
    (context : Digest64 → OuterGkr.Context) (bs : ByteArray) : Bool :=
  match parse? bs with
  | none => false
  | some (st,b) =>
    permit st &&
      Paired.verifyWith (fun k => Work.filter k (raw st k)) (fold st) s (context st.claim) st.cm b

def verifyFor (expected : Statement) :=
  verifyAuthorized (fun st => decide (st = expected))

variable (permit : Statement → Bool) (expected : Statement) (s : FirstFold.Setup)
  (context : Digest64 → OuterGkr.Context) (bs : ByteArray)

attribute [local irreducible] parse? Paired.verifyWith

theorem verifyAuthorized_iff :
    verifyAuthorized permit s context bs = true ↔
      verify s context bs = true ∧ ∃ st b, parse? bs = some (st,b) ∧ permit st = true := by
  unfold verifyAuthorized verify verifyWith
  cases h : parse? bs with
  | none => simp
  | some p =>
    obtain ⟨st,b⟩ := p
    rw [Bool.and_eq_true]
    constructor
    · exact fun ok => ⟨ok.2,st,b,rfl,ok.1⟩
    · rintro ⟨yes,x,y,eq,allowed⟩
      cases Option.some.inj eq
      exact ⟨allowed,yes⟩

theorem verifyFor_iff :
    verifyFor expected s context bs = true ↔
      verify s context bs = true ∧ ∃ b, parse? bs = some (expected,b) := by
  rw [verifyFor,verifyAuthorized_iff]
  apply and_congr_right
  intro _
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨st,b,read,rfl⟩
    exact ⟨b,read⟩
  · rintro ⟨b,read⟩
    exact ⟨expected,b,read,rfl⟩

theorem verifyFor_encoded (st : Statement) (b : ByteArray) :
    verifyFor expected s context (encode st b) = true ↔
      st = expected ∧ b.size < 99676 ∧
      Paired.verifyWith (fun k => Work.filter k (raw st k)) (fold st)
        s (context st.claim) st.cm b = true := by
  rw [verifyFor_iff,verify,verify_encoded]
  constructor
  · rintro ⟨ok,x,read⟩
    have actual := (parse_iff (encode st b) st b).mpr
      ⟨by rw [encoded_size];omega,rfl⟩
    exact ⟨(Prod.mk.inj (Option.some.inj (actual.symm.trans read))).1,ok⟩
  · rintro ⟨rfl,ok⟩
    exact ⟨ok,b,(parse_iff ..).mpr ⟨by rw [encoded_size];omega,rfl⟩⟩

end Cryptix.CertiAkita.OuterAir.Paired.Public
