import CryptixProofs.CertiAkita.DirectTailProgramCore

/-!
# Execution and oracle dependence of a packed-tail product

Parsing failures and invalid work nonces are ordinary rejecting
branches. For fixed lanes, varying any oracle answers outside the
NProd03 personalization leaves the complete result unchanged.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (E F)
open Reduction (Cursor Pending)
open Product (Query)
open DigitCheck (Program andThen? run_next)
open LinkDigest (Space)
open TraceLine (Hash)
open Cryptix.CertiFRI.Oracle (OracleComp)
open scoped Classical

def sample (H : Hash) (q : Query) : Option E :=
  if ok : live q then QuadDraw.draw? (H (addr q ok)) else none

theorem ask_run {α : Type} (q : Query) (k : E → Program α) (H : Hash) :
    (ask q k).run H = (sample H q).bind fun x => (k x).run H := by
  unfold ask sample
  split
  · next ok =>
    rw [OracleComp.run_queryBind]
    cases QuadDraw.draw? (H (addr q ok)) <;> rfl
  · rfl

theorem ask_live {α : Type} {q : Query} (ok : live q) (k : E → Program α) (H : Hash) :
    (ask q k).run H = (QuadDraw.draw? (H (addr q ok))).bind fun x => (k x).run H := by
  rw [ask_run,sample,dite_eq_left ok]

theorem walk_zero (pre raw : ByteArray) (a : E) (off : ℕ) (c : Cursor) (H : Hash) :
    (walk pre raw a 0 off c).run H = some c := rfl

theorem walk_run (pre raw : ByteArray) (a : E) (n off : ℕ) (c : Cursor) (H : Hash) :
    (walk pre raw a (n+1) off c).run H = (do
      let lo ← QuadField.read? raw off
      let hi ← QuadField.read? raw (off+32)
      let r ← sample H ⟨pre,a,c,lo,hi,false,raw.extract (off+64) (off+68)⟩
      (walk pre raw a n (off+68) (Tail.advance c lo hi r)).run H) := by
  rw [walk]
  cases QuadField.read? raw off with
  | none => rfl
  | some lo =>
    cases QuadField.read? raw (off+32) with
    | none => rfl
    | some hi => exact ask_run _ _ _

theorem program_run (h : Header) (setup : Array F) (ch : ℕ → QuadShell.Challenge)
    (proof : ByteArray) (H : Hash) :
    (program h setup ch proof).run H = (do
      guard (setup.size = h.a.capacity ∧ proof.size = proofBytes h.a)
      let a ← sample H (initial h proof)
      let c ← (walk h.prior proof a (Tail.variables h.a) (headerBytes+4)
        ⟨[],target h a⟩).run H
      finish h setup ch proof a c) := by
  unfold program
  split
  · next ok =>
    rw [guard,ite_eq_left ok]
    simp only [ask_run,run_next,OracleComp.run_pure,Option.bind_eq_bind,Option.pure_def,
      Option.bind_some]
  · next bad =>
    rw [guard,ite_eq_right bad]
    rfl

variable {H G : Hash}

theorem ask_local {q : Query} {α : Type} {k : E → Program α}
    (agree : ∀ z : Space, z.personal = tag → H z = G z)
    (rest : ∀ x, (k x).run H = (k x).run G) :
    (ask q k).run H = (ask q k).run G := by
  unfold ask
  split
  · next ok =>
    rw [OracleComp.run_queryBind,OracleComp.run_queryBind,agree (addr q ok) rfl]
    cases QuadDraw.draw? (G (addr q ok)) with
    | none => rfl
    | some x => exact rest _
  · rfl

theorem walk_local (agree : ∀ z : Space, z.personal = tag → H z = G z)
    (pre raw : ByteArray) (a : E) (n off : ℕ) (c : Cursor) :
    (walk pre raw a n off c).run H = (walk pre raw a n off c).run G := by
  induction n generalizing off c with
  | zero => rfl
  | succ n ih =>
    rw [walk]
    split
    · exact ask_local agree fun _ => ih _ _
    · rfl

theorem program_local (agree : ∀ z : Space, z.personal = tag → H z = G z)
    (h : Header) (setup : Array F) (ch : ℕ → QuadShell.Challenge) (proof : ByteArray) :
    (program h setup ch proof).run H = (program h setup ch proof).run G := by
  unfold program
  split
  · apply ask_local agree
    intro a
    rw [run_next,run_next,walk_local agree]
    rfl
  · rfl

end Cryptix.CertiAkita.Direct.Tail.Replay
