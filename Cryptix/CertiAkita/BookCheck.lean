import Cryptix.CertiAkita.BookTerminal
import Cryptix.CertiAkita.BookSparseInjective
import Cryptix.CertiAkita.BookSparseSelectiveRank

/-!
# Checked transcript and remaining nonterminal equations

The verifier derives the Akita point, replays the complete v8
transcript, decodes each scheduled sparse message, checks the
terminal matrix, both last-block digests and the final opening.
The residual list keeps the as yet unauthenticated nonterminal
matrix evaluations separate from the 20 quintic AIR targets.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open BookSparse (Challenge decodeLevel?)

structure Residual where
  equation : Equation
  challenges : Array Challenge

def resolve? (p : Profile) (e : Equation) : Option Residual := do
  let cs ← decodeLevel? p.nv e.index e.stage.prepared.tape
  return ⟨e,cs⟩

def resolveAll? (p : Profile) : List Equation → Option (List Residual)
  | [] => some []
  | e::es => do
    let r ← resolve? p e
    let rs ← resolveAll? p es
    return r::rs

structure Checked where
  transcript : Obligations
  pending : List Residual
  terminal : Array Challenge
  recovered : BookTerminal.Last

def checkpoint? (pcs : WideAir.Frame) : Option Checked := do
  let o ← replay? pcs
  let pending ← resolveAll? o.profile o.equations
  let cs ← BookTerminal.challenges? o.profile o.terminal
  let last ← BookTerminal.checked? o.terminal cs
  return ⟨o,pending,cs,last⟩

def jointWith (H : Cryptix.CertiWHIR.WhirHashOracle) (x : WideAir.Public)
    (ctx pcs air : ByteArray) : Option (WideAir.Obligations × Checked) := do
  let r ← WideAir.prepareWith H x ctx pcs air
  let checked ← checkpoint? r.pcs
  return (r,checked)

theorem checkpoint_iff (pcs : WideAir.Frame) (c : Checked) :
    checkpoint? pcs = some c ↔
    replay? pcs = some c.transcript ∧
    resolveAll? c.transcript.profile c.transcript.equations = some c.pending ∧
    BookTerminal.challenges? c.transcript.profile c.transcript.terminal = some c.terminal ∧
    BookTerminal.checked? c.transcript.terminal c.terminal = some c.recovered := by
  cases c
  simp only [checkpoint?,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Checked.mk.injEq]
  constructor
  · rintro ⟨_,a,_,b,_,d,_,e,rfl,rfl,rfl,rfl⟩
    exact ⟨a,b,d,e⟩
  · rintro ⟨a,b,d,e⟩
    exact ⟨_,a,_,b,_,d,_,e,rfl,rfl,rfl,rfl⟩

theorem joint_iff (H : Cryptix.CertiWHIR.WhirHashOracle) (x : WideAir.Public)
    (ctx pcs air : ByteArray) (o : WideAir.Obligations) (c : Checked) :
    jointWith H x ctx pcs air = some (o,c) ↔
    WideAir.prepareWith H x ctx pcs air = some o ∧ checkpoint? o.pcs = some c := by
  simp only [jointWith,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,_,g,rfl,rfl⟩
    exact ⟨h,g⟩
  · rintro ⟨h,g⟩
    exact ⟨_,h,_,g,rfl,rfl⟩

end Cryptix.CertiAkita.Book
