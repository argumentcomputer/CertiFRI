import CryptixProofs.CertiAkita.BookChain
import CryptixProofs.CertiAkita.BookResolve

/-!
# Functional certificate for the two direct opening schedules

The claim comes from the public commitment and its derived point.
The final carry is bound to the opened terminal rows. Every intervening
step has a checked range reduction and an independent field equation
over the same seed-derived setup. This is an execution theorem. It does
not extract a hidden witness or assert computational soundness.
-/

noncomputable section
namespace Cryptix.CertiAkita.Book

open Fp128 (F)
open BookWire (Profile)

structure Closed (p : Profile) (es : List Equation) (setup : Array F) (prefixKey : BookOracle.Setup) :
    Prop where
  setupSource : BookSetup.Receipt p setup
  prefixSource : Fp128.setup? Fp128.seed = some prefixKey
  shared : setup.extract 0 65536 = prefixKey.toArray
  length : es.length = (BookOracle.shapes p).size
  evaluations : ∀ x ∈ es.zipIdx, x.1.index = x.2 ∧
    ∃ plan cs weights, BookScan.Evaluated p setup prefixKey x.1 plan cs weights

attribute [local irreducible] BookSetup.derive? BookSetup.small? Fp128.setup? BookOracle.checkAll
  advance? loop? open? terminal? BookTerminal.checked? resolveAll?

theorem close_sound {c : Checked} (ok : close c = true) :
    ∃ setup prefixKey, Closed c.transcript.profile c.transcript.equations setup prefixKey := by
  unfold close at ok
  dsimp only at ok
  cases read : BookSetup.derive? c.transcript.profile with
  | none => rw [read] at ok; contradiction
  | some setup =>
    rw [read] at ok
    obtain ⟨bound,valid⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨s,key,cut,_⟩ := BookSetup.small_setup read (of_decide_eq_true bound)
    obtain ⟨len,t,h,all⟩ := BookOracle.checkAll_iff .. |>.mp valid
    obtain rfl := Option.some.inj (h.symm.trans key)
    refine ⟨setup,t,BookSetup.derive_receipt read,h,cut,len,?_⟩
    intro a mem
    obtain ⟨index,checks⟩ := all a mem
    exact ⟨index,BookScan.evaluated checks⟩

def Start (f : WideAir.Frame) (o : Obligations) (x : Carry) : Prop :=
  f.point? = some x.input.point ∧ x.input.cm = f.group ∧ x.input.value = f.value ∧
  start? o.profile f = some x.cursor.state ∧ x.cursor.frames = o.frame.messages.toList

def Finish (o : Obligations) (y : Carry) :=
  ∃ e, o.equations.getLast? = some e ∧
    terminal? o.frame e y = some o.terminal ∧ o.terminal.input = e.next

structure Full (f : WideAir.Frame) (o : Obligations) : Prop where
  wire : BookTerminal.Wire f o
  order : o.equations.map Equation.index = List.range (formats o.profile).size
  chain : ∃ x y, Start f o x ∧ History o.profile (List.range (formats o.profile).size)
    x o.equations y ∧ Finish o y

theorem full {f : WideAir.Frame} {o : Obligations} (h : replay? f = some o) : Full f o := by
  have wire := BookTerminal.replay_wire h
  obtain ⟨p,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨point,hp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨frame,c⟩,parsed,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨es,y⟩,run,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e,last,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,term,done⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj done
  have path := history run
  obtain ⟨hs,_,cursor⟩ := opened parsed
  have final := (BookTerminal.terminal_data term).2.1
  exact ⟨wire,path.order,_,y,⟨hp,rfl,rfl,hs,cursor⟩,path,
    e,last,term,final.trans (path.last last)⟩

structure Verified (f : WideAir.Frame) (c : Checked) : Prop where
  replay : Full f c.transcript
  paired : c.pending.map Residual.equation = c.transcript.equations
  sparse : ∀ r ∈ c.pending, Sampled c.transcript.profile r
  terminalDraw : BookTerminal.Draw c.transcript.terminal c.terminal
  terminal : BookTerminal.Receipt c.transcript.terminal c.terminal c.recovered
  matrix : ∃ setup prefixKey,
    Closed c.transcript.profile c.transcript.equations setup prefixKey

theorem verified {f : WideAir.Frame} {c : Checked} (ok : verifyFrame? f = some c) :
    Verified f c := by
  obtain ⟨checkpoint,final⟩ := (verifyFrame_iff ..).mp ok
  obtain ⟨run,sparse,draw,term⟩ := (checkpoint_iff ..).mp checkpoint
  obtain ⟨paired,all⟩ := resolved sparse
  exact ⟨full run,paired,all,BookTerminal.draw_receipt draw,
    BookTerminal.checked_receipt term,close_sound final⟩

theorem opening {x : WideAir.Public} {ctx pcs : ByteArray} (ok : verifyOpening x ctx pcs = true) :
    ∃ s f c, s.valid = true ∧ WideAir.context x s = ctx ∧ WideAir.readFrame? s ctx pcs = some f ∧
      Verified f c := by
  obtain ⟨s,f,c,h,read,pass⟩ := (verifyOpening_iff ..).mp ok
  have valid := WideAir.shape_valid h
  exact ⟨s,f,c,valid.1,valid.2,read,verified pass⟩

end Cryptix.CertiAkita.Book
