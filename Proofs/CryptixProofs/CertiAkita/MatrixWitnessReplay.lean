import CryptixProofs.CertiAkita.MatrixWitnessProgram

/-!
# Exact event correspondence on a fixed public setup

Both directions use the same packet and tagged oracle. Acceptance
is checked inside the script. No existential discrepancy is used to
choose its output. The public pin is a premise in both directions.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness

open Fp128
open Fp128.QuadraticRoot (Point)
open FirstFold (Setup)

variable {W : Type} (packet : W → ByteArray) {s : Setup} {z : W} {H : Hash}
  (pin : Example.pin? = some s)
include pin

theorem of_binding (h : binding packet s z H) :
    Success s ((extract s (packet z)).run H) := by
  obtain ⟨ok,o,r,p,read,req,coords,bad⟩ := h
  rw [Pinned.program_run, specialize pin] at ok
  obtain ⟨short,check⟩ := ok
  have point := (Point.ofCoords_iff _ _).mpr coords
  simp only [Paired.verifyWith,read,Option.any_some,req,point] at check
  obtain ⟨_,l,u⟩ := (at_iff ..).mp check
  have cm := ((Example.pin_iff s).mp pin).2
  rw [extract_run,ite_eq_left short,← cm,read,Option.bind_some,atProof,req,
    Option.bind_some,point,Option.bind_some,atPoint,ite_eq_left check]
  exact post_success l u bad

/-- A returned value always solves the relation, even before the
external success predicate is applied. -/
theorem emitted {w : Witness} (out : (extract s (packet z)).run H = some w) :
    Relation s w ∧ binding packet s z H := by
  have cm := ((Example.pin_iff s).mp pin).2
  rw [extract_run,← cm] at out
  split at out
  · next short =>
    obtain ⟨o,read,out⟩ := Option.bind_eq_some_iff.mp out
    rw [atProof] at out
    obtain ⟨r,req,out⟩ := Option.bind_eq_some_iff.mp out
    obtain ⟨p,point,out⟩ := Option.bind_eq_some_iff.mp out
    rw [atPoint] at out
    split at out
    · next accepted =>
      obtain ⟨_,l,u⟩ := (at_iff ..).mp accepted
      obtain ⟨ok,bad⟩ := post_some l u out
      refine ⟨ok, ?_, o, r, p, read, req, (Point.ofCoords_iff _ _).mp point, bad⟩
      rw [Pinned.program_run,specialize pin]
      refine ⟨short,?_⟩
      simpa only [Paired.verifyWith,read,Option.any_some,req,point] using accepted
    · cases out
  · cases out

theorem binding_iff :
    binding packet s z H ↔ Success s ((extract s (packet z)).run H) := by
  refine ⟨of_binding packet pin,?_⟩
  rintro ⟨w,out,_⟩
  exact (emitted packet pin out).2

end Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness
