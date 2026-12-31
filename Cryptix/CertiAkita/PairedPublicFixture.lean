import Cryptix.CertiAkita.PairedPublicPolicy

/-!
# Executable APQ2 example for the public multiplication claim

The client fixes the entire statement and rejects overlong inputs
before sampling the public setup. The acceptance theorem exposes the
exact public statement and canonical inner packet. Establishing that
the reference grid commits to the expected words is a separate pin.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired.PublicFixture

open Fp128
open Cryptix.CertiBlake2b (Digest64)

def expected : Public.Statement := ⟨Example.context.anchor,Example.commitment⟩

def context (d : Digest64) : OuterGkr.Context := {Example.context with anchor := d}

def verify (bs : ByteArray) : Bool :=
  if bs.size ≥ 100000 then false
  else (setup? seed).any fun s => Public.verifyFor expected s context bs

theorem accepts (bs : ByteArray) (ok : verify bs = true) :
    bs.size < 100000 ∧ ∃ (s : FirstFold.Setup) (o : Paired.Proof),
      setup? seed = some s ∧ Public.verifyFor expected s context bs = true ∧
      Public.parse? bs = some (expected,Paired.encode o) ∧
      Public.encode expected (Paired.encode o) = bs ∧
      Paired.Fits o ∧ (Paired.encode o).size < 99676 := by
  unfold verify at ok
  split at ok
  · cases ok
  obtain ⟨s,setup,passed⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨yes,b,parsed⟩ := (Public.verifyFor_iff ..).mp passed
  obtain ⟨size,st,o,bytes,fits,short⟩ := Public.canonical Public.raw Public.fold s context bs yes
  have read := (Public.parse_iff bs st (Paired.encode o)).mpr ⟨size,bytes.symm⟩
  have same := (Prod.mk.inj (Option.some.inj (read.symm.trans parsed))).1
  subst st
  exact ⟨size,s,o,setup,passed,read,bytes.symm,fits,short⟩

end Cryptix.CertiAkita.OuterAir.Paired.PublicFixture
