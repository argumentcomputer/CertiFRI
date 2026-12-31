import Cryptix.CertiAkita.PairedPublicCert
import CryptixProofs.CertiAkita.PairedPublicClaim

/-!
# Checked client theorem for the experimental public APQ2 profile

An invocation supplies a byte array and its positive result. The
conclusion includes canonical acceptance and the reusable quantified
reduction for this verifier. The matrix term is explicit. The bit
implementation, budget fit and computational bound are required only
for the additional numerical corollary.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.PublicCert

open Fp128 PublicFixture
open FirstFold (Setup)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Circuit Cost Word Realization)
open Meter.Matrix (publicPorts Limit)
open scoped Classical

attribute [local irreducible] Example.pin? Fp128.setup? Public.parse? Public.verifyFor

private theorem fromPin_iff (o : Option Setup) (bs : ByteArray)
    (yes : ∀ s, o = some s → (fromPin o bs).run Family.concrete = PublicFixture.verify bs) :
    (fromPin o bs).run Family.concrete = true ↔
      PublicFixture.verify bs = true ∧ ∃ s, o = some s := by
  cases o with
  | none => simp [fromPin,Cryptix.CertiFRI.Oracle.OracleComp.run_pure]
  | some s => rw [yes s rfl, and_iff_left ⟨s,rfl⟩]

theorem program_eq (bs : ByteArray) : (PublicFixture.program bs).run Family.concrete = checked bs :=
  Bool.eq_iff_iff.mpr ((fromPin_iff Example.pin? bs fun _ h =>
    PublicFixture.specialize h bs).trans (checked_iff bs).symm)

def Security (s : Setup) : Prop :=
  (∀ b, (PublicFixture.program b).QueryBound (accounting.airCalls + accounting.foldCalls) ∧
    (PublicFixture.program b).run Family.concrete = checked b) ∧
  (∀ (W : Type) [Fintype W] (frame : W → ByteArray)
    (A : Qrom.Prover Public.Domain Digest64 W) (Q : ℕ),
    Qrom.probability A Qrom.xor Q (PublicFixture.failure frame s) ≤
      Qrom.probability A Qrom.xor Q (Public.found s context table frame) +
        21/256 * Pinned.target Q) ∧
  (∀ (n : ℕ) (frame : Word n → ByteArray)
    (M : Realization (publicPorts n) frame (Public.extract s context table) 100)
    (A : Circuit Public.Domain Digest64 (Word n)) (cap : Cost),
    (M.cost A).Fits cap → count A.calls ≤ 2^64 →
    Limit (publicPorts n) s cap (235/256 * Pinned.target A.calls) →
    A.probability Qrom.xor (PublicFixture.failure frame s) ≤ Pinned.target A.calls ∧
      Pinned.target A.calls ≤ 1/2^128)

theorem security {s : Setup} (pin : Example.pin? = some s) : Security s := by
  refine ⟨fun b => ⟨PublicFixture.program_cost b,program_eq b⟩,?_,?_⟩
  · intro W _ frame A Q
    exact PublicFixture.reduction frame s A Q pin
  · intro n frame M A cap fits bound paid
    exact PublicFixture.conditional s M A pin fits bound paid

theorem checked_sound_ep1 (bs : ByteArray) (ok : checked bs = true) :
    bs.size < 100000 ∧ checkOK = true ∧
    ∃ (s : Setup) (o : Paired.Proof), pin? = some s ∧
      Public.parse? bs = some (PublicFixture.expected,Paired.encode o) ∧
      Public.encode PublicFixture.expected (Paired.encode o) = bs ∧ Paired.Fits o ∧
      (Paired.encode o).size < 99676 ∧
      Public.verifyFor PublicFixture.expected s context bs = true ∧
      (PublicFixture.program bs).run Family.concrete = true ∧ Security s := by
  obtain ⟨yes,s,pin⟩ := (checked_iff bs).mp ok
  obtain ⟨size,s',o,setup,pass,read,enc,fit,short⟩ := PublicFixture.accepts bs yes
  obtain rfl := Option.some.inj (((Example.pin_iff s).mp pin).1.symm.trans setup)
  exact ⟨size,check_ok,_,o,pin_eq.trans pin,read,enc,fit,short,pass,
    (program_eq bs).trans ok,security pin⟩

end Cryptix.CertiAkita.OuterAir.Paired.PublicCert
