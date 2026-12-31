import CryptixProofs.CertiAkita

/-!
# Downstream checks for the public APQ2 theorem

The artifact pins the two-argument theorem. This client also checks
how to instantiate the numerical part using the verified frame compiler.
An implementation of the remaining inner script in the stated machine
model and an explicit bound for that matrix game are still required.
-/

noncomputable section
namespace CertiAkitaPublicCheck

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open OuterAir.Paired Meter.Compile Meter.Compile.APQ2
open scoped Classical

def Conditional (s : FirstFold.Setup) : Prop :=
  ∀ (body : Processor) (A : Strategy) (budget : Meter.Cost),
    Meter.Guard.Handles body s PublicFixture.context →
    (Meter.Guard.charge body A).Fits budget →
    PublicCert.count A.calls ≤ 2^64 →
    Meter.Matrix.Limit Ports s budget (235/256 * Pinned.target A.calls) →
    A.probability Qrom.xor (PublicFixture.failure (packet cap) s) ≤
      Pinned.target A.calls ∧ Pinned.target A.calls ≤ 1/(2:ℝ)^128

theorem client (bs : ByteArray) (ok : PublicCert.Bytes.verify bs = true) :
    bs.size < 100000 ∧ PublicCert.checkOK = true ∧
    ∃ (s : FirstFold.Setup) (o : Paired.Proof),
      Example.pin? = some s ∧ Public.encode PublicFixture.expected (Paired.encode o) = bs ∧
      (PublicFixture.program bs).run Family.concrete = true ∧ PublicCert.Security s ∧
      Conditional s := by
  obtain ⟨size,cert,s,o,pin,_,bytes,_,_,_,run,_,game⟩ := PublicCert.Bytes.sound_ep1 bs ok
  rw [PublicCert.pin_eq] at pin
  refine ⟨size,cert,s,o,pin,bytes,run,game,?_⟩
  intro body A budget implements fits range matrix
  exact Meter.Guard.at_64 pin implements A fits range matrix

#print axioms PublicCert.Bytes.sound_ep1
#print axioms client
#print axioms Public.FS.fs_to_block
#print axioms Public.FS.fs_to_grid

end CertiAkitaPublicCheck
