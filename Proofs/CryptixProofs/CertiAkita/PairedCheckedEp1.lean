import Cryptix.CertiAkita.PairedCheckedBytes
import CryptixProofs.CertiAkita.PairedPublicEp1

/-!
# Quantified APQ2 theorem for the byte-specialized stdin verifier

The public client and the verifier in the oracle game agree on every
input. The security experiment, its matrix event and its conditional
numerical result are the same ones as for the general decoder.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes

theorem exact_program (bs : ByteArray) :
    (PublicFixture.program bs).run Family.concrete = verify bs :=
  (program_eq bs).trans (verify_eq bs).symm

theorem sound_ep1 (bs : ByteArray) (ok : verify bs = true) :
    bs.size < 100000 ∧ checkOK = true ∧
    ∃ (s : FirstFold.Setup) (o : Paired.Proof), pin? = some s ∧
      Public.parse? bs = some (PublicFixture.expected,Paired.encode o) ∧
      Public.encode PublicFixture.expected (Paired.encode o) = bs ∧ Paired.Fits o ∧
      (Paired.encode o).size < 99676 ∧
      Public.verifyFor PublicFixture.expected s PublicFixture.context bs = true ∧
      (PublicFixture.program bs).run Family.concrete = true ∧
      (∀ input, (PublicFixture.program input).run Family.concrete = verify input) ∧
      Security s := by
  obtain ⟨size,certificate,s,o,pin,parse,encode,fit,short,pass,run,bound⟩ :=
    checked_sound_ep1 bs ((verify_eq bs).symm.trans ok)
  exact ⟨size,certificate,s,o,pin,parse,encode,fit,short,pass,run,exact_program,bound⟩

end Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes
