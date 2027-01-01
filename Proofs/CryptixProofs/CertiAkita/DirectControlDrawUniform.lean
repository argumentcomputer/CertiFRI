import CryptixProofs.CertiAkita.DirectControlDrawSampler

/-!
# Uniform work distribution on the 64-byte digest register

This strategy uses zero oracle calls. Its gate tape is the full
binary preparation tree over all 512-bit work words.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiBlake2b (Digest64)
open TraceLine (Hash)
open ExtractMeter (Strategy)
open Fork.Tail (observed)

structure Draw.Prepared {W : Type} [Fintype W] (A : Strategy W) : Prop where
  noCalls : A.calls = 0
  count : A.tape.length + 1 = Fintype.card W
  law : ∀ (H : Hash) (w : W), observed A.prover A.calls H w = 1/(Fintype.card W : ℝ)

theorem Draw.full_prepared {W : Type} [Fintype W] (n : ℕ) (size : Fintype.card W = 2^n) :
    Draw.Prepared (Draw.full n size) :=
  ⟨Draw.full_calls size,Draw.full_length size,Draw.full_mass size⟩

def uniform : Strategy Digest64 := Draw.full 512 Qrom.digest_card

theorem uniform_prepared : Draw.Prepared uniform := Draw.full_prepared 512 Qrom.digest_card

theorem uniform_calls : uniform.calls = 0 := uniform_prepared.noCalls

theorem uniform_length : uniform.tape.length + 1 = Fintype.card Digest64 :=
  uniform_prepared.count

theorem uniform_mass (H : Hash) (y : Digest64) :
    observed uniform.prover uniform.calls H y = 1/(Fintype.card Digest64 : ℝ) :=
  uniform_prepared.law H y

end Cryptix.CertiAkita.Direct.Control
