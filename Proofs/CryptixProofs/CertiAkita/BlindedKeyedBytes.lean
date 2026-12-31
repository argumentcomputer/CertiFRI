import CryptixProofs.CertiAkita.BlindedKeyed

/-!
# Byte experiment for the keyed distinguishing term

The challenger samples a 32-byte key and returns the prover's
64-byte outputs for every leaf of the first tree, or samples a
uniform table of 64-byte outputs. Both tests consume the same byte
format. Reindexing converts this experiment to the salt experiment.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Keyed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
  Cryptix.CertiWHIR Cryptix.CertiWHIR.WhirZk

abbrev Output := Fin (2^24) → Leaf.Bytes

def encode : Salts ≃ Output :=
  Equiv.arrowCongr (Equiv.refl _) Leaf.codec

theorem prover_size (key : Bytes) (i : Fin (2^24)) :
    (Prover.deriveZkLeafSalt key.val leaves i.val).size = 64 := by
  obtain ⟨k,rfl⟩ := codec.surjective key
  rw [←derive_m22 k i]
  exact (Leaf.codec (derive k i)).property

def prover (key : Bytes) : Output := fun i =>
  ⟨Prover.deriveZkLeafSalt key.val leaves i.val,prover_size key i⟩

theorem prover_codec (k : Key) : prover (codec k) = encode (derive k) := by
  funext i
  exact Subtype.ext (derive_m22 k i).symm

local instance : Fintype Bytes := Fintype.ofEquiv Key codec
local instance : Fintype Leaf.Bytes := Fintype.ofEquiv Salt64 Leaf.codec

def byteGap (test : Output → ℝ) : ℝ :=
  |(avg fun key => test (prover key)) - avg test|

def byteTest (test : Salts → ℝ) (output : Output) := test (encode.symm output)

theorem byteTest_bounded {test : Salts → ℝ} (h : Bounded test) :
    ∀ output, 0 ≤ byteTest test output ∧ byteTest test output ≤ 1 :=
  fun _ => h _

theorem operational (test : Salts → ℝ) : prfGap test = byteGap (byteTest test) := by
  unfold prfGap byteGap
  rw [←avg_equiv codec (fun key => byteTest test (prover key)),
    ←avg_equiv encode (byteTest test)]
  simp only [prover_codec,byteTest,Equiv.symm_apply_apply]

end Cryptix.CertiAkita.BlindedHop.Keyed
