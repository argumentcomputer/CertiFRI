import CryptixProofs.CertiAkita.LinkCoinSigns
import CryptixProofs.CertiAkita.LinkCoinBound

/-!
# Sign stream in the shared personalized digest space

A sign row covers both axes at the larger dimension. The smaller
profile takes a prefix of each bank. The equality with the concrete
verifier covers the two supported linked profiles.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (blake toDigest)
open LinkWire (Transcript)
open LinkCombined (Draws sampleSigns)

theorem sign_code (d : Digest64) (i : Fin 262144) : tagCode (signPlace d i) = 271 := by
  rw [tagCode,signPlace_tag]
  decide +kernel

def signStream : Stream 262143 where
  label := signPlace
  injective := signPlace_inj
  apart d i a h := by
    have eq := congrArg tagCode h
    rw [sign_code] at eq
    have := parent_code a
    omega

def takeSigns (n : ℕ) (v : SignRow) : LinkSign.Signs (Fin n) (Fin n) :=
  if size : n ≤ 65536 then signs size v else fun _ => (fun _ => false,fun _ => false)

theorem takeSigns_eq {n : ℕ} (size : n ≤ 65536) (v : SignRow) :
    takeSigns n v = signs size v := by
  rw [takeSigns,dite_eq_left size]

def probes (S : Digest64 → SignRow) (t : Transcript) : Draws t :=
  takeSigns (2^(t.nv/2)) (S (toDigest t.seed))

theorem sign_width {nv : ℕ} (sel : nv = 30 ∨ nv = 32) : 2^(nv/2) ≤ 65536 := by
  rcases sel with rfl | rfl <;> decide

attribute [local irreducible] blake signPlace signAt LinkWire.sign?

theorem probes_blake (t : Transcript) (sel : t.nv = 30 ∨ t.nv = 32) :
    probes (signStream.view blake) t = sampleSigns t := by
  have viewed (d : Digest64) : signStream.view blake d = blake ∘ signPlace d := rfl
  rw [probes,takeSigns_eq (sign_width sel),viewed]
  funext k
  apply Prod.ext
  · funext i
    exact signAt_blake t.seed false (Fin.castLE (sign_width sel) i) k
  · funext i
    exact signAt_blake t.seed true (Fin.castLE (sign_width sel) i) k

end Cryptix.CertiAkita.LinkCoin
