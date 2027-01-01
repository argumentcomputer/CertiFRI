import Cryptix.CertiAkita.OuterLogUp
import Cryptix.CertiWHIR.Hop4Air

/-!
# Verified operations for the matrix request

These equations keep the bounds proof on the four-byte header, the
successful UTF-8 decode and the sign of an integer explicit. Each
right hand side agrees with the existing function on its entire input.
-/

set_option autoImplicit false
namespace IxMatrixEquations

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR
open Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Ext5Air
open Cryptix.CertiAkita.OuterLogUp (activeWeight activeWeight_eq)

/-- Avoid the equality recursor inside the dependent option getter.
The premise of `utf8DecodeChar` rules out the fallback. -/
theorem utf8Char (b : ByteArray) (i : Nat) (h : (b.utf8DecodeChar? i).isSome) :
    b.utf8DecodeChar i h = (b.utf8DecodeChar? i).getD '0' :=
  Option.get_eq_getD _

def readHeader (bytes : ByteArray) : Option (WhirMode × TwoCursor) :=
  if h : bytes.size < 4 then
    none
  else if bytes[0] != 0xF9 || bytes[2] != 0x00 || bytes[3] != 0x06 then
    none
  else if bytes[1] == 0x04 then
    some (.transparent, { bytes := bytes, front := 4, back := bytes.size })
  else if bytes[1] == 0x05 then
    some (.zk, { bytes := bytes, front := 4, back := bytes.size })
  else
    none

theorem cursorInit (b : ByteArray) : TwoCursor.init b = readHeader b := by
  by_cases h : b.size < 4
  · simp only [TwoCursor.init, readHeader, ite_eq_left h, dite_eq_left h]
  · simp only [TwoCursor.init, readHeader, ite_eq_right h, dite_eq_right h,
      getElem!_pos b 0 (by omega), getElem!_pos b 1 (by omega),
      getElem!_pos b 2 (by omega), getElem!_pos b 3 (by omega)]

def signed : Int → GoldilocksExt5
  | .ofNat n => ext5OfNat n
  | .negSucc n => (ext5OfNat (n+1)).neg

theorem signed_eq (m : Int) : signed m = ext5OfInt m := by
  cases m with
  | ofNat n => simp [signed, ext5OfInt]
  | negSucc n => simp [signed, ext5OfInt]

def publicSum (alphaLu betaBus : GoldilocksExt5)
    (entries : Array SignedPubEntry) : Option GoldilocksExt5 := do
  let mut acc := GoldilocksExt5.zero
  for e in entries do
    if activeWeight e.mult then
      let fp := busFingerprint betaBus e.tag e.vals
      let den := alphaLu.sub fp
      if den == GoldilocksExt5.zero then
        failure
      acc := acc.add ((signed e.mult).mul den.inv)
  some acc

theorem signedSum (a b : GoldilocksExt5) (es : Array SignedPubEntry) :
    computeSignedPubRat a b es = publicSum a b es := by
  simp only [computeSignedPubRat, publicSum, activeWeight_eq, signed_eq]

end IxMatrixEquations
