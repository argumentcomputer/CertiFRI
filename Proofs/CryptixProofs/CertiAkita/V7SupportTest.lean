import CryptixProofs.CertiAkita.V7SupportLimit
import Lean

/-!
# Supported-address regressions

A pair of commitments may occur in a logical message, but each step
of its actual sponge split carries at most one digest. Exercise both
marker words and a live digest reference in a short register.
-/

namespace Cryptix.CertiAkita.V7.Support
namespace Regression

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Exec.Stark

theorem two_digests (a b state : Digest64) :
    ¬ Short (F := Goldilocks) (E := GoldilocksExt5) (K := Fp5Model)
      (.chal 0 state (.squeeze [.digest a,.digest b])) := by
  simp [Short,SpongeStarkMsg.chunk,digestsIn]

theorem split_pair (a b : Digest64) :
    splitToSponge (F := Goldilocks) (EF := GoldilocksExt5) [.digest a,.digest b] =
      [.absorb [.digest a],.squeeze [.digest b]] := rfl

private def d : Digest64 := ⟨1,0,0,0,0,0,0,0⟩

private def tests : IO Unit := do
  let base := cell (.base (Goldilocks.ofNat 3))
  let ext := cell (.ext (GoldilocksExt5.embed (Goldilocks.ofNat 3)))
  let ref := cell (.digest d)
  unless base 0 && !base 1 && base 32 && base 63 && base 64 && base 65 &&
      ext 0 && ext 1 && !ext 32 && !ext 63 && !ext 64 &&
      !ref 0 && ref 1 && ref 32 && ref 63 && !ref 64 do
    throw (IO.userError "base, quintic or digest reference marker")
  let letters : List Index.Obs := [.base 0,.digest d]
  let bits : Meter.Word 1154 := data 2 letters
  unless !bits 0 && bits 1 && bits 2 && !bits 3 && bits 514 && !bits 515 &&
      !bits 834 && bits 835 && !bits 1153 do
    throw (IO.userError "length, digest or reference position")
  let q : Index.Query := .chal 75 d (.squeeze letters)
  let large := record 76 862987 78368 q
  if large ⟨276156892,by decide +kernel⟩ then
    throw (IO.userError "unexpected nonzero final padding bit")

run_cmd tests

end Regression

end Cryptix.CertiAkita.V7.Support
