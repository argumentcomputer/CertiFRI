import CryptixProofs.CertiAkita.V7IndexLimits
import Lean

/-!
# Small-address CPU controls

Use two observation slots and the same 76 step, 1305 lane geometry as
the dynamic profile. Inspect both ends of the digest, the encoded list
length, both observation tags and all address tags. The large profile
check computes only the width.
-/

namespace Cryptix.CertiAkita.V7.Index
namespace Regression

open Meter (Word)
open Cryptix.CertiFRI.P3

theorem dimensions :
    register 1305 76 2 1 = 1562 ∧
    register 1305 76 862987 78368 = 443575870 := by decide +kernel

private def sample : Digest64 := ⟨0x81,0,0,0,0,0,0,0x8000000000000000⟩

private def key (q : Key 76 2 1) : Word 1562 :=
  fun i => address ((q,⟨1304,by decide⟩) : Key 76 2 1 × Fin 1305)
    (Fin.cast dimensions.1.symm i)

private def lastProbe : Bool :=
  let message : Query := .chal 75 sample (.squeeze [])
  record 76 862987 78368 message
    ⟨443575858,by decide +kernel⟩

private def test : IO Unit := do
  let data : List Obs := [.base (Goldilocks.ofNat 1),.digest sample]
  let a := key ⟨.chal 75 sample (.squeeze data),⟨by decide,by decide⟩⟩
  unless a 10 && a 8 && a 4 && a 3 && !a 0 && !a 11 && a 12 &&
      a 13 && a 14 && !a 15 && a 16 && a 19 do
    throw (IO.userError "lane, step or message tag")
  unless a 20 && !a 21 && a 27 && a 531 && !a 532 && a 533 &&
      !a 534 && !a 535 && a 536 && !a 537 && !a 1047 &&
      a 1048 && !a 1049 && a 1050 && a 1561 do
    throw (IO.userError "digest or typed observation layout")
  let absorb := key ⟨.chal 75 sample (.absorb []),⟨by decide,by decide⟩⟩
  let rowKey := key ⟨.other (.rows #[]),by decide⟩
  let pair := key ⟨.other (.node sample sample),trivial⟩
  unless !absorb 11 && !absorb 12 && !absorb 532 && !absorb 533 && !absorb 1561 &&
      rowKey 11 && !rowKey 12 && pair 11 && pair 12 && pair 13 && pair 524 &&
      pair 525 && pair 1036 && !pair 1037 do
    throw (IO.userError "absorb, row or node encoding")
  let baseRow := key ⟨.other (.rows #[Merkle.base (Goldilocks.ofNat 1)]),by decide⟩
  let extRow := key ⟨.other (.rows #[Fp5Model.xElem]),by decide⟩
  unless baseRow 16 && !baseRow 13 && baseRow 19 && !baseRow 20 &&
      extRow 13 && extRow 16 && extRow 18 && !extRow 19 && extRow 83 do
    throw (IO.userError "base or non-base Merkle row length and payload")
  if lastProbe then
    throw (IO.userError "nonzero final padding bit in the full dynamic layout")

run_cmd test

end Regression

end Cryptix.CertiAkita.V7.Index
