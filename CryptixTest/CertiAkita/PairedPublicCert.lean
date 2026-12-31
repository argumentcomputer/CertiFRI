import Cryptix.CertiAkita.PairedCheckedBytes
import Lean

/-!
# Positive fixture and wrong-profile checks for the APQ2 certificate

The last test runs setup generation, reference commitment recomputation
and the complete statement-authorized verifier on the same frame.
-/

namespace CryptixTest.CertiAkita.PairedPublicCert

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Paired.PublicCert

#guard checkOK
#guard !checkFormat {format with magic := Paired.header}
#guard !checkFormat {format with innerMagic := FirstFold.header}
#guard !checkFormat {format with domain := Paired.personal}
#guard !checkFormat {format with claimBytes := 0}
#guard !checkFormat {format with commitmentBytes := 255}
#guard !checkFormat {format with compactOnly := true}
#guard !checkFormat {format with cap := 100001}
#guard format.innerCap == 99676
#guard count ParamCert.limit == accounting.ceiling
#guard count (ParamCert.limit+1) > accounting.ceiling
#guard !checked ByteArray.empty

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  let bs ← IO.FS.readBinFile (dir / "vectors" / "paired_public.bin")
  unless checked bs do throwError "APQ2 setup pin or verifier failed"
  unless Bytes.verify bs do throwError "APQ2 byte-specialized client failed"
  for i in [0,4,68] do
    let changed := bs.set! i (bs[i]! ^^^ 1)
    if checked changed || Bytes.verify changed then
      throwError "APQ2 certificate accepted a changed public input"
  let large := bs ++ ByteArray.mk (Array.replicate (100000-bs.size) 0)
  if checked large || Bytes.verify large then
    throwError "APQ2 certificate accepted the exclusive cap"

end CryptixTest.CertiAkita.PairedPublicCert
