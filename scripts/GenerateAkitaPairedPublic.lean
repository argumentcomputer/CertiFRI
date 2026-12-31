import CryptixTest.CertiAkita.PairedPublicProver

/-!
# Regenerate the APQ2 CPU fixture

From the repository root, run these commands with the pinned toolchain.

```
lake build CryptixTest.CertiAkita.PairedPublicProver
lake env lean --run scripts/GenerateAkitaPairedPublic.lean /tmp/paired_public.bin
cmp /tmp/paired_public.bin CryptixTest/CertiAkita/vectors/paired_public.bin
```

Nonce search can take considerably longer in the interpreter.
-/

def main (args : List String) : IO Unit := do
  let [path] := args
    | throw (IO.userError "expected an output path")
  let some bs := CryptixTest.CertiAkita.PairedPublic.generate ()
    | throw (IO.userError "public paired fixture generation or replay failed")
  IO.FS.writeBinFile path bs
  IO.println s!"Wrote {bs.size} bytes to {path}"
