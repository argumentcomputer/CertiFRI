import IxCCCorrect.Ep1Bridge.CellsShipped

/-!
# Standalone IxCK check for the Route A comparison theorem

The inputs are a theorem environment and three independently reviewed
addresses. The kernel must admit the whole closure. The theorem must
have the verified function at the head of the application in the
fourth binder, equated to Bool.true. The linked checker takes seven
arguments. The other checkers take six. The theorem address pins
the entire conclusion and all arguments. There is no ELF or ABI input
to this consumer. Use the full Route D consumer for an executable.
-/

set_option autoImplicit false

open IxCC IxCC.Correct IxCC.Correct.Ep1Bridge Ix.Kernel
open IxCC.Grounding (KKey KExpr)

private def limits := { Src.KernelFront.defaultLimits with
  maxRecords := 196608, maxBlobs := 196608, maxTotalBytes := 448 * 1024 * 1024,
  maxRecordBytes := 8 * 1024 * 1024 }

private def premise (linked : Bool) (verifier : KKey) (expr : KExpr) : Bool :=
  match expr with
  | .forallE _ (.forallE _ (.forallE _ (.forallE
      (.app (.app (.app (.const eqK [.succ .zero]) (.const boolK []))
        (.app (.app (.app (.app (.app (.app head _) _) _) _) _) _))
        (.const trueK [])) _ _) _) _) _ =>
    let rightHead := match linked,head with
      | false,.const f [] | true,.app (.const f []) _ => decide (f = verifier)
      | _,_ => false
    rightHead && decide (eqK = eqName ∧ boolK = boolName ∧ trueK = boolTrueName)
  | _ => false

private def check (linked : Bool) (bytes : ByteArray) (target spec digest : Ixon.Address) : Except String Unit := do
  unless Ixon.Address.b2m16Pure bytes == digest do
    throw "The theorem environment digest differs."
  let .ok env := decodeTheorem limits bytes | throw "The theorem environment could not be decoded."
  let .ok acc := Src.KernelFront.accept env limits | throw "IxCK did not admit the environment."
  let t := EnvReading.ofAccepted acc
  let some f := t.keyAt target | throw "The verifier address is absent."
  let some k := t.keyAt spec | throw "The theorem address is absent."
  let some (.defnInfo _ _ _) := t.kenv.find? f | throw "The verifier is not a definition."
  let some (.thmInfo cv _) := t.kenv.find? k | throw "The proof address is not a theorem."
  unless premise linked f cv.type do throw "The theorem does not have the required verifier premise."

private def pins (a b c : String) : Option (Ixon.Address × Ixon.Address × Ixon.Address) := do
  guard ([a,b,c].all fun x => x.length = 128)
  return (← Ixon.Address.fromString a, ← Ixon.Address.fromString b, ← Ixon.Address.fromString c)

def main (args : List String) : IO UInt32 := do
  let (linked,rest) := match args with
    | "--linked" :: xs => (true,xs)
    | _ => (false,args)
  let [file,a,b,c] := rest |
    IO.eprintln "CheckAdmission [--linked] THM.ixe VERIFIER THEOREM THM_B2M16"
    return 2
  let some (target,spec,digest) := pins a b c | IO.eprintln "Expected three 64-byte pins."; return 2
  if (← (System.FilePath.mk file).metadata).byteSize.toNat > limits.maxTotalBytes then
    IO.eprintln "The theorem file exceeds its allowance."
    return 3
  let bytes ← IO.FS.readBinFile file
  match check linked bytes target spec digest with
  | .error reason => IO.eprintln reason;return 3
  | .ok () =>
    IO.println s!"IxCK admitted theorem {spec} with verifier premise {target}."
    IO.println "Theorem closure only. This check does not certify an ELF or discharge the hypotheses."
    return 0
