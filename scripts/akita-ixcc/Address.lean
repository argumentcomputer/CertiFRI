import Ix.Ixon
import Ix.Address.Pure

/-! Read a named address from a verified Ixon environment, or hash a file. -/

def main (args : List String) : IO Unit := do
  let [name,file] := args | throw (IO.userError "expected name or --digest and filename")
  let bs ← IO.FS.readBinFile file
  if name == "--digest" then
    IO.println s!"{Address.b2m16Pure bs}"
  else
    let parts ← IO.ofExcept (← Ixon.deEnvVerifiedLazyIO bs)
    let some i := parts.rowIdx[Ix.Name.fromLeanName name.toName]?
      | throw (IO.userError s!"missing constant {name}")
    let some row := parts.namedRows[i]? | throw (IO.userError "missing row")
    IO.println s!"{row.addr}"
