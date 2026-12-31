import Ix.Cert.Akita.Admission
import CryptixProofs.CertiAkita.V7MainPriceCheck
import CryptixProofs.CertiAkita.V7ChainReplay
import CryptixProofs.CertiAkita.V7RecoverPort

/-!
# Physical prefix and opening budgets for aggregation-v7

Check the dynamic key against the Ix program pins before reporting
the arithmetic gate and label capacity. The cap bounds the initialized
hash message in bytes. It is independent of proof serialization size.
This probe does not supply a proof or establish live-event coverage.
-/

set_option autoImplicit false

open Ix.Cert.Akita.Binding
open Ix.Cert.MultiStark.V7PureVerifier
open Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Qrom (pinnedMsgMax)

private def checkPrice (k : DecodedV7Key) : IO Unit := do
  let b := Index.dynamicBounds
  let sys := Profile.capped k.sys
  let constraints := Admissible.constraintBound sys 5
  let point := Admissible.zetaBound sys
  let cosets := Admissible.cosetBound sys
  let len := Admissible.lenBound sys b
  let z := 45 * b.rows
  let beta := 2 * Admissible.rowItemBound b
  let gamma := beta * len
  let alpha := 10 * (constraints - 1)
  let zeta := 10 * point + cosets
  let total := MainPrice.tally k.sys b
  unless FixedKey.check sys b && MainPrice.check k.sys do
    throw (IO.userError "fixed-key or five-turn budget gate rejected the dynamic key")
  unless total == z + beta + gamma + alpha + zeta && total == MainPrice.limit do
    throw (IO.userError "unexpected dynamic five-turn numerator")
  unless PinPrice.lengthCheck k.sys 219 && !PinPrice.lengthCheck k.sys 218 do
    throw (IO.userError "unexpected lookup length boundary")
  IO.println s!"circuits {sys.circuits.size}, queries {sys.fri.numQueries}, max log degree {sys.maxLogDegree}"
  IO.println s!"constraint bound {constraints}, zeta bound {point}, coset bound {cosets}, length bound {len}"
  IO.println s!"numerators z0 {z}, beta {beta}, gamma {gamma}, alpha {alpha}, zeta {zeta}"
  IO.println s!"five-turn numerator {total}, checked limit {MainPrice.limit}"
  let extraCircuit := {k.sys with circuits := k.sys.circuits.push (k.sys.circuits.getD 0 default)}
  if MainPrice.check extraCircuit then throw (IO.userError "oversized circuit set accepted")
  let badFri := {k.sys with fri := {k.sys.fri with numQueries := 1}}
  if MainPrice.check badFri then throw (IO.userError "unsupported FRI parameters accepted")

private def checkSpan (k : DecodedV7Key) : IO Unit := do
  let b := Index.dynamicBounds
  let sys := Profile.capped k.sys
  let first := Physical.firstCap sys b
  let pins := pinnedMsgMax sys b.toBounds 5
  let cap := PrefixChain.cap k.sys b
  let base := WireHash.span k.sys 0
  let span := WireHash.span k.sys cap
  unless cap == max first (72 + 40 * pins) && cap == 6269512 && span == cap do
    throw (IO.userError "unexpected dynamic prefix span")
  unless base < cap && WireHash.span k.sys (cap-1) < cap do
    throw (IO.userError "one-byte-short span passed the prefix capacity check")
  IO.println s!"first cap {first} bytes, pin message bound {pins} field elements"
  IO.println s!"prefix cap {cap} bytes, base span {base} bytes, span {span} bytes at extra {cap}"
  let count := RecoverLayout.countCap sys
  let full := Recovery.cap k.sys b
  unless sys.fri.numQueries == 187 && sys.fri.queryPowBits == 28 &&
      sys.fri.commitPowBits == 0 && sys.fri.maxLogArity ≤ 4 do
    throw (IO.userError "unexpected physical opening schedule")
  unless count == 705312 && full == max cap (72 + 40 * count) && full == 28212552 &&
      WireHash.span k.sys full == full && WireHash.width k.sys full == 225700953 do
    throw (IO.userError "unexpected physical opening budget")
  unless WireHash.span k.sys (full-1) < full && cap ≤ WireHash.span k.sys (full-1) do
    throw (IO.userError "opening cap boundary mismatch")
  IO.println s!"opening bound {count} field elements, full span {full} bytes"
  IO.println s!"tagged address {WireHash.width k.sys full + 1} bits, grinding 28 bits"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "CheckSourcePrefix aggregation-v7.vk")
  let vk ← IO.FS.readBinFile file
  let some k := decodeV7Key vk | throw (IO.userError "source key refused by the Ix verifier")
  let some pins := pins? .dynamicC | throw (IO.userError "missing dynamic-C program key pins")
  unless checkKey .dynamicC pins vk do throw (IO.userError "wrong dynamic program key")
  IO.println s!"pinned dynamic key, {vk.size} bytes"
  checkPrice k
  checkSpan k
  IO.println "rejected short length and span, extra circuit and unsupported FRI controls"
