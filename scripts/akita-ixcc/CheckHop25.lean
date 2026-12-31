import Ix.Cert.Akita.BindingPins

/-!
# Replay the transparent Hop 2.5 boundary with the original Ix claim

The caller fixes the A or C program. Only the two program identifiers
are shared with the WHIR route. This test stops at the narrow F9 00
proof. It makes no claim about CheckEnv, privacy or a terminal proof.
-/

set_option autoImplicit false

namespace Ix.Cert.Akita.Hop25

open Ix.Cert.Akita.Binding
open Ix.Cert.MultiStark.V7PureVerifier
open Ix.Cert.Whir.BoundVerifier (hop25NarrowClaimsBytes)
open Cryptix.CertiFRI.P3.Wire (decodeClaims)

inductive Cut where
  | fixedA
  | fixedC

def Cut.route : Cut → Route
  | .fixedA => .narrowA
  | .fixedC => .narrowC

def original (bs : ByteArray) : Bool :=
  bs.size == 160 && (decodeClaims bs).any fun cs =>
    cs.size == 1 && (cs[0]?).any fun row => row.size == 18

def check (c : Cut) (root claims key narrow envelope : ByteArray) : Bool :=
  original claims &&
  (hop25NarrowClaimsBytes 1 claims).toOption.any (fun x => decide (x = narrow)) &&
  (pins? c.route.root).any (fun pins => checkKey c.route.root pins root) &&
  endorsed c.route.program &&
  (v7VkAuthDigest64OfKeyBytes key).toOption.any
    (fun d => decide (d.toBytes = c.route.program.vkDigest64.toBytes)) &&
  (verifyV7EnvelopeBytes false key narrow envelope).toOption.isSome

theorem check_iff (c : Cut) (root claims key narrow envelope : ByteArray) :
    check c root claims key narrow envelope = true ↔
    original claims = true ∧
    hop25NarrowClaimsBytes 1 claims = .ok narrow ∧
    (∃ pins, pins? c.route.root = some pins ∧ checkKey c.route.root pins root = true) ∧
    endorsed c.route.program = true ∧
    (∃ d, v7VkAuthDigest64OfKeyBytes key = .ok d ∧
      d.toBytes = c.route.program.vkDigest64.toBytes) ∧
    verifyV7EnvelopeBytes false key narrow envelope = .ok () := by
  have unit (e : Except String Unit) : (∃ a, e = .ok a) ↔ e = .ok () :=
    ⟨fun ⟨a,h⟩ => by cases a; exact h,fun h => ⟨(),h⟩⟩
  simp only [check, Bool.and_eq_true, and_assoc, Option.any_eq_true,
    Option.isSome_iff_exists, decide_eq_true_eq, toOption_iff, unit, exists_eq_right]

end Ix.Cert.Akita.Hop25

open Ix.Cert.Akita.Hop25

def main (args : List String) : IO Unit := do
  let [kind, vkFile, claimFile, keyFile, narrowFile, envelopeFile] := args |
    throw (IO.userError "CheckHop25 A|C ROOT_VK ROOT_CLAIMS HOP25_VK HOP25_CLAIMS HOP25_F900")
  let c : Cut ← match kind with
    | "A" => pure .fixedA
    | "C" => pure .fixedC
    | _ => throw (IO.userError "expected pinned A or C")
  let root ← IO.FS.readBinFile vkFile
  let claims ← IO.FS.readBinFile claimFile
  let key ← IO.FS.readBinFile keyFile
  let narrow ← IO.FS.readBinFile narrowFile
  let envelope ← IO.FS.readBinFile envelopeFile
  let t ← IO.monoMsNow
  unless check c root claims key narrow envelope do
    throw (IO.userError "Hop 2.5 key, derivation or envelope rejected")
  IO.println s!"Hop 2.5 {kind} accepted {claims.size} → {narrow.size} bytes, proof {envelope.size} bytes, {(← IO.monoMsNow) - t} ms"
  if check c root (claims.set! 16 (claims[16]! ^^^ 1)) key narrow envelope ||
      check c root claims key (narrow.set! 175 1) envelope then
    throw (IO.userError "Hop 2.5 accepted a changed claim")
  IO.println "changed original and narrow claims rejected"
