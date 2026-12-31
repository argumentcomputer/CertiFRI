import CheckV7Key
import Ix.Cert.MultiStark.StarkKey
import Lean

/-!
# Layout-8 key regression controls

The shipped Ix two-circuit fixture supplies a kernel-checked witness
for the decoding theorem. Controls also exercise the special 136-query
profile and reject malformed headers, digests and trailers.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.V7Key

open Ix.Cert.MultiStark Ix.Cert.MultiStark.V7PureVerifier
open Cryptix.CertiWHIR.Hop3Air

theorem fixture :
    ∃ k, decodeV7Key StarkKey.sampleValidV7FullVk = some k ∧
      Facts StarkKey.sampleValidV7FullVk k ∧
      k.sys.fri.numQueries = 187 ∧ k.sys.circuits.size = 2 := by
  have h : (decodeV7Key StarkKey.sampleValidV7FullVk).any
      (fun k => k.sys.fri.numQueries == 187 && k.sys.circuits.size == 2) = true := by
    decide +kernel
  obtain ⟨k,read,info⟩ := (Option.any_eq_true ..).mp h
  simp only [Bool.and_eq_true,beq_iff_eq] at info
  exact ⟨k,read,decoded read,info⟩

private def controls : IO Unit := do
  let vk := StarkKey.sampleValidV7FullVk
  let ep := ((vk.set! 70 4).set! 76 3).set! 78 136
  for bytes in [vk,ep] do
    let some k := decodeV7Key bytes | throw (IO.userError "layout-8 key rejected")
    let .ok auth := v7VkAuthDigest64OfKeyBytes bytes | throw (IO.userError "key auth failed")
    unless k.seed == v7BatchSeedBytes 0 k.sys.fri &&
        k.vkDigest64.toBytes == bytes.extract 6 70 &&
        auth == v7VkAuthDigest64Of k.sys k.vkDigest64 &&
        meetsCdhz25FloorHop3 0 k.sys.fri do
      throw (IO.userError "Hop 3 key correspondence")
  for bytes in [vk.set! 0 6, vk.set! 2 3, vk.set! 4 0, vk.set! 6 (vk.get! 6 ^^^ 1),
      vk.set! 69 (vk.get! 69 ^^^ 1), vk.set! 72 1, vk.set! 76 1, vk.set! 78 186,
      ep.set! 76 4, ep.set! 78 135, vk.set! 84 0, vk.extract 0 87, vk.push 0] do
    if (decodeV7Key bytes).isSome || (v7VkAuthDigest64OfKeyBytes bytes).isOk then
      throw (IO.userError "invalid layout-8 key or authorization accepted")

run_cmd controls

end Ix.Cert.Akita.V7Key
