import Cryptix.CertiAkita.OuterGkrProver
import Cryptix.CertiAkita.OuterGoldilocks

/-!
Measure one public 16-bit range table. Goldilocks rows are synthetic.
The reference checker recomputes the leaf evaluation directly. This is
a component test with public counts and fixed bus challenges.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterLogUp Cryptix.CertiAkita.OuterGkr
open Cryptix.CertiAkita.Fp128 Cryptix.CertiFRI.P3

private def entry (n : Nat) (x : F) : Entry := ⟨n,16,[Ext.embed x]⟩

private def fixture (bits : Nat) : IO (Context × Array (List Entry)) := do
  let size := 2^bits
  let mut counts := Array.replicate (2^16) 0
  let mut groups := Array.mkEmpty size
  for i in [0:size/26] do
    let x := Goldilocks.ofNat ((i+1) * 0x9e3779b97f4a7c15)
    let y := Goldilocks.ofNat (i*i + 0xd1b54a32d192ed03)
    let row := OuterGoldilocks.witness x y
    unless row.check && row.remainder.value == (x*y).toNat do
      throw (IO.userError s!"invalid product row {i}")
    for v in row.cells do
      counts := counts.modify v.val (· + 1)
      groups := groups.push [entry 1 v]
  let mut pub := #[]
  for i in [0:counts.size] do
    if counts[i]! != 0 then pub := pub.push (entry counts[i]! (Fin.ofNat q i))
  for _ in [groups.size:size] do groups := groups.push []
  return (⟨.zero,Ext.u,1,pub.toList⟩,groups)

def main (args : List String) : IO Unit := do
  let [depth] := args | throw (IO.userError "expected the log2 number of leaves")
  let some bits := depth.toNat? | throw (IO.userError "expected a natural number")
  unless 5 ≤ bits ∧ bits ≤ 257 do throw (IO.userError "depth must fit a row and GKR schedule")
  let (ctx,groups) ← fixture bits
  let start ← IO.monoMsNow
  let some (proof,out) := OuterGkr.prove? ctx bits 131072 groups
    | throw (IO.userError "tree construction or nonce search failed")
  let proved ← IO.monoMsNow
  let some replayed := replay? ctx bits proof | throw (IO.userError "replay failed")
  let checked ← IO.monoMsNow
  let leaves := groups.map (group ctx.alpha ctx.beta)
  unless out == replayed && replayed.node == evaluate out.point (lookup leaves) &&
      out.point.length == bits && proof.size == byteSize bits do
    throw (IO.userError "wrong endpoint or frame size")
  let evaluated ← IO.monoMsNow
  let corrupt := proof.set! (proof.size-1) ((proof[proof.size-1]?.getD 0) ^^^ 1)
  if OuterGkr.verify ctx bits corrupt (fun s => s.node == evaluate s.point (lookup leaves)) then
    throw (IO.userError "changed proof passed")
  let rows := groups.size / 26
  IO.println s!"bits={bits} leaves={groups.size} rows={rows} range_lookups={rows*26} distinct={ctx.publicEntries.length}"
  IO.println s!"proof_bytes={proof.size} prove_ms={proved-start} replay_ms={checked-proved} leaf_check_ms={evaluated-checked}"
