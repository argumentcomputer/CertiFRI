import Cryptix.CertiAkita.OuterV2Fast
import Cryptix.CertiAkita.OuterV2Pinned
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

private def publicExample : IO Unit := do
  let v := Ext.embed 6
  let ctx := V2.Pinned.ctx v
  let groups := V2.Pinned.groups
  let bytes ← IO.FS.readBinFile "CryptixTest/CertiAkita/vectors/gkr_v2.bin"
  let start ← IO.monoMsNow
  let some (b,_) := V2.prove? ctx 5 65536 groups
    | throw (IO.userError "proving failed")
  let proved ← IO.monoMsNow
  let some (fast,_) := V2.Cache.prove? ctx 5 65536 groups
    | throw (IO.userError "incremental proving failed")
  let cached ← IO.monoMsNow
  unless b == fast && b == bytes && V2.Pinned.verify (v.encode ++ b) do
    throw (IO.userError "public GKR fixture mismatch")
  let checked ← IO.monoMsNow
  IO.println s!"GKR V2 fixture bytes={b.size} stdin_bytes={32+b.size} exact_match=true"
  IO.println s!"prove_ms={proved-start} cached_ms={cached-proved} verify_ms={checked-cached}"

def main (args : List String) : IO Unit := do
  if args == ["--v2-fixture"] then return ← publicExample
  let (indexed,cached,depth) ← match args with
    | [d] => pure (false,false,d)
    | ["--v2",d] => pure (true,true,d)
    | ["--v2-reference",d] => pure (true,false,d)
    | _ => throw (IO.userError "expected [--v2|--v2-reference] LOG_LEAVES or --v2-fixture")
  let some bits := depth.toNat? | throw (IO.userError "expected a natural number")
  unless 5 ≤ bits ∧ bits ≤ 257 do throw (IO.userError "depth must fit a row and GKR schedule")
  let (ctx,groups) ← fixture bits
  let build := if cached then V2.Cache.prove? else if indexed then V2.prove? else OuterGkr.prove?
  let replay := if indexed then V2.replay? else OuterGkr.replay?
  let verify := if indexed then V2.verify else OuterGkr.verify
  let size := if indexed then V2.byteSize else OuterGkr.byteSize
  let start ← IO.monoMsNow
  let some (proof,out) := build ctx bits 131072 groups
    | throw (IO.userError "tree construction or nonce search failed")
  let proved ← IO.monoMsNow
  let some replayed := replay ctx bits proof | throw (IO.userError "replay failed")
  let checked ← IO.monoMsNow
  let leaves := groups.map (group ctx.alpha ctx.beta)
  unless out == replayed && replayed.node == evaluate out.point (lookup leaves) &&
      out.point.length == bits && proof.size == size bits do
    throw (IO.userError "wrong endpoint or frame size")
  let evaluated ← IO.monoMsNow
  let corrupt := proof.set! (proof.size-1) ((proof[proof.size-1]?.getD 0) ^^^ 1)
  if verify ctx bits corrupt (fun s => s.node == evaluate s.point (lookup leaves)) then
    throw (IO.userError "changed proof passed")
  if indexed then IO.println s!"profile=V2 incremental={cached} scalar_queries={V2.queries bits}"
  let rows := groups.size / 26
  IO.println s!"bits={bits} leaves={groups.size} rows={rows} range_lookups={rows*26} distinct={ctx.publicEntries.length}"
  IO.println s!"proof_bytes={proof.size} prove_ms={proved-start} replay_ms={checked-proved} leaf_check_ms={evaluated-checked}"
