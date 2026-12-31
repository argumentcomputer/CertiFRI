import Cryptix.CertiAkita.ShellMessage
import Lean

/-!
# Parent and child address regressions

Python hashlib vectors use struct.pack("<8Q",1,2,512,256,1024,1,lane,0).
Append the eight little-endian 64-bit words 1..8, the sixteen little-endian
128-bit words j·(2^112+1) for j=1..16 and bytes [0,1,255,0]. Hash using
blake2b with person=b"Ix-Akita-Q2-SP01". For the child use only the
header and parent lane-zero digest, with person=b"Ix-Akita-Q2-SH01".
-/

namespace CryptixTest.CertiAkita.ShellMessageCases

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128
open Cryptix.CertiAkita.Shallow Cryptix.CertiAkita.Shallow.ShellMessage

private def plan := Plan.two .d512 .d256 .d1024

private def statement : OuterAir.Paired.Public.Statement :=
  ⟨⟨1,2,3,4,5,6,7,8⟩,Vector.ofFn fun i => Fin.ofNat q ((i.val+1)*(2^112+1))⟩

private def check : IO Unit := do
  let body := ByteArray.mk #[0,1,255,0]
  let level : Level plan := ⟨1,by decide⟩
  let last : Index := ⟨2^64-1,by decide⟩
  let codec := bounded plan 4
  let some m := message? plan 4 level statement body
    | throw (IO.userError "four-byte prefix rejected")
  let bs := parentInput plan codec m 0
  let some decoded := read? plan 4 level 0 bs
    | throw (IO.userError "full parent preimage rejected")
  unless bs.size == 388 && decoded.2.1 == statement && decoded.2.2.bytes == body &&
      parentInput plan codec decoded 0 == bs do
    throw (IO.userError "parent preimage round trip")
  let ref := link plan codec m
  unless ref.toHex ==
      "d1cb4c9d2b51f92211c173825b074702bb1549575ef05f5392fc38acb30328fc53905ef8c55fe6ced92c915ac12d551624662242354fa79fb13fab67e24a520a" &&
      (concrete plan codec (.inl m,last)).toHex ==
      "68ea99e7d05ef6535f27136bffb662611b24507215ed99c9b726df9aab61807c9b152b1a1e846ebdae623f9d56feb9659c2093b8d5afb145593e59c463881e3a" &&
      (concrete plan codec (.inr (level,ref),last)).toHex ==
      "e16841cce17b96b3de5b886d8b4cebda9f122bf3baa288eb00145f380c548ed0c4c05aeedaf80e405faf364795df7a900bb9db4a912f7825e778bc66ba48df99" do
    throw (IO.userError "parent or child address disagrees with hashlib")
  let other := Plan.one .d512 .d1024
  if (read? other 4 ⟨1,by decide⟩ 0 bs).isSome ||
      (read? plan 4 ⟨2,by decide⟩ 0 bs).isSome ||
      (read? plan 4 level last bs).isSome ||
      (read? plan 4 level 0 (bs.push 0)).isSome ||
      (message? plan 3 level statement body).isSome ||
      (read? plan 4 level 0 (bs.extract 0 383)).isSome then
    throw (IO.userError "incorrect plan, level, lane, length or cap accepted")
  unless (read? plan 0 level 0 (bs.extract 0 384)).isSome do
    throw (IO.userError "empty prefix rejected")
  let some shorter := read? plan 4 level 0 (bs.extract 0 387)
    | throw (IO.userError "three-byte prefix rejected")
  if link plan codec shorter == ref then
    throw (IO.userError "trailing zero was ignored")
  for i in [0:16] do
    let offset := 128 + 16*i
    let changed := bs.extract 0 offset ++ le 16 q ++ bs.extract (offset+16) bs.size
    if (read? plan 4 level 0 changed).isSome then
      throw (IO.userError s!"noncanonical commitment scalar {i} accepted")

run_cmd check

end CryptixTest.CertiAkita.ShellMessageCases
