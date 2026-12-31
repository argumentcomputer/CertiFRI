import Cryptix.CertiAkita.OuterCompression

/-! Trace all column and diagonal steps for the one-block input abc. -/

namespace CryptixTest.CertiAkita.OuterCompression

open Cryptix.CertiAkita.OuterBlake Cryptix.CertiBlake2b
open Cryptix.CertiAkita.OuterBlake.Compression

private def sample : Bool := Id.run do
  let h := initState
  let m := bytesBlock "abc".toUTF8 0
  let ts := trace h m 3 0 true
  let digest := Cryptix.CertiBlake2b.hash "abc".toUTF8
  let some last := ts.getLast? | return false
  let bad := {last.columns.r0.first.a with hi := 2}
  let broken := {last with columns.r0.first.a := bad}
  return ts.length == 12 && digest.toHex ==
      "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923" &&
    check h m 3 0 true ts digest &&
    !(check h m 3 0 true (ts.dropLast ++ [broken]) digest) &&
    !(check h m 3 0 true ts.dropLast digest) &&
    !(check h m 3 0 true (ts ++ [last]) digest) &&
    !(check h m 3 0 true ts.reverse digest) &&
    !(check h m 4 0 true ts digest) &&
    !(check h m 3 1 true ts digest) &&
    !(check h m 3 0 false ts digest) &&
    !(check h {m with m15 := 1} 3 0 true ts digest) &&
    !(check h m 3 0 true ts {digest with w7 := digest.w7 ^^^ 1})

#guard sample

end CryptixTest.CertiAkita.OuterCompression
