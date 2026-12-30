import Cryptix.CertiAkita.Recursion

/-!
# Two packing folds and one terminal

Use the same first-fold statement and challenges as the independent
modulo-13 arithmetic fixture in `Interactive`. The first successor now
has an ordinary commitment. The second fold provides the terminal images.
-/

namespace CryptixTest.CertiAkita.Recursion

open Cryptix.CertiAkita Cryptix.CertiAkita.Recursion

private def p : Params 13 := ⟨fun i => Fin.ofNat 13 (i*i+2*i+3), 1, 2, 4, 6⟩
private def f (i : Nat) := Fin.ofNat 13 (i+1)
private def point : Point 13 := ⟨2, 3, [4]⟩
private def challenge (i : Nat) : R 13 :=
  match i % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

private def first : Coins 13 :=
  ⟨challenge, 3, [2,3,4,5,6,7,8], [2,4,6,8], [6,2,4,8,11,3,9], 6, 8,
    ⟨3,6,[10,4,2,5,12]⟩, challenge⟩

private def second : Coins 13 :=
  ⟨fun i => challenge (i+1), 7, [3,2,4,9,6,7,12,5,2], [4,6,7,10], [5,4,6,7,3,10,2,9,8],
    11, 5, ⟨4,8,[3,2,5,7,9,10,11]⟩, fun i => challenge (i+2)⟩

private def tape : Tape 13 1 := .direct first (.last second)

private def checkTwo : Bool :=
  let π := prove p f point tape
  let cm := p.commit f
  let accept := verify p cm point 12 tape
  match π with
  | .direct msg nextCm (.last msg' images response) =>
    let delta : R 13 := ⟨1, 0⟩
    let short : Tape 13 1 := .direct first (.last { second with virt := second.virt.tail })
    cm == ⟨0,2⟩ && Params.value f point == 12 &&
    msg.opening == ⟨0,3⟩ && msg.wClaim == 9 &&
    p.tail == 5 && (successor p).tail == 7 && images.length == 128 &&
    nextCm == (successor p).commit (p.witness f point first.root) &&
    accept π &&
    !(verify p cm point 11 tape π) &&
    !(verify p cm point 12 short π) &&
    !(accept (.direct msg (nextCm + delta) (.last msg' images response))) &&
    !(accept (.direct msg nextCm (.last msg' images.tail response))) &&
    !(accept (.direct msg nextCm (.last msg' images { response with z0 := response.z0 + delta })))

#guard checkTwo

end CryptixTest.CertiAkita.Recursion
