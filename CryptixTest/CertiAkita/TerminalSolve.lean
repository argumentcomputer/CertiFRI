import Cryptix.CertiAkita.TerminalInverse
import Cryptix.CertiAkita.Fp128

/-!
# Terminal extraction fixtures

The first statement has two nonzero blocks over the field of order 13.
The row is `(1+X, X)` and the position is one. Thus the disclosed
partials are the second elements of the blocks. The two blocks are
`(X, -1+2X)` and `(-2, 1+2X)`. Their doubled coefficients just meet
the bound of four.
-/

namespace CryptixTest.CertiAkita.TerminalSolve

open Cryptix.CertiAkita Cryptix.CertiAkita.TerminalExtract

private def st : Statement 13 :=
  ⟨fun i => if i = 2 then 0 else 1, [⟨10,0⟩, ⟨9,12⟩], [⟨12,2⟩, ⟨1,2⟩],
    ⟨4,1,[3]⟩, 6, 2⟩

private def expected (o : TerminalExtract.Opening st) : Bool :=
  (List.range 12).map (fun i => (o.table i).val) == [0,1,12,2,11,0,1,2,0,0,0,0]

#guard determinant st == ⟨1,1⟩
#guard inverse (determinant st) == ⟨7,6⟩
#guard (solve? st 7 ⟨7,6⟩).any expected
#guard (autoSolve? st).any expected

-- Invalid half and determinant inverse hints fail independently.
#guard (solve? st 6 ⟨7,6⟩).isNone
#guard (solve? st 7 ⟨1,0⟩).isNone

#guard (autoSolve? {st with images := st.images.tail}).isNone
#guard (autoSolve? {st with partials := st.partials.tail}).isNone
#guard (autoSolve? {st with images := 0 :: st.images}).isNone
#guard (autoSolve? {st with v := st.v + 1}).isNone
#guard (autoSolve? {st with cap := 1}).isNone
-- Change only the last image so its reconstructed first element is 3.
#guard (autoSolve? {st with images := [⟨10,0⟩, ⟨1,4⟩]}).isNone

private def zeroFrame (q : Nat) [NeZero q] (setup : Nat → Fin q) : Statement q :=
  ⟨setup, [0], [0], ⟨0,1,[]⟩, 0, 0⟩

-- The nonzero determinant 5+X has norm zero modulo 13.
private def singular := zeroFrame 13 (fun i => if i = 0 then 5 else 1)

#guard determinant singular == ⟨5,1⟩
#guard scalarNorm (determinant singular) == 0
#guard (autoSolve? singular).isNone
-- Check both the missing half and an invalid Fermat hint for a composite modulus.
#guard (autoSolve? (zeroFrame 2 (fun i => if i = 0 then 1 else 0))).isNone
#guard (autoSolve? (zeroFrame 9 (fun i => if i = 0 then 2 else 0))).isNone

-- Use the pinned fp128 modulus in the dimension-two reference ring.
private def large : Statement Fp128.q :=
  ⟨fun i => if i = 0 then 1 else if i = 1 then 2 else 0,
    [⟨1,2⟩], [0], ⟨0,1,[]⟩, 0, 1⟩

#guard inverse (determinant large) * determinant large == ⟨1,0⟩
#guard (autoSolve? large).any fun o =>
  (List.range 4).map (fun i => (o.table i).val) == [1,0,0,0]

end CryptixTest.CertiAkita.TerminalSolve
