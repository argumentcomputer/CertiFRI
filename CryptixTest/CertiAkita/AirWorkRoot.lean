import Cryptix.CertiAkita.AirWorkRoot
import Lean

/-!
# Linked frame fixture

The reference point is derived from the new prefix. Substituting the
old D image fails even though the grid and commitment have not changed.
The native check additionally recomputes the full Akita commitment.
-/

namespace CryptixTest.CertiAkita.AirWorkRoot

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.Fp128

private def replay (dir : System.FilePath) : IO Unit := do
  let frame ← IO.FS.readBinFile (dir / "air_work_root.bin")
  let pre ← IO.FS.readBinFile (dir / "air_work.bin")
  let original ← IO.FS.readBinFile (dir / "air_public.bin")
  let prior ← IO.FS.readBinFile (dir / "quadratic_root.bin")
  unless frame.size == 44620 && WorkRoot.pre frame == pre &&
      (WorkRoot.payload frame).size == 512 do
    throw (IO.userError "root framing")
  let some req := Work.request? 9 Example.context Example.commitment pre
    | throw (IO.userError "invalid AIR request")
  let some r := QuadraticRoot.Point.ofCoords? req.point | throw (IO.userError "point arity")
  let some s := setup? seed | throw (IO.userError "setup failed")
  let g := grid Example.rows
  unless Disclosure.recover? (WorkRoot.core frame) == some g &&
      WorkRoot.core frame == (pre ++ Disclosure.openingBytes original) &&
      WorkRoot.pack s g pre r == frame && WorkRoot.payload frame != prior do
    throw (IO.userError "unexpected quadratic opening")
  if WorkRoot.verify (frame.push 0) ||
      WorkRoot.verify (frame.extract 0 (frame.size-1)) ||
      WorkRoot.verify (WorkRoot.core frame) || WorkRoot.verify original then
    throw (IO.userError "incorrect frame length accepted")

run_cmd do
  let some dir := (System.FilePath.mk (← readThe Lean.Elab.Command.Context).fileName).parent
    | throwError "missing fixture directory"
  replay (dir / "vectors")

end CryptixTest.CertiAkita.AirWorkRoot
