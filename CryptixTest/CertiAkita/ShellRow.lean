import Cryptix.CertiAkita.ShellRow
import Lean

/-!
# Native two-lane row at each signed shell dimension

Use the terminal level of a one-fold plan. With input polynomials
1 and X, the reference result is coefficientwise addition of the
first challenge and a one-place negacyclic rotation of the second.

The lane-one digest constants were generated with Python hashlib
over struct.pack("<8Q",1,2,D,0,D,1,1,0) followed by 64 zero bytes,
with BLAKE2b personalization "Ix-Akita-Q2-SH01".
-/

namespace CryptixTest.CertiAkita.ShellRow

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128
open Cryptix.CertiAkita.Fp128.UnitShell
open Cryptix.CertiAkita.Shallow
open Cryptix.CertiBlake2b (Digest64)

private def expected : Profile → String
  | .d256 =>
    "68fa760852003abd77fcdc9fd5a8a862420bf80d725da784412122d7f6bfa220f7bccfcd521d4a9c7b8f0d67bb8ede78c780a6f10d829d8e4b5f3837435db5f2"
  | .d512 =>
    "dbed14b8018ed06daea5b3420e2f01267fd2489f9025c79d949de5f1faba466123067746b7f55cb54fae9fdc0749a33ba2d2952cb2b8c66a530e2db15009e0d7"
  | .d1024 =>
    "ed0afab56a2b52adcd787fe4b85a175c962337dd0b123daecae1798b50d05306379326f5a1b974b2bf6e71eb6c8e42847f9c29d9f87a9f7ecebb132ffef520b4"
  | .d2048 =>
    "ac864bf437d72be47f12855c49fda8568d0daf2d02b8b0d43687c1d7677590e029f11b78a84e57c3877741a363b89231d0c274294545dca06bd1433cc6c06366"

private def check (p : Profile) : IO Unit := do
  let plan := Plan.one p p
  let level : Fin plan.levels.length := ⟨1,by change 1 < 2;decide⟩
  let link := Digest64.zero
  let a : Vector F p.d := challenge plan (level,0,link)
  let b : Vector F p.d := challenge plan (level,1,link)
  unless (blake plan (level,1,link)).toHex == expected p && a != b do
    throw (IO.userError s!"shell lane transcript at D={p.d}")
  let input : Fin 2 → Poly q p.d := fun i j => if i.val == j.val then 1 else 0
  let slots : 2 ≤ 2^64 := by decide
  let actual := ShellRow.native plan level link slots input
  let reference : Vector F p.d := Vector.ofFn fun j =>
    a.get j + (if j.val = 0 then -b.toArray[p.d-1]! else b.toArray[j.val-1]!)
  unless actual == reference do
    throw (IO.userError s!"wrong negacyclic row at D={p.d}")
  let empty : Fin 0 → Poly q p.d := fun _ _ => 0
  unless (ShellRow.native plan level link (by decide : 0 ≤ 2^64) empty).all (· == 0) do
    throw (IO.userError s!"empty row at D={p.d}")
  if ShellRow.collision plan level link slots input input then
    throw (IO.userError "equal operands are not a row discrepancy")

run_cmd do
  for p in [Profile.d256,.d512,.d1024,.d2048] do check p

end CryptixTest.CertiAkita.ShellRow
