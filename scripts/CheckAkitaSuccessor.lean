import Cryptix.CertiAkita.QuadSuccessorCommit
import Cryptix.CertiAkita.QuadSetup

/-!
# Full-size private vector reader regression

Run separately from the small guards. This allocates one actual
p275 input per profile. The sentinel vectors test layout and ranges
only and are unrelated to any private statement.
-/

set_option autoImplicit false
open Cryptix.CertiAkita.QuadSuccessor
open Cryptix.CertiAkita.QuadField (F)
open Cryptix.CertiAkita.QuadRoot (Profile)

private def exercise (a : Profile) (z e t len : Nat) : IO Unit := do
  let mut v : Array F := Array.replicate len 0
  v := v.set! 0 (-32768)
  v := v.set! (z-1) 32767
  v := v.set! z (-5)
  v := v.set! (e-1) 7
  v := v.set! e 9
  v := v.set! (t-1) (-11)
  v := v.set! t (-1)
  v := v.set! (t+65535) (-1)
  v := v.set! (t+65536) (-1)
  v := v.set! (len-1) (-1)
  let some x := read? a v | throw (IO.userError "reader rejected valid alphabet")
  have pos : 0 < a.width := by cases a <;> decide
  unless x.response ⟨0,by omega⟩ 0 == -32768 &&
      x.response ⟨3*(8*a.width)-1,by omega⟩ 1023 == 32767 &&
      x.opening.main ⟨0,by omega⟩ 0 == -5 &&
      x.opening.main ⟨8*(2*a.width)-1,by omega⟩ 255 == 7 &&
      x.source.main ⟨0,by omega⟩ 0 == 9 &&
      x.source.main ⟨8*(4*a.width)-1,by omega⟩ 255 == -11 &&
      x.source.first 0 0 == -1 && x.source.first 1023 31 == 0 &&
      x.opening.first 0 0 == 0 && x.opening.first 1023 31 == -1 &&
      x.source.second 0 0 == -1 && x.source.second 255 15 == 0 &&
      x.opening.second 0 0 == 0 && x.opening.second 255 15 == -1 do
    throw (IO.userError "incorrect successor offset")
  unless (read? a (v.set! (t-1) 32768)).isNone &&
      (read? a (v.set! t 1)).isNone &&
      (read? a (v.set! (len-1) (-2))).isNone &&
      (read? a (v.push 0)).isNone && (read? a v.pop).isNone do
    throw (IO.userError "invalid digit or wrong active length accepted")
  IO.println s!"{len} entries passed all seven segment checks and five rejection controls"

-- The same two-block input is used by the Rust identity-gadget test.
-- The second block ends partway through its first polynomial.
private def checkCommitment : IO Unit := do
  let some s := Cryptix.CertiAkita.QuadSetup.derive? 32768 | throw (IO.userError "setup")
  let choices : Array F := #[0,32767,-32768,-1,1,246,-3,-32767]
  let v := Array.ofFn fun i : Fin 2305 => choices[i.val%8]!
  let mat := Cryptix.CertiAkita.QuadCompress.matrix s 1024 2
  let rows := Vector.ofFn fun b : Fin 2 =>
    Cryptix.CertiAkita.Poly.Packed.row (mat 0) (load v (b.val*2048))
  let inner := rows.flatten
  let outer := Cryptix.CertiAkita.QuadMatrixCommit.outer s inner.toArray 2
  let payload := Cryptix.CertiAkita.QuadCompress.compress s outer
  let encode := fun {n} (xs : Vector F n) => Cryptix.CertiAkita.QuadProduct.encodeRow xs
  let data := encode inner ++ encode outer ++ encode payload
  let hash := (Cryptix.CertiBlake2b.hash data).toHex
  unless data.size == 37120 && hash ==
      ("37180f99bef351d4b4144e2d9b535edf7e8ebba385d9d6c364e9b4f865cbf7aa" ++
       "67eec4dbc6ded38e7fca673229f6dd4915a16952b1601785cae9c740c7c5cdf1") do
    throw (IO.userError "one-digit commitment mismatch")
  IO.println s!"{data.size} commitment fixture bytes passed"

def main (args : List String) : IO Unit := do
  checkCommitment
  if args == ["--kat"] then return
  unless args.isEmpty do throw (IO.userError "usage CheckAkitaSuccessor [--kat]")
  exercise .nv30 25165824 29360128 37748736 37822464
  exercise .nv32 50331648 58720256 75497472 75571200
