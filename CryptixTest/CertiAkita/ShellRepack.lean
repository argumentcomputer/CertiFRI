import Cryptix.CertiAkita.ShellRepack
import Lean

/-!
# Public shell transition controls

The slot-zero challenge has 64 leading positive units in dimension
256. Multiplying it by a constant with radix-2³² digits 3, 7, 5, 1
gives a simple check of the entire flattened result. The negative
input exercises the signed digit branch. Both nonzero and zero coefficient
positions are checked independently of the transition generator.
-/

namespace CryptixTest.CertiAkita.ShellRepackCases

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128
open Cryptix.CertiAkita.Shallow Cryptix.CertiAkita.Shallow.ShellRepack
open ShellMessageMatrix (Batch)
open Cryptix.CertiBlake2b (Digest64)

private def base : Batch .d256 :=
  let x := Fin.ofNat q (3 + 7*2^32 + 5*2^64 + 2^96)
  ⟨1,1,1,by decide,by decide,
    #v[#v[Vector.ofFn (Poly.mono 0 x)]],#v[#v[Vector.ofFn (Poly.mono 0 (-x))]]⟩

private def step : Step := ⟨2^31,4,2,1,1⟩

private def bump {n w d : Nat} (xs : Vector (Vector (Vector F d) w) n) :=
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn fun k =>
    let x := ((xs.get i).get j).get k
    if i.val+1 = n ∧ j.val+1 = w ∧ k.val+1 = d then x+1 else x

private def controls : IO Unit := do
  let ds : UnitShell.Recover.Digests base.count := Vector.replicate _ Digest64.zero
  let some mid := generate? .d512 step base ds
    | throw (IO.userError "first transition failed")
  unless link step base ds mid && mid.lhs != mid.rhs do
    throw (IO.userError "first link or unequal outputs")
  let xs := (stream mid.lhs).toArray
  let ys := (stream mid.rhs).toArray
  unless xs.size == 1024 && ys.size == 1024 do
    throw (IO.userError "coefficient count")
  for k in [0:1024] do
    let v : F := if k%256 < 64 then #[3,7,5,1][k/256]! else 0
    unless xs[k]! == v && ys[k]! == -v do
      throw (IO.userError s!"wrong digit, position or sign at {k}")
  let es : UnitShell.Recover.Digests mid.count :=
    Vector.ofFn fun i => {Digest64.zero with w0 := i.val.toUInt64}
  let some last := generate? .d1024 step mid es
    | throw (IO.userError "second transition failed")
  unless link step mid es last do throw (IO.userError "second link")
  let ignored := Vector.replicate base.count {Digest64.zero with w7 := 1}
  let changed := Vector.replicate base.count {Digest64.zero with w0 := 1}
  unless link step base ignored mid do throw (IO.userError "unused digest bits affected link")
  if link step base changed mid || link step base ds {mid with lhs := bump mid.lhs} ||
      link step base ds {mid with rhs := bump mid.rhs} then
    throw (IO.userError "changed challenge or final digit accepted")
  let other := {step with count := 1, stride := 2}
  let some moved := generate? .d512 other base ds
    | throw (IO.userError "changed stride rejected")
  unless link other base ds moved && (stream moved.lhs).toArray == xs &&
      (stream moved.rhs).toArray == ys do
    throw (IO.userError "nonunit stride changed the stream")
  if link step base ds moved || link other base ds mid then
    throw (IO.userError "same-size layout substitution accepted")
  for bad in [{step with radius := 0},{step with radius := q},
      {step with radius := 512},{step with depth := 0},{step with stride := 0},
      {step with count := 0},{step with count := 2^64+1},{step with width := 2}] do
    if link bad base ds mid || (generate? .d512 bad base ds).isSome then
      throw (IO.userError "invalid alphabet or shape accepted")
  unless (Step.mk 1 128 1 1 1).check && !(Step.mk 1 127 1 1 1).check &&
      (Step.mk 512 13 1 1 1).check do
    throw (IO.userError "gadget coverage boundary")
  let same := {base with rhs := base.lhs}
  let some equal := generate? .d512 step same ds
    | throw (IO.userError "equal-input transition failed")
  unless link step same ds equal && equal.lhs == equal.rhs do
    throw (IO.userError "equality not preserved")
  let empty : Batch .d256 := ⟨0,1,0,by decide,by decide,#v[],#v[]⟩
  let blank := {step with width := 0}
  let some zero := generate? .d2048 blank empty (Vector.replicate _ .zero)
    | throw (IO.userError "empty transition failed")
  unless link blank empty (Vector.replicate _ .zero) zero && zero.lhs == zero.rhs do
    throw (IO.userError "empty streams")

run_cmd controls

end CryptixTest.CertiAkita.ShellRepackCases
