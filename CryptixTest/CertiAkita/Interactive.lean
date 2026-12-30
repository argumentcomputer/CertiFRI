import Cryptix.CertiAkita.Claim

/-!
# CertiAkita interactive known-answer tests

`vectors/reference.py` computes this small example independently over
the integers modulo 13. It assembles the public matrix explicitly and
interpolates the round polynomials from evaluations. These fixed coins
exercise one fold and the full-disclosure terminal.
-/

namespace CryptixTest.CertiAkita.Interactive

open Cryptix.CertiAkita

-- Rust quickstart.rs uses the table i+1 and the point j+2 in the fp128 field.
-- The low-bit-first MLE is 1 + 14 * 2^14.
private abbrev fp128 := 0xffffffffffffffffffffffff95dc7fe1

#guard mle ((List.range 14).map fun j => Fin.ofNat fp128 (j+2))
  (fun i => Fin.ofNat fp128 (i+1)) == 229377

private def p : Params 13 := ⟨fun i => Fin.ofNat 13 (i*i+2*i+3), 1, 2, 4, 4⟩
private def f (i : Nat) := Fin.ofNat 13 (i+1)
private def r : Point 13 := ⟨2, 3, [4]⟩
private def challenge (i : Nat) : R 13 :=
  match i % 4 with
  | 0 => ⟨1,0⟩
  | 1 => ⟨0,1⟩
  | 2 => ⟨-1,0⟩
  | _ => ⟨0,-1⟩
private def coins : Coins 13 :=
  ⟨challenge, 3, [2,3,4,5,6,7,8], [2,4,6,8], [6,2,4,8,11,3,9], 6, 8,
    ⟨3,6,[10,4,2,5,12]⟩, challenge⟩

-- The fixed-tape consistency theorem applies to every proof in this fixture.
example (π : Proof 13) (a b : Fin 13) (cm : R 13)
    (ha : p.verify cm r a coins π = true) (hb : p.verify cm r b coins π = true) : a = b :=
  p.value_unique (by decide) cm r a b coins π (by unfold Params.Regular; decide) ha hb

#guard (⟨0,1⟩ : R 13) * ⟨0,1⟩ == ⟨12,0⟩
#guard (List.range 13).all fun i =>
  let x := Fin.ofNat 13 i
  Gadget.decode 4 2 (Gadget.base4 2 x) == x && Gadget.decode 2 4 (Gadget.binary 4 x) == x

private def cm : R 13 := ⟨0,2⟩

#guard p.commit f == cm
#guard p.opening f r == ⟨0,3⟩
#guard Params.value f r == 12
#guard (List.range 8).map (p.quotient f r challenge) == [12,0,4,3,2,1,12,12]

-- Z, E, T, ordinary quotients, then both compression layers with quotients.
#guard (List.range 20).map (p.values f r challenge) ==
  [⟨0,12⟩, ⟨2,2⟩, ⟨0,11⟩, ⟨2,0⟩, ⟨7,8⟩, ⟨11,12⟩, ⟨7,12⟩, ⟨4,6⟩,
   ⟨12,0⟩, ⟨0,0⟩, ⟨4,0⟩, ⟨3,0⟩, ⟨4,10⟩, ⟨4,9⟩, ⟨2,0⟩, ⟨1,0⟩,
   ⟨9,5⟩, ⟨10,5⟩, ⟨12,0⟩, ⟨12,0⟩]

private def live : List (Fin 13) :=
  [ 0,12, 0, 0,11,11, 1, 1, 0,11, 0, 0,11, 0, 1, 0,
   11,12,12,12,11,12, 0, 0,11,12,12, 0, 0, 1, 1,11,
   12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,12, 0, 1, 0,
   12,12, 0,12, 0, 0,12, 0,12, 0, 0, 0, 0,12,12, 0,
   11, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0,12, 0, 0,12,
   12, 0,12, 0, 0, 0, 0,12,12, 0, 0, 0,12, 0, 0, 0]

#guard p.layout.size == 96 && p.tail == 5
#guard (List.range 128).map (p.witness f r challenge) == live ++ List.replicate 32 0
#guard (List.range 128).filter p.layout.binary == List.range' 48 16 ++ List.range' 72 16
#guard (List.range 9).map (fun i => p.row r challenge 3 i (p.witness f r challenge)) ==
  [0,0,0,0,0,0,6,9,12]

private def expected : Proof 13 where
  opening := ⟨0,3⟩
  images :=
    [⟨6,10⟩, ⟨12,11⟩, ⟨12,7⟩, ⟨5,6⟩, ⟨7,8⟩, ⟨0,11⟩, ⟨2,6⟩, ⟨2,12⟩,
     ⟨10,7⟩, ⟨0,0⟩, ⟨11,5⟩, ⟨8,12⟩, ⟨8,6⟩, ⟨2,8⟩, ⟨10,7⟩, ⟨8,5⟩,
     ⟨5,6⟩, ⟨3,6⟩, ⟨0,0⟩, ⟨2,9⟩, ⟨12,2⟩, ⟨5,2⟩, ⟨10,7⟩, ⟨10,7⟩] ++ List.replicate 8 0
  range := [⟨11,2⟩, ⟨5,5⟩, ⟨10,0⟩, ⟨10,9⟩, ⟨2,9⟩, ⟨10,0⟩, ⟨5,10⟩]
  sClaim := 11
  fused := [⟨0,1,8⟩, ⟨5,11,7⟩, ⟨9,5,3⟩, ⟨1,10,8⟩, ⟨11,5,5⟩, ⟨0,1,9⟩, ⟨0,6,7⟩]
  wClaim := 9
  terminal := {
    partials :=
      [⟨0,5⟩, ⟨3,3⟩, ⟨0,10⟩, ⟨3,0⟩, ⟨4,12⟩, ⟨10,5⟩, ⟨4,5⟩, ⟨6,9⟩,
       ⟨5,0⟩, ⟨0,0⟩, ⟨6,0⟩, ⟨11,0⟩, ⟨5,12⟩, ⟨7,0⟩, ⟨5,0⟩, ⟨7,5⟩,
       ⟨3,0⟩, ⟨8,0⟩, ⟨0,0⟩, ⟨5,7⟩, ⟨12,0⟩, ⟨0,7⟩, ⟨5,0⟩, ⟨5,0⟩] ++ List.replicate 8 0
    z0 := ⟨0,2⟩
    z1 := ⟨9,9⟩ }

#guard mle coins.finalPoint.coords (p.columns r coins) == 7
#guard mle coins.finalPoint.coords (p.weights coins) == 8
#guard p.prove f r coins == expected
#guard p.verify cm r 12 coins expected

-- Single changes to the statement, geometry or verifier draws.
#guard !(p.verify ⟨1,2⟩ r 12 coins expected)
#guard !(p.verify cm r 11 coins expected)
#guard !(p.verify cm { r with pos := 4 } 12 coins expected)
#guard !({ p with n := 1 }.verify cm r 12 coins expected)
#guard !(p.verify cm r 12 { coins with tau1 := coins.tau1.tail } expected)
#guard !(p.verify cm r 12 { coins with zetaBin := 0 } expected)

private def accepts (π : Proof 13) := p.verify cm r 12 coins π

-- Check each reduction and the exact round counts.
#guard !(accepts { expected with opening := ⟨1,3⟩ })
#guard !(accepts { expected with range := ⟨12,2⟩ :: expected.range.tail })
#guard !(accepts { expected with range := expected.range.tail })
#guard !(accepts { expected with sClaim := 10 })
#guard !(accepts { expected with fused := ⟨1,1,8⟩ :: expected.fused.tail })
#guard !(accepts { expected with fused := expected.fused ++ [⟨0,0,0⟩] })
#guard !(accepts { expected with wClaim := 10 })

-- Terminal checks, including a coefficient exactly at the scheduled cap.
#guard !({ p with cap := 3 }.verify cm r 12 coins expected)
#guard !(accepts { expected with images := ⟨7,10⟩ :: expected.images.tail })
#guard !(accepts { expected with images := expected.images.dropLast })
#guard !(accepts { expected with terminal.partials := ⟨1,5⟩ :: expected.terminal.partials.tail })
#guard !(accepts { expected with terminal.partials := expected.terminal.partials ++ [0] })
#guard !(accepts { expected with terminal.z0 := ⟨1,2⟩ })

end CryptixTest.CertiAkita.Interactive
