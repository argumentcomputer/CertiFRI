import Cryptix.CertiAkita.LinkWire

/-!
# Public factors for the linked AIR opening

The low point coordinates index the first axis. The second axis puts
the remaining point coordinates inside each of the 20 column blocks
and pads the unused blocks with zeros. The point and targets come from
the transparent AIR checker. The caller must parse the transcript
against the same statement, AIR bytes and commitment root.

The signed diagonals have already incorporated X⁵ = 3. Evaluating the
five rows at two must give four times the mixed opening in the quintic
field before the public factors are used by the link sum-check.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.LinkAxis

open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5)
open Cryptix.CertiWHIR (buildEqTable powersExt5)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkWire (Transcript componentCount momentCount momentBound)

structure Axes where
  a : Array GoldilocksExt5
  b : Array GoldilocksExt5
  deriving DecidableEq

def nv? : Nat → Option Nat
  | 24 => some 30
  | 27 => some 32
  | _ => none

def signed : Int → Goldilocks
  | .ofNat n => Goldilocks.ofNat n
  | .negSucc n => (Goldilocks.ofNat (n+1)).neg

/-- Little-endian polynomial coefficients, reduced at each doubling. -/
def atTwo (xs : Array Int) (start : Nat) : Nat → Goldilocks
  | 0 => Goldilocks.zero
  | n+1 =>
    let tail := atTwo xs (start+1) n
    (tail.add tail).add (signed (xs.getD start 0))

def momentValue (xs : Array Int) : GoldilocksExt5 :=
  let component := fun k => atTwo xs (k*momentCount) momentCount
  ⟨component 0,component 1,component 2,component 3,component 4⟩

def powers (t : Transcript) := powersExt5 (GoldilocksExt5.ofBasis t.gold) 20

def mixed (targets weights : Array GoldilocksExt5) : GoldilocksExt5 :=
  (List.range 20).foldl (fun acc i =>
    acc.add ((targets.getD i GoldilocksExt5.zero).mul (weights.getD i GoldilocksExt5.zero)))
    GoldilocksExt5.zero

def fourTarget (targets weights : Array GoldilocksExt5) : GoldilocksExt5 :=
  let y := mixed targets weights
  ((y.add y).add y).add y

/-- The remaining Boolean row bits vary faster than the column number. -/
def right (hi weights : Array GoldilocksExt5) (j : Nat) : GoldilocksExt5 :=
  let col := j / hi.size
  if col < 20 then
    (hi.getD (j % hi.size) GoldilocksExt5.zero).mul (weights.getD col GoldilocksExt5.zero)
  else GoldilocksExt5.zero

def factors (k : Nat) (point weights : Array GoldilocksExt5) : Axes :=
  let a := buildEqTable (point.extract 0 k)
  let hi := buildEqTable (point.extract k point.size)
  ⟨a,Array.ofFn (n := 2^k) fun j => right hi weights j.val⟩

def shape (t : Transcript) (o : OuterAirTransparentResult) : Bool :=
  decide (nv? o.zWhir.size = some t.nv ∧ t.nonce < 16 ∧
    t.gold.size = componentCount ∧ o.targets.size = 20 ∧
    t.moments.size = componentCount*momentCount) &&
    t.moments.all (fun x => decide (x.natAbs ≤ momentBound))

def axes? (t : Transcript) (o : OuterAirTransparentResult) : Option Axes :=
  if shape t o then
    let weights := powers t
    if momentValue t.moments = fourTarget o.targets weights then
      some (factors (t.nv / 2) o.zWhir weights)
    else none
  else none

theorem axes_iff (t : Transcript) (o : OuterAirTransparentResult) (axes : Axes) :
    axes? t o = some axes ↔ shape t o = true ∧
      momentValue t.moments = fourTarget o.targets (powers t) ∧
      factors (t.nv / 2) o.zWhir (powers t) = axes := by
  by_cases ok : shape t o = true
  · by_cases eq : momentValue t.moments = fourTarget o.targets (powers t) <;>
      simp [axes?,ok,eq]
  · simp [axes?,ok]

end Cryptix.CertiAkita.LinkAxis
