import Cryptix.CertiAkita.OuterV2Cache
import Cryptix.CertiAkita.OuterV2Prover

/-!
# Reusing partially evaluated child tables

Fold the table once at each successful challenge. Evaluate the remaining
Boolean suffixes on the reduced table, retaining the full point for the
equality polynomial and Fiat–Shamir requests.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2.Cache

open Fp128 OuterLogUp
open Cryptix.CertiBlake2b (Digest64)

def message (l : Layer) (lam : Ext) (table : Array Node) (past : List Ext) :
    OuterRound.Message :=
  let f := fun u => equality l.point (past ++ u) *
    (fastChildren l.fan u (lookup table)).gate lam
  OuterRound.omitLinear (OuterRound.interpolate l.fan.stage.nodes fun r =>
    OuterRound.cube f (l.n-past.length-1) [r])

def loop? (l : Layer) (tries : Nat) (anchor : Digest64) (lam : Ext) :
    Nat → OuterRound.Result → ByteArray → Array Node → Option (OuterRound.Result × ByteArray)
  | 0, prev, before, _ => some (prev,before)
  | j+1, prev, before, table => do
    let m := message l lam table prev.point
    let (packet,next) ← Prover.round? l tries anchor lam prev m
    let r ← next.point.getLast?
    loop? l tries anchor lam j next (before ++ packet) (shrink l.fan table r)

def chain? (l : Layer) (tries : Nat) (anchor : Digest64) (lam : Ext)
    (node : Node) (table : Array Node) : Option (OuterRound.Claim × OuterRound.Result) := do
  let initial := mix lam node
  let (out,proof) ← loop? l tries anchor lam l.n ⟨anchor,[],initial⟩ .empty table
  return (⟨anchor,initial,proof⟩,out)

end Cryptix.CertiAkita.OuterGkr.V2.Cache
