import Cryptix.CertiAkita.OuterChain

/-!
# Reference outer sum-check prover

Enumerate the remaining Boolean cube for each interpolation node.
This is an independent small-table reference. A large-table prover
should reuse folded evaluations between rounds.
-/

namespace Cryptix.CertiAkita.OuterRound

open Fp128 Cryptix.CertiBlake2b

def cube (f : List Ext → Ext) : Nat → List Ext → Ext
  | 0, xs => f xs
  | n+1, xs => cube f n (xs ++ [0]) + cube f n (xs ++ [1])

/-- Coefficients of b + (X - x) p in increasing order. -/
def bump (x b : Ext) : List Ext → List Ext
  | [] => [b]
  | a :: as => (b - x*a) :: bump x a as

def interpolate : List Ext → (Ext → Ext) → List Ext
  | [], _ => []
  | x :: xs, f =>
    let b := f x
    bump x b (interpolate xs fun t => (f t - b) / (t - x))

def Stage.nodes (s : Stage) : List Ext :=
  (List.range (s.degree + 1)).map fun i => Ext.embed (Fin.ofNat q i)

theorem Stage.nodes_nodup (s : Stage) : s.nodes.Nodup := by
  cases s <;> decide +kernel

theorem Stage.nodes_length (s : Stage) : s.nodes.length = s.degree + 1 := by
  simp [nodes]

def omitLinear : List Ext → Message
  | c :: _ :: cs => ⟨c,cs⟩
  | _ => ⟨0,[]⟩

def denseMessage (s : Stage) (n : Nat) (f : List Ext → Ext) (past : List Ext)
    (_claim : Ext) : Message :=
  omitLinear (interpolate s.nodes fun r => cube f (n-past.length-1) (past ++ [r]))

def denseProve? (s : Stage) (n tries : Nat) (anchor : Digest64) (f : List Ext → Ext) :
    Option (Claim × Result) :=
  prove? s n tries anchor (cube f n []) (denseMessage s n f)

end Cryptix.CertiAkita.OuterRound
