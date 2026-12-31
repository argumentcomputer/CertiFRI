import Cryptix.CertiAkita.Fp128Ext

/-!
# Rational LogUp reduction for the candidate Akita outer AIR

The four-way tree groups consecutive leaves in low-bit-first order.
An odd leaf depth gives a binary gate at the root. The verifier derives
the root numerator from a signed public boundary and the transmitted
denominator, following the transparent Hop 4 convention.

This executable reference computes every node from supplied leaves.
GKR sum-checks and authentication of the underlying trace are separate.
-/

namespace Cryptix.CertiAkita.OuterLogUp

open Fp128

/-- A signed interaction on a tagged bus. Tuple order matters. -/
structure Entry where
  mult : Int
  tag : Nat
  vals : List Ext
  deriving Repr, DecidableEq, Inhabited

def signed : Int → Ext
  | .ofNat n => Ext.embed (Fin.ofNat q n)
  | .negSucc n => -(Ext.embed (Fin.ofNat q (n+1)))

/-- Horner evaluation of tag + β·v₀ + β²·v₁ + ... . -/
def fingerprint (beta : Ext) (tag : Nat) (vals : List Ext) : Ext :=
  Ext.embed (Fin.ofNat q tag) + beta * vals.foldr (fun v acc => v + beta * acc) 0

structure Node where
  num : Ext
  den : Ext
  deriving Repr, DecidableEq, Inhabited

/-- Padding contributes zero with denominator one. -/
def emptyLeaf : Node := ⟨0,1⟩

def leaf (alpha beta : Ext) (e : Entry) : Node :=
  ⟨signed e.mult, alpha - fingerprint beta e.tag e.vals⟩

@[inline] def binary (a b : Node) : Node :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

@[inline] def quad (a b c d : Node) : Node :=
  binary (binary a b) (binary c d)

/-- Batch the two gate outputs using the public layer challenge. -/
def mix (lam : Ext) (v : Node) : Ext := v.num + lam * v.den

def gate2 (a b : Node) (lam : Ext) : Ext := mix lam (binary a b)
def gate4 (a b c d : Node) (lam : Ext) : Ext := mix lam (quad a b c d)

/-- Each physical leaf may contain several interactions. Empty lists
give the padding leaf. All supplied denominators enter the product. -/
def group (alpha beta : Ext) (entries : List Entry) : Node :=
  entries.foldl (fun acc e => binary acc (leaf alpha beta e)) emptyLeaf

/-- Pattern matching keeps the integer order instance and its indexed
proof constructors outside the compiled verifier's closure. -/
def activeWeight : Int → Bool
  | .ofNat 0 => false
  | _ => true

theorem activeWeight_eq (m : Int) : activeWeight m = (m != 0) := by
  apply Bool.eq_iff_iff.mpr
  cases m with
  | ofNat n => cases n <;> rw [activeWeight] <;> simp <;> omega
  | negSucc n => simp [activeWeight]

/-- Hop 4 omits public entries with zero integer multiplicity. Use
one inversion after combining all remaining terms. -/
def publicRat? (alpha beta : Ext) (entries : List Entry) : Option Ext :=
  let r := group alpha beta (entries.filter (fun e => activeWeight e.mult))
  if r.den = 0 then none else some (r.num / r.den)

/-- The single root denominator is the claimed value. -/
def boundary? (alpha beta : Ext) (entries : List Entry) (den : Ext) : Option Node := do
  if den = 0 then return ← none
  let value ← publicRat? alpha beta entries
  return ⟨value * den, den⟩

def checkRoot (alpha beta : Ext) (entries : List Entry) (den : Ext) (actual : Node) : Bool :=
  decide (boundary? alpha beta entries den = some actual)

def child (d : Nat) (i : Fin (2^d)) (j : Fin 4) : Fin (2^(d+2)) :=
  ⟨4*i.val+j.val, by rw [Nat.pow_succ, Nat.pow_succ]; omega⟩

def layer (d : Nat) (xs : Vector Node (2^(d+2))) : Vector Node (2^d) :=
  Vector.ofFn fun i =>
    quad (xs.get (child d i 0)) (xs.get (child d i 1))
      (xs.get (child d i 2)) (xs.get (child d i 3))

/-- Each array holds the children of one layer. The first array feeds
the root, the final array is the original leaf table. -/
structure Tree where
  root : Node
  children : Array (Array Node)
  deriving Repr, DecidableEq

/-- Reduce the two lowest remaining index bits in each four-way
layer. An unpaired bit is consumed last at a binary root. -/
def build : (bits : Nat) → Vector Node (2^bits) → Tree
  | 0, xs => ⟨xs[0], #[]⟩
  | 1, xs => ⟨binary xs[0] xs[1], #[xs.toArray]⟩
  | d+2, xs =>
    let t := build d (layer d xs)
    ⟨t.root, t.children.push xs.toArray⟩

def layerWidths : Nat → List Nat
  | 0 => []
  | 1 => [2]
  | d+2 => layerWidths d ++ [2^(d+2)]

theorem build_widths (bits : Nat) (xs : Vector Node (2^bits)) :
    (build bits xs).children.toList.map Array.size = layerWidths bits := by
  induction bits, xs using build.induct with
  | case1 xs => simp [build, layerWidths]
  | case2 xs => simp [build, layerWidths]
  | case3 d xs ih => simp [build, layerWidths, ih]

theorem layerCount (bits : Nat) : (layerWidths bits).length = (bits+1)/2 := by
  induction bits using layerWidths.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 d ih =>
    rw [layerWidths, List.length_append, ih, List.length_singleton]
    omega

/-- The verifier configuration fixes `bits`. For the four-bank layout
use the original row arity plus two, with 16 consecutive slots per
macro-row. An empty group must be supplied explicitly for each padding
slot. Never drop excess leaves or synthesize missing ones. -/
def prove? (alpha beta : Ext) (bits : Nat) (groups : Array (List Entry)) : Option Tree :=
  if h : groups.size = 2^bits then
    let leaves : Vector Node (2^bits) := ⟨groups.map (group alpha beta), by simp [h]⟩
    let t := build bits leaves
    if t.root.den = 0 then none else some t
  else none

/-- Reference check against the full table. Only a denominator is
supplied as the claim. The public entries come from the caller. -/
def verify (alpha beta : Ext) (bits : Nat) (groups : Array (List Entry))
    (publicEntries : List Entry) (den : Ext) : Bool :=
  (prove? alpha beta bits groups).any (fun t => checkRoot alpha beta publicEntries den t.root)

end Cryptix.CertiAkita.OuterLogUp
