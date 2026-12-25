import Cryptix.CertiFRI.Stark.Admissible

/-!
# Checks on the public statement of a batch and on the lookups of a key

Lookup balance in the field identifies two messages with the same fingerprint
polynomial, and an unbounded multiplicity can stand for any integer. Turning
it into balance of the messages over the integers needs checks of two kinds:

* on the key: every lookup sends on a channel, a tag given by a constant first
  argument, whose messages all have one arity; the lookups whose multiplicity
  a syntactic analysis bounds are the senders, with a weight; and the total
  weight the senders of a batch within the bounds can carry is below the
  characteristic;
* on the public statement: every claim and every message of the batch is on a
  channel of the key, with its arity, and every message is pushed (`1`) or
  pulled (`-1`) once.

This file computes them as `Bool`s. What they give is proved in
`Proofs/CryptixProofs/CertiFRI/Exec/Stark/BalancePinnedBatch.lean`.

## Contents

* `bound₂`, `nodeWeight`, `sweepWeight`: an analysis of the graph of a circuit
  that bounds the absolute value of a node as an integer, from bounds for the
  constants and the columns taken to be boolean.
* `boolZeroCols`: the columns some zero of a circuit forces to be boolean, by
  the shapes `c * (c - 1)`, `(c - 1) * c` and `c * c - c` (`boolColOf`).
* `unitWeight`: the constants `0`, `1` and `-1` with their weights.
* `lookupWeight`, `circuitWeight`, `keyWeight`: the weight of a lookup, the
  largest weight of a lookup of a circuit, and the largest over the circuits
  of a key.
* `tagArityOk`, `chansOk`, `lookupArityOk`, `circuitArityOk`,
  `systemArityOk`, `argsArityOk`, `preambleArityOk`: the arity checks of a
  list of channels on a system and on the claims and messages of a preamble.
* `keyChans`: the channels a key declares through its lookups.
* `statementOk`: the check on the claims and messages of a batch.
  `preambleClaims`: the claims of all shards of a preamble.
* `balanceKeyOk`: the check on a key, for size bounds and a characteristic.
-/

namespace Cryptix.CertiFRI.Stark.Model

open Cryptix.CertiFRI.Stark

variable {F D : Type}

/-! ## The weight analysis -/

section Weight

/-- Two optional bounds combined by `f`, when both are known. -/
def bound₂ (f : Nat → Nat → Nat) : Option Nat → Option Nat → Option Nat
  | some x, some y => some (f x y)
  | _, _ => none

/-- A bound on the absolute value of a node as an integer, given bounds `buf`
for the nodes before it: `cw c` for a constant `c`, `1` for a column of
`boolCol`, the sum of the bounds for a sum or a difference, their product for
a product, the bound of the operand for a negation. Nothing is known about
the other nodes, or about a reference to a node with no known bound. -/
def nodeWeight (cw : F → Option Nat) (boolCol : ColRef → Bool) (buf : Array (Option Nat)) :
    Node F → Option Nat
  | .const c => cw c
  | .var col => if boolCol col then some 1 else none
  | .add a b => bound₂ (· + ·) (buf.getD a none) (buf.getD b none)
  | .sub a b => bound₂ (· + ·) (buf.getD a none) (buf.getD b none)
  | .mul a b => bound₂ (· * ·) (buf.getD a none) (buf.getD b none)
  | .neg a => buf.getD a none
  | .pub _ => none
  | .isFirstRow => none
  | .isLastRow => none
  | .isTransition => none

/-- The bounds of all nodes, first to last, as `sweep` computes their values. -/
def sweepWeight (cw : F → Option Nat) (boolCol : ColRef → Bool) (nodes : Array (Node F)) :
    Array (Option Nat) :=
  nodes.foldl (fun buf node => buf.push (nodeWeight cw boolCol buf node)) #[]

end Weight

/-! ## Boolean columns -/

section Shapes

/-- The column of the node `i` when it is a column of the main or fixed
trace. -/
def varColAt (nodes : Array (Node F)) (i : Nat) : Option ColRef :=
  match nodes[i]? with
  | some (.var col) => if col.source = .stage2 then none else some col
  | _ => none

/-- The node `j` is a constant that `isOne` recognises. -/
def oneAt (isOne : F → Bool) (nodes : Array (Node F)) (j : Nat) : Bool :=
  match nodes[j]? with
  | some (.const c) => isOne c
  | _ => false

/-- The column `c` when the node `y` is `c - 1`, over nodes before it. -/
def minusOneCol (isOne : F → Bool) (nodes : Array (Node F)) (y : Nat) : Option ColRef :=
  match nodes[y]? with
  | some (.sub i j) => if i < y ∧ j < y ∧ oneAt isOne nodes j = true then varColAt nodes i else none
  | _ => none

/-- The column `c` when the node `x` is `c` and the node `y` is `c - 1`. -/
def pairCol (isOne : F → Bool) (nodes : Array (Node F)) (x y : Nat) : Option ColRef :=
  match varColAt nodes x, minusOneCol isOne nodes y with
  | some c, some c' => if c = c' then some c else none
  | _, _ => none

/-- The column `c` when the node `m` is `c * c`, over nodes before it. -/
def squareCol (nodes : Array (Node F)) (m : Nat) : Option ColRef :=
  match nodes[m]? with
  | some (.mul a b) =>
    if a < m ∧ b < m then
      match varColAt nodes a, varColAt nodes b with
      | some c, some c' => if c = c' then some c else none
      | _, _ => none
    else none
  | _ => none

/-- The column the node `z` forces to be boolean when it vanishes: `c` when the
node is `c * (c - 1)`, `(c - 1) * c` or `c * c - c`, over nodes before it. -/
def boolColOf (isOne : F → Bool) (nodes : Array (Node F)) (z : Nat) : Option ColRef :=
  match nodes[z]? with
  | some (.mul a b) =>
    if a < z ∧ b < z then
      match pairCol isOne nodes a b with
      | some c => some c
      | none => pairCol isOne nodes b a
    else none
  | some (.sub m k) =>
    if m < z ∧ k < z then
      match squareCol nodes m, varColAt nodes k with
      | some c, some c' => if c = c' then some c else none
      | _, _ => none
    else none
  | _ => none

/-- The columns some zero of the graph forces to be boolean. -/
def boolZeroCols (isOne : F → Bool) (g : Graph F) (col : ColRef) : Bool :=
  g.zeros.any fun z => decide (boolColOf isOne g.nodes z = some col)

end Shapes

/-! ## The weights of a key -/

section KeyWeight

variable [FieldOps F]

/-- The weights of the constants `0`, `1` and `-1`: `0`, `1` and `1`. -/
def unitWeight (c : F) : Option Nat :=
  if c == 0 then some 0 else if c == 1 then some 1 else if c == -1 then some 1 else none

/-- The weight of each lookup of the circuit: the bound of the analysis on its
multiplicity, with the constants of `unitWeight` and the columns that the
zeros of the circuit force boolean; nothing when there is no bound. -/
def lookupWeights (c : Circuit F) : Array (Option Nat) :=
  let ws := sweepWeight unitWeight (boolZeroCols (· == 1) c.graph) c.graph.nodes
  c.graph.lookups.map fun l => ws.getD l.multiplicity none

/-- The largest weight of a lookup of the circuit that has one. -/
def circuitWeight (c : Circuit F) : Nat :=
  (lookupWeights c).foldl (fun acc w => max acc (w.getD 0)) 0

/-- The largest weight of a lookup of a circuit of the key that has one: the
weight of a sender. -/
def keyWeight (sys : System F D) : Nat :=
  sys.circuits.foldl (fun acc c => max acc (circuitWeight c)) 0

end KeyWeight

/-! ## Channels with a fixed arity -/

section Checks

variable [BEq F]

/-- The tag `t` is declared with arity `n`. -/
def tagArityOk (chans : List (F × Nat)) (t : F) (n : Nat) : Bool :=
  chans.any fun c => (c.1 == t) && (c.2 == n)

/-- The tags of the channels are pairwise distinct. -/
def chansOk : List (F × Nat) → Bool
  | [] => true
  | c :: cs => cs.all (fun c' => !(c.1 == c'.1)) && chansOk cs

/-- The first argument of the lookup is a constant node that is a declared
tag, with the arity of the lookup. -/
def lookupArityOk (chans : List (F × Nat)) (nodes : Array (Node F)) (l : Lookup) : Bool :=
  match l.args[0]? with
  | some a =>
    match nodes[a]? with
    | some (Node.const t) => tagArityOk chans t l.args.size
    | _ => false
  | none => false

/-- Every lookup of the circuit passes `lookupArityOk`. -/
def circuitArityOk (chans : List (F × Nat)) (c : Circuit F) : Bool :=
  c.graph.lookups.all (lookupArityOk chans c.graph.nodes)

/-- The tags are distinct and every lookup of every circuit passes
`lookupArityOk`. -/
def systemArityOk (chans : List (F × Nat)) (sys : System F D) : Bool :=
  chansOk chans && sys.circuits.all (circuitArityOk chans)

/-- The first argument of a claim or a message is a declared tag, with its
arity. -/
def argsArityOk (chans : List (F × Nat)) (args : Array F) : Bool :=
  match args[0]? with
  | some t => tagArityOk chans t args.size
  | none => false

/-- Every public claim and every message of the preamble passes
`argsArityOk`. -/
def preambleArityOk (chans : List (F × Nat)) (pre : BatchPreamble F D) : Bool :=
  pre.headers.all (fun h => h.claims.all (argsArityOk chans)) &&
    pre.messages.all fun m => argsArityOk chans m.args

/-- The channel of a lookup: its first argument when that is a constant node,
with the number of its arguments. -/
def lookupChan (nodes : Array (Node F)) (l : Lookup) : Option (F × Nat) :=
  match l.args[0]? with
  | some a =>
    match nodes[a]? with
    | some (Node.const t) => some (t, l.args.size)
    | _ => none
  | none => none

/-- Adds a channel to a list of channels, unless it is in it. -/
def addChan (chans : List (F × Nat)) (c : F × Nat) : List (F × Nat) :=
  if tagArityOk chans c.1 c.2 then chans else chans ++ [c]

/-- **The channels of a key**: the tag and the arity of every lookup whose
first argument is a constant node, each once. A tag used with two arities
gives two channels with the same tag, which `chansOk` rejects. -/
def keyChans (sys : System F D) : List (F × Nat) :=
  sys.circuits.foldl (fun acc c =>
    c.graph.lookups.foldl (fun acc l =>
      match lookupChan c.graph.nodes l with
      | some ch => addChan acc ch
      | none => acc) acc) []

end Checks

/-! ## The checks -/

section Statement

variable [FieldOps F]

/-- The public claims of all shards of a preamble, shard after shard. -/
def preambleClaims (pre : BatchPreamble F D) : Array (Array F) :=
  pre.headers.flatMap ShardHeader.claims

/-- **The check on the public statement of a batch**: every claim and every
message is on a channel of the key (`keyChans`) with its arity, and every
message has multiplicity `1` (pushed) or `-1` (pulled). -/
def statementOk (sys : System F D) (claims : Array (Array F))
    (messages : Array (BatchMessage F)) : Bool :=
  let chans := keyChans sys
  claims.all (argsArityOk chans) &&
    messages.all fun m =>
      argsArityOk chans m.args && (m.multiplicity == 1 || m.multiplicity == -1)

/-- **The check on a key for integer lookup balance**, for size bounds `B` and
a field of characteristic `p`: every lookup sends on a channel of the key with
its arity (`systemArityOk` of `keyChans`), and the senders of a batch within
the bounds carry a total weight below `p`: at most `B.shards * B.claims`
claims of weight one, at most `B.lookupRows` lookup messages of the traces,
each of weight at most `keyWeight`, and at most `B.messages` messages of
weight one. -/
def balanceKeyOk (p : Nat) (B : BatchBounds) (sys : System F D) : Bool :=
  systemArityOk (keyChans sys) sys &&
    decide (B.shards * B.claims + B.lookupRows * keyWeight sys + B.messages < p)

end Statement

end Cryptix.CertiFRI.Stark.Model
