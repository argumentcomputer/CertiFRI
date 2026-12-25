import Cryptix.CertiFRI.Stark.Statement

/-!
# Channels given by a constant prefix

A channel of `keyChans` is a constant first argument with an arity. On keys whose lookups
call functions, a tag is shared by every function (`1` for a call, `2` for a memory read) and
the function is named by the second argument: the channel of such a lookup is the constant
prefix `(tag, index)`, with an arity per prefix.

A lookup whose first `k` arguments are constant nodes has the constant prefix of length `k`
(`lookupPrefix`); the other lookups are dynamic: a grouped circuit selects their leading
arguments by columns. `prefixChansOk k sys` says that among the lookups with a constant prefix
of length `k`, the prefix fixes the arity.

The fingerprint polynomial identifies a message up to trailing zeros. On a prefix channel of
arity `n`, a message of length `n` is recovered from its trimmed form by appending zeros up to
`n` (`Proofs/CryptixProofs/CertiFRI/Exec/Stark/PrefixChannels.lean`): integer balance of the trimmed
messages is integer balance of the messages of the channel, for the lookups with the constant
prefix. A dynamic lookup may send a message of the channel padded with zeros to its own arity;
its trimmed message is counted with the messages of the channel.

## Contents

* `lookupPrefix`, `prefixChans`, `prefixChansOk`, `dynamicLookups`.
-/

namespace Cryptix.CertiFRI.Stark.Model

open Cryptix.CertiFRI.Stark

variable {F D : Type} [BEq F]

/-- The value of the node `a` when it is a constant. -/
def constAt (nodes : Array (Node F)) (a : Nat) : Option F :=
  match nodes[a]? with
  | some (Node.const c) => some c
  | _ => none

/-- The first `k` arguments of the lookup when they are all constant nodes, with the arity of the
lookup. -/
def lookupPrefix (k : Nat) (nodes : Array (Node F)) (l : Lookup) : Option (List F × Nat) :=
  if k ≤ l.args.size then
    ((l.args.toList.take k).mapM (constAt nodes)).map fun p => (p, l.args.size)
  else none

/-- Adds a prefix channel, unless it is there. -/
def addPrefixChan (chans : List (List F × Nat)) (c : List F × Nat) : List (List F × Nat) :=
  if chans.any (fun d => d.1 == c.1 && d.2 == c.2) then chans else chans ++ [c]

/-- The prefix channels of length `k` of a key: the constant prefix and the arity of every lookup
with a constant prefix, each once. -/
def prefixChans (k : Nat) (sys : System F D) : List (List F × Nat) :=
  sys.circuits.foldl (fun acc c =>
    c.graph.lookups.foldl (fun acc l =>
      match lookupPrefix k c.graph.nodes l with
      | some ch => addPrefixChan acc ch
      | none => acc) acc) []

/-- No two prefix channels in the list have the same prefix. -/
def prefixChansDistinct : List (List F × Nat) → Bool
  | [] => true
  | c :: cs => cs.all (fun c' => !(c.1 == c'.1)) && prefixChansDistinct cs

/-- **The constant prefix of length `k` fixes the arity** of the lookups that have one. -/
def prefixChansOk (k : Nat) (sys : System F D) : Bool :=
  prefixChansDistinct (prefixChans k sys)

/-- The number of lookups of the key without a constant prefix of length `k`. -/
def dynamicLookups (k : Nat) (sys : System F D) : Nat :=
  sys.circuits.foldl (fun n c =>
    c.graph.lookups.foldl (fun n l =>
      match lookupPrefix k c.graph.nodes l with
      | some _ => n
      | none => n + 1) n) 0

end Cryptix.CertiFRI.Stark.Model
