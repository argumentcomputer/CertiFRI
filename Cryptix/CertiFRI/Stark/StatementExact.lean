import Cryptix.CertiFRI.Stark.BalanceField

/-!
# Signatures of lookup messages, and their separation

Lookup balance in the field compares messages by their fingerprint polynomial `∑ m_i X ^ i`. Two
messages have the same polynomial exactly when they agree after their trailing zeros are dropped:
messages of one length are told apart, but a message `m` and `m ++ [0, …, 0]` are not. This file
computes a check that rules out such a confusion for the messages of a key and of a batch, from
the syntax of the lookups alone.

## Signatures

The **signature** of a lookup is an `Array (Option F)` with one entry per argument: `some c` when
the argument is a constant node `.const c`, `none` otherwise. Its size is the arity of the lookup.
Every message the lookup sends, on any row, has that length and the constant `c` at every position
where the signature has `some c`. A claim or a message of the batch, with known arguments, has the
signature with `some` at every position (`argsSig`).

Two signatures `a` and `b` are **separated** (`sigSep`) when they have the same size, or when,
with `s` the shorter and `l` the longer:

* some position `i < s.size` has `s[i] = some x` and `l[i] = some y` with `x ≠ y`; or
* some position `s.size ≤ i < l.size` has `l[i] = some y` with `y ≠ 0`.

Messages `m` of signature `s` and `m'` of signature `l` with the same fingerprint polynomial are
equal: if their lengths differ, `m'` is `m` followed by zeros, which the first clause contradicts at
`i` (`m_i = x ≠ y = m'_i`) and the second at `i` (`m'_i = y ≠ 0`); if their lengths agree, the
polynomial determines the message.

A signature is **exact** for a list of signatures (`exactSigOk`) when it is separated from each of
them. When every message of a balance matches a signature of the list, the messages matching an
exact signature are told apart from every other message by their polynomial, and balance by
polynomial is balance by message for them.

## Relation to the channel check

`systemArityOk` asks every lookup to have a constant first argument, its tag, with one arity per
tag. The signatures of two such lookups of different arities have `some t` and `some t'` at
position `0` with distinct tags, so they are separated by the first clause. The check of this file
asks for no tag: it reads every constant argument, and a constant nonzero argument past the end of
the shorter signature separates as well.

## Contents

* `lookupSig`, `argsSig`: the signatures of a lookup and of known arguments.
* `optEqv`, `sigEqv`, `insertSig`, `addSigs`: signatures compared entry by entry, and a list of
  signatures each added once.
* `keySigs`, `statementSigs`: the signatures of a key, and with the claims and messages of a batch.
* `sigSepLe`, `sigSep`, `exactSigOk`: separation and exactness.
* `exactLookupOk`, `exactKeyOk`, `statementExactOk`: the checks on a lookup, a key, and a batch.
-/

namespace Cryptix.CertiFRI.Stark.Model

open Cryptix.CertiFRI.Stark

variable {F D : Type}

/-! ## Signatures -/

section Sigs

variable [BEq F]

/-- **The signature of a lookup**: for each argument, its constant when the argument is a constant
node, and `none` otherwise. -/
def lookupSig (nodes : Array (Node F)) (l : Lookup) : Array (Option F) :=
  l.args.map fun a =>
    match nodes[a]? with
    | some (Node.const c) => some c
    | _ => none

/-- The signature of known arguments: every entry is its argument. -/
def argsSig (args : Array F) : Array (Option F) :=
  args.map some

/-- Two entries of signatures agree: both unknown, or both constants that `==` identifies. -/
def optEqv : Option F → Option F → Bool
  | some x, some y => x == y
  | none, none => true
  | _, _ => false

/-- Two signatures agree entry by entry (`optEqv`). -/
def sigEqv (a b : Array (Option F)) : Bool :=
  a.isEqv b optEqv

/-- Adds a signature to a list, unless the list has one that agrees with it. -/
def insertSig (sigs : List (Array (Option F))) (σ : Array (Option F)) : List (Array (Option F)) :=
  if sigs.any (sigEqv σ) then sigs else σ :: sigs

/-- Adds signatures to a list, each unless the list already has one that agrees with it. -/
def addSigs (sigs : List (Array (Option F))) (new : List (Array (Option F))) :
    List (Array (Option F)) :=
  new.foldl insertSig sigs

/-- The signature of every lookup of every circuit of a key, circuit after circuit, with
repetitions. -/
def keySigList (sys : System F D) : List (Array (Option F)) :=
  sys.circuits.toList.flatMap fun c => c.graph.lookups.toList.map (lookupSig c.graph.nodes)

/-- The signatures of the lookups of a key, of the claims and of the messages of a batch, with
repetitions. -/
def statementSigList (sys : System F D) (claims : Array (Array F))
    (messages : Array (BatchMessage F)) : List (Array (Option F)) :=
  keySigList sys ++ claims.toList.map argsSig ++ messages.toList.map fun m => argsSig m.args

/-- **The signatures of a key**: those of the lookups of all its circuits, each up to `sigEqv`
once. -/
def keySigs (sys : System F D) : List (Array (Option F)) :=
  addSigs [] (keySigList sys)

/-- **The signatures of a batch**: those of the lookups of the key, of the claims and of the
messages, each up to `sigEqv` once. -/
def statementSigs (sys : System F D) (claims : Array (Array F))
    (messages : Array (BatchMessage F)) : List (Array (Option F)) :=
  addSigs [] (statementSigList sys claims messages)

end Sigs

/-! ## Separation -/

section Sep

variable [BEq F] [Zero F]

/-- The shorter signature `s` and the longer `l` are separated: at a position of `s` both have
constants that `==` tells apart, or past the end of `s` the signature `l` has a constant other than
`0`. -/
def sigSepLe (s l : Array (Option F)) : Bool :=
  (List.range s.size).any (fun i =>
    match s[i]?, l[i]? with
    | some (some x), some (some y) => !(x == y)
    | _, _ => false) ||
  (List.range' s.size (l.size - s.size)).any fun i =>
    match l[i]? with
    | some (some y) => !(y == 0)
    | _ => false

/-- **Two signatures are separated**: they have the same size, or the shorter and the longer pass
`sigSepLe`. A message of one and a message of the other with the same fingerprint polynomial are
then equal. -/
def sigSep (a b : Array (Option F)) : Bool :=
  if a.size = b.size then true
  else if a.size < b.size then sigSepLe a b
  else sigSepLe b a

/-- **A signature is exact for a list of signatures**: it is separated from each of them. -/
def exactSigOk (sigs : List (Array (Option F))) (σ : Array (Option F)) : Bool :=
  sigs.all (sigSep σ)

/-- The signature of a lookup is exact for `sigs`. -/
def exactLookupOk (sigs : List (Array (Option F))) (nodes : Array (Node F)) (l : Lookup) : Bool :=
  exactSigOk sigs (lookupSig nodes l)

/-- **The check on a key**: the signature of every lookup of every circuit is exact for the
signatures of the key. -/
def exactKeyOk (sys : System F D) : Bool :=
  (keySigList sys).all (exactSigOk (keySigs sys))

/-- **The check on a key and the public statement of a batch**: the signature of every lookup of
the key, of every claim and of every message is exact for the signatures of the key, the claims and
the messages. -/
def statementExactOk (sys : System F D) (claims : Array (Array F))
    (messages : Array (BatchMessage F)) : Bool :=
  (statementSigList sys claims messages).all (exactSigOk (statementSigs sys claims messages))

end Sep

end Cryptix.CertiFRI.Stark.Model
