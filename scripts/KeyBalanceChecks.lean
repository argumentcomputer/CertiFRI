import Cryptix.CertiFRI.P3.VerifyBytes
import Cryptix.CertiFRI.Stark.BalanceField
import Cryptix.CertiFRI.Stark.PrefixChannels
import Cryptix.CertiFRI.Stark.StatementExact

/-!
# The lookup-balance checks on a key file

Run from the repository root with
`lake env lean --run scripts/KeyBalanceChecks.lean <name> <key.bin> [<name> <key.bin> …]`.

For each pinned key it prints:

* the key checks of the byte-level theorems (`admissible`, `pinningOk`, `mainWidthOk`, `wireOk`),
  at the size bounds below;
* the channel checks of the integer theorems (`balanceKeyOk`, `systemArityOk`, `chansOk`) and the
  weight check `balanceKeyOk'` of the field-balance counting corollaries;
* the prefix channels (`prefixChansOk k`, `dynamicLookups k`, `k = 1, 2`) and the exact-signature
  check (`exactKeyOk`, the number of lookups that pass `exactLookupOk`, and a separating failure);
* a selector analysis of the grouped lookups: for a lookup without a constant `(tag, index)`
  prefix, each boolean column read by its first argument is taken as a selector, set to one with
  the other selectors zero, and the arguments are evaluated symbolically. When the branch has a
  constant `(tag, index)` and its nonzero arguments fit in the arity of a lookup of the key with
  that prefix and a smaller arity, the pair matches only up to trailing zeros. The analysis does
  not prove that the selectors are exclusive; it locates the padding, it is not a check of the
  theorems.

The size bounds are those used for the evaluation of the real keys: `2 ^ 16` shards, one claim per
shard, `2 ^ 17` messages, messages up to the longest lookup, and the row budgets of a round budget
`3 p ^ 3 / 2 ^ 130`.
-/

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

abbrev G := Goldilocks
abbrev Sig := Array (Option G)

def roundBudget : Nat := 3 * Goldilocks.order ^ 3 / 2 ^ 130

def maxLookupLen (k : Key) : Nat :=
  k.circuits.foldl (fun m c => c.graph.lookups.foldl (fun m l => max m l.args.size) m) 0

def boundsOf (k : Key) (sys : System G Digest) : BatchBounds :=
  let B : BatchBounds :=
    { shards := 65536, claims := 1, messages := 2 * 65536, len := max 3 (maxLookupLen k),
      rows := 0, lookupRows := 0 }
  { B with rows := roundBudget / 10,
           lookupRows := roundBudget / (2 * Admissible.lenBound sys B) -
             (B.shards * B.claims + B.messages) }

inductive Sym | zero | c (x : G) | other deriving Inhabited

def Sym.add : Sym → Sym → Sym
  | .zero, y => y | x, .zero => x | .c a, .c b => .c (a + b) | _, _ => .other
def Sym.neg : Sym → Sym
  | .zero => .zero | .c a => .c (-a) | .other => .other
def Sym.mul : Sym → Sym → Sym
  | .zero, _ => .zero | _, .zero => .zero | .c a, .c b => .c (a * b)
  | .c a, y => if a == 1 then y else .other | x, .c b => if b == 1 then x else .other
  | _, _ => .other
def Sym.norm : Sym → Sym | .c a => if a == 0 then .zero else .c a | x => x

/-- Symbolic values of all nodes with selector `s` on and the other selectors off. -/
def symEval (nodes : Array (Node G)) (sels : List Nat) (s : Nat) : Array Sym :=
  nodes.foldl (fun buf n =>
    let v := match n with
      | .const x => Sym.norm (.c x)
      | .var col => if col.source == .main && !col.next && sels.contains col.index then
          (if col.index == s then .c 1 else .zero) else .other
      | .add a b => (Sym.add (buf.getD a .other) (buf.getD b .other)).norm
      | .sub a b => (Sym.add (buf.getD a .other) (Sym.neg (buf.getD b .other))).norm
      | .mul a b => (Sym.mul (buf.getD a .other) (buf.getD b .other)).norm
      | .neg a => (Sym.neg (buf.getD a .other)).norm
      | _ => .other
    buf.push v) #[]

partial def mainVars (nodes : Array (Node G)) (i : Nat) (acc : List Nat) (fuel : Nat) : List Nat :=
  if fuel = 0 then acc else
  match nodes[i]? with
  | some (.var col) => if col.source == .main && !col.next && !acc.contains col.index then col.index :: acc else acc
  | some (.add a b) | some (.sub a b) | some (.mul a b) =>
      mainVars nodes b (mainVars nodes a acc (fuel - 1)) (fuel - 1)
  | some (.neg a) => mainVars nodes a acc (fuel - 1)
  | _ => acc

def showSig (s : Sig) (k : Nat) : String :=
  s!"{(s.toList.take k).map (fun o => match o with | some x => s!"{x.val}" | none => "_")}"

def report (name : String) (kb : ByteArray) : IO Unit := do
  let some k := decodeKey kb | IO.println s!"{name}: decodeKey = none"
  let some sys := k.buildSystem | IO.println s!"{name}: buildSystem = none"
  let B := boundsOf k sys
  IO.println s!"{name}: circuits {sys.circuits.size}, lookups {sys.circuits.foldl (fun n c => n + c.graph.lookups.size) 0}"
  IO.println s!"  admissible {sys.admissible}, pinningOk {Admissible.pinningOk Goldilocks.order 3 5 B sys}, mainWidthOk {Admissible.mainWidthOk sys}, wireOk {k.wireOk}"
  IO.println s!"  balanceKeyOk {Model.balanceKeyOk Goldilocks.order B sys} (systemArityOk {Model.systemArityOk (Model.keyChans sys) sys}, chansOk {Model.chansOk (Model.keyChans sys)}), balanceKeyOk' {Model.balanceKeyOk' Goldilocks.order B sys} (keyWeight {Model.keyWeight sys})"
  for n in [1, 2] do
    IO.println s!"  prefixChansOk {n} {Model.prefixChansOk n sys}: {(Model.prefixChans n sys).length} prefix channels, {Model.dynamicLookups n sys} dynamic lookups"
  let sigs := Model.keySigs sys
  let mut exact := 0
  let mut example? : Option String := none
  for h : ci in [0:sys.circuits.size] do
    let c := sys.circuits[ci]
    for h2 : li in [0:c.graph.lookups.size] do
      let l := c.graph.lookups[li]
      if Model.exactLookupOk sigs c.graph.nodes l then exact := exact + 1
      else if example?.isNone then
        let σ := Model.lookupSig c.graph.nodes l
        match sigs.find? (fun τ => !Model.sigSep σ τ) with
        | some τ => example? := some s!"C{ci}/L{li} {showSig σ 4} (arity {σ.size}) is not separated from {showSig τ 4} (arity {τ.size})"
        | none => pure ()
  IO.println s!"  exactKeyOk {Model.exactKeyOk sys}: {sigs.length} signatures, {exact} exact lookups; first failure: {example?.getD "none"}"
  -- selector analysis
  let pre2 (s : Sig) : Option (G × G) := match s[0]?, s[1]? with
    | some (some a), some (some b) => some (a, b) | _, _ => none
  let mut all : Array (Nat × Nat × Sig) := #[]
  for h : ci in [0:sys.circuits.size] do
    let c := sys.circuits[ci]
    for h2 : li in [0:c.graph.lookups.size] do
      all := all.push (ci, li, Model.lookupSig c.graph.nodes c.graph.lookups[li])
  let mut shown : Array String := #[]
  let mut seen : Array (Nat × G × G × Nat × Nat) := #[]
  for h : ci in [0:sys.circuits.size] do
    let c := sys.circuits[ci]
    let isBool := fun (j : Nat) =>
      Model.boolZeroCols (· == 1) c.graph { source := .main, next := false, index := j }
    for h2 : li in [0:c.graph.lookups.size] do
      let l := c.graph.lookups[li]
      if (pre2 (Model.lookupSig c.graph.nodes l)).isNone && l.args.size > 0 then
        let sels := (mainVars c.graph.nodes l.args[0]! [] 64).filter isBool
        for s in sels do
          let ev := symEval c.graph.nodes sels s
          let argv := l.args.map fun a => ev.getD a .other
          let bsig : Sig := argv.map fun v => match v with
            | .c x => some x | .zero => some 0 | .other => none
          let eff := (List.range argv.size).foldl (fun e i => match argv[i]! with
            | .zero => e | _ => i + 1) 0
          match pre2 bsig with
          | some p =>
            for (cj, lj, sj) in all do
              if pre2 sj == some p && sj.size < l.args.size && eff ≤ sj.size then
                if !seen.contains (ci, p.1, p.2, l.args.size, sj.size) then
                  seen := seen.push (ci, p.1, p.2, l.args.size, sj.size)
                  if shown.size < 12 then
                    shown := shown.push s!"    C{ci}/L{li} arity {l.args.size}, selector m{s}: branch ({p.1.val}, {p.2.val}, …) with at most {eff} nonzero arguments ~ C{cj}/L{lj} arity {sj.size}"
          | none => pure ()
  IO.println s!"  trailing-zero matches (circuit, prefix, padded arity, short arity): {seen.size}"
  for x in shown do IO.println x

def main (args : List String) : IO Unit := do
  let rec go : List String → IO Unit
    | name :: key :: rest => do report name (← IO.FS.readBinFile key); go rest
    | _ => pure ()
  go args
