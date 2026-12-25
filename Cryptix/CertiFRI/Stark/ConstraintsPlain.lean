import Cryptix.CertiFRI.Stark.Admissible

/-!
# Constraints that read neither the lookup trace nor public values

A zero of a circuit graph is *plain* when it lies in the longest prefix of
nodes none of which reads a column of the lookup (stage-2) trace or a public
value (`Admissible.plainPrefixLen`, `Admissible.nodeIsPlain`). The value of a
plain zero on a row is then a function of the fixed trace, the main trace and
the row selectors alone: it does not depend on the lookup challenges `β`, `γ`,
on the lookup accumulators, or on the lookup trace.

The soundness statement of the STARK says that on every row there are lookup
challenges and accumulators for which every constraint value vanishes. For a
key whose zeros are all plain this is a statement about the fixed and main
columns alone: every user constraint vanishes on every row, with no lookup
trace and no public values. `constraintsPlainOk` checks this property of a key
by evaluation; its meaning is stated in
`Proofs/CryptixProofs/CertiFRI/Exec/Stark/StatementPlain.lean`.
-/

namespace Cryptix.CertiFRI.Stark.Admissible

variable {F D : Type}

/-- Every zero of the circuit is a node of the longest plain prefix of its
graph: it reads neither the lookup trace nor a public value, directly or
through an earlier node. The prefix is measured once, not once per zero. -/
def circuitZerosPlainOk (c : Circuit F) : Bool :=
  let k := plainPrefixLen c.graph.nodes
  c.graph.zeros.all fun z => decide (z < k)

/-- **The zeros of every circuit are plain** (`circuitZerosPlainOk`).

In multi-stark (`multi-stark/src/graph.rs`, `compile`) a base constraint
cannot read the lookup trace (`Stage2InBaseContext`), but it can read a
public value (`Expr::Public`); an extension constraint
(`CircuitInputs::ext_constraints`) can read both. The lookup constraints are
not zeros of the graph: the verifier computes them separately, so they are not
subject to this check. A key that has a constraint reading a public value or
the lookup trace fails this check; for such a key only the weaker statement
remains, in which the constraints vanish for some lookup challenges and
accumulators. -/
def constraintsPlainOk (sys : System F D) : Bool :=
  sys.circuits.all circuitZerosPlainOk

/-- What `circuitZerosPlainOk` says: a prefix of plain nodes holds every
zero. -/
theorem circuitZerosPlainOk_spec {c : Circuit F} (h : circuitZerosPlainOk c = true) :
    ∃ k, k ≤ c.graph.nodes.size ∧
      (∀ i < k, ∀ node, c.graph.nodes[i]? = some node → nodeIsPlain node = true) ∧
      ∀ z ∈ c.graph.zeros, z < k :=
  ⟨plainPrefixLen c.graph.nodes, plainPrefixLen_le c.graph.nodes,
    plainPrefixLen_isPlain c.graph.nodes,
    fun z hz => of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp h z hz)⟩

/-- What `constraintsPlainOk` says, circuit by circuit. -/
theorem constraintsPlainOk_spec {sys : System F D} (h : constraintsPlainOk sys = true) :
    ∀ c ∈ sys.circuits, circuitZerosPlainOk c = true :=
  fun c hc => Array.all_eq_true_iff_forall_mem.mp h c hc

end Cryptix.CertiFRI.Stark.Admissible
