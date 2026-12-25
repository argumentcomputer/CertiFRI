import CryptixProofs.CertiFRI.Exec.Stark.Meaning
import Cryptix.CertiFRI.Stark.ConstraintsPlain

/-!
# The key hypotheses of completeness as runnable checks

The completeness theorems take of a key the propositions `System.FixedOk`, `Circuit.LookupsPlain`,
`Circuit.ZerosPlain` and the width of the lookup trace. Each is the meaning of a runnable check:

* `Admissible.fixedOk` gives `System.FixedOk` (`fixedOk_spec`);
* `Admissible.lookupsPlainOk` gives `LookupsPlain` of every circuit (`lookupsPlain_of_check`);
* `Admissible.constraintsPlainOk` gives `ZerosPlain` of every circuit (`zerosPlain_of_check`);
* `stage2WidthOk d` gives `stage2Width = lookupGroups · d` of every circuit
  (`stage2Width_of_check`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Admissible

variable {F D : Type}

/-- A node that passes `nodeIsPlain` is plain. -/
theorem plain_of_nodeIsPlain {node : Node F} (h : nodeIsPlain node = true) : node.Plain := by
  cases node with
  | var col =>
    simp only [nodeIsPlain, bne_iff_ne, ne_eq] at h
    exact h
  | pub _ => simp [nodeIsPlain] at h
  | _ => trivial

/-- **`lookupsPlainOk` gives `LookupsPlain` of every circuit.** -/
theorem lookupsPlain_of_check {sys : System F D} (h : lookupsPlainOk sys = true) :
    ∀ c ∈ sys.circuits.toList, c.LookupsPlain := by
  intro c hc
  obtain ⟨k, -, hnodes, hl⟩ := circuitLookupsPlainOk_spec
    (lookupsPlainOk_spec h c (Array.mem_toList_iff.mp hc))
  exact ⟨k, fun i hi node hn => plain_of_nodeIsPlain (hnodes i hi node hn), hl⟩

/-- **`constraintsPlainOk` gives `ZerosPlain` of every circuit.** -/
theorem zerosPlain_of_check {sys : System F D} (h : constraintsPlainOk sys = true) :
    ∀ c ∈ sys.circuits.toList, c.ZerosPlain := by
  intro c hc
  obtain ⟨k, -, hnodes, hz⟩ := circuitZerosPlainOk_spec
    (constraintsPlainOk_spec h c (Array.mem_toList_iff.mp hc))
  exact ⟨k, fun i hi node hn => plain_of_nodeIsPlain (hnodes i hi node hn), hz⟩

/-- The lookup trace of every circuit has one extension element of `d` columns per group of
lookups. -/
def stage2WidthOk (d : ℕ) (sys : System F D) : Bool :=
  sys.circuits.all fun c => c.stage2Width == lookupGroups c.graph.lookups.size c.lookupGroupSize * d

/-- **`stage2WidthOk` gives the width of the lookup trace of every circuit.** -/
theorem stage2Width_of_check {d : ℕ} {sys : System F D} (h : stage2WidthOk d sys = true) :
    ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * d := by
  intro c hc
  have := Array.all_eq_true_iff_forall_mem.mp h c (Array.mem_toList_iff.mp hc)
  simpa using this

end Cryptix.CertiFRI.Exec.Stark
