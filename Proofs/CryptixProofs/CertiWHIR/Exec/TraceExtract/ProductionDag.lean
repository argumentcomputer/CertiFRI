import CryptixProofs.CertiWHIR.Exec.TraceExtract.DagPushCerts
import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusAuthDag

/-!
# Checking the static DAG used in trace extraction

Each production table assigns distinct output registers. A linear pass proposes
the index of the defining entry for each register. The proof uses only the
subsequent per-entry checks, so it does not require trust in the index builder.
The static check is intentionally stricter than `DagEntriesSsa` on repeated
constant padding. The production compiler allocates fresh padding registers.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.WhirVerTables

private def proposeOwners (dag : Array DagEntry) : Array Nat := Id.run do
  let mut owners := Array.replicate 32768 dag.size
  for h : i in [:dag.size] do
    match dag[i] with
    | .const r _ => owners := owners.setIfInBounds r i
    | .ops a b =>
      owners := owners.setIfInBounds a.to_ i
      owners := owners.setIfInBounds b.to_ i
  return owners

private def checkEntry (owners : Array Nat) (i : Nat) : DagEntry → Bool
  | .const r _ => decide (r < dagInvSentinel ∧ 349 ≤ r ∧ owners[r]? = some i)
  | .ops a b => decide (
      (a.ta < 65536 ∧ a.tb < 65536 ∧ a.td < 65536 ∧ a.to_ < dagInvSentinel ∧
       b.ta < 65536 ∧ b.tb < 65536 ∧ b.td < 65536 ∧ b.to_ < 32768 ∧ a.to_ ≠ b.to_) ∧
      349 ≤ a.to_ ∧ 349 ≤ b.to_ ∧ owners[a.to_]? = some i ∧ owners[b.to_]? = some i)

/-- Check the authenticated static input for a production WHIR verifier table. -/
def checkProductionDag (cfg : WhirVerConfig) (dag : Array DagEntry) : Bool :=
  let owners := proposeOwners dag
  decide (cfg.dagLen = dag.size ∧ 8 ≤ dag.size ∧ dag.size % 8 = 0 ∧ dag.size < pcHaltSentinel) &&
    (Array.range dag.size).all (fun i => checkEntry owners i dag[i]!) &&
    decide (cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)

private theorem distinctOwner {owners : Array Nat} {i j r s : Nat}
    (ne : i ≠ j) (hr : owners[r]? = some i) (hs : owners[s]? = some j) : r ≠ s := by
  rintro rfl
  exact ne (Option.some.inj (hr.symm.trans hs))

theorem checkProductionDag_sound {cfg : WhirVerConfig} {dag : Array DagEntry}
    (h : checkProductionDag cfg dag = true) :
    cfg.dagLen = dag.size ∧ cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag ∧
    DagEntriesSsa dag ∧ DagOutputsOutside dag 16 349 := by
  simp only [checkProductionDag, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlen, hlo, hmod, hhi⟩, hall⟩, hdig⟩ := h
  have row (i : Nat) (hi : i < dag.size) : checkEntry (proposeOwners dag) i dag[i] = true := by
    have hr := Array.all_eq_true.mp hall i (by simpa using hi)
    simpa [hi] using hr
  refine ⟨hlen, hdig, ⟨hlo, hmod, hhi, ?_, ?_⟩, ?_⟩
  · intro i hi
    have hi' := row i hi
    cases e : dag[i] <;> simp only [e, checkEntry, decide_eq_true_eq] at hi' <;> exact hi'.1
  · intro i hi j hj
    by_cases eq : i = j
    · subst j
      cases dag[i] <;> simp
    have hi' := row i hi
    have hj' := row j hj
    cases ei : dag[i] <;> cases ej : dag[j] <;>
      simp only [ei, ej, checkEntry, decide_eq_true_eq] at hi' hj'
    · exact fun _ => ⟨distinctOwner eq hi'.2.2.2.1 hj'.2.2.2.1,
        distinctOwner eq hi'.2.2.2.1 hj'.2.2.2.2,
        distinctOwner eq hi'.2.2.2.2 hj'.2.2.2.1,
        distinctOwner eq hi'.2.2.2.2 hj'.2.2.2.2⟩
    · exact ⟨distinctOwner eq hi'.2.2.2.1 hj'.2.2, distinctOwner eq hi'.2.2.2.2 hj'.2.2⟩
    · exact ⟨distinctOwner eq hi'.2.2 hj'.2.2.2.1, distinctOwner eq hi'.2.2 hj'.2.2.2.2⟩
    · exact fun he => False.elim (distinctOwner eq hi'.2.2 hj'.2.2 he)
  · intro i hi
    have hi' := row i hi
    cases e : dag[i] <;> simp only [e, checkEntry, decide_eq_true_eq] at hi'
    · exact ⟨Or.inr hi'.2.1, Or.inr hi'.2.2.1⟩
    · exact Or.inr hi'.2.1

/-- info: 'Cryptix.CertiWHIR.Exec.TraceExtract.checkProductionDag_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkProductionDag_sound

end Cryptix.CertiWHIR.Exec.TraceExtract
