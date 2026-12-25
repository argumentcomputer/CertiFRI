import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Checks

/-!
# The proof of the honest prover: basic facts

What the runnable checks on the key and the witness say (`shardWitnessOk_spec`, `rankOk`), the
circuits with a fixed trace (`fixedCircuits`) and their ranks, the opened rows of the honest
prover (`openRow`), and the fixed rows the verifier reads from the honest proof
(`preprocessedRows_skeleton_active`, `preprocessedRows_skeleton_inactive`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

/-! ## Lists -/

section Lists

/-- An entry of an array built from a list mapped over its indexed elements. -/
theorem getD_map_zipIdx_toArray {α β : Type} (f : α × ℕ → β) {l : List α} {a : α} {i : ℕ}
    (h : (a, i) ∈ l.zipIdx) (d : β) : (l.zipIdx.map f).toArray.getD i d = f (a, i) := by
  rw [Array.getD_eq_getD_getElem?, getElem?_map_zipIdx f h, Option.getD_some]

/-- An entry of a list mapped over its indexed elements. -/
theorem getD_map_zipIdx {α β : Type} (f : α × ℕ → β) {l : List α} {a : α} {i : ℕ}
    (h : (a, i) ∈ l.zipIdx) (d : β) : (l.zipIdx.map f).getD i d = f (a, i) := by
  rw [← getD_map_zipIdx_toArray f h d, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]

/-- The position of an entry of the indexed list is below the length. -/
theorem lt_length_of_mem_zipIdx {α : Type} {l : List α} {p : α × ℕ} (h : p ∈ l.zipIdx) :
    p.2 < l.length :=
  (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp h)).1

/-- An entry of the indexed list is an entry of the list. -/
theorem mem_of_mem_zipIdx' {α : Type} {l : List α} {p : α × ℕ} (h : p ∈ l.zipIdx) : p.1 ∈ l :=
  List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h)

/-- Every position below the length is indexed. -/
theorem exists_mem_zipIdx {α : Type} {l : List α} {i : ℕ} (h : i < l.length) :
    ∃ a, (a, i) ∈ l.zipIdx :=
  ⟨l[i], List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h)⟩

end Lists

/-! ## The checks on the key and the witness -/

section Checks

variable {F D : Type} (sys : System F D)

/-- The active circuits of a bitmap are below its size. -/
theorem lt_size_of_mem_activeIndices {active : Array Bool} {ci : ℕ}
    (h : ci ∈ activeIndices active) : ci < active.size :=
  List.mem_range.mp (List.mem_filter.mp h).1

/-- What the shape check of a witness says. -/
theorem shardWitnessOk_spec {w : ShardWitness F} (hw : shardWitnessOk sys w = true) :
    w.active.size = sys.circuits.size ∧ activeIndices w.active ≠ [] ∧
      w.logDegrees.size = (activeIndices w.active).length ∧
      ∀ p ∈ (activeIndices w.active).zipIdx,
        w.logDegrees.getD p.2 0 ≤ sys.maxLogDegree ∧
        w.logDegrees.getD p.2 0 + Nat.log2 (sys.circuits.getD p.1 default).quotientDegree ≤
          sys.maxLogDegree ∧
        ((sys.circuits.getD p.1 default).preprocessedHeight = 0 ∨
          2 ^ w.logDegrees.getD p.2 0 = (sys.circuits.getD p.1 default).preprocessedHeight) := by
  simp only [shardWitnessOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hw
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hw
  exact ⟨h1, h2, h3, fun p hp => ⟨(h4 p hp).1.1, (h4 p hp).1.2, (h4 p hp).2⟩⟩

/-- An active circuit of a witness that passes its shape check is a circuit of the system. -/
theorem lt_size_of_shardWitnessOk {w : ShardWitness F} (hw : shardWitnessOk sys w = true)
    {ci : ℕ} (h : ci ∈ activeIndices w.active) : ci < sys.circuits.size := by
  rw [← (shardWitnessOk_spec sys hw).1]
  exact lt_size_of_mem_activeIndices h

/-- A circuit has a fixed trace exactly when it is among `fixedCircuits`, for a circuit of the
system. -/
theorem mem_fixedCircuits {ci : ℕ} :
    ci ∈ fixedCircuits sys ↔
      ci < sys.circuits.size ∧ (sys.preprocessedIndices.getD ci none).isSome = true := by
  simp [fixedCircuits]

/-- **The fixed trace of a circuit is at its rank among `fixedCircuits`.** -/
theorem getElem?_fixedCircuits_fixedRank {ci : ℕ} (hci : ci < sys.circuits.size)
    (hfix : (sys.preprocessedIndices.getD ci none).isSome = true) :
    (fixedCircuits sys)[fixedRank sys ci]? = some ci := by
  have h := getElem?_filterMap_range (fun c => if (sys.preprocessedIndices.getD c none).isSome
    then some c else none) (fun c => (sys.preprocessedIndices.getD c none).isSome)
    (fun c => by cases (sys.preprocessedIndices.getD c none).isSome <;> rfl) hci
    (y := ci) (by simp only [hfix, ↓reduceIte])
  rw [fixedRank, ← h, fixedCircuits, ← List.filterMap_eq_filter]
  congr 2

/-- When no circuit beyond the last has a position, the circuits with a fixed trace are the
positions the verifier counts. -/
theorem length_fixedCircuits (hle : sys.preprocessedIndices.size ≤ sys.circuits.size) :
    (fixedCircuits sys).length = (sys.preprocessedIndices.toList.filter Option.isSome).length := by
  have hl : sys.preprocessedIndices.toList =
      (List.range sys.preprocessedIndices.size).map fun i => sys.preprocessedIndices.getD i none := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using h1)]
  rw [hl, List.filter_map, List.length_map, fixedCircuits]
  generalize sys.circuits.size = N at hle ⊢
  induction N, hle using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hnone : sys.preprocessedIndices.getD n none = none := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hn, Option.getD_none]
    rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_singleton, hnone]
    rfl

/-- Under `rankOk`, the position of a fixed trace is its rank. -/
theorem eq_fixedRank_of_rankOk (hrank : rankOk sys = true) {ci v : ℕ}
    (h : sys.preprocessedIndices.getD ci none = some v) : v = fixedRank sys ci := by
  have hci : ci < sys.preprocessedIndices.size := by
    by_contra hge
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none] at h
    cases h
  have h1 := List.all_eq_true.mp hrank ci (List.mem_range.mpr hci)
  rw [h] at h1
  exact beq_iff_eq.mp h1

end Checks

/-! ## Opened rows -/

section Rows

variable {F EF K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K]
  (M : StarkModel F EF K)

theorem size_openRow (width : ℕ) (cols : ℕ → K[X]) (x : K) :
    (openRow M width cols x).size = width := by
  simp [openRow]

/-- An opened row, in the model, lists the values of the columns. -/
theorem map_openRow (width : ℕ) (cols : ℕ → K[X]) (x : K) :
    (openRow M width cols x).map M.ext.toModel = Array.ofFn fun j : Fin width => (cols j).eval x := by
  simp only [openRow, Array.map_ofFn]
  congr 1
  funext j
  exact Function.surjInv_eq M.surj _

/-- An entry of an opened row, in the model, is the value of its column. -/
theorem toModel_getD_openRow (width : ℕ) (cols : ℕ → K[X]) (x : K) {j : ℕ} (hj : j < width)
    (d : EF) : M.ext.toModel ((openRow M width cols x).getD j d) = (cols j).eval x := by
  rw [openRow, getD_ofFn _ hj]
  exact Function.surjInv_eq M.surj _

end Rows

/-! ## The fixed rows of the honest proof -/

section Fixed

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (commitIn : List (Merkle.Matrix F) → D)

theorem size_fixedOpened (w : ShardWitness F) (ζ : K) :
    (fixedOpened M sys T w ζ).size = (fixedCircuits sys).length := by
  simp [fixedOpened]

/-- The opened rows of the honest prover for the fixed trace of a circuit that has one, at its
rank. -/
theorem getD_fixedOpened_fixedRank (w : ShardWitness F) (ζ : K) {ci : ℕ}
    (hci : ci < sys.circuits.size)
    (hfix : (sys.preprocessedIndices.getD ci none).isSome = true) :
    (fixedOpened M sys T w ζ).getD (fixedRank sys ci) #[] =
      match (activeIndices w.active).idxOf? ci with
      | some pos =>
        #[openRow M (sys.circuits.getD ci default).preprocessedWidth (fixedCol M sys T ci) ζ,
          openRow M (sys.circuits.getD ci default).preprocessedWidth (fixedCol M sys T ci)
            (ζ * M.gen (w.logDegrees.getD pos 0))]
      | none =>
        #[openRow M (sys.circuits.getD ci default).preprocessedWidth (fixedCol M sys T ci) ζ] := by
  rw [fixedOpened, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    getElem?_fixedCircuits_fixedRank sys hci hfix, Option.map_some, Option.getD_some]
  rfl

variable {IP CP : Type} (w : ShardWitness F) (P : ShardPolys K) (βK γK acc αK zK : K)
  (stage2 quot : D) (op : FriProof F EF D IP CP)

/-- The fixed rows the verifier reads from the honest proof for an active circuit with a fixed
trace: at `ζ` and at its successor. -/
theorem preprocessedRows_skeleton_active (hrank : rankOk sys = true) {ci pos : ℕ}
    (hci : ci < sys.circuits.size)
    (hfix : (sys.preprocessedIndices.getD ci none).isSome = true)
    (hp : (ci, pos) ∈ (activeIndices w.active).zipIdx) :
    preprocessedRows sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK zK stage2 quot op) ci =
      #[openRow M (sys.circuits.getD ci default).preprocessedWidth (fixedCol M sys T ci) zK,
        openRow M (sys.circuits.getD ci default).preprocessedWidth (fixedCol M sys T ci)
          (zK * M.gen (w.logDegrees.getD pos 0))] := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hfix
  have hidx : (activeIndices w.active).idxOf? ci = some pos :=
    idxOf?_of_mem_zipIdx (List.Nodup.filter _ List.nodup_range) hp
  have hrk := eq_fixedRank_of_rankOk sys hrank hv
  simp only [preprocessedRows, hv, hrk]
  show (fixedOpened M sys T w zK).getD (fixedRank sys ci) #[] = _
  rw [getD_fixedOpened_fixedRank M sys T w zK hci hfix, hidx]

/-- The fixed rows the verifier reads from the honest proof for an inactive circuit with a fixed
trace: at `ζ`. -/
theorem preprocessedRows_skeleton_inactive (hrank : rankOk sys = true) {ci : ℕ}
    (hci : ci < sys.circuits.size)
    (hfix : (sys.preprocessedIndices.getD ci none).isSome = true)
    (hn : ci ∉ activeIndices w.active) :
    preprocessedRows sys
        (shardSkeleton M sys T commitIn w P βK γK acc αK zK stage2 quot op) ci =
      #[openRow M (sys.circuits.getD ci default).preprocessedWidth (fixedCol M sys T ci) zK] := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hfix
  have hidx : (activeIndices w.active).idxOf? ci = none := List.idxOf?_eq_none_iff.mpr hn
  have hrk := eq_fixedRank_of_rankOk sys hrank hv
  simp only [preprocessedRows, hv, hrk]
  show (fixedOpened M sys T w zK).getD (fixedRank sys ci) #[] = _
  rw [getD_fixedOpened_fixedRank M sys T w zK hci hfix, hidx]

omit [FieldOps F] [TwoAdicOps F] in
/-- A circuit without a fixed trace has no fixed rows. -/
theorem preprocessedRows_of_none {EF IP CP : Type} {proof : Proof F EF D IP CP} {ci : ℕ}
    (h : sys.preprocessedIndices.getD ci none = none) : preprocessedRows sys proof ci = #[] := by
  simp [preprocessedRows, h]

end Fixed

end Cryptix.CertiFRI.Exec.Stark
