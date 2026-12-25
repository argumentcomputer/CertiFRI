import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Basic

/-!
# The honest proof has the shape the verifier checks

The proof skeleton of the honest prover passes `shapeOk`, and its values at the pinning point
have the layout of its bitmap (`shardPinsOk`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (commitIn : List (Merkle.Matrix F) → D)

omit [FieldOps EF] [TwoAdicOps F] in
/-- Two rows of one width. -/
theorem rowsOk_pair {a b : Array EF} {width : ℕ} (ha : a.size = width) (hb : b.size = width) :
    rowsOk #[a, b] 2 width = true := by
  simp [rowsOk, ha, hb]

omit [FieldOps EF] [TwoAdicOps F] in
/-- One row of its width. -/
theorem rowsOk_single {a : Array EF} {width : ℕ} (ha : a.size = width) :
    rowsOk #[a] 1 width = true := by
  simp [rowsOk, ha]

/-- **The honest proof passes the shape check.** -/
theorem shapeOk_skeleton {IP CP : Type} (hrank : rankOk sys = true)
    (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit.isNone = true ↔ fixedCircuits sys = [])
    (w : ShardWitness F) (P : ShardPolys K) (hw : shardWitnessOk sys w = true)
    (βK γK acc αK zK : K) (stage2 quot : D) (op : FriProof F EF D IP CP) :
    shapeOk sys (shardSkeleton M sys T commitIn w P βK γK acc αK zK stage2 quot op) = true := by
  obtain ⟨hsize, hne, hlog, hall⟩ := shardWitnessOk_spec sys hw
  have hle : sys.preprocessedIndices.size ≤ sys.circuits.size := by
    simp only [fixedTraceOk, Bool.and_eq_true, decide_eq_true_eq] at hT
    exact hT.1.2
  have hnum := length_fixedCircuits sys hle
  have hpos : 0 < sys.circuits.size := by
    obtain ⟨ci, hci⟩ := List.exists_mem_of_ne_nil _ hne
    exact lt_of_le_of_lt (Nat.zero_le _) (lt_size_of_shardWitnessOk sys hw hci)
  simp only [Stark.shapeOk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, hsize⟩, hne⟩, hlog⟩, ?_⟩, ?_⟩, by simp [shardSkeleton]⟩,
    by simp [shardSkeleton]⟩, by simp [shardSkeleton]⟩, by simp [shardSkeleton]⟩, ?_⟩, ?_⟩
  · rw [← hnum]
    by_cases h : fixedCircuits sys = []
    · rw [hcommit.mpr h, h]
      rfl
    · have h' : sys.preprocessedCommit.isNone = false := by
        cases hc : sys.preprocessedCommit.isNone
        · rfl
        · exact absurd (hcommit.mp hc) h
      rw [h']
      cases hl : fixedCircuits sys with
      | nil => exact absurd hl h
      | cons a l => rfl
  · rw [← hnum]
    exact size_fixedOpened M sys T w zK
  · intro ci hci
    rw [List.mem_range] at hci
    by_cases hact : w.active.getD ci false = true
    · exact Or.inl (Or.inl hact)
    · cases hfix : (sys.preprocessedIndices.getD ci none).isSome
      · refine Or.inl (Or.inr ?_)
        revert hfix
        cases sys.preprocessedIndices.getD ci none <;> simp
      · refine Or.inr ?_
        have hn : ci ∉ activeIndices w.active := by
          intro hmem
          exact hact (List.mem_filter.mp hmem).2
        rw [preprocessedRows_skeleton_inactive M sys T commitIn w P βK γK acc αK zK stage2 quot op
          hrank hci hfix hn]
        exact rowsOk_single (size_openRow M _ _ _)
  · rintro ⟨ci, pos⟩ hp
    change (ci, pos) ∈ (activeIndices w.active).zipIdx at hp
    obtain ⟨h1, h2, h3⟩ := hall _ hp
    have hci := lt_size_of_shardWitnessOk sys hw (mem_of_mem_zipIdx' hp)
    refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rcases h3 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr h3
    · simp only [shardSkeleton]
      rw [getD_map_zipIdx_toArray _ hp]
      exact rowsOk_pair (size_openRow M _ _ _) (size_openRow M _ _ _)
    · simp only [shardSkeleton]
      rw [getD_map_zipIdx_toArray _ hp]
      exact rowsOk_pair (size_openRow M _ _ _) (size_openRow M _ _ _)
    · cases hfix : (sys.preprocessedIndices.getD ci none).isSome
      · refine Or.inl ?_
        revert hfix
        cases sys.preprocessedIndices.getD ci none <;> simp
      · refine Or.inr ?_
        rw [preprocessedRows_skeleton_active M sys T commitIn w P βK γK acc αK zK stage2 quot op
          hrank hci hfix hp]
        exact rowsOk_pair (size_openRow M _ _ _) (size_openRow M _ _ _)
    · simp only [shardSkeleton]
      rw [getD_map_zipIdx_toArray _ hp]
      exact rowsOk_single (size_openRow M _ _ _)

/-- **The values of the honest prover at the pinning point have the layout of the bitmap.** -/
theorem shardPinsOk_pinsOf (w : ShardWitness F) (P : ShardPolys K) (z0 : K) :
    shardPinsOk sys w.active (honestPins M sys T w P z0) = true := by
  simp only [shardPinsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨by simp [honestPins], ?_⟩
  rintro ⟨ci, pos⟩ hp
  rw [honestPins, getD_map_zipIdx_toArray _ hp]
  simp only [Array.size_append, size_openRow, pinnedWidth]

end Cryptix.CertiFRI.Exec.Stark
