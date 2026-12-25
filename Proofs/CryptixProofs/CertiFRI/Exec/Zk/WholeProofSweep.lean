import CryptixProofs.CertiFRI.Exec.Zk.WholeProofHybrid

/-!
# A sweep of the named hypotheses of whole-proof zero knowledge

Hypotheses of `nizk_hidingSingle` and of its hybrid, checked against the model.

## Small layers: `WholeBadBound` fails

`HGoodM.count` asks every layer `h` of the batch for `2 · [K : F] + |ptSetL h| ≤ N h` rows: the
column blindings of degree `< N h` must hide the values at `ζ`, `g ζ` and at the distinct query
points of the layer and their successors. Over Goldilocks with the cubic extension,
`[K : F] = 3`. A layer below that count makes every challenge record bad (`not_hGood_of_count`
for `HGood`), so `WholeBadBound … (FriGoodAt …) ε` fails for every `ε < 1`
(`not_wholeBadBound_of_count`), and for every decoding when a layer has fewer than `6` rows
(`not_wholeBadBound_of_small`). The record circuits share the heights of the base circuit, so
the condition is one on the shape.

## Public keys: the unmemoized prover is predictable

When the system has preprocessed traces, the unmemoized prover `hidingSingleProve` opens the
fixed tree of the proving key (`inputBatches`), whose rows and salts are public. Its pruned
opening recomputes at least one sibling node when the fixed tree has more than `numQueries`
leaves (`siblingPositions_ne_nil`), and the first query of a node is the hash of a fixed leaf.
So every outcome of the unmemoized prover, on every algebraic part and salts, logs one of the
`2 ^ t` leaf hashes of the fixed tree (`fixedKey_logged`), and one of them is logged with
probability at least `2 ^ (-t)` (`not_proverUnpredictable_of_cover`,
`not_proverUnpredictable_hidingSingleProve`; `not_simUnpredictable_of_cover` for a simulator
that runs the same code). The memoized prover `wholeProve` reads the fixed tree from the key's
table and makes no query for it, so this does not apply to it.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-! ## Small layers -/

section Small

/-- A layer with fewer rows than `2 · [K : F]` plus its point set makes the record bad. -/
theorem not_hGood_of_count {F K : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F]
    {d n w S P R WR : ℕ} {C : HCircuit F K d n w S P R} {ch : HChal C WR} (h : Fin (R + 1))
    (hN : C.N h < 2 * Module.finrank F K + (ptSetL ch h).card) : ¬ HGood C ch :=
  fun hG => absurd (hG.count h) (not_le.mpr hN)

variable {n w S P R WR nF H L B : ℕ} {Cf : Type}

/-- **`WholeBadBound` fails below the row count.** If at every record some layer of the base
circuit has fewer than `6` rows plus its point set, every record is bad and the bound needs
`ε ≥ 1`. -/
theorem not_wholeBadBound_of_count (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) (rs : Cf → List (ℕ × Fp3Model))
    (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model) (s : Cf → Fin R → Fp3Model)
    (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (hcount : ∀ x, ∃ h, C₀.N h < 6 + (ptSetL (dec x) h).card) {ε : ℝ} (hε : ε < 1) :
    ¬ WholeBadBound pk fuel dummy toC (FriGoodAt C₀ NumOf rd dec rs Q Pq s) nF H L B ε := by
  intro hb
  have hbad : ∀ x, ¬ FriGoodAt C₀ NumOf rd dec rs Q Pq s x := fun x hx => by
    obtain ⟨h, hN⟩ := hcount x
    have hc := hx.1.count h
    rw [finrank_fp3Model] at hc
    exact absurd hc (by show ¬ _ ≤ C₀.N h; omega)
  have e : (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
      DecodeZk.ind (¬ FriGoodAt C₀ NumOf rd dec rs Q Pq s
        (toC #[] (streamChal pk fuel dummy #[] σω.1 σω.2)))) =
      fun _ => 1 := funext fun σω => by
    unfold DecodeZk.ind
    simp [hbad]
  have h1 := hb #[]
  rw [e, avg_const] at h1
  linarith

/-- With fewer than `6` rows on some layer, every decoding gives bad records. -/
theorem not_wholeBadBound_of_small (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) (rs : Cf → List (ℕ × Fp3Model))
    (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model) (s : Cf → Fin R → Fp3Model)
    (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (h : Fin (R + 1)) (hN : C₀.N h < 6) {ε : ℝ} (hε : ε < 1) :
    ¬ WholeBadBound pk fuel dummy toC (FriGoodAt C₀ NumOf rd dec rs Q Pq s) nF H L B ε :=
  not_wholeBadBound_of_count C₀ NumOf rd dec rs Q Pq s pk fuel dummy toC
    (fun _ => ⟨h, by omega⟩) hε

end Small

/-! ## Unpredictability from a finite cover -/

section Cover

universe u v

variable {X : Type u} {Y : X → Type v} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]

/-- The union bound over a finite set of keys. -/
theorem prob_exists_mem_le {α : Type*} (K : Finset X) (c : OracleComp Y α) (l : Log Y) :
    prob (fun _ P => ∃ x ∈ K, x ∈ P.keys) c l ≤ ∑ x ∈ K, prob (fun _ P => x ∈ P.keys) c l := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine le_of_le_of_eq (prob_mono (E' := fun _ _ => False) (fun _ _ h => ?_) c l)
      (prob_false c l)
    obtain ⟨x, hx, -⟩ := h
    simp at hx
  | @insert a K ha ih =>
    rw [Finset.sum_insert ha]
    refine (prob_mono (E' := fun _ P => a ∈ P.keys ∨ ∃ x ∈ K, x ∈ P.keys) (fun _ P h => ?_) c
      l).trans ((prob_or_le _ _ c l).trans (add_le_add le_rfl ih))
    obtain ⟨x, hx, hP⟩ := h
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl hP
    · exact Or.inr ⟨x, hx, hP⟩

/-- **A prover that always logs a key of a finite set `K` is predictable**: some key of `K` is
logged with average probability at least `1 / |K|`. -/
theorem not_proverUnpredictable_of_cover {S Wt R Pf : Type*} [Fintype R] [Nonempty R]
    (Rel : S → Wt → Prop) (prove : S → Wt → R → OracleComp Y Pf) {s : S} {w : Wt}
    (hR : Rel s w) (K : Finset X)
    (hcov : ∀ r a P, Outcome (prove s w r) [] a P → ∃ x ∈ K, x ∈ P.keys) {δ : ℝ}
    (hδ : (K.card : ℝ) * δ < 1) : ¬ ProverUnpredictable Rel prove δ := by
  intro hP
  have h1 : ∀ r, 1 ≤ ∑ x ∈ K, prob (fun _ P => x ∈ P.keys) (prove s w r) [] := fun r =>
    (prob_eq_one_of_outcome (hcov r)).symm.le.trans (prob_exists_mem_le K _ [])
  have h2 : 1 ≤ ∑ x ∈ K, avg (fun r => prob (fun _ P => x ∈ P.keys) (prove s w r) []) := by
    calc (1 : ℝ) = avg (fun _ : R => (1 : ℝ)) := (avg_const 1).symm
      _ ≤ avg (fun r => ∑ x ∈ K, prob (fun _ P => x ∈ P.keys) (prove s w r) []) := avg_mono h1
      _ = _ := by
        simp only [avg, Finset.sum_div]
        exact Finset.sum_comm
  have h3 : ∑ x ∈ K, avg (fun r => prob (fun _ P => x ∈ P.keys) (prove s w r) []) ≤
      K.card * δ := by
    calc _ ≤ ∑ _x ∈ K, δ := Finset.sum_le_sum fun x _ => hP s w hR x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- **A simulator whose log always holds a key of a finite set `K` is predictable**: some key
of `K` is in the log for at least a fraction `1 / |K|` of the randomness. -/
theorem not_simUnpredictable_of_cover {S Wt R' Pf : Type*} [Fintype R'] [Nonempty R']
    (Rel : S → Wt → Prop) (sim : S → R' → Pf × Log Y) {s : S} {w : Wt} (hR : Rel s w)
    (K : Finset X) (hcov : ∀ r', ∃ x ∈ K, x ∈ (sim s r').2.keys) {δ : ℝ}
    (hδ : (K.card : ℝ) * δ < 1) : ¬ SimUnpredictable Rel sim δ := by
  intro hS
  have hcard : (Fintype.card R' : ℝ) ≤
      ∑ x ∈ K, ((Finset.univ.filter fun r' => x ∈ (sim s r').2.keys).card : ℝ) := by
    classical
    have hsub : (Finset.univ : Finset R') ⊆
        K.biUnion (fun x => Finset.univ.filter fun r' => x ∈ (sim s r').2.keys) := by
      intro r' _
      obtain ⟨x, hx, hk⟩ := hcov r'
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    rw [Finset.card_univ] at h
    exact_mod_cast h
  have hpos : (0 : ℝ) < Fintype.card R' := by exact_mod_cast Fintype.card_pos
  have hle : ∀ x ∈ K, ((Finset.univ.filter fun r' => x ∈ (sim s r').2.keys).card : ℝ) ≤
      δ * Fintype.card R' := fun x _ => by
    have := hS s w hR x
    rwa [div_le_iff₀ hpos] at this
  have hsum : (Fintype.card R' : ℝ) ≤ K.card * δ * Fintype.card R' := by
    refine hcard.trans ((Finset.sum_le_sum hle).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  nlinarith

end Cover

/-! ## Pruned walks always read a sibling -/

section Walk

/-- A frontier without missing siblings pairs up: it has twice as many nodes as its parents. -/
theorem length_eq_of_missingIdx_nil :
    ∀ fr : List ℕ, missingIdx fr = [] → fr.length = 2 * (parentIndices fr).length
  | [] => fun _ => rfl
  | [j] => fun h => by simp [missingIdx] at h
  | j :: k :: rest => fun h => by
    simp only [missingIdx] at h
    by_cases hjk : j / 2 = k / 2
    · simp only [hjk, ↓reduceIte] at h
      have := length_eq_of_missingIdx_nil rest h
      simp only [parentIndices, hjk, ↓reduceIte, List.length_cons]
      omega
    · simp [hjk] at h

theorem parentIndices_ne_nil : ∀ fr : List ℕ, fr ≠ [] → parentIndices fr ≠ []
  | [] => fun h => absurd rfl h
  | [j] => fun _ => by simp [parentIndices]
  | j :: k :: rest => fun _ => by
    simp only [parentIndices]
    split_ifs <;> simp

/-- **A frontier of fewer than `2 ^ t` nodes leaves a sibling to read.** -/
theorem siblingPositions_ne_nil :
    ∀ (t : ℕ) (fr : List ℕ), fr ≠ [] → fr.length < 2 ^ t → siblingPositions t fr ≠ []
  | 0, fr, hne, hlt => by
    rw [pow_zero] at hlt
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | t + 1, fr, hne, hlt => by
    simp only [siblingPositions]
    intro h
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
    have hm : missingIdx fr = [] := List.map_eq_nil_iff.mp h1
    have hl := length_eq_of_missingIdx_nil fr hm
    refine siblingPositions_ne_nil t (parentIndices fr) (parentIndices_ne_nil fr hne) ?_ h2
    rw [pow_succ] at hlt
    omega

theorem mem_missingIdx :
    ∀ {fr : List ℕ} {j : ℕ}, j ∈ missingIdx fr → ∃ i ∈ fr, j = i ^^^ 1
  | [], _, h => by simp [missingIdx] at h
  | [i], j, h => ⟨i, by simp, by simpa [missingIdx] using h⟩
  | i :: k :: rest, j, h => by
    simp only [missingIdx] at h
    split_ifs at h
    · obtain ⟨a, ha, rfl⟩ := mem_missingIdx h
      exact ⟨a, by simp [ha], rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨i, by simp, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := mem_missingIdx h
        exact ⟨a, List.mem_cons_of_mem _ ha, rfl⟩

theorem mem_parentIndices :
    ∀ {fr : List ℕ} {j : ℕ}, j ∈ parentIndices fr → ∃ i ∈ fr, j = i / 2
  | [], _, h => by simp [parentIndices] at h
  | [i], j, h => ⟨i, by simp, by simpa [parentIndices] using h⟩
  | i :: k :: rest, j, h => by
    simp only [parentIndices] at h
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨i, by simp, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := mem_parentIndices h
        exact ⟨a, by simp [ha], rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨i, by simp, rfl⟩
      · obtain ⟨a, ha, rfl⟩ := mem_parentIndices h
        exact ⟨a, List.mem_cons_of_mem _ ha, rfl⟩

/-- The positions a walk reads lie in the tree: at log height at most `t`, inside the layer. -/
theorem siblingPositions_bound :
    ∀ (t : ℕ) (fr : List ℕ), (∀ i ∈ fr, i < 2 ^ t) →
      ∀ p ∈ siblingPositions t fr, p.1 ≤ t ∧ p.2 < 2 ^ p.1
  | 0, _, _, p, hp => by simp [siblingPositions] at hp
  | t + 1, fr, hfr, p, hp => by
    simp only [siblingPositions, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨j, hj, rfl⟩ | hp
    · obtain ⟨i, hi, rfl⟩ := mem_missingIdx hj
      exact ⟨le_rfl, Nat.xor_lt_two_pow (hfr i hi) (Nat.one_lt_two_pow (by omega))⟩
    · have hpar : ∀ i ∈ parentIndices fr, i < 2 ^ t := fun i hi => by
        obtain ⟨a, ha, rfl⟩ := mem_parentIndices hi
        have := hfr a ha
        rw [pow_succ] at this
        omega
      obtain ⟨h1, h2⟩ := siblingPositions_bound t _ hpar p hp
      exact ⟨by omega, h2⟩

end Walk

/-! ## The honest prover hashes a public leaf -/

section Fixed

/-- The hash input of leaf `j` at log height `h` of the tree over `ms`. -/
def leafKey (sep : DomainSep) {R : Type} (enc : Array R → ByteArray) (ms : List (Matrix R))
    (h j : ℕ) : DomainSep.KeyedInput :=
  sep.leafInput (enc (Merkle.Tree.groupAt ms h j).toArray)

/-- A node is computed from its leftmost leaf first. -/
theorem firstKey_nodeFromO (sep : DomainSep) {R : Type} (enc : Array R → ByteArray)
    (ms : List (Matrix R)) : ∀ dist h j,
      firstKey (nodeFromO sep enc ms dist h j) =
        some (leafKey sep enc ms (h + dist) (j * 2 ^ dist))
  | 0, h, j => by
    simp only [Nat.add_zero, pow_zero, mul_one]
    rfl
  | dist + 1, h, j => by
    simp only [nodeFromO]
    rw [firstKey_bind (firstKey_nodeFromO sep enc ms dist (h + 1) (2 * j))]
    have e1 : h + 1 + dist = h + (dist + 1) := by omega
    have e2 : 2 * j * 2 ^ dist = j * 2 ^ (dist + 1) := by ring
    rw [e1, e2]

/-- The keys of a log grow along a prefix. -/
theorem keys_subset_of_prefix {X Ans : Type} {l l' : Log (fun _ : X => Ans)} (h : l <+: l')
    {x : X} (hx : x ∈ l.keys) : x ∈ l'.keys :=
  (h.map Sigma.fst).subset hx

/-- The first query of a computation is a key of the log of each of its outcomes. -/
theorem mem_keys_of_firstKey {X Ans α : Type} [DecidableEq X]
    {c : OracleComp (fun _ : X => Ans) α} {x : X} (hc : firstKey c = some x)
    {l l' : Log (fun _ : X => Ans)} {a : α} (h : Outcome c l a l') : x ∈ l'.keys := by
  cases c with
  | pure _ => exact absurd hc (by simp [firstKey])
  | queryBind y k =>
    have hy : y = x := Option.some.inj hc
    subst hy
    cases hx : l.dlookup y with
    | some b =>
      rw [outcome_queryBind_of_lookup hx] at h
      exact keys_subset_of_prefix (Outcome.prefix h) (List.dlookup_isSome.mp (by rw [hx]; rfl))
    | none =>
      rw [outcome_queryBind_of_fresh hx] at h
      obtain ⟨b, hb⟩ := h
      exact keys_subset_of_prefix (Outcome.prefix hb) (by simp [List.keys])

/-- Every element of a mapped list is run, and the log of its run is a prefix of the final log. -/
theorem outcome_mapO_mem {α β : Type} (f : α → OracleComp ByteAns β) :
    ∀ (l : List α) {L L' : Log ByteAns} {res : List β}, Outcome (mapO f l) L res L' →
      ∀ b ∈ l, ∃ L₁ a L₂, Outcome (f b) L₁ a L₂ ∧ L₂ <+: L'
  | [], _, _, _, _, b, hb => absurd hb List.not_mem_nil
  | a :: as, L, L', res, h, b, hb => by
    simp only [mapO] at h
    obtain ⟨b0, L1, h1, h2⟩ := outcome_bind.mp h
    obtain ⟨bs, L2, h3, h4⟩ := outcome_bind.mp h2
    have hL : L' = L2 := (outcome_pure.mp h4).2
    subst hL
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨L, b0, L1, h1, Outcome.prefix h3⟩
    · exact outcome_mapO_mem f as h3 b hb

theorem outcome_sampleBitsO_lt {sep : DomainSep} {s : ChallengerState} {bits : ℕ}
    {L L' : Log ByteAns} {a : ℕ × ChallengerState} (h : Outcome (sampleBitsO sep s bits) L a L') :
    a.1 < 2 ^ bits := by
  unfold sampleBitsO at h
  obtain ⟨p, L1, -, h2⟩ := outcome_bind.mp h
  rw [(outcome_pure.mp h2).1]
  exact Nat.mod_lt _ (by positivity)

theorem outcome_sampleIndicesO_lt (sep : DomainSep) (bits : ℕ) :
    ∀ (count : ℕ) (s : ChallengerState) {L L' : Log ByteAns} {idx : List ℕ},
      Outcome (sampleIndicesO sep bits count s) L idx L' → ∀ i ∈ idx, i < 2 ^ bits
  | 0, s, L, L', idx, h => by
    simp only [sampleIndicesO, outcome_pure] at h
    rw [h.1]
    simp
  | count + 1, s, L, L', idx, h => by
    simp only [sampleIndicesO] at h
    obtain ⟨p, L1, h1, h2⟩ := outcome_bind.mp h
    obtain ⟨l, L2, h3, h4⟩ := outcome_bind.mp h2
    rw [(outcome_pure.mp h4).1]
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact outcome_sampleBitsO_lt h1
    · exact outcome_sampleIndicesO_lt sep bits count p.2 h3 i hi

/-- The query indices of the FRI part lie in the first domain. -/
theorem outcome_friOutO_indices (params : FriParams) (alg : HidingAlg) (salts : HidingSalts)
    (ch : StarkChal) (fuel : ℕ) (claims : Array (CommitmentOpening Ext Digest))
    (s : ChallengerState) {L L' : Log ByteAns} {fr : FriRun}
    (h : Outcome (friOutO params alg salts ch fuel claims s) L fr L') :
    ∀ i ∈ fr.indices, i < 2 ^ logMaxHeight params.logBlowup (claimShape claims) := by
  simp only [friOutO] at h
  obtain ⟨sched, L1, -, h1⟩ := outcome_bind.mp h
  obtain ⟨rr, L2, -, h2⟩ := outcome_bind.mp h1
  obtain ⟨pq, L3, -, h3⟩ := outcome_bind.mp h2
  obtain ⟨idx, L4, h4, h5⟩ := outcome_bind.mp h3
  rw [(outcome_pure.mp h5).1]
  intro i hi
  exact outcome_sampleIndicesO_lt _ _ _ _ h4 i (by simpa using hi)

theorem shift_lt {i n t : ℕ} (hi : i < 2 ^ n) : i >>> (n - t) < 2 ^ t := by
  rw [Nat.shiftRight_eq_div_pow]
  by_cases htn : t ≤ n
  · have e : 2 ^ t * 2 ^ (n - t) = 2 ^ n := by rw [← pow_add]; congr 1; omega
    rw [Nat.div_lt_iff_lt_mul (by positivity), e]
    exact hi
  · have : n - t = 0 := by omega
    rw [this, pow_zero, Nat.div_one]
    exact lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The shifted indices of an input batch lie in its tree. -/
theorem inputIdx_lt (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (ms : List (Matrix Goldilocks))
    (hidx : ∀ i ∈ indices, i < 2 ^ logMaxHeight params.logBlowup shape) :
    ∀ i ∈ inputIdx params shape indices ms, i < 2 ^ Merkle.maxLogHeight (dimsOf ms).toList := by
  intro i hi
  obtain ⟨t, rfl⟩ := Array.mem_ofFn.mp hi
  apply shift_lt
  rw [Array.getD_eq_getD_getElem?]
  cases hg : indices[t.val]? with
  | none => simp
  | some v => simpa using hidx v (Array.mem_of_getElem? hg)

theorem frontierOf_ne_nil {idx : Array ℕ} (h : 0 < idx.size) : frontierOf idx ≠ [] := by
  intro he
  have hl := congrArg List.length he
  unfold frontierOf at hl
  rw [Finset.length_sort, List.length_nil, Finset.card_eq_zero, List.toFinset_eq_empty_iff] at hl
  have : idx.size = 0 := by rw [← Array.length_toList, hl]; rfl
  omega

theorem mem_of_mem_frontierOf {idx : Array ℕ} {i : ℕ} (h : i ∈ frontierOf idx) : i ∈ idx := by
  simpa [frontierOf] using h

/-- **The pruned opening of a tree hashes one of its leaves** when the queried leaves are fewer
than all of them. -/
theorem hidingProofO_logs (sep : DomainSep) {T : Type} (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (ms : List (Matrix T)) (salt : SaltTape) (idx : Array ℕ) (hsize : 0 < idx.size)
    (hlen : idx.size < 2 ^ Merkle.maxLogHeight (dimsOf ms).toList)
    (hlt : ∀ i ∈ idx, i < 2 ^ Merkle.maxLogHeight (dimsOf ms).toList)
    {L L' : Log ByteAns} {o : HidingMultiProof Wire.Salt (PrunedPaths Digest)}
    (h : Outcome (hidingProofO sep enc ms salt idx) L o L') :
    ∃ i < 2 ^ Merkle.maxLogHeight (dimsOf ms).toList,
      leafKey sep enc (saltedMats ms salt) (Merkle.maxLogHeight (dimsOf ms).toList) i ∈
        L'.keys := by
  unfold hidingProofO at h
  obtain ⟨pr, L1, h1, h2⟩ := outcome_bind.mp h
  have e2 : L' = L1 := (outcome_pure.mp h2).2
  subst e2
  unfold prunedProofO at h1
  obtain ⟨ds, L2, h3, h4⟩ := outcome_bind.mp h1
  have e4 : L' = L2 := (outcome_pure.mp h4).2
  subst e4
  rw [maxLogHeight_saltedMats] at h3
  have hne := frontierOf_ne_nil hsize
  have hfl := (length_frontierOf_le idx).trans_lt hlen
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (siblingPositions_ne_nil _ _ hne hfl)
  obtain ⟨hp1, hp2⟩ := siblingPositions_bound _ _
    (fun i hi => hlt i (mem_of_mem_frontierOf hi)) p hp
  obtain ⟨La, d, Lb, hnode, hLb⟩ := outcome_mapO_mem _ _ h3 p hp
  unfold nodeO at hnode
  rw [maxLogHeight_saltedMats] at hnode
  have hk := mem_keys_of_firstKey (firstKey_nodeFromO _ _ _ _ _ _) hnode
  have e : p.1 + (Merkle.maxLogHeight (dimsOf ms).toList - p.1) =
      Merkle.maxLogHeight (dimsOf ms).toList := by omega
  rw [e] at hk
  refine ⟨p.2 * 2 ^ (Merkle.maxLogHeight (dimsOf ms).toList - p.1), ?_,
    keys_subset_of_prefix hLb hk⟩
  calc p.2 * 2 ^ (Merkle.maxLogHeight (dimsOf ms).toList - p.1)
      < 2 ^ p.1 * 2 ^ (Merkle.maxLogHeight (dimsOf ms).toList - p.1) :=
        Nat.mul_lt_mul_of_pos_right hp2 (by positivity)
    _ = 2 ^ Merkle.maxLogHeight (dimsOf ms).toList := by rw [← pow_add, e]

/-- The leaf hashes of the fixed tree of a proving key. -/
def fixedKeys (pk : ProvingKey) : Finset DomainSep.KeyedInput :=
  (Finset.range (2 ^ Merkle.maxLogHeight (dimsOf pk.fixed).toList)).image fun i =>
    leafKey .v6ZkSingle saltedEntriesBytes (saltedMats pk.fixed pk.fixedSalt)
      (Merkle.maxLogHeight (dimsOf pk.fixed).toList) i

theorem card_fixedKeys_le (pk : ProvingKey) :
    (fixedKeys pk).card ≤ 2 ^ Merkle.maxLogHeight (dimsOf pk.fixed).toList :=
  Finset.card_image_le.trans (by simp)

theorem fixed_mem_inputBatches (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (ch : StarkChal) (hpre : pk.pub.sys.preprocessedCommit.isSome) :
    (pk.fixed, pk.fixedSalt) ∈ inputBatches pk alg salts ch := by
  unfold inputBatches
  cases h : pk.pub.sys.preprocessedCommit with
  | none => simp [h] at hpre
  | some _ => simp

/-- **Every outcome of the honest prover logs a leaf hash of the fixed tree**, whatever the
algebraic part and the salts, when the system has preprocessed traces and the fixed tree has more
leaves than there are queries. -/
theorem fixedKey_logged (pk : ProvingKey) (hpre : pk.pub.sys.preprocessedCommit.isSome)
    (hq0 : 0 < pk.pub.sys.fri.numQueries)
    (hqt : pk.pub.sys.fri.numQueries < 2 ^ Merkle.maxLogHeight (dimsOf pk.fixed).toList)
    (alg : HidingAlg) (salts : HidingSalts) (cl : Claims) (fuel : ℕ) {L L' : Log ByteAns}
    {a : ByteArray} (h : Outcome (hidingSingleProve pk alg salts cl fuel) L a L') :
    ∃ x ∈ fixedKeys pk, x ∈ L'.keys := by
  unfold hidingSingleProve at h
  obtain ⟨p, L1, h1, h2⟩ := outcome_bind.mp h
  have e2 : L' = L1 := (outcome_pure.mp h2).2
  subst e2
  simp only [hidingSingleProofO] at h1
  obtain ⟨sr, L2, -, h3⟩ := outcome_bind.mp h1
  obtain ⟨fr, L3, hfr, h4⟩ := outcome_bind.mp h3
  obtain ⟨sch, L4, -, h5⟩ := outcome_bind.mp h4
  obtain ⟨ins, L5, hins, h6⟩ := outcome_bind.mp h5
  obtain ⟨La, o, Lb, hop, hLb⟩ := outcome_mapO_mem _ _ hins (pk.fixed, pk.fixedSalt)
    (fixed_mem_inputBatches pk alg salts sr.ch hpre)
  unfold inputOpeningO at hop
  obtain ⟨pf, Lc, hpf, h7⟩ := outcome_bind.mp hop
  have e7 : Lb = Lc := (outcome_pure.mp h7).2
  subst e7
  have hidx := inputIdx_lt _ _ _ pk.fixed (outcome_friOutO_indices _ _ _ _ _ _ _ hfr)
  obtain ⟨i, hi, hk⟩ := hidingProofO_logs _ _ _ _ _
    (by simp only [inputIdx, Array.size_ofFn]; omega)
    (by simp only [inputIdx, Array.size_ofFn]; omega) hidx hpf
  refine ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩, ?_⟩
  exact keys_subset_of_prefix (hLb.trans (Outcome.prefix h6)) hk

end Fixed

/-! ## The unmemoized prover is predictable -/

section Unpred

theorem card_mul_lt_one (pk : ProvingKey) {δ : ℝ}
    (hδ : (2 : ℝ) ^ Merkle.maxLogHeight (dimsOf pk.fixed).toList * δ < 1) :
    ((fixedKeys pk).card : ℝ) * δ < 1 := by
  have hc : ((fixedKeys pk).card : ℝ) ≤ 2 ^ Merkle.maxLogHeight (dimsOf pk.fixed).toList := by
    exact_mod_cast card_fixedKeys_le pk
  rcases le_or_gt 0 δ with hd | hd
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc hd) hδ
  · have : ((fixedKeys pk).card : ℝ) * δ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hd.le
    linarith

/-- **`ProverUnpredictable` fails at every prover that runs the unmemoized code** with
preprocessed traces: some leaf hash of the fixed tree of height `t` is logged with probability
at least `2 ^ (-t)`, whatever the algebraic part and the salts. -/
theorem not_proverUnpredictable_hidingSingleProve {St Wt Rn : Type} [Fintype Rn] [Nonempty Rn]
    (Rel : St → Wt → Prop) (pk : ProvingKey) (hpre : pk.pub.sys.preprocessedCommit.isSome)
    (hq0 : 0 < pk.pub.sys.fri.numQueries)
    (hqt : pk.pub.sys.fri.numQueries < 2 ^ Merkle.maxLogHeight (dimsOf pk.fixed).toList)
    (fuel : ℕ) (alg : St → Wt → Rn → HidingAlg) (salts : St → Wt → Rn → HidingSalts)
    (cl : St → ByteZk.Claims) {s : St} {wt : Wt} (hR : Rel s wt) {δ : ℝ}
    (hδ : (2 : ℝ) ^ Merkle.maxLogHeight (dimsOf pk.fixed).toList * δ < 1) :
    ¬ ProverUnpredictable Rel
      (fun s wt ρ => hidingSingleProve pk (alg s wt ρ) (salts s wt ρ) (cl s) fuel) δ :=
  not_proverUnpredictable_of_cover _ _ hR (fixedKeys pk)
    (fun _ _ _ h => fixedKey_logged pk hpre hq0 hqt _ _ _ _ h) (card_mul_lt_one pk hδ)

end Unpred

end Cryptix.CertiFRI.Zk.WholeProof
