import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard
import CryptixProofs.CertiFRI.Theory.Stark.LogupHonest
import CryptixProofs.CertiFRI.Theory.Stark.QuotientHonest

/-!
# The honest polynomials of a shard

The prover of `Exec/Stark/HonestProver.lean` is parametric in the polynomials it commits to
(`ShardPolys`). This file gives the honest ones for a shard witness and proves that they satisfy
`ShardPolys.Honest`, the hypothesis of the one-shard completeness theorem.

## The polynomials

For the active circuit at position `pos`, with `k` its log trace height, `n = 2 ^ k` and `g` the
generator of the trace domain:

* `mainInterp`: the interpolant on the trace domain of each column of the main trace;
* `accChain`: the lookup sums along the active circuits, from the sum `acc` entering the shard,
  each circuit adding the lookup sum of the messages of its rows (`honestNext`,
  `Theory/Stark/LogupHonest.lean`);
* `stage2Interp`: the interpolant of each column of the honest lookup trace (`honestStage2`);
* the quotient: `honestQuotientCols` of `Theory/Stark/QuotientHonest.lean`.

## What the witness satisfies

`ZerosHold`: on every row `r` of the trace domain of every active circuit, every zero of the
circuit vanishes on the values of the columns at rows `r` and `r + 1` (the fixed trace of `T`, the
main trace of the witness), with the selectors of the verifier: the polynomials
`∑ i < n, X ^ i`, `g * ∑ i < n, (g X) ^ i` and `X - g⁻¹` at the point `g ^ r` of the row. These take
the value `n` on the first row, `n · g` on the last row, and `g ^ r - g⁻¹` on row `r`: a zero that
uses a selector is evaluated with these values, not with `1` and `0`. `LookupsNonzero`: no message
of a row of an active circuit has a vanishing denominator `β + Σ γ ^ i · arg_i`.

## Assumptions

* The coordinates of the extension are independent over the base field
  (`ExtData.IndepOver`, needed to make every coordinate of a lookup constraint vanish).
* The zeros and the lookups of every circuit read neither the lookup trace nor the public values
  (`Circuit.ZerosPlain`, `Circuit.LookupsPlain`).
* The lookup trace has one extension element per group of lookups (`stage2Width`).
* The degree check `Circuit.quotientFitsOk` passes at the trace height of every active circuit.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K]

section Defs

variable (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (w : ShardWitness F)

/-- The interpolant of values on the trace domain of `2 ^ k` rows. -/
noncomputable def traceInterp (k : ℕ) (v : ℕ → K) : K[X] :=
  Lagrange.interpolate (Finset.range (2 ^ k)) (fun r => M.gen k ^ r) v

/-- Column `col` of the main trace at position `pos`, as the interpolant of its rows. -/
noncomputable def mainInterp (pos col : ℕ) : K[X] :=
  traceInterp M (w.logDegrees.getD pos 0) fun r => M.base.toModel ((w.main pos r).getD col 0)

/-- The fixed and main columns at position `pos`, with no lookup trace and no quotient. -/
noncomputable def baseCols (pos : ℕ) : Columns K :=
  ⟨fixedCol M sys T (circuitAt w.active pos), mainInterp M w pos, fun _ => 0, fun _ => 0⟩

/-- The circuit at position `pos`. -/
def circAt (pos : ℕ) : Circuit F := sys.circuits.getD (circuitAt w.active pos) default

/-- The lookup sum entering position `p`, from `acc` entering the shard. -/
noncomputable def accChain (β γ acc : K) : ℕ → K
  | 0 => acc
  | p + 1 =>
    honestNext M.base.toModel (circAt sys w p) (2 ^ w.logDegrees.getD p 0)
      (M.gen (w.logDegrees.getD p 0)) (baseCols M sys T w p) β γ (accChain β γ acc p)

/-- Column `j` of the honest lookup trace at position `pos`. -/
noncomputable def stage2Interp (β γ acc : K) (pos j : ℕ) : K[X] :=
  traceInterp M (w.logDegrees.getD pos 0) fun r =>
    honestStage2 M.base.toModel M.extData (circAt sys w pos) (2 ^ w.logDegrees.getD pos 0)
      (M.gen (w.logDegrees.getD pos 0)) (baseCols M sys T w pos) β γ (accChain M sys T w β γ acc pos)
      r j

/-- The public values at position `pos`. -/
noncomputable def publicsAt (β γ acc : K) (pos : ℕ) : Array K :=
  M.extData.publics β γ (accChain M sys T w β γ acc pos) (accChain M sys T w β γ acc (pos + 1))

/-- The fixed, main and lookup columns at position `pos`. -/
noncomputable def fullCols (β γ acc : K) (pos : ℕ) : Columns K :=
  ⟨fixedCol M sys T (circuitAt w.active pos), mainInterp M w pos, stage2Interp M sys T w β γ acc pos,
    fun _ => 0⟩

/-- **The honest polynomials of a shard.** -/
noncomputable def honestShardPolys : ShardPolys K where
  main := mainInterp M w
  stage2 := stage2Interp M sys T w
  accOut β γ acc pos := accChain M sys T w β γ acc (pos + 1)
  quotient β γ acc α pos :=
    honestQuotientCols M.base.toModel M.extData (circAt sys w pos) (2 ^ w.logDegrees.getD pos 0)
      (M.gen (w.logDegrees.getD pos 0)) (fullCols M sys T w β γ acc pos)
      (publicsAt M sys T w β γ acc pos)
      (deltaScaled M.extData.d (2 ^ w.logDegrees.getD pos 0) (M.gen (w.logDegrees.getD pos 0))
        (publicsAt M sys T w β γ acc pos)) α

/-- **The zeros hold on the rows of the witness.** -/
def ZerosHold : Prop :=
  ∀ p ∈ (activeIndices w.active).zipIdx, ∀ r < 2 ^ w.logDegrees.getD p.2 0,
    ∀ z ∈ (sys.circuits.getD p.1 default).graph.zeros,
      (sweep M.base.toModel (sys.circuits.getD p.1 default).graph.nodes
        (pointRow (sys.circuits.getD p.1 default) (2 ^ w.logDegrees.getD p.2 0)
          (M.gen (w.logDegrees.getD p.2 0)) (baseCols M sys T w p.2) #[]
          (M.gen (w.logDegrees.getD p.2 0) ^ r))).getD z 0 = 0

/-- **No message of a row has a vanishing denominator**, for the lookup challenges `β`, `γ`. -/
def LookupsNonzero (β γ : K) : Prop :=
  ∀ p ∈ (activeIndices w.active).zipIdx, ∀ r < 2 ^ w.logDegrees.getD p.2 0,
    ∀ l ∈ (sys.circuits.getD p.1 default).graph.lookups,
      messageVal β γ (rowBuf M.base.toModel (sys.circuits.getD p.1 default)
        (2 ^ w.logDegrees.getD p.2 0) (M.gen (w.logDegrees.getD p.2 0)) (baseCols M sys T w p.2) r)
        l ≠ 0

end Defs

section Facts

variable {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F} {w : ShardWitness F}

/-- The sum entering position `pos` is `accChain` at `pos`. -/
theorem accIn_honestShardPolys (β γ acc : K) (pos : ℕ) :
    (honestShardPolys M sys T w).accIn β γ acc pos = accChain M sys T w β γ acc pos := by
  unfold ShardPolys.accIn
  split
  · next h => subst h; rfl
  · next h =>
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rfl

/-- The circuit of a member of the active positions. -/
theorem circuitAt_of_mem {active : Array Bool} {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices active).zipIdx) : circuitAt active pos = ci := by
  rw [List.mem_zipIdx_iff_getElem?] at hp
  rw [circuitAt, List.getD_eq_getElem?_getD, hp, Option.getD_some]

/-- A polynomial whose coefficients are in a subfield takes values in it at its points. -/
theorem eval_mem_of_coeff_mem (L : Subfield K) {p : K[X]} (hp : ∀ t, p.coeff t ∈ L) {x : K}
    (hx : x ∈ L) : p.eval x ∈ L := by
  rw [eval_eq_sum_range]
  exact sum_mem fun t _ => L.mul_mem (hp t) (L.pow_mem hx _)

/-- The generator of the trace domain is in the base field. -/
theorem gen_mem_baseField (M : StarkModel F EF K) (k : ℕ) : M.gen k ∈ baseField M :=
  ⟨_, rfl⟩

/-- Every coordinate of an element is in the base field. -/
theorem coord_mem_baseField (M : StarkModel F EF K) (y : K) {k : ℕ} (hk : k < M.extData.d) :
    M.extData.coord y k ∈ baseField M := by
  obtain ⟨x, rfl⟩ := M.surj y
  exact ⟨_, M.toBasis x k hk⟩

/-- An interpolant on the trace domain of base-field values takes base-field values at base-field
points. -/
theorem eval_traceInterp_mem (M : StarkModel F EF K) (k : ℕ) {v : ℕ → K}
    (hv : ∀ r, v r ∈ baseField M) {x : K} (hx : x ∈ baseField M) :
    (traceInterp M k v).eval x ∈ baseField M :=
  eval_interpolate_mem _ (fun r _ => (baseField M).pow_mem (gen_mem_baseField M k) r)
    (fun r _ => hv r) hx

/-- An interpolant on the trace domain has degree below its size. -/
theorem natDegree_traceInterp_lt (M : StarkModel F EF K) {k : ℕ}
    (hk : k ≤ TwoAdicOps.twoAdicity (F := F)) (v : ℕ → K) :
    (traceInterp M k v).natDegree < 2 ^ k := by
  have h := Lagrange.degree_interpolate_lt (s := Finset.range (2 ^ k))
    (v := fun r => M.gen k ^ r) v
    (fun a ha b hb hab => (M.generator _ hk).pow_inj (Finset.mem_coe.mp ha |> Finset.mem_range.mp)
      (Finset.mem_coe.mp hb |> Finset.mem_range.mp) hab)
  rw [Finset.card_range] at h
  by_cases h0 : traceInterp M k v = 0
  · rw [h0, natDegree_zero]; exact Nat.two_pow_pos k
  · exact (natDegree_lt_iff_degree_lt h0).mpr h

/-- An interpolant on the trace domain takes its values on the rows. -/
theorem eval_traceInterp (M : StarkModel F EF K) {k : ℕ}
    (hk : k ≤ TwoAdicOps.twoAdicity (F := F)) (v : ℕ → K) {r : ℕ} (hr : r < 2 ^ k) :
    (traceInterp M k v).eval (M.gen k ^ r) = v r :=
  Lagrange.eval_interpolate_at_node _
    (fun _a ha _b hb hab => (M.generator _ hk).pow_inj (Finset.mem_coe.mp ha |> Finset.mem_range.mp)
      (Finset.mem_coe.mp hb |> Finset.mem_range.mp) hab) (Finset.mem_range.mpr hr)

end Facts

/-! ## Truncated coordinates -/

section Trunc

/-- The extension structure with the coordinates beyond the degree set to zero. -/
def truncExt (E : ExtData K) : ExtData K where
  d := E.d
  basis := E.basis
  coord y k := if k < E.d then E.coord y k else 0
  d_pos := E.d_pos
  basis_zero := E.basis_zero
  sum_coord y := by
    conv_rhs => rw [← E.sum_coord y]
    exact Finset.sum_congr rfl fun k hk => by simp only [Finset.mem_range.mp hk, ↓reduceIte]

theorem truncExt_table (E : ExtData K) : (truncExt E).table = E.table := by
  unfold ExtData.table
  congr 1
  funext t
  show (if t.val % E.d < E.d then _ else 0) = _
  simp only [Nat.mod_lt _ E.d_pos, ↓reduceIte]
  rfl

theorem truncExt_publics (E : ExtData K) (β γ a b : K) :
    (truncExt E).publics β γ a b = E.publics β γ a b := by
  unfold ExtData.publics
  congr 1
  refine List.flatMap_congr fun x _ => List.map_congr_left fun k hk => ?_
  show (if k < E.d then _ else 0) = _
  simp only [show k < E.d from List.mem_range.mp hk, ↓reduceIte]

theorem honestStage2_truncExt {F : Type} (ι : F → K) (E : ExtData K) (c : Circuit F) (n : ℕ)
    (g : K) (cols : Columns K) (β γ acc : K) (r j : ℕ) :
    honestStage2 ι (truncExt E) c n g cols β γ acc r j = honestStage2 ι E c n g cols β γ acc r j := by
  by_cases hj : j < lookupGroups c.graph.lookups.size c.lookupGroupSize * E.d
  · simp only [honestStage2, truncExt, hj, ↓reduceIte, Nat.mod_lt _ E.d_pos]
  · simp only [honestStage2, truncExt, hj, ↓reduceIte]

end Trunc

/-! ## The polynomials are honest -/

section Main

variable (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (w : ShardWitness F)

omit [FieldOps F] [TwoAdicOps F] in
/-- What the shape check of the witness says of an active position. -/
theorem shardWitnessOk_pos (hw : shardWitnessOk sys w = true) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices w.active).zipIdx) :
    w.logDegrees.getD pos 0 ≤ sys.maxLogDegree ∧
      ((sys.circuits.getD ci default).preprocessedHeight = 0 ∨
        2 ^ w.logDegrees.getD pos 0 = (sys.circuits.getD ci default).preprocessedHeight) := by
  simp only [shardWitnessOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq] at hw
  have h := hw.2 _ hp
  exact ⟨h.1.1, h.2⟩

/-- The fixed columns of a circuit have degree below its trace height and base-field values. -/
theorem fixedCol_facts (hT : fixedTraceOk sys T = true) (hw : shardWitnessOk sys w = true)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F)) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices w.active).zipIdx) (j : ℕ) :
    (fixedCol M sys T ci j).natDegree < 2 ^ w.logDegrees.getD pos 0 ∧
      ∀ x ∈ baseField M, (fixedCol M sys T ci j).eval x ∈ baseField M := by
  obtain ⟨hk, hh⟩ := shardWitnessOk_pos sys w hw hp
  unfold fixedCol
  split
  · next hfix =>
    obtain ⟨-, hpow, -, hsize⟩ := fixedTraceOk_spec hT hfix
    have hlog : fixedLog T ci = w.logDegrees.getD pos 0 := by
      have hne : (sys.circuits.getD ci default).preprocessedHeight ≠ 0 := by
        rw [hpow]; exact (Nat.two_pow_pos _).ne'
      rcases hh with h0 | h2
      · exact absurd h0 hne
      · rw [fixedLog, hsize, ← h2, Nat.log2_two_pow]
    refine ⟨?_, fun x hx => ?_⟩
    · have hd := degree_fixedInterp_lt M T ci j (hlog ▸ hk.trans htwo)
      rw [hlog] at hd
      by_cases h0 : fixedInterp M T ci j = 0
      · rw [h0, natDegree_zero]; exact Nat.two_pow_pos _
      · exact (natDegree_lt_iff_degree_lt h0).mpr hd
    · exact eval_interpolate_mem _ (fun r _ => (baseField M).pow_mem (gen_mem_baseField M _) r)
        (fun r _ => ⟨_, rfl⟩) hx
  · exact ⟨by rw [natDegree_zero]; exact Nat.two_pow_pos _,
      fun x _ => by rw [eval_zero]; exact (baseField M).zero_mem⟩

/-- **The honest polynomials of a shard are honest.** For a witness that passes the shape check,
whose zeros hold on its rows and whose messages have nonzero denominators for `β`, `γ`, the
polynomials `honestShardPolys` satisfy `ShardPolys.Honest` for `β`, `γ` and every lookup sum
`acc` entering the shard. -/
theorem honestShardPolys_honest (hindep : M.extData.IndepOver (baseField M))
    (hT : fixedTraceOk sys T = true) (hw : shardWitnessOk sys w = true)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hplain : ∀ p ∈ (activeIndices w.active).zipIdx,
      (sys.circuits.getD p.1 default).LookupsPlain ∧ (sys.circuits.getD p.1 default).ZerosPlain)
    (hwidth : ∀ p ∈ (activeIndices w.active).zipIdx,
      (sys.circuits.getD p.1 default).stage2Width =
        lookupGroups (sys.circuits.getD p.1 default).graph.lookups.size
          (sys.circuits.getD p.1 default).lookupGroupSize * M.extData.d)
    (hfit : ∀ p ∈ (activeIndices w.active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk (w.logDegrees.getD p.2 0) = true)
    (hzeros : ZerosHold M sys T w) (β γ acc : K) (hne : LookupsNonzero M sys T w β γ) :
    (honestShardPolys M sys T w).Honest M sys T w β γ acc := by
  have hk : ∀ {ci pos : ℕ}, (ci, pos) ∈ (activeIndices w.active).zipIdx →
      w.logDegrees.getD pos 0 ≤ TwoAdicOps.twoAdicity (F := F) := fun hp =>
    (shardWitnessOk_pos sys w hw hp).1.trans htwo
  have hstage2Mem : ∀ pos j r, honestStage2 M.base.toModel M.extData (circAt sys w pos)
      (2 ^ w.logDegrees.getD pos 0) (M.gen (w.logDegrees.getD pos 0)) (baseCols M sys T w pos) β γ
      (accChain M sys T w β γ acc pos) r j ∈ baseField M := by
    intro pos j r
    unfold honestStage2
    split
    · exact coord_mem_baseField M _ (Nat.mod_lt _ M.extData.d_pos)
    · exact (baseField M).zero_mem
  refine ⟨fun α p hp col => ?_, fun α p hp col x hx => ?_, fun α p hp => ?_⟩
  · obtain ⟨ci, pos⟩ := p
    refine ⟨natDegree_traceInterp_lt M (hk hp) _, natDegree_traceInterp_lt M (hk hp) _, ?_⟩
    exact natDegree_honestQuotientCols_lt _ _ _ _ _ _ _ _ _ _
  · obtain ⟨ci, pos⟩ := p
    refine ⟨eval_traceInterp_mem M _ (fun r => ⟨_, rfl⟩) hx,
      eval_traceInterp_mem M _ (fun r => hstage2Mem pos col r) hx, ?_⟩
    refine eval_mem_of_coeff_mem _ (fun t => ?_) hx
    show (honestQuotientCols _ _ _ _ _ _ _ _ α col).coeff t ∈ _
    rcases coeff_honestQuotientCols _ _ _ _ _ _ _ _ α col t with h | ⟨y, h⟩
    · rw [h]; exact (baseField M).zero_mem
    · rw [h]; exact coord_mem_baseField M y (Nat.mod_lt _ M.extData.d_pos)
  · obtain ⟨ci, pos⟩ := p
    have hfit' := hfit (ci, pos) hp
    dsimp only at hfit'
    have hci := circuitAt_of_mem hp
    have hkp := hk hp
    have hg : IsPrimitiveRoot (M.gen (w.logDegrees.getD pos 0)) (2 ^ w.logDegrees.getD pos 0) :=
      M.generator _ hkp
    set k := w.logDegrees.getD pos 0 with hkdef
    set c := sys.circuits.getD ci default with hcdef
    have hcirc : circAt sys w pos = c := by rw [circAt, hci]
    have hfixed := fixedCol_facts M sys T w hT hw htwo hp
    have hbase : baseCols M sys T w pos =
        ⟨fixedCol M sys T ci, mainInterp M w pos, fun _ => 0, fun _ => 0⟩ := by
      rw [baseCols, hci]
    have hnext : accChain M sys T w β γ acc (pos + 1) =
        honestNext M.base.toModel c (2 ^ k) (M.gen k) (baseCols M sys T w pos) β γ
          (accChain M sys T w β γ acc pos) := by
      rw [accChain, hcirc]
    rw [accIn_honestShardPolys]
    show compPoly M.base.toModel M.extData.d M.extData.table c (2 ^ k) (M.gen k)
        ⟨fixedCol M sys T ci, mainInterp M w pos, stage2Interp M sys T w β γ acc pos,
          honestQuotientCols M.base.toModel M.extData (circAt sys w pos) (2 ^ k) (M.gen k)
            (fullCols M sys T w β γ acc pos) (publicsAt M sys T w β γ acc pos)
            (deltaScaled M.extData.d (2 ^ k) (M.gen k) (publicsAt M sys T w β γ acc pos)) α⟩
        (M.extData.publics β γ (accChain M sys T w β γ acc pos)
          (accChain M sys T w β γ acc (pos + 1)))
        (deltaScaled M.extData.d (2 ^ k) (M.gen k) (M.extData.publics β γ
          (accChain M sys T w β γ acc pos) (accChain M sys T w β γ acc (pos + 1)))) α =
      (X ^ 2 ^ k - 1) * Model.quotientPoly M.extData.basis M.extData.d (2 ^ k) c.quotientDegree
        ⟨fixedCol M sys T ci, mainInterp M w pos, stage2Interp M sys T w β γ acc pos,
          honestQuotientCols M.base.toModel M.extData (circAt sys w pos) (2 ^ k) (M.gen k)
            (fullCols M sys T w β γ acc pos) (publicsAt M sys T w β γ acc pos)
            (deltaScaled M.extData.d (2 ^ k) (M.gen k) (publicsAt M sys T w β γ acc pos)) α⟩
    have hfull : fullCols M sys T w β γ acc pos =
        ⟨fixedCol M sys T ci, mainInterp M w pos, stage2Interp M sys T w β γ acc pos,
          fun _ => 0⟩ := by
      rw [fullCols, hci]
    rw [hcirc, hfull, show M.extData.publics β γ (accChain M sys T w β γ acc pos)
      (accChain M sys T w β γ acc (pos + 1)) = publicsAt M sys T w β γ acc pos from rfl]
    refine compPoly_eq_vanishing_mul_honestQuotient M.base.toModel M.extData c hg
      ⟨fixedCol M sys T ci, mainInterp M w pos, stage2Interp M sys T w β γ acc pos, fun _ => 0⟩
      (fun j => (hfixed j).1) (fun j => natDegree_traceInterp_lt M hkp _)
      (fun j => natDegree_traceInterp_lt M hkp _) (publicsAt M sys T w β γ acc pos)
      (deltaScaled M.extData.d (2 ^ k) (M.gen k) (publicsAt M sys T w β γ acc pos)) α (fun r hr i => ?_) hfit'
    obtain ⟨hlp, hzp⟩ := hplain _ hp
    by_cases hi : i < c.graph.zeros.size
    · -- a zero of the graph
      rw [getD_constraintVals_zero _ _ _ _ _ _ hi]
      obtain ⟨kk, hkk, hzk⟩ := hzp
      have hmem : c.graph.zeros.getD i 0 ∈ c.graph.zeros := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
        exact Array.getElem_mem hi
      have hagree : RowAgree
          (pointRow c (2 ^ k) (M.gen k)
            ⟨fixedCol M sys T ci, mainInterp M w pos, stage2Interp M sys T w β γ acc pos,
              fun _ => 0⟩
            (publicsAt M sys T w β γ acc pos) (M.gen k ^ r))
          (pointRow c (2 ^ k) (M.gen k) (baseCols M sys T w pos) #[] (M.gen k ^ r)) := by
        rw [hbase]
        constructor <;> rfl
      rw [getD_sweep_congr_of_plain M.base.toModel c.graph.nodes kk hkk hagree (hzk _ hmem)]
      exact hzeros _ hp r hr _ hmem
    · -- a lookup constraint
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
      have hn : ((2 ^ k : ℕ) : K) ≠ 0 := by
        have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
        exact (hg.neZero').out
      have h := honest_constraintVals_logup_eq_zero (truncExt M.extData) (baseField M) hindep
        (fun y kk => by
          show (if kk < M.extData.d then _ else 0) ∈ _
          split
          · exact coord_mem_baseField M y ‹_›
          · exact (baseField M).zero_mem)
        M.base.toModel (fun a => ⟨a, rfl⟩) c hlp (hwidth _ hp) hg (gen_mem_baseField M k) hn
        (baseCols M sys T w pos)
        ⟨fixedCol M sys T ci, mainInterp M w pos, stage2Interp M sys T w β γ acc pos,
          fun _ => 0⟩
        (fun jj rr _ => by rw [hbase]; exact (hfixed jj).2 _ ((baseField M).pow_mem
          (gen_mem_baseField M k) rr))
        (fun jj rr _ => by
          rw [hbase]
          exact eval_traceInterp_mem M _ (fun r => ⟨_, rfl⟩)
            ((baseField M).pow_mem (gen_mem_baseField M k) rr))
        (by rw [hbase]) (by rw [hbase]) β γ (accChain M sys T w β γ acc pos)
        (fun jj rr hrr => by
          rw [honestStage2_truncExt]
          show (traceInterp M k _).eval _ = _
          rw [eval_traceInterp M hkp _ hrr, hcirc])
        (fun rr hrr l hl => hne _ hp rr hrr l hl) hr j
      rw [truncExt_table, truncExt_publics, ← hnext] at h
      exact h

end Main

end Cryptix.CertiFRI.Exec.Stark
