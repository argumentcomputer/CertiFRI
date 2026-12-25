import CryptixProofs.CertiFRI.Exec.Stark.JohnsonLookups

/-!
# Pinning a member of a Johnson ball by an out-of-domain sample

Beyond the unique-decoding radius the stage-1 columns of an active circuit are
explained by every member of its stage-1 ball (`InBall1`), which has at most
`L` members. Lookup balance is a property of a *selection*, one member per
active circuit of every shard, and there are up to `L ^ P` selections for `P`
pairs (shard, circuit). This file proves what an out-of-domain sample `z₀`,
drawn after the stage-1 commitments and before the lookup challenges, buys.

Two distinct tuples of polynomials of degree at most `d` differ in some
coordinate, and that coordinate's difference has at most `d` roots. So at most
a fraction `C(L, 2) * d / |K|` of the points `z₀` let two distinct members of
a set of at most `L` tuples agree at `z₀` on every coordinate. Outside that
fraction the values at `z₀` determine at most one member. Over the pairs of a
batch the union is additive: `C(L, 2) * Σ d / |K|`, the sum of the degree
bounds `2 ^ k` of the pairs, which the headers fix before `z₀` and the row
budget `rows` bounds (`RowBudgetOk`). Once the claimed values
at `z₀` are fixed, the selection they pin is unique, and each lookup challenge
is a single Schwartz–Zippel event with no factor `L`.

## Contents

* `AgreeAt`, `fractionLE_agreeAt`: two distinct tuples agree at `z` on every
  coordinate for at most a fraction `d / |K|` of the points.
* `PinFails`, `fractionLE_pinFails`, `eq_of_not_pinFails`,
  `card_pinned_le_one`: **the pinning lemma** for a finite set of at most `L`
  tuples.
* `PinFail1`, `fractionLE_pinFail1`: the pinning lemma for the stage-1 ball of
  one active circuit, at degree `2 ^ k`.
* `shardPairs`, `sum_shardPairs_eq_preambleRows`: the pairs (shard, active
  circuit) of a preamble, whose weighted trace heights sum to the rows of the
  preamble (`Admissible.preambleRows`).
* `PinFailBatch`, `fractionLE_pinFailBatch`: the union over all pairs of a
  preamble within the row budget, additive: `C(L, 2) * rows / |K|`.
* `length_batchItemsJ_le_rows`: the lookup messages of a batch, at most
  `rowItemBound` under the row budget `lookupRows`.
* `Selection`, `batchItemsJ`, `SelInBall1`, `SelPinned`: selections of one
  stage-1 tuple per pair, the lookup messages of the whole batch for a
  selection, and the selections that the claimed values at `z₀` pin.
* `PinBetaFail`, `PinGammaFail`, `fractionLE_pinBetaFail`,
  `fractionLE_pinGammaFail`: once `z₀` pins, the lookup challenges cost
  `2 * n / |K|` and `2 * n * len / |K|`, the unique-decoding errors.
* `PinnedDoomed`, `fractionLE_pinnedDoomed_zero`, `_one`, `_two`: the three
  rounds `z₀`, `β`, `γ` as a state function, each round bounded for every
  choice of the claimed values made after `z₀`; `_one_bounds`, `_two_bounds`:
  `2 * rowItemBound / |K|` and `2 * rowItemBound * lenBound / |K|`.
* `SelBetaFail`, `SelGammaFail`, `fractionLE_selBetaFail`,
  `fractionLE_selGammaFail`: without pinning, the lookup challenges of a batch
  with `P` pairs cost the union bound `L ^ P` over selections.
* `lookupSum_batchItemsJ_eq_zero`: the sum identity of a batch, for one tuple
  satisfying the constraints per pair: the verifier's checks on the
  accumulators make the lookup sum of all messages of the batch vanish.
* `balanced_of_pinned_johnson`, `balanced_of_sel_johnson`: one witness for
  constraints and balance across all circuits and shards, with pinning (round
  errors free of `L`) and without (round errors `L ^ P` times larger).

The state-function results are about an abstract protocol: they assume that the
claimed values at `z₀` are absorbed before `β` and that every member of a ball
the final witness comes from matches them (`SelPinned`). For a verifier that
opens the stage-1 matrices at `z₀`, the latter is what the opening proof
establishes: `Exec/Stark/PinnedLink.lean` and `Exec/Stark/JohnsonPinnedBatch.lean`
prove it for `verifyBatchPinned`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

/-! ## The pinning lemma -/

section Pinning

variable {K : Type} [Field K] [DecidableEq K]

/-- Two tuples of polynomials take the same value at `z` on every coordinate. -/
def AgreeAt {m : ℕ} (s t : Fin m → K[X]) (z : K) : Prop :=
  ∀ i, (s i).eval z = (t i).eval z

omit [DecidableEq K] in
/-- Two distinct tuples of polynomials of degree at most `d` agree at `z` on
every coordinate for at most a fraction `d / |K|` of the points `z`. -/
theorem fractionLE_agreeAt [Fintype K] {m d : ℕ} {s t : Fin m → K[X]} (hst : s ≠ t)
    (hs : ∀ i, (s i).natDegree ≤ d) (ht : ∀ i, (t i).natDegree ≤ d) :
    FractionLE (AgreeAt s t) (d / Fintype.card K) := by
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
    by_contra h
    push Not at h
    exact hst (funext h)
  refine ((fractionLE_eval_eq_zero (sub_ne_zero.mpr hi)).mono_left fun z hz => ?_).mono_right ?_
  · rw [eval_sub, hz i, sub_self]
  · exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((natDegree_sub_le _ _).trans (max_le (hs i) (ht i)))) (Nat.cast_nonneg _)

/-- **`z` fails to pin `S`**: two distinct members of `S` agree at `z` on every
coordinate. -/
def PinFails {m : ℕ} (S : Finset (Fin m → K[X])) (z : K) : Prop :=
  ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ AgreeAt s t z

/-- **The pinning lemma.** For a set of at most `L` tuples of polynomials of
degree at most `d`, at most a fraction `C(L, 2) * d / |K|` of the points `z`
let two distinct members agree at `z` on every coordinate. -/
theorem fractionLE_pinFails [Fintype K] {m d L : ℕ} {S : Finset (Fin m → K[X])}
    (hS : S.card ≤ L) (hdeg : ∀ s ∈ S, ∀ i, (s i).natDegree ≤ d) :
    FractionLE (PinFails S) (L.choose 2 * ((d : ℝ) / Fintype.card K)) := by
  have hpairs : (S.powersetCard 2).card ≤ L.choose 2 := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose 2 hS
  refine (fractionLE_exists_mem_finset
    (p := fun u z => ∃ s ∈ u, ∃ t ∈ u, s ≠ t ∧ AgreeAt s t z) (by positivity) hpairs
    fun u hu => ?_).mono_left fun z hz => ?_
  · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hu
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    refine (fractionLE_agreeAt hab (hdeg a (hsub (by simp))) (hdeg b (hsub (by simp)))).mono_left
      fun z ⟨s, hs, t, ht, hst, hagree⟩ => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact absurd rfl hst
    · exact hagree
    · exact fun i => (hagree i).symm
    · exact absurd rfl hst
  · obtain ⟨s, hs, t, ht, hst, hagree⟩ := hz
    refine ⟨{s, t}, Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, Finset.card_pair hst⟩,
      s, by simp, t, by simp, hst, hagree⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption

omit [DecidableEq K] in
/-- Where `z` pins `S`, two members of `S` that agree at `z` are equal. -/
theorem eq_of_not_pinFails {m : ℕ} {S : Finset (Fin m → K[X])} {z : K} (h : ¬ PinFails S z)
    {s t : Fin m → K[X]} (hs : s ∈ S) (ht : t ∈ S) (hst : AgreeAt s t z) : s = t := by
  by_contra hne
  exact h ⟨s, hs, t, ht, hne, hst⟩

omit [DecidableEq K] in
/-- **The values at a pinning point determine at most one member**: for every
vector of claimed values `y`, at most one member of `S` takes the values `y` at
`z`. -/
theorem card_pinned_le_one {m : ℕ} {S : Finset (Fin m → K[X])} {z : K} (h : ¬ PinFails S z)
    (y : Fin m → K) [DecidablePred fun s : Fin m → K[X] => ∀ i, (s i).eval z = y i] :
    (S.filter fun s => ∀ i, (s i).eval z = y i).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun s hs t ht => ?_
  obtain ⟨hsS, hsy⟩ := Finset.mem_filter.mp hs
  obtain ⟨htS, hty⟩ := Finset.mem_filter.mp ht
  exact eq_of_not_pinFails h hsS htS fun i => by rw [hsy i, hty i]

omit [DecidableEq K] in
/-- The lookup sum of a `flatMap` is the sum of the lookup sums. -/
theorem lookupSum_flatMap {α : Type} (β γ : K) (f : α → List (K × List K)) (l : List α) :
    lookupSum β γ (l.flatMap f) = (l.map fun a => lookupSum β γ (f a)).sum := by
  induction l with
  | nil => simp [lookupSum]
  | cons a l ih => rw [List.flatMap_cons, lookupSum_append, ih, List.map_cons, List.sum_cons]

end Pinning

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-! ## Pinning a stage-1 ball -/

section Ball1Pin

variable (M : StarkModel F EF K) (sys : System F D)

/-- **`z` fails to pin the stage-1 ball** of the active circuit `p`: two
distinct members of the ball agree at `z` on every `pre` and `main`
coordinate. -/
def PinFail1 (com : Compiled.Committed K D) (active : Array Bool) (logDegrees : Array ℕ)
    (stage1 : D) (θ : ℝ) (p : ℕ × ℕ) (z : K) : Prop :=
  ∃ s t : Fin (w1 (sys.circuits.getD p.1 default)) → K[X],
    InBall1 M sys com active logDegrees stage1 θ p s ∧
      InBall1 M sys com active logDegrees stage1 θ p t ∧ s ≠ t ∧ AgreeAt s t z

variable {M sys}

/-- A member of a stage-1 ball has coordinates of degree at most `2 ^ k`. -/
theorem natDegree_le_of_inBall1 {com : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 : D} {θ : ℝ} {p : ℕ × ℕ} {m : ℕ} {v : Fin m → K[X]}
    (h : InBall1 M sys com active logDegrees stage1 θ p v) (i : Fin m) :
    (v i).natDegree ≤ 2 ^ logDegrees.getD p.2 0 :=
  natDegree_le_iff_degree_le.mpr (Order.le_of_lt_succ (by exact_mod_cast h.1 i))

/-- **The pinning lemma for a stage-1 ball.** In the Johnson regime, for an
active circuit whose coset exists in the field, at most a fraction
`C(L, 2) * 2 ^ k / |K|` of the points `z` let two distinct members of its
stage-1 ball agree at `z`, for a trace of `2 ^ k` rows. -/
theorem fractionLE_pinFail1 [Fintype K] (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 : D) {θ : ℝ} (p : ℕ × ℕ) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hh : logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) :
    FractionLE (PinFail1 M sys com active logDegrees stage1 θ p)
      (L.choose 2 * (((2 ^ logDegrees.getD p.2 0 : ℕ) : ℝ) / Fintype.card K)) := by
  classical
  obtain ⟨S, hS, hmem⟩ := exists_ball1Finset (M := M) (sys := sys) com active logDegrees stage1 p
    (w1 (sys.circuits.getD p.1 default)) hθ0 hθ1 hgap hL hh
  set S' := S.filter fun v => InBall1 M sys com active logDegrees stage1 θ p v
  have hS' : S'.card ≤ L := (Finset.card_filter_le _ _).trans hS
  refine (fractionLE_pinFails hS' fun v hv i =>
    natDegree_le_of_inBall1 (Finset.mem_filter.mp hv).2 i).mono_left fun z hz => ?_
  obtain ⟨s, t, hs, ht, hst, hagree⟩ := hz
  exact ⟨s, Finset.mem_filter.mpr ⟨hmem s hs, hs⟩, t, Finset.mem_filter.mpr ⟨hmem t ht, ht⟩,
    hst, hagree⟩

end Ball1Pin

/-! ## All pairs of a batch -/

section Pairs

/-- **The pairs of a preamble**: `(h, hdr, p)` for the header `hdr` at position
`h` and every active circuit `p = (ci, pos)` of it. -/
def shardPairs (pre : BatchPreamble F D) : List (ℕ × ShardHeader F D × (ℕ × ℕ)) :=
  pre.headers.toList.zipIdx.flatMap fun e =>
    (activeIndices e.1.active).zipIdx.map fun p => (e.2, e.1, p)

omit [FieldOps F] in
theorem mem_shardPairs {pre : BatchPreamble F D} {e : ShardHeader F D × ℕ}
    (he : e ∈ pre.headers.toList.zipIdx) {p : ℕ × ℕ} (hp : p ∈ (activeIndices e.1.active).zipIdx) :
    (e.2, e.1, p) ∈ shardPairs pre :=
  List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨p, hp, rfl⟩⟩

omit [FieldOps F] in
theorem header_mem_of_mem_shardPairs {pre : BatchPreamble F D}
    {q : ℕ × ShardHeader F D × (ℕ × ℕ)} (hq : q ∈ shardPairs pre) :
    q.2.1 ∈ pre.headers ∧ q.2.2 ∈ (activeIndices q.2.1.active).zipIdx := by
  obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  refine ⟨Array.mem_toList_iff.mp ?_, hp⟩
  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp he)

omit [FieldOps F] [TwoAdicOps F] in
/-- A preamble within the bounds has at most `B.shards * circuits` pairs. -/
theorem length_shardPairs_le {sys : System F D} {B : Bounds} {pre : BatchPreamble F D}
    (hpre : PreOk sys B pre) : (shardPairs pre).length ≤ B.shards * sys.circuits.size := by
  rw [shardPairs, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ sys.circuits.size fun x hx => ?_).trans ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have hhdr : e.1 ∈ pre.headers :=
      Array.mem_toList_iff.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp he))
    rw [List.length_map, List.length_zipIdx, ← (hpre.header _ hhdr).active, activeIndices]
    exact (List.length_filter_le _ _).trans (List.length_range).le
  · rw [List.length_map, List.length_zipIdx, Array.length_toList, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hpre.shards

omit [FieldOps F] [TwoAdicOps F] in
/-- **The weighted rows of a preamble are a sum over its pairs**: for every pair
(shard, active circuit), the trace height `2 ^ k` of its header times the
weight `w` of its circuit (`Admissible.preambleRows`). -/
theorem sum_shardPairs_eq_preambleRows (sys : System F D) (w : Circuit F → ℕ)
    (pre : BatchPreamble F D) :
    ((shardPairs pre).map fun q =>
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 * w (sys.circuits.getD q.2.2.1 default)).sum =
      Admissible.preambleRows w sys pre := by
  have hl : ∀ l : List (ShardHeader F D × ℕ),
      ((l.flatMap fun e => (activeIndices e.1.active).zipIdx.map fun p => (e.2, e.1, p)).map
        fun q : ℕ × ShardHeader F D × (ℕ × ℕ) =>
          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 * w (sys.circuits.getD q.2.2.1 default)).sum =
        (l.map fun e => Admissible.headerRows w sys e.1).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
        List.map_map]
      rfl
  rw [shardPairs, hl, Admissible.preambleRows]
  conv_rhs => rw [← List.zipIdx_map_fst 0 pre.headers.toList, List.map_map]
  rfl

omit [FieldOps F] [TwoAdicOps F] in
/-- The rows of a preamble within the row budgets: the trace heights of its
pairs sum to at most `B.rows`. -/
theorem sum_shardPairs_le_rows {sys : System F D} {B : Bounds} {pre : BatchPreamble F D}
    (h : RowBudgetOk sys B pre) :
    ((shardPairs pre).map fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0).sum ≤ B.rows := by
  have e := sum_shardPairs_eq_preambleRows sys (fun _ => 1) pre
  simp only [Nat.mul_one] at e
  exact e ▸ h.rows

variable (M : StarkModel F EF K) (sys : System F D)

/-- **`z` fails to pin some stage-1 ball of the batch**: for some pair
(shard, active circuit), two distinct members of its stage-1 ball agree at
`z`. -/
def PinFailBatch (com : Compiled.Committed K D) (θ : ℝ) (pre : BatchPreamble F D) (z : K) :
    Prop :=
  ∃ q ∈ shardPairs pre,
    PinFail1 M sys com q.2.1.active q.2.1.logDegrees q.2.1.stage1Commit θ q.2.2 z

variable {M sys}

/-- **The pinning round, over a batch.** For a preamble within the row budget
`rows` whose trace domains exist in the field, at most a fraction
`C(L, 2) * rows / |K|` of the points `z` fail to pin some stage-1 ball: the
union over pairs is additive, a pair of trace height `2 ^ k` contributing
`C(L, 2) * 2 ^ k / |K|`. -/
theorem fractionLE_pinFailBatch [Fintype K] (com : Compiled.Committed K D) {θ : ℝ} {B : Bounds}
    {pre : BatchPreamble F D} (hrows : RowBudgetOk sys B pre) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) :
    FractionLE (PinFailBatch M sys com θ pre) ((L.choose 2 * B.rows : ℕ) / Fintype.card K) := by
  have hl := FractionLE.exists_mem_list_nat (shardPairs pre)
    (p := fun q => PinFail1 M sys com q.2.1.active q.2.1.logDegrees q.2.1.stage1Commit θ q.2.2)
    (fun q => L.choose 2 * 2 ^ q.2.1.logDegrees.getD q.2.2.2 0) fun q hq =>
      (fractionLE_pinFail1 com _ _ _ q.2.2 hθ0 hθ1 hgap hL (htwo q hq)).mono_right
        (le_of_eq (by push_cast; ring))
  refine hl.mono_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _))
  rw [List.sum_map_mul_left]
  exact Nat.mul_le_mul_left _ (sum_shardPairs_le_rows hrows)

end Pairs

/-! ## Selections and the lookup messages of a batch -/

section Selections

variable (M : StarkModel F EF K) (sys : System F D)

/-- **A selection**: a stage-1 tuple for the active circuit `p = (ci, pos)` of
the shard at position `h`, for every `h` and `p`. Only the values at the pairs
of the preamble matter. -/
abbrev Selection := ℕ → (p : ℕ × ℕ) → Fin (w1 (sys.circuits.getD p.1 default)) → K[X]

/-- **The lookup messages of a batch for a selection**: for every shard, its
public claims and the messages of its active circuits read off the selected
tuples; then the messages of the batch. -/
noncomputable def batchItemsJ (pre : BatchPreamble F D) (sel : Selection (K := K) sys) :
    List (K × List K) :=
  pre.headers.toList.zipIdx.flatMap (fun e =>
      claimItems M e.1.claims ++ (activeIndices e.1.active).zipIdx.flatMap fun p =>
        stage1Items M sys e.1 p (sel e.2 p)) ++
    msgItems M pre

/-- Every selected tuple lies in the stage-1 ball of its pair. -/
def SelInBall1 (com : Compiled.Committed K D) (θ : ℝ) (pre : BatchPreamble F D)
    (sel : Selection (K := K) sys) : Prop :=
  ∀ q ∈ shardPairs pre,
    InBall1 M sys com q.2.1.active q.2.1.logDegrees q.2.1.stage1Commit θ q.2.2 (sel q.1 q.2.2)

/-- **The selection is pinned by the claimed values** `y h p i` (coordinate `i`
of the stage-1 tuple of pair `(h, p)`) at the point `z`. -/
def SelPinned (pre : BatchPreamble F D) (z : K) (y : ℕ → ℕ × ℕ → ℕ → K)
    (sel : Selection (K := K) sys) : Prop :=
  ∀ q ∈ shardPairs pre, ∀ i, (sel q.1 q.2.2 i).eval z = y q.1 q.2.2 i

variable {M sys}

omit [DecidableEq K] in
/-- The messages of a batch only read the selection at the pairs of the
preamble. -/
theorem batchItemsJ_congr {pre : BatchPreamble F D} {sel sel' : Selection (K := K) sys}
    (h : ∀ q ∈ shardPairs pre, sel q.1 q.2.2 = sel' q.1 q.2.2) :
    batchItemsJ M sys pre sel = batchItemsJ M sys pre sel' := by
  unfold batchItemsJ
  refine congrArg (· ++ msgItems M pre) (List.flatMap_congr fun e he => ?_)
  refine congrArg (claimItems M e.1.claims ++ ·) (List.flatMap_congr fun p hp => ?_)
  rw [h _ (mem_shardPairs he hp)]

omit [FieldOps F] [TwoAdicOps F] in
/-- An entry of a list of numbers is at most their maximum. -/
private theorem le_foldr_max_sel {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

omit [DecidableEq K] in
/-- The messages a circuit sends on its trace, read off a stage-1 tuple: one per
row and lookup. -/
theorem length_stage1Items (hdr : ShardHeader F D) (p : ℕ × ℕ)
    (s : Fin (w1 (sys.circuits.getD p.1 default)) → K[X]) :
    (stage1Items M sys hdr p s).length =
      2 ^ hdr.logDegrees.getD p.2 0 * (sys.circuits.getD p.1 default).graph.lookups.size := by
  simp [stage1Items, colsItems, circuitItems, List.length_flatMap]

omit [FieldOps F] [TwoAdicOps F] in
/-- The circuits of the active positions of a bitmap of one bit per circuit
are a sublist of the circuits: a sum over them of nonnegative terms is at most
the sum over all circuits. -/
private theorem sum_active_le {active : Array Bool} (hact : active.size = sys.circuits.size)
    (g : Circuit F → ℕ) :
    ((activeIndices active).map fun ci => g (sys.circuits.getD ci default)).sum ≤
      (sys.circuits.toList.map g).sum := by
  have hrange : (List.range sys.circuits.size).map (fun ci => g (sys.circuits.getD ci default)) =
      sys.circuits.toList.map g := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using h2),
      Option.getD_some]
  rw [← hrange, activeIndices, hact]
  exact (List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _

omit [DecidableEq K] in
/-- **The number of lookup messages of a batch for a selection** is at most
`itemBound`, for a preamble within the size bounds. -/
theorem length_batchItemsJ_le {B : Bounds} {pre : BatchPreamble F D} (hpre : PreOk sys B pre)
    (sel : Selection (K := K) sys) : (batchItemsJ M sys pre sel).length ≤ itemBound sys B := by
  set Cs := (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size).sum
  have hshard : ∀ e ∈ pre.headers.toList.zipIdx,
      (claimItems M e.1.claims ++ (activeIndices e.1.active).zipIdx.flatMap fun p =>
        stage1Items M sys e.1 p (sel e.2 p)).length ≤ B.claims + Cs := by
    intro e he
    have hok := hpre.header _
      (Array.mem_toList_iff.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp he)))
    rw [List.length_append, claimItems, List.length_map, Array.length_toList, List.length_flatMap]
    refine Nat.add_le_add hok.claims ?_
    calc (((activeIndices e.1.active).zipIdx.map fun p =>
            (stage1Items M sys e.1 p (sel e.2 p)).length)).sum
        ≤ (((activeIndices e.1.active).zipIdx.map fun p =>
            2 ^ sys.maxLogDegree * (sys.circuits.getD p.1 default).graph.lookups.size)).sum := by
          refine List.sum_le_sum fun p _ => ?_
          rw [length_stage1Items]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (hok.logDegree_le _))
      _ = ((activeIndices e.1.active).map fun ci =>
            2 ^ sys.maxLogDegree * (sys.circuits.getD ci default).graph.lookups.size).sum := by
          conv_rhs => rw [← List.zipIdx_map_fst 0 (activeIndices e.1.active), List.map_map]
          rfl
      _ ≤ Cs := sum_active_le hok.active fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size
  rw [batchItemsJ, List.length_append, List.length_flatMap, itemBound]
  refine Nat.add_le_add ?_ (by rw [msgItems, List.length_map, Array.length_toList]; exact
    hpre.messages)
  refine (List.sum_le_length_nsmul _ (B.claims + Cs) fun x hx => ?_).trans ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hshard e he
  · rw [List.length_map, List.length_zipIdx, Array.length_toList, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hpre.shards

omit [DecidableEq K] in
/-- **The number of lookup messages of a batch for a selection** is at most
`rowItemBound`, for a preamble within the size bounds and the row budget
`lookupRows`: the messages the traces send are one per row and lookup of every
pair, as many as the lookup rows of the preamble. -/
theorem length_batchItemsJ_le_rows {B : Bounds} {pre : BatchPreamble F D}
    (hpre : PreOk sys B pre) (hrows : RowBudgetOk sys B pre) (sel : Selection (K := K) sys) :
    (batchItemsJ M sys pre sel).length ≤ rowItemBound B := by
  have hshard : ∀ e : ShardHeader F D × ℕ,
      (claimItems M e.1.claims ++ (activeIndices e.1.active).zipIdx.flatMap fun p =>
        stage1Items M sys e.1 p (sel e.2 p)).length =
        e.1.claims.size + Admissible.headerRows (fun c => c.graph.lookups.size) sys e.1 := by
    intro e
    rw [List.length_append, claimItems, List.length_map, Array.length_toList, List.length_flatMap,
      Admissible.headerRows]
    exact congrArg (e.1.claims.size + ·) (congrArg List.sum (List.map_congr_left fun p _ =>
      length_stage1Items e.1 p (sel e.2 p)))
  have hclaims : ((pre.headers.toList.zipIdx).map fun e : ShardHeader F D × ℕ =>
      e.1.claims.size).sum ≤ B.shards * B.claims := by
    refine (List.sum_le_length_nsmul _ B.claims fun x hx => ?_).trans ?_
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact (hpre.header _ (Array.mem_toList_iff.mp
        (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp he)))).claims
    · rw [List.length_map, List.length_zipIdx, Array.length_toList, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hpre.shards
  have hlookups : ((pre.headers.toList.zipIdx).map fun e : ShardHeader F D × ℕ =>
      Admissible.headerRows (fun c => c.graph.lookups.size) sys e.1).sum ≤ B.lookupRows := by
    have e : ((pre.headers.toList.zipIdx).map fun e : ShardHeader F D × ℕ =>
        Admissible.headerRows (fun c => c.graph.lookups.size) sys e.1) =
        pre.headers.toList.map (Admissible.headerRows (fun c => c.graph.lookups.size) sys) := by
      conv_rhs => rw [← List.zipIdx_map_fst 0 pre.headers.toList, List.map_map]
      rfl
    rw [e]
    exact hrows.lookupRows
  rw [batchItemsJ, List.length_append, List.length_flatMap, List.map_congr_left fun e _ => hshard e,
    List.sum_map_add, rowItemBound]
  refine Nat.add_le_add (Nat.add_le_add hclaims hlookups) ?_
  rw [msgItems, List.length_map, Array.length_toList]
  exact hpre.messages

omit [DecidableEq K] in
/-- **The lookup messages of a batch for a selection have length at most
`lenBound`**, for a preamble within the size bounds. -/
theorem length_args_batchItemsJ_le {B : Bounds} {pre : BatchPreamble F D}
    (hpre : PreOk sys B pre) (sel : Selection (K := K) sys) :
    ∀ it ∈ batchItemsJ M sys pre sel, it.2.length ≤ lenBound sys B := by
  intro it hit
  rw [batchItemsJ, List.mem_append] at hit
  rcases hit with hit | hit
  · obtain ⟨e, he, hit⟩ := List.mem_flatMap.mp hit
    have hhdr : e.1 ∈ pre.headers :=
      Array.mem_toList_iff.mp (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp he))
    have hok := hpre.header _ hhdr
    rcases List.mem_append.mp hit with hit | hit
    · rw [claimItems] at hit
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
      rw [List.length_map, Array.length_toList]
      exact (hok.claim_len c (Array.mem_toList_iff.mp hc)).trans (le_max_left _ _)
    · obtain ⟨p, hp, hit⟩ := List.mem_flatMap.mp hit
      unfold stage1Items colsItems circuitItems at hit
      obtain ⟨r, -, hit⟩ := List.mem_flatMap.mp hit
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hit
      rw [List.length_map, Array.length_toList]
      exact le_trans
        (le_trans (le_foldr_max_sel (List.mem_map_of_mem (f := fun l => l.args.size) hl))
          (le_foldr_max_sel (List.mem_map_of_mem
            (f := fun c : Circuit F =>
              (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0)
            (getD_mem_circuitsJ hok.active.le hp))))
        (le_max_right _ _)
  · rw [msgItems] at hit
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
    rw [List.length_map, Array.length_toList]
    exact (hpre.message_len m (Array.mem_toList_iff.mp hm)).trans (le_max_left _ _)

/-- **Outside the bad points, the claimed values pin one selection**: two
selections in the stage-1 balls that both take the claimed values at a point
pinning every ball agree at every pair. -/
theorem sel_eq_of_not_pinFailBatch {com : Compiled.Committed K D} {θ : ℝ}
    {pre : BatchPreamble F D} {z : K} {y : ℕ → ℕ × ℕ → ℕ → K}
    (hz : ¬ PinFailBatch M sys com θ pre z) {sel sel' : Selection (K := K) sys}
    (hs : SelInBall1 M sys com θ pre sel) (hs' : SelInBall1 M sys com θ pre sel')
    (hy : SelPinned sys pre z y sel) (hy' : SelPinned sys pre z y sel') :
    ∀ q ∈ shardPairs pre, sel q.1 q.2.2 = sel' q.1 q.2.2 := by
  intro q hq
  by_contra hne
  exact hz ⟨q, hq, _, _, hs q hq, hs' q hq, hne, fun i => by rw [hy q hq i, hy' q hq i]⟩

end Selections

/-! ## The lookup rounds after pinning -/

section PinnedRounds

variable (M : StarkModel F EF K) (sys : System F D)

/-- **The lookup event at `β`, after pinning**: some selection in the stage-1
balls, taking the claimed values `y` at `z`, has unbalanced messages, yet
`balPoly` of them vanishes identically in `γ` at `β = b`. -/
def PinBetaFail (com : Compiled.Committed K D) (θ : ℝ) (pre : BatchPreamble F D) (z : K)
    (y : ℕ → ℕ × ℕ → ℕ → K) (b : K) : Prop :=
  ∃ sel : Selection (K := K) sys, SelInBall1 M sys com θ pre sel ∧ SelPinned sys pre z y sel ∧
    ¬ Balanced (batchItemsJ M sys pre sel) ∧ (balPoly (batchItemsJ M sys pre sel)).eval (C b) = 0

/-- **The lookup event at `γ`, after pinning**: some pinned selection has
unbalanced messages whose `balPoly` does not vanish identically at `β = b`,
yet vanishes at `β = b` and `γ = c`. -/
def PinGammaFail (com : Compiled.Committed K D) (θ : ℝ) (pre : BatchPreamble F D) (z : K)
    (y : ℕ → ℕ × ℕ → ℕ → K) (b c : K) : Prop :=
  ∃ sel : Selection (K := K) sys, SelInBall1 M sys com θ pre sel ∧ SelPinned sys pre z y sel ∧
    ¬ Balanced (batchItemsJ M sys pre sel) ∧ (balPoly (batchItemsJ M sys pre sel)).eval (C b) ≠ 0 ∧
      ((balPoly (batchItemsJ M sys pre sel)).eval (C b)).eval c = 0

variable {M sys}

/-- **The `β` round after pinning.** If `z` pins every stage-1 ball of the
batch then, whatever the claimed values `y`, at most a fraction `2 * n / |K|`
of the values of `β` make the pinned lookup event happen, for batches of at
most `n` messages: the error of unique decoding, with no factor `L`. -/
theorem fractionLE_pinBetaFail [Fintype K] {com : Compiled.Committed K D} {θ : ℝ}
    {pre : BatchPreamble F D} {z : K} (hz : ¬ PinFailBatch M sys com θ pre z)
    (y : ℕ → ℕ × ℕ → ℕ → K) {n : ℕ} (hn : ∀ sel, (batchItemsJ M sys pre sel).length ≤ n) :
    FractionLE (PinBetaFail M sys com θ pre z y) ((2 * n : ℕ) / Fintype.card K) := by
  by_cases hex : ∃ sel : Selection (K := K) sys,
      SelInBall1 M sys com θ pre sel ∧ SelPinned sys pre z y sel
  swap
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun b ⟨sel, hs, hy, _⟩ =>
      hex ⟨sel, hs, hy⟩
  obtain ⟨sel₀, hs₀, hy₀⟩ := hex
  have heq : ∀ sel, SelInBall1 M sys com θ pre sel → SelPinned sys pre z y sel →
      batchItemsJ M sys pre sel = batchItemsJ M sys pre sel₀ := fun sel hs hy =>
    batchItemsJ_congr (sel_eq_of_not_pinFailBatch hz hs hs₀ hy hy₀)
  by_cases hb : Balanced (batchItemsJ M sys pre sel₀)
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun b ⟨sel, hs, hy, hnb, _⟩ =>
      hnb (by rw [heq sel hs hy]; exact hb)
  · refine ((fractionLE_balPoly_beta hb).mono_left fun b hb' => ?_).mono_right ?_
    · obtain ⟨sel, hs, hy, -, hz'⟩ := hb'
      rwa [heq sel hs hy] at hz'
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (hn sel₀)))
        (Nat.cast_nonneg (α := ℝ) _)

/-- **The `γ` round after pinning.** If `z` pins every stage-1 ball of the
batch then, whatever the claimed values `y` and `β`, at most a fraction
`2 * n * len / |K|` of the values of `γ` make the pinned lookup event happen,
for batches of at most `n` messages of length at most `len`. -/
theorem fractionLE_pinGammaFail [Fintype K] {com : Compiled.Committed K D} {θ : ℝ}
    {pre : BatchPreamble F D} {z : K} (hz : ¬ PinFailBatch M sys com θ pre z)
    (y : ℕ → ℕ × ℕ → ℕ → K) {n len : ℕ} (hn : ∀ sel, (batchItemsJ M sys pre sel).length ≤ n)
    (hlen : ∀ sel, ∀ it ∈ batchItemsJ M sys pre sel, it.2.length ≤ len) (b : K) :
    FractionLE (PinGammaFail M sys com θ pre z y b) ((2 * n * len : ℕ) / Fintype.card K) := by
  by_cases hex : ∃ sel : Selection (K := K) sys,
      SelInBall1 M sys com θ pre sel ∧ SelPinned sys pre z y sel
  swap
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun c ⟨sel, hs, hy, _⟩ =>
      hex ⟨sel, hs, hy⟩
  obtain ⟨sel₀, hs₀, hy₀⟩ := hex
  have heq : ∀ sel, SelInBall1 M sys com θ pre sel → SelPinned sys pre z y sel →
      batchItemsJ M sys pre sel = batchItemsJ M sys pre sel₀ := fun sel hs hy =>
    batchItemsJ_congr (sel_eq_of_not_pinFailBatch hz hs hs₀ hy hy₀)
  by_cases hb : (balPoly (batchItemsJ M sys pre sel₀)).eval (C b) = 0
  · exact (FractionLE.false.mono_right (by positivity)).mono_left
      fun c ⟨sel, hs, hy, _, hb', _⟩ => hb' (by rw [heq sel hs hy]; exact hb)
  · refine ((fractionLE_balPoly_gamma (hlen sel₀) hb).mono_left fun c hc' => ?_).mono_right ?_
    · obtain ⟨sel, hs, hy, -, -, hc⟩ := hc'
      rwa [heq sel hs hy] at hc
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 2 (hn sel₀)))) (Nat.cast_nonneg (α := ℝ) _)

variable (M sys)

/-- **The state function of the pinned lookup rounds.** The challenges are
`z₀`, `β`, `γ` in this order; the claimed values `y` are sent after `z₀` and
before `β`. After `z₀` it pins every stage-1 ball; after `β` and `γ`,
moreover, neither pinned lookup event happened. -/
def PinnedDoomed (com : Compiled.Committed K D) (θ : ℝ) (pre : BatchPreamble F D)
    (y : ℕ → ℕ × ℕ → ℕ → K) : List K → Prop
  | [] => True
  | [z] => ¬ PinFailBatch M sys com θ pre z
  | [z, b] => ¬ PinFailBatch M sys com θ pre z ∧ ¬ PinBetaFail M sys com θ pre z y b
  | z :: b :: c :: _ => ¬ PinFailBatch M sys com θ pre z ∧
      ¬ PinBetaFail M sys com θ pre z y b ∧ ¬ PinGammaFail M sys com θ pre z y b c

variable {M sys}

/-- **Round `z₀`.** For every choice of the claimed values, at most a fraction
`C(L, 2) * rows / |K|` of the points `z₀` leave the pinned state, for a
preamble within the row budget `rows`. -/
theorem fractionLE_pinnedDoomed_zero [Fintype K] (com : Compiled.Committed K D) {θ : ℝ}
    {B : Bounds} {pre : BatchPreamble F D} (hrows : RowBudgetOk sys B pre) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (y : ℕ → ℕ × ℕ → ℕ → K) :
    FractionLE (fun z => ¬ PinnedDoomed M sys com θ pre y [z])
      ((L.choose 2 * B.rows : ℕ) / Fintype.card K) :=
  (fractionLE_pinFailBatch com hrows hθ0 hθ1 hgap hL htwo).mono_left fun _ h => not_not.mp h

/-- **Round `β`.** From a pinned state, for every choice of the claimed values,
at most a fraction `2 * n / |K|` of the values of `β` leave it. -/
theorem fractionLE_pinnedDoomed_one [Fintype K] {com : Compiled.Committed K D} {θ : ℝ}
    {pre : BatchPreamble F D} {y : ℕ → ℕ × ℕ → ℕ → K} {z : K}
    (hd : PinnedDoomed M sys com θ pre y [z]) {n : ℕ}
    (hn : ∀ sel, (batchItemsJ M sys pre sel).length ≤ n) :
    FractionLE (fun b => ¬ PinnedDoomed M sys com θ pre y [z, b])
      ((2 * n : ℕ) / Fintype.card K) :=
  (fractionLE_pinBetaFail hd y hn).mono_left fun _ h => by
    by_contra hno
    exact h ⟨hd, hno⟩

/-- **Round `γ`.** From a state that survived `β`, at most a fraction
`2 * n * len / |K|` of the values of `γ` leave it. -/
theorem fractionLE_pinnedDoomed_two [Fintype K] {com : Compiled.Committed K D} {θ : ℝ}
    {pre : BatchPreamble F D} {y : ℕ → ℕ × ℕ → ℕ → K} {z b : K}
    (hd : PinnedDoomed M sys com θ pre y [z, b]) {n len : ℕ}
    (hn : ∀ sel, (batchItemsJ M sys pre sel).length ≤ n)
    (hlen : ∀ sel, ∀ it ∈ batchItemsJ M sys pre sel, it.2.length ≤ len) :
    FractionLE (fun c => ¬ PinnedDoomed M sys com θ pre y [z, b, c])
      ((2 * n * len : ℕ) / Fintype.card K) :=
  (fractionLE_pinGammaFail hd.1 y hn hlen b).mono_left fun _ h => by
    by_contra hno
    exact h ⟨hd.1, hd.2, hno⟩

/-- **Round `β` with the size bounds and the row budgets**: the error is
`2 * rowItemBound / |K|`. -/
theorem fractionLE_pinnedDoomed_one_bounds [Fintype K] {com : Compiled.Committed K D} {θ : ℝ}
    {B : Bounds} {pre : BatchPreamble F D} (hpre : PreOk sys B pre)
    (hrows : RowBudgetOk sys B pre) {y : ℕ → ℕ × ℕ → ℕ → K}
    {z : K} (hd : PinnedDoomed M sys com θ pre y [z]) :
    FractionLE (fun b => ¬ PinnedDoomed M sys com θ pre y [z, b])
      ((2 * rowItemBound B : ℕ) / Fintype.card K) :=
  fractionLE_pinnedDoomed_one hd (length_batchItemsJ_le_rows hpre hrows)

/-- **Round `γ` with the size bounds and the row budgets**: the error is
`2 * rowItemBound * lenBound / |K|`. -/
theorem fractionLE_pinnedDoomed_two_bounds [Fintype K] {com : Compiled.Committed K D} {θ : ℝ}
    {B : Bounds} {pre : BatchPreamble F D} (hpre : PreOk sys B pre)
    (hrows : RowBudgetOk sys B pre) {y : ℕ → ℕ × ℕ → ℕ → K}
    {z b : K} (hd : PinnedDoomed M sys com θ pre y [z, b]) :
    FractionLE (fun c => ¬ PinnedDoomed M sys com θ pre y [z, b, c])
      ((2 * rowItemBound B * lenBound sys B : ℕ) / Fintype.card K) :=
  fractionLE_pinnedDoomed_two hd (length_batchItemsJ_le_rows hpre hrows)
    (length_args_batchItemsJ_le hpre)

end PinnedRounds

/-! ## The lookup rounds without pinning: the union bound over selections -/

section SelRounds

variable (M : StarkModel F EF K) (sys : System F D)

/-- **The lookup event at `β`, over all selections**: some selection in the
stage-1 balls has unbalanced messages, yet `balPoly` of them vanishes
identically in `γ` at `β = b`. -/
def SelBetaFail (com : Compiled.Committed K D) (θ : ℝ) (pre : BatchPreamble F D) (b : K) :
    Prop :=
  ∃ sel : Selection (K := K) sys, SelInBall1 M sys com θ pre sel ∧
    ¬ Balanced (batchItemsJ M sys pre sel) ∧ (balPoly (batchItemsJ M sys pre sel)).eval (C b) = 0

/-- **The lookup event at `γ`, over all selections.** -/
def SelGammaFail (com : Compiled.Committed K D) (θ : ℝ) (pre : BatchPreamble F D) (b c : K) :
    Prop :=
  ∃ sel : Selection (K := K) sys, SelInBall1 M sys com θ pre sel ∧
    ¬ Balanced (batchItemsJ M sys pre sel) ∧ (balPoly (batchItemsJ M sys pre sel)).eval (C b) ≠ 0 ∧
      ((balPoly (batchItemsJ M sys pre sel)).eval (C b)).eval c = 0

variable {M sys}

open Classical in
/-- **The messages of the selections in the stage-1 balls take at most
`L ^ P` values**, for `P` the number of pairs of the preamble: they are
determined by the selected tuples at the pairs, at most `L` per pair. -/
theorem exists_itemsFinset (com : Compiled.Committed K D) {θ : ℝ} (pre : BatchPreamble F D)
    {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) :
    ∃ T : Finset (List (K × List K)), T.card ≤ L ^ (shardPairs pre).length ∧
      (∀ t ∈ T, ∃ sel, t = batchItemsJ M sys pre sel) ∧
      ∀ sel, SelInBall1 M sys com θ pre sel → batchItemsJ M sys pre sel ∈ T := by
  set Q := shardPairs pre
  -- The stage-1 ball of each pair, as tuples padded to `ℕ → K[X]`.
  have hball : ∀ j : Fin Q.length, ∃ S : Finset (ℕ → K[X]), S.card ≤ L ∧
      ∀ v, InBall1 M sys com Q[j].2.1.active Q[j].2.1.logDegrees Q[j].2.1.stage1Commit θ
        Q[j].2.2 v → tupleAt v ∈ S := fun j => by
    obtain ⟨S, hS, hmem⟩ := exists_ball1Finset (M := M) (sys := sys) com Q[j].2.1.active
      Q[j].2.1.logDegrees Q[j].2.1.stage1Commit Q[j].2.2
      (w1 (sys.circuits.getD Q[j].2.2.1 default)) hθ0 hθ1 hgap hL (htwo _ (List.getElem_mem _))
    exact ⟨S.image tupleAt, Finset.card_image_le.trans hS,
      fun v hv => Finset.mem_image_of_mem _ (hmem v hv)⟩
  choose S hS hmem using hball
  -- A selection restricted to the pairs.
  let r : Selection (K := K) sys → Fin Q.length → (ℕ → K[X]) :=
    fun sel j => tupleAt (sel Q[j].1 Q[j].2.2)
  have hr : ∀ sel sel', r sel = r sel' → ∀ q ∈ Q, sel q.1 q.2.2 = sel' q.1 q.2.2 := by
    intro sel sel' h q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    funext i
    have := congrFun (congrFun h ⟨j, hj⟩) i.val
    dsimp only [r] at this
    unfold tupleAt at this
    simpa only [Fin.getElem_fin, i.isLt, dite_true, Fin.eta] using this
  let G : (Fin Q.length → (ℕ → K[X])) → List (K × List K) := fun t =>
    if h : ∃ sel, r sel = t then batchItemsJ M sys pre (Classical.choose h)
    else batchItemsJ M sys pre fun _ _ _ => 0
  have hG : ∀ sel, G (r sel) = batchItemsJ M sys pre sel := by
    intro sel
    have h : ∃ sel', r sel' = r sel := ⟨sel, rfl⟩
    simp only [G, dite_eq_left h]
    exact batchItemsJ_congr (hr _ _ (Classical.choose_spec h))
  refine ⟨(Fintype.piFinset S).image G, ?_, fun t ht => ?_, fun sel hsel => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    exact (Finset.prod_le_pow_card _ _ _ fun j _ => hS j).trans (by rw [Finset.card_univ,
      Fintype.card_fin])
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp ht
    simp only [G]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · rw [← hG sel]
    exact Finset.mem_image_of_mem _
      (Fintype.mem_piFinset.mpr fun j => hmem j _ (hsel _ (List.getElem_mem _)))

/-- **The `β` round over all selections.** At most a fraction
`L ^ P * 2 * n / |K|` of the values of `β` make the lookup event over
selections happen, for `P` pairs and batches of at most `n` messages. -/
theorem fractionLE_selBetaFail [Fintype K] (com : Compiled.Committed K D) {θ : ℝ}
    (pre : BatchPreamble F D) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {n : ℕ} (hn : ∀ sel, (batchItemsJ M sys pre sel).length ≤ n) :
    FractionLE (SelBetaFail M sys com θ pre)
      ((L ^ (shardPairs pre).length : ℕ) * ((2 * n : ℕ) / Fintype.card K)) := by
  obtain ⟨T, hT, hTsel, hmem⟩ :=
    exists_itemsFinset (M := M) (sys := sys) com pre hθ0 hθ1 hgap hL htwo
  refine (fractionLE_exists_balPoly_beta hT id fun t ht => ?_).mono_left fun b hb => ?_
  · obtain ⟨sel, rfl⟩ := hTsel t ht
    exact hn sel
  · obtain ⟨sel, hs, hnb, hz⟩ := hb
    exact ⟨_, hmem sel hs, hnb, hz⟩

/-- **The `γ` round over all selections.** At most a fraction
`L ^ P * 2 * n * len / |K|` of the values of `γ` make the lookup event over
selections happen. -/
theorem fractionLE_selGammaFail [Fintype K] (com : Compiled.Committed K D) {θ : ℝ}
    (pre : BatchPreamble F D) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {n len : ℕ} (hn : ∀ sel, (batchItemsJ M sys pre sel).length ≤ n)
    (hlen : ∀ sel, ∀ it ∈ batchItemsJ M sys pre sel, it.2.length ≤ len) (b : K) :
    FractionLE (SelGammaFail M sys com θ pre b)
      ((L ^ (shardPairs pre).length : ℕ) * ((2 * n * len : ℕ) / Fintype.card K)) := by
  obtain ⟨T, hT, hTsel, hmem⟩ :=
    exists_itemsFinset (M := M) (sys := sys) com pre hθ0 hθ1 hgap hL htwo
  refine (fractionLE_exists_balPoly_gamma hT id (fun t ht => ?_) (fun t ht => ?_) b).mono_left
    fun c hc => ?_
  · obtain ⟨sel, rfl⟩ := hTsel t ht
    exact hn sel
  · obtain ⟨sel, rfl⟩ := hTsel t ht
    exact hlen sel
  · obtain ⟨sel, hs, hnb, hb, hz⟩ := hc
    exact ⟨_, hmem sel hs, hnb, hb, hz⟩

/-- The Johnson list bound `L` is at least one: the ratio
`(θ - ρ) / (θ ^ 2 - ρ)` is at least one for `θ ≤ 1`. -/
theorem one_le_of_johnson {θ ρ : ℝ} {L : ℕ} (hθ1 : θ ≤ 1) (hθ0 : 0 < θ) (hgap : ρ < θ ^ 2)
    (hL : (θ - ρ) / (θ ^ 2 - ρ) < L + 1) : 1 ≤ L := by
  have hpos : 0 < θ ^ 2 - ρ := sub_pos.mpr hgap
  have hone : 1 ≤ (θ - ρ) / (θ ^ 2 - ρ) := by
    rw [one_le_div hpos]
    nlinarith
  have : (0 : ℝ) < L := by linarith
  exact_mod_cast this

/-- **The `β` round over all selections, with the size bounds**: the error is
`L ^ (B.shards * circuits) * 2 * itemBound / |K|`. -/
theorem fractionLE_selBetaFail_bounds [Fintype K] (com : Compiled.Committed K D) {θ : ℝ}
    {B : Bounds} {pre : BatchPreamble F D} (hpre : PreOk sys B pre) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) :
    FractionLE (SelBetaFail M sys com θ pre)
      ((L ^ (B.shards * sys.circuits.size) : ℕ) *
        ((2 * itemBound sys B : ℕ) / Fintype.card K)) :=
  (fractionLE_selBetaFail com pre hθ0 hθ1 hgap hL htwo (length_batchItemsJ_le hpre)).mono_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.pow_le_pow_right
      (one_le_of_johnson hθ1 hθ0 hgap hL) (length_shardPairs_le hpre))) (by positivity))

/-- **The `γ` round over all selections, with the size bounds**: the error is
`L ^ (B.shards * circuits) * 2 * itemBound * lenBound / |K|`. -/
theorem fractionLE_selGammaFail_bounds [Fintype K] (com : Compiled.Committed K D) {θ : ℝ}
    {B : Bounds} {pre : BatchPreamble F D} (hpre : PreOk sys B pre) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (b : K) :
    FractionLE (SelGammaFail M sys com θ pre b)
      ((L ^ (B.shards * sys.circuits.size) : ℕ) *
        ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)) :=
  (fractionLE_selGammaFail com pre hθ0 hθ1 hgap hL htwo (length_batchItemsJ_le hpre)
    (length_args_batchItemsJ_le hpre) b).mono_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.pow_le_pow_right
      (one_le_of_johnson hθ1 hθ0 hgap hL) (length_shardPairs_le hpre))) (by positivity))

end SelRounds

/-! ## One witness for constraints and balance, across circuits and shards -/

section Joint

variable {M : StarkModel F EF K} {sys : System F D}

/-- **The lookup sum of a batch, for one constraint-satisfying tuple per
pair.** Take, for every shard `h`, lookup sums `accs h` (one per active
circuit) and, for every active circuit `p` of it, a tuple `w h p` for which no
constraint of `p` fails, the sum entering the first circuit being that of the
shard's public claims. If the lookups are plain, the trace domains exist in the
field, no message of the batch has a zero denominator, and the sums leaving the
shards plus the sum of the batch's messages vanish (the verifier's final
check), then the lookup sum of all the messages of the batch, read off the
stage-1 projections of the tuples, vanishes. -/
theorem lookupSum_batchItemsJ_eq_zero (h2 : (2 : K) ≠ 0) {pre : BatchPreamble F D} {β γ : K}
    (w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X])
    (accs : ℕ → Array K)
    (hcons : ∀ q ∈ shardPairs pre, ¬ CircCFail M sys q.2.1.logDegrees β γ
      (lookupSum β γ (claimItems M q.2.1.claims)) (accs q.1) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default) (qwOf M (sys.circuits.getD q.2.2.1 default))
        (w q.1 q.2.2)))
    (hplain : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).LookupsPlain)
    (htwo : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := F))
    (hsize : ∀ e ∈ pre.headers.toList.zipIdx,
      (accs e.2).size = (activeIndices e.1.active).length)
    (hne : ∀ it ∈ batchItemsJ M sys pre (fun h p => projTuple1 _ (w h p)),
      β + (fpPoly it.2).eval γ ≠ 0)
    (hzero : lookupSum β γ (msgItems M pre) + (pre.headers.toList.zipIdx.map fun e =>
      (accs e.2).back?.getD (lookupSum β γ (claimItems M e.1.claims))).sum = 0) :
    lookupSum β γ (batchItemsJ M sys pre (fun h p => projTuple1 _ (w h p))) = 0 := by
  rw [← hzero, batchItemsJ, lookupSum_append, lookupSum_flatMap, add_comm]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  -- The messages of the shard, read off the tuples.
  have hitems : ∀ p, colsItems M sys e.1.logDegrees p
      (colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default))
        (w e.2 p)) = stage1Items M sys e.1 p (projTuple1 _ (w e.2 p)) := fun p => by
    obtain ⟨hpre, hmain⟩ := colsOfTuple_projTuple1 (sys.circuits.getD p.1 default) 0
      (qwOf M (sys.circuits.getD p.1 default)) (w e.2 p)
    exact (colsItems_congr hpre hmain).symm
  have hshard := lookupSum_of_forall_not_circCFail h2 (M := M) (sys := sys)
    (active := e.1.active) (logDegrees := e.1.logDegrees)
    (acc0 := lookupSum β γ (claimItems M e.1.claims)) (accs := accs e.2)
    (fun p => colsOfTuple (sys.circuits.getD p.1 default) (qwOf M (sys.circuits.getD p.1 default))
      (w e.2 p))
    (fun p hp => hcons _ (mem_shardPairs he hp)) (fun p hp => hplain _ (mem_shardPairs he hp))
    (fun p hp => htwo _ (mem_shardPairs he hp)) (hsize e he) (fun it hit => hne it ?_)
  · rw [hshard, lookupSum_append, lookupSum_flatMap, lookupSum_flatMap]
    congr 2
    exact List.map_congr_left fun p _ => by rw [hitems]
  · obtain ⟨p, hp, hit⟩ := List.mem_flatMap.mp hit
    rw [hitems] at hit
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, List.mem_append_right _ ?_⟩)
    exact List.mem_flatMap.mpr ⟨p, hp, hit⟩

/-- **One witness for constraints and balance across circuits and shards,
with pinning.** Suppose that for every pair `(h, p)` of the preamble the tuple
`w h p` lies in the Johnson ball of `p` in shard `h` and satisfies every
constraint of `p`, that the stage-1 projections take the claimed values `y` at
`z` (`SelPinned`), that the pinned state survived the rounds `z`, `β`, `γ`, and
that the verifier's accumulator checks pass. Then the messages of the whole
batch, read off the stage-1 projections of these same tuples, are balanced. -/
theorem balanced_of_pinned_johnson (h2 : (2 : K) ≠ 0) {com : Compiled.Committed K D} {θ : ℝ}
    {pre : BatchPreamble F D} {z β γ : K} {y : ℕ → ℕ × ℕ → ℕ → K}
    (w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X])
    (stage2 quot : ℕ → D) (accs : ℕ → Array K)
    (hball : ∀ q ∈ shardPairs pre, InBall M sys com q.2.1.active q.2.1.logDegrees
      q.2.1.stage1Commit (stage2 q.1) (quot q.1) θ q.2.2 (w q.1 q.2.2))
    (hcons : ∀ q ∈ shardPairs pre, ¬ CircCFail M sys q.2.1.logDegrees β γ
      (lookupSum β γ (claimItems M q.2.1.claims)) (accs q.1) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default) (qwOf M (sys.circuits.getD q.2.2.1 default))
        (w q.1 q.2.2)))
    (hplain : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).LookupsPlain)
    (htwo : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := F))
    (hsize : ∀ e ∈ pre.headers.toList.zipIdx,
      (accs e.2).size = (activeIndices e.1.active).length)
    (hpin : SelPinned sys pre z y fun h p => projTuple1 _ (w h p))
    (hd : PinnedDoomed M sys com θ pre y [z, β, γ])
    (hzero : lookupSum β γ (msgItems M pre) + (pre.headers.toList.zipIdx.map fun e =>
      (accs e.2).back?.getD (lookupSum β γ (claimItems M e.1.claims))).sum = 0) :
    Balanced (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p)) := by
  obtain ⟨-, hβ, hγ⟩ := hd
  have hsel : SelInBall1 M sys com θ pre fun h p => projTuple1 _ (w h p) :=
    fun q hq => inBall1_projTuple1 (hball q hq)
  by_contra hnb
  have hb0 : (balPoly (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p))).eval (C β) ≠ 0 :=
    fun hz => hβ ⟨_, hsel, hpin, hnb, hz⟩
  have hbc : ((balPoly (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p))).eval
      (C β)).eval γ ≠ 0 := fun hz => hγ ⟨_, hsel, hpin, hnb, hb0, hz⟩
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero hbc
  exact hsum (lookupSum_batchItemsJ_eq_zero h2 w accs hcons hplain htwo hsize hne hzero)

/-- **One witness for constraints and balance across circuits and shards,
without pinning.** As `balanced_of_pinned_johnson`, for the protocol without
the out-of-domain sample: the lookup events range over all selections in the
stage-1 balls (`SelBetaFail`, `SelGammaFail`), whose fractions carry the factor
`L ^ P` (`fractionLE_selBetaFail`, `fractionLE_selGammaFail`). -/
theorem balanced_of_sel_johnson (h2 : (2 : K) ≠ 0) {com : Compiled.Committed K D} {θ : ℝ}
    {pre : BatchPreamble F D} {β γ : K}
    (w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X])
    (stage2 quot : ℕ → D) (accs : ℕ → Array K)
    (hball : ∀ q ∈ shardPairs pre, InBall M sys com q.2.1.active q.2.1.logDegrees
      q.2.1.stage1Commit (stage2 q.1) (quot q.1) θ q.2.2 (w q.1 q.2.2))
    (hcons : ∀ q ∈ shardPairs pre, ¬ CircCFail M sys q.2.1.logDegrees β γ
      (lookupSum β γ (claimItems M q.2.1.claims)) (accs q.1) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default) (qwOf M (sys.circuits.getD q.2.2.1 default))
        (w q.1 q.2.2)))
    (hplain : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).LookupsPlain)
    (htwo : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := F))
    (hsize : ∀ e ∈ pre.headers.toList.zipIdx,
      (accs e.2).size = (activeIndices e.1.active).length)
    (hβ : ¬ SelBetaFail M sys com θ pre β) (hγ : ¬ SelGammaFail M sys com θ pre β γ)
    (hzero : lookupSum β γ (msgItems M pre) + (pre.headers.toList.zipIdx.map fun e =>
      (accs e.2).back?.getD (lookupSum β γ (claimItems M e.1.claims))).sum = 0) :
    Balanced (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p)) := by
  have hsel : SelInBall1 M sys com θ pre fun h p => projTuple1 _ (w h p) :=
    fun q hq => inBall1_projTuple1 (hball q hq)
  by_contra hnb
  have hb0 : (balPoly (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p))).eval (C β) ≠ 0 :=
    fun hz => hβ ⟨_, hsel, hnb, hz⟩
  have hbc : ((balPoly (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p))).eval
      (C β)).eval γ ≠ 0 := fun hz => hγ ⟨_, hsel, hnb, hb0, hz⟩
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero hbc
  exact hsum (lookupSum_batchItemsJ_eq_zero h2 w accs hcons hplain htwo hsize hne hzero)

end Joint

end Cryptix.CertiFRI.Exec.Stark
