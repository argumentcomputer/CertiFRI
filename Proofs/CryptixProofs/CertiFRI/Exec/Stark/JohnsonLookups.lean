import CryptixProofs.CertiFRI.Exec.Stark.LookupsGeneral
import CryptixProofs.CertiFRI.Exec.Stark.SpongeGoodLogTensor

/-!
# Lookup balance in the Johnson regime, for one circuit and one shard

Beyond the unique-decoding radius a committed column is explained by every
member of a Johnson ball (`Exec/Stark/JohnsonBall.lean`), so the lookup
messages of a proof are not a function of the transcript. For a system with
one circuit and a batch with one shard, the messages are a function of the
member of the Johnson ball of the `pre ++ main` columns, the *stage-1 ball*,
which is fixed by the first message, before the lookup challenges are drawn.
It has at most `L` members, so each lookup challenge costs a factor `L` over
the unique-decoding error.

## Contents

* `w1`, `projTuple1`: the first `pre + main` coordinates of a tuple laid out as
  `pre ++ main ++ stage2`.
* `InBall1`: the stage-1 ball, `InBall` read on the `pre` and `main` columns
  only. `inBall1_projTuple1`: the projection of a member of the Johnson ball of
  the circuit lies in the stage-1 ball, with the same agreement `θ` and the
  same degree bound. `exists_ball1Finset`: the stage-1 ball has at most `L`
  members in the Johnson regime.
* `claimItems`, `msgItems`, `stage1Items`, `itemsJ`: the lookup messages of a
  shard for a member of the stage-1 ball: the public claims, the messages of
  the circuit, and the messages of the batch.
* `LookupBetaFailJ`, `LookupGammaFailJ`: some member of the stage-1 ball has
  unbalanced messages, yet `balPoly` of them vanishes at the challenge `β`
  (identically in `γ`), or at `β` and `γ`. `fractionLE_lookupBetaFailJ`,
  `fractionLE_lookupGammaFailJ`: at most a fraction `L * 2 * n / |K|`, resp.
  `L * 2 * n * len / |K|`, of the challenges, for `n` messages of length at
  most `len`.
* `balanced_of_johnson`: the deterministic core. For one active circuit, if
  some tuple of its Johnson ball satisfies every constraint, neither lookup
  event happened and the verifier's sum checks pass, then *that same tuple* has
  balanced messages.
* `LookupDoomedJ`, `sdoomedTensorJBL`, `sdoomedTensorMultiJBL`: the Johnson
  state functions of `Exec/Stark/StateTensorJohnson.lean` and
  `Exec/MultiArity/StarkState.lean`, with the two lookup rounds.
  `fractionLE_sdoomedTensorJBL`, `fractionLE_sdoomedTensorMultiJBL`: their
  round errors `roundErrJB`, the Johnson round errors `roundErrJ` raised by
  `L * 2 * itemBound / |K|` at round `0` and
  `L * 2 * itemBound * lenBound / |K|` at round `1`.
  `prob_not_goodLogTensorSpongeJBL_le`,
  `prob_not_goodLogTensorMultiSpongeJBL_le`: the resulting bounds on the
  probability of a bad sponge log.

## The lookup rounds

The state at the lookup rounds reads the preamble the first message decodes
to, its first header `hdr` and the first active circuit `p` of that header.
When the system has one circuit and the batch one shard these are the only
ones. Using `balPoly` rather than a test that the lookup sum is zero also
covers the challenges at which a denominator vanishes
(`of_eval_balPoly_ne_zero`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-! ## Stage-1 tuples -/

section Stage1

/-- The number of `pre` and `main` columns of a circuit. -/
def w1 (c : Circuit F) : ℕ := c.preprocessedWidth + c.mainWidth

omit [FieldOps F] [TwoAdicOps F] in
theorem w1_le_w12 (c : Circuit F) : w1 c ≤ w12 c := by
  unfold w1 w12
  omega

/-- The first `w1 c` coordinates of a tuple laid out as `pre ++ main ++ stage2`:
its `pre` and `main` columns. -/
def projTuple1 (c : Circuit F) (w : Fin (w12 c) → K[X]) : Fin (w1 c) → K[X] :=
  fun i => w (Fin.castLE (w1_le_w12 c) i)

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
private theorem tupleAt_projTuple1 (c : Circuit F) (w : Fin (w12 c) → K[X]) {i : ℕ}
    (hi : i < w1 c) : tupleAt (projTuple1 c w) i = tupleAt w i := by
  unfold tupleAt projTuple1
  rw [dite_eq_left hi, dite_eq_left (lt_of_lt_of_le hi (w1_le_w12 c))]
  rfl

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
/-- The stage-1 projection keeps the `pre` and `main` columns, whatever the
number of quotient coordinates on either side. -/
theorem colsOfTuple_projTuple1 (c : Circuit F) (q qw : ℕ) (w : Fin (w12 c) → K[X]) :
    (colsOfTuple c q (projTuple1 c w)).pre = (colsOfTuple c qw w).pre ∧
      (colsOfTuple c q (projTuple1 c w)).main = (colsOfTuple c qw w).main := by
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · simp only [colsOfTuple]
    split_ifs with hj
    · exact tupleAt_projTuple1 c w (by unfold w1; omega)
    · rfl
  · simp only [colsOfTuple]
    split_ifs with hj
    · exact tupleAt_projTuple1 c w (by unfold w1; omega)
    · rfl

end Stage1

/-! ## The stage-1 ball -/

section Ball1

variable (M : StarkModel F EF K) (sys : System F D)

/-- The committed words of the `pre` and `main` coordinates of a circuit do not
read the commitments to the lookup traces and the quotients. -/
theorem circWord_stage1 (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 stage2 quot : D) (p : ℕ × ℕ) {i : ℕ}
    (hi : i < w1 (sys.circuits.getD p.1 default)) :
    circWord M sys com active logDegrees stage1 stage2 quot p i =
      circWord M sys com active logDegrees stage1 stage1 stage1 p i := by
  unfold w1 at hi
  unfold circWord
  split_ifs <;> first | omega | rfl

/-- **The stage-1 ball of active circuit `p = (ci, pos)`**: tuples of
polynomials of degree at most `2 ^ logDegrees[pos]` agreeing jointly with the
committed words of the `pre ++ main` columns of the circuit on a common set `B`
of the coset holding a fraction `θ` of it. It only reads the commitments to the
fixed and the main traces, which the first message carries. -/
def InBall1 (com : Compiled.Committed K D) (active : Array Bool) (logDegrees : Array ℕ)
    (stage1 : D) (θ : ℝ) (p : ℕ × ℕ) {m : ℕ} (v : Fin m → K[X]) : Prop :=
  (∀ i, (v i).degree < (2 ^ logDegrees.getD p.2 0 + 1 : ℕ)) ∧
    ∃ B ⊆ M.coset (logDegrees.getD p.2 0 + sys.fri.logBlowup),
      θ * (M.coset (logDegrees.getD p.2 0 + sys.fri.logBlowup)).card ≤ B.card ∧
      ∀ x ∈ B, ∀ i : Fin m,
        circWord M sys com active logDegrees stage1 stage1 stage1 p i x = (v i).eval x

variable {M sys}

/-- The stage-1 ball is the Johnson ball read with the commitment to the main
traces in place of the others. -/
theorem inBall1_iff {com : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 : D} {θ : ℝ} {p : ℕ × ℕ} {m : ℕ} {v : Fin m → K[X]} :
    InBall1 M sys com active logDegrees stage1 θ p v ↔
      InBall M sys com active logDegrees stage1 stage1 stage1 θ p v :=
  Iff.rfl

/-- **The stage-1 projection lands in the stage-1 ball**, with the same
agreement `θ` and the same degree bound: the `pre` and `main` coordinates of a
member of the Johnson ball of a circuit agree with their committed words on the
same set. -/
theorem inBall1_projTuple1 {com : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ} {p : ℕ × ℕ}
    {w : Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : InBall M sys com active logDegrees stage1 stage2 quot θ p w) :
    InBall1 M sys com active logDegrees stage1 θ p
      (projTuple1 (sys.circuits.getD p.1 default) w) := by
  obtain ⟨hdeg, B, hB, hcard, hagree⟩ := h
  refine ⟨fun i => hdeg _, B, hB, hcard, fun x hx i => ?_⟩
  rw [← circWord_stage1 M sys com active logDegrees stage1 stage2 quot p i.isLt]
  exact hagree x hx (Fin.castLE (w1_le_w12 _) i)

/-- The stage-1 ball only reads the committed rows under the commitments to the
main traces and to the fixed traces. -/
theorem inBall1_congr {com com' : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 : D} {θ : ℝ} {p : ℕ × ℕ}
    (h1 : com stage1 = com' stage1)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root)
    {v : Fin (w1 (sys.circuits.getD p.1 default)) → K[X]} :
    InBall1 M sys com active logDegrees stage1 θ p v ↔
      InBall1 M sys com' active logDegrees stage1 θ p v := by
  have hw : ∀ i : Fin (w1 (sys.circuits.getD p.1 default)),
      circWord M sys com active logDegrees stage1 stage1 stage1 p i =
        circWord M sys com' active logDegrees stage1 stage1 stage1 p i := by
    intro i
    unfold circWord
    split_ifs with ha
    · cases hpc : sys.preprocessedCommit with
      | none => rfl
      | some root =>
        simp only
        unfold StarkModel.colWord
        rw [h3 root hpc]
    all_goals (unfold StarkModel.colWord; rw [h1])
  unfold InBall1
  simp only [hw]

/-- **The stage-1 ball is small (Lemma B at width `pre + main`).** In the
Johnson regime the stage-1 ball of an active circuit whose coset exists in the
field lies in a finset of at most `L` tuples. -/
theorem exists_ball1Finset (com : Compiled.Committed K D) (active : Array Bool)
    (logDegrees : Array ℕ) (stage1 : D) {θ : ℝ} (p : ℕ × ℕ) (m : ℕ) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hh : logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) :
    ∃ S : Finset (Fin m → K[X]), S.card ≤ L ∧
      ∀ v : Fin m → K[X], InBall1 M sys com active logDegrees stage1 θ p v → v ∈ S := by
  obtain ⟨S, hS, hmem⟩ := exists_ballFinset (M := M) (sys := sys) com active logDegrees stage1
    stage1 stage1 p m hθ0 hθ1 hgap hL hh
  exact ⟨S, hS, fun v hv => hmem v (inBall1_iff.mp hv)⟩

end Ball1

/-! ## The lookup messages of a stage-1 tuple -/

section Items

variable (M : StarkModel F EF K) (sys : System F D)

/-- The public claims of a shard, each with multiplicity one. -/
noncomputable def claimItems (claims : Array (Array F)) : List (K × List K) :=
  claims.toList.map fun c => ((1 : K), c.toList.map M.base.toModel)

/-- The messages of a batch, with their multiplicities. -/
noncomputable def msgItems (pre : BatchPreamble F D) : List (K × List K) :=
  pre.messages.toList.map fun m => (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)

/-- The messages the active circuit `p` of the shard `hdr` sends, read off a
tuple of its stage-1 ball. -/
noncomputable def stage1Items (hdr : ShardHeader F D) (p : ℕ × ℕ)
    (s : Fin (w1 (sys.circuits.getD p.1 default)) → K[X]) : List (K × List K) :=
  colsItems M sys hdr.logDegrees p (colsOfTuple (sys.circuits.getD p.1 default) 0 s)

/-- **The lookup messages of a one-circuit shard for a stage-1 tuple**: the
public claims of the shard, the messages of its circuit read off the tuple, and
the messages of the batch. -/
noncomputable def itemsJ (pre : BatchPreamble F D) (hdr : ShardHeader F D) (p : ℕ × ℕ)
    (s : Fin (w1 (sys.circuits.getD p.1 default)) → K[X]) : List (K × List K) :=
  claimItems M hdr.claims ++ stage1Items M sys hdr p s ++ msgItems M pre

variable {M sys}

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] in
/-- The number of messages a circuit sends on `n` rows: one per row and
lookup. -/
private theorem length_circuitItemsJ (ι : F → K) (c : Circuit F) (rows : ℕ → RowValues K)
    (n : ℕ) : (circuitItems ι c rows n).length = n * c.graph.lookups.size := by
  simp [circuitItems, List.length_flatMap]

/-- An entry of a list of numbers is at most their maximum. -/
private theorem le_foldr_max_items {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

omit [DecidableEq K] in
/-- **The number of lookup messages of a stage-1 tuple** is at most
`itemBound`, for a header of a preamble within the size bounds. -/
theorem length_itemsJ_le {B : Bounds} {pre : BatchPreamble F D} (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : hdr ∈ pre.headers) {p : ℕ × ℕ}
    (hp : p ∈ (activeIndices hdr.active).zipIdx)
    (s : Fin (w1 (sys.circuits.getD p.1 default)) → K[X]) :
    (itemsJ M sys pre hdr p s).length ≤ itemBound sys B := by
  have hok := hpre.header hdr hhdr
  have hsh : 0 < B.shards := lt_of_lt_of_le (Array.size_pos_of_mem hhdr) hpre.shards
  have hc : sys.circuits.getD p.1 default ∈ sys.circuits.toList :=
    getD_mem_circuitsJ hok.active.le hp
  have hterm : 2 ^ sys.maxLogDegree * (sys.circuits.getD p.1 default).graph.lookups.size ≤
      (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  have hcirc : (stage1Items M sys hdr p s).length ≤
      2 ^ sys.maxLogDegree * (sys.circuits.getD p.1 default).graph.lookups.size := by
    rw [stage1Items, colsItems, length_circuitItemsJ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (hok.logDegree_le _))
  have hclaims : (claimItems M hdr.claims).length ≤ B.claims := by
    rw [claimItems, List.length_map, Array.length_toList]
    exact hok.claims
  have hmsgs : (msgItems M pre).length ≤ B.messages := by
    rw [msgItems, List.length_map, Array.length_toList]
    exact hpre.messages
  rw [itemsJ, List.length_append, List.length_append, itemBound]
  calc (claimItems M hdr.claims).length + (stage1Items M sys hdr p s).length +
        (msgItems M pre).length
      ≤ (B.claims + (sys.circuits.toList.map fun c =>
          2 ^ sys.maxLogDegree * c.graph.lookups.size).sum) + B.messages :=
        Nat.add_le_add (Nat.add_le_add hclaims (hcirc.trans hterm)) hmsgs
    _ ≤ B.shards * (B.claims + (sys.circuits.toList.map fun c =>
          2 ^ sys.maxLogDegree * c.graph.lookups.size).sum) + B.messages :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hsh) _

omit [DecidableEq K] in
/-- **The lookup messages of a stage-1 tuple have length at most `lenBound`**,
for a header of a preamble within the size bounds. -/
theorem length_args_itemsJ_le {B : Bounds} {pre : BatchPreamble F D} (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : hdr ∈ pre.headers) {p : ℕ × ℕ}
    (hp : p ∈ (activeIndices hdr.active).zipIdx)
    (s : Fin (w1 (sys.circuits.getD p.1 default)) → K[X]) :
    ∀ it ∈ itemsJ M sys pre hdr p s, it.2.length ≤ lenBound sys B := by
  have hok := hpre.header hdr hhdr
  intro it hit
  rw [itemsJ, List.mem_append, List.mem_append] at hit
  rcases hit with (hit | hit) | hit
  · rw [claimItems] at hit
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hit
    rw [List.length_map, Array.length_toList]
    exact (hok.claim_len c (Array.mem_toList_iff.mp hc)).trans (le_max_left _ _)
  · unfold stage1Items colsItems circuitItems at hit
    obtain ⟨r, -, hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hit
    rw [List.length_map, Array.length_toList]
    exact le_trans
      (le_trans (le_foldr_max_items (List.mem_map_of_mem (f := fun l => l.args.size) hl))
        (le_foldr_max_items (List.mem_map_of_mem
          (f := fun c : Circuit F =>
            (c.graph.lookups.toList.map fun l => l.args.size).foldr max 0)
          (getD_mem_circuitsJ hok.active.le hp))))
      (le_max_right _ _)
  · rw [msgItems] at hit
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
    rw [List.length_map, Array.length_toList]
    exact (hpre.message_len m (Array.mem_toList_iff.mp hm)).trans (le_max_left _ _)

end Items

/-! ## The two lookup challenges over the stage-1 ball -/

section Challenges

omit [DecidableEq K] in
/-- **The first lookup challenge, over a list of candidates.** For at most `L`
candidate lists of at most `n` messages each, at most a fraction
`L * 2 * n / |K|` of the values of `β` make `balPoly` of some unbalanced
candidate vanish identically in `γ`. -/
theorem fractionLE_exists_balPoly_beta [Fintype K] {ι : Type*} {S : Finset ι} {L n : ℕ}
    (hS : S.card ≤ L) (items : ι → List (K × List K)) (hn : ∀ i ∈ S, (items i).length ≤ n) :
    FractionLE
      (fun b : K => ∃ i ∈ S, ¬ Balanced (items i) ∧ (balPoly (items i)).eval (C b) = 0)
      (L * ((2 * n : ℕ) / Fintype.card K)) := by
  refine fractionLE_exists_mem_finset (by positivity) hS fun i hi => ?_
  by_cases hb : Balanced (items i)
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun b h => h.1 hb
  · refine ((fractionLE_balPoly_beta hb).mono_right ?_).mono_left fun b h => h.2
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (hn i hi)))
      (Nat.cast_nonneg _)

/-- **The second lookup challenge, over a list of candidates.** For at most `L`
candidate lists of at most `n` messages of length at most `len`, and any `β`,
at most a fraction `L * 2 * n * len / |K|` of the values of `γ` make `balPoly`
of some unbalanced candidate, not identically zero at `β`, vanish at `β` and
`γ`. -/
theorem fractionLE_exists_balPoly_gamma [Fintype K] {ι : Type*} {S : Finset ι} {L n len : ℕ}
    (hS : S.card ≤ L) (items : ι → List (K × List K)) (hn : ∀ i ∈ S, (items i).length ≤ n)
    (hlen : ∀ i ∈ S, ∀ it ∈ items i, it.2.length ≤ len) (b : K) :
    FractionLE
      (fun c : K => ∃ i ∈ S, ¬ Balanced (items i) ∧ (balPoly (items i)).eval (C b) ≠ 0 ∧
        ((balPoly (items i)).eval (C b)).eval c = 0)
      (L * ((2 * n * len : ℕ) / Fintype.card K)) := by
  refine fractionLE_exists_mem_finset (by positivity) hS fun i hi => ?_
  by_cases hb : (balPoly (items i)).eval (C b) = 0
  · exact (FractionLE.false.mono_right (by positivity)).mono_left fun c h => h.2.1 hb
  · refine ((fractionLE_balPoly_gamma (hlen i hi) hb).mono_right ?_).mono_left
      fun c h => h.2.2
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 (hn i hi)))) (Nat.cast_nonneg _)

variable (M : StarkModel F EF K) (sys : System F D) (θ : ℝ)

/-- **The lookup event at `β`**: some tuple of the stage-1 ball of the active
circuit `p` of the shard `hdr` has unbalanced messages, yet `balPoly` of them
vanishes identically in `γ` at `β = b`. -/
def LookupBetaFailJ (com : Compiled.Committed K D) (pre : BatchPreamble F D)
    (hdr : ShardHeader F D) (p : ℕ × ℕ) (b : K) : Prop :=
  ∃ s : Fin (w1 (sys.circuits.getD p.1 default)) → K[X],
    InBall1 M sys com hdr.active hdr.logDegrees hdr.stage1Commit θ p s ∧
      ¬ Balanced (itemsJ M sys pre hdr p s) ∧ (balPoly (itemsJ M sys pre hdr p s)).eval (C b) = 0

/-- **The lookup event at `γ`**: some tuple of the stage-1 ball has unbalanced
messages whose `balPoly` does not vanish identically at `β = b`, yet vanishes
at `β = b` and `γ = c`. -/
def LookupGammaFailJ (com : Compiled.Committed K D) (pre : BatchPreamble F D)
    (hdr : ShardHeader F D) (p : ℕ × ℕ) (b c : K) : Prop :=
  ∃ s : Fin (w1 (sys.circuits.getD p.1 default)) → K[X],
    InBall1 M sys com hdr.active hdr.logDegrees hdr.stage1Commit θ p s ∧
      ¬ Balanced (itemsJ M sys pre hdr p s) ∧
      (balPoly (itemsJ M sys pre hdr p s)).eval (C b) ≠ 0 ∧
      ((balPoly (itemsJ M sys pre hdr p s)).eval (C b)).eval c = 0

variable {M sys θ}

/-- **The `β` round (Johnson).** At most a fraction `L * 2 * n / |K|` of the
values of `β` make the lookup event at `β` happen, for an active circuit whose
coset exists in the field and messages of at most `n` items. -/
theorem fractionLE_lookupBetaFailJ [Fintype K] {L n : ℕ} {com : Compiled.Committed K D}
    {pre : BatchPreamble F D} {hdr : ShardHeader F D} {p : ℕ × ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hh : hdr.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hn : ∀ s, (itemsJ M sys pre hdr p s).length ≤ n) :
    FractionLE (fun b : K => LookupBetaFailJ M sys θ com pre hdr p b)
      (L * ((2 * n : ℕ) / Fintype.card K)) := by
  obtain ⟨S, hS, hmem⟩ := exists_ball1Finset (M := M) (sys := sys) com hdr.active
    hdr.logDegrees hdr.stage1Commit p (w1 (sys.circuits.getD p.1 default)) hθ0 hθ1 hgap hL hh
  refine (fractionLE_exists_balPoly_beta hS (itemsJ M sys pre hdr p)
    fun s _ => hn s).mono_left fun b hb => ?_
  obtain ⟨s, hs, hnb, hz⟩ := hb
  exact ⟨s, hmem s hs, hnb, hz⟩

/-- **The `γ` round (Johnson).** For any `β`, at most a fraction
`L * 2 * n * len / |K|` of the values of `γ` make the lookup event at `γ`
happen, for messages of at most `n` items of length at most `len`. -/
theorem fractionLE_lookupGammaFailJ [Fintype K] {L n len : ℕ} {com : Compiled.Committed K D}
    {pre : BatchPreamble F D} {hdr : ShardHeader F D} {p : ℕ × ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hh : hdr.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hn : ∀ s, (itemsJ M sys pre hdr p s).length ≤ n)
    (hlen : ∀ s, ∀ it ∈ itemsJ M sys pre hdr p s, it.2.length ≤ len) (b : K) :
    FractionLE (fun c : K => LookupGammaFailJ M sys θ com pre hdr p b c)
      (L * ((2 * n * len : ℕ) / Fintype.card K)) := by
  obtain ⟨S, hS, hmem⟩ := exists_ball1Finset (M := M) (sys := sys) com hdr.active
    hdr.logDegrees hdr.stage1Commit p (w1 (sys.circuits.getD p.1 default)) hθ0 hθ1 hgap hL hh
  refine (fractionLE_exists_balPoly_gamma hS (itemsJ M sys pre hdr p) (fun s _ => hn s)
    (fun s _ => hlen s) b).mono_left fun c hc => ?_
  obtain ⟨s, hs, hnb, hb, hz⟩ := hc
  exact ⟨s, hmem s hs, hnb, hb, hz⟩

/-- The `β` round with the size bounds of a preamble: the fraction is
`L * 2 * itemBound / |K|`. -/
theorem fractionLE_lookupBetaFailJ_bounds [Fintype K] {L : ℕ} {B : Bounds}
    {com : Compiled.Committed K D} {pre : BatchPreamble F D} (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : hdr ∈ pre.headers) {p : ℕ × ℕ}
    (hp : p ∈ (activeIndices hdr.active).zipIdx)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hh : hdr.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) :
    FractionLE (fun b : K => LookupBetaFailJ M sys θ com pre hdr p b)
      (L * ((2 * itemBound sys B : ℕ) / Fintype.card K)) :=
  fractionLE_lookupBetaFailJ hθ0 hθ1 hgap hL hh fun s => length_itemsJ_le hpre hhdr hp s

/-- The `γ` round with the size bounds of a preamble: the fraction is
`L * 2 * itemBound * lenBound / |K|`. -/
theorem fractionLE_lookupGammaFailJ_bounds [Fintype K] {L : ℕ} {B : Bounds}
    {com : Compiled.Committed K D} {pre : BatchPreamble F D} (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : hdr ∈ pre.headers) {p : ℕ × ℕ}
    (hp : p ∈ (activeIndices hdr.active).zipIdx)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hh : hdr.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (b : K) :
    FractionLE (fun c : K => LookupGammaFailJ M sys θ com pre hdr p b c)
      (L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)) :=
  fractionLE_lookupGammaFailJ hθ0 hθ1 hgap hL hh (fun s => length_itemsJ_le hpre hhdr hp s)
    (fun s => length_args_itemsJ_le hpre hhdr hp s) b

/-- The lookup event at `β` only reads the committed rows under the commitments
to the main traces and to the fixed traces. -/
theorem lookupBetaFailJ_congr {com com' : Compiled.Committed K D} {pre : BatchPreamble F D}
    {hdr : ShardHeader F D} {p : ℕ × ℕ} {b : K}
    (h1 : com hdr.stage1Commit = com' hdr.stage1Commit)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    LookupBetaFailJ M sys θ com pre hdr p b ↔ LookupBetaFailJ M sys θ com' pre hdr p b := by
  unfold LookupBetaFailJ
  exact exists_congr fun _ => and_congr_left' (inBall1_congr h1 h3)

/-- The lookup event at `γ` only reads the committed rows under the commitments
to the main traces and to the fixed traces. -/
theorem lookupGammaFailJ_congr {com com' : Compiled.Committed K D} {pre : BatchPreamble F D}
    {hdr : ShardHeader F D} {p : ℕ × ℕ} {b c : K}
    (h1 : com hdr.stage1Commit = com' hdr.stage1Commit)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    LookupGammaFailJ M sys θ com pre hdr p b c ↔
      LookupGammaFailJ M sys θ com' pre hdr p b c := by
  unfold LookupGammaFailJ
  exact exists_congr fun _ => and_congr_left' (inBall1_congr h1 h3)

end Challenges

/-! ## One witness for constraints and balance -/

section Joint

variable {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}

/-- **The deterministic core: one witness for both properties.** Take a shard
`hdr` whose only active circuit is `ci` (at position `0`), with plain lookups,
a trace domain that exists in the field and characteristic not two. Suppose

* no constraint fails for every tuple of the Johnson ball (`¬ ConstraintFailJ`),
* neither lookup event happened at `β` and `γ`,
* the lookup sum entering the circuit is that of the public claims, and
* the lookup sum leaving the circuit plus that of the messages of the batch is
  zero (the verifier's final check).

Then some tuple `w` of the Johnson ball satisfies every constraint of the
circuit *and* the messages read off its `pre` and `main` columns are balanced. -/
theorem balanced_of_johnson (h2 : (2 : K) ≠ 0) {com : Compiled.Committed K D}
    {pre : BatchPreamble F D} {hdr : ShardHeader F D} {stage2 quot : D} {β γ acc0 : K}
    {accs : Array K} {ci : ℕ} (hact : activeIndices hdr.active = [ci])
    (hplain : (sys.circuits.getD ci default).LookupsPlain)
    (htwo : hdr.logDegrees.getD 0 0 ≤ TwoAdicOps.twoAdicity (F := F))
    (hfail : ¬ ConstraintFailJ M sys θ com hdr.active hdr.logDegrees hdr.stage1Commit stage2 quot
      β γ acc0 accs)
    (hβ : ¬ LookupBetaFailJ M sys θ com pre hdr (ci, 0) β)
    (hγ : ¬ LookupGammaFailJ M sys θ com pre hdr (ci, 0) β γ)
    (hacc0 : acc0 = lookupSum β γ (claimItems M hdr.claims))
    (hzero : lookupSum β γ (msgItems M pre) + accOut accs 0 = 0) :
    ∃ w : Fin (w12 (sys.circuits.getD ci default)) → K[X],
      InBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit stage2 quot θ (ci, 0) w ∧
        ¬ CircCFail M sys hdr.logDegrees β γ acc0 accs (ci, 0)
          (colsOfTuple (sys.circuits.getD ci default) (qwOf M (sys.circuits.getD ci default)) w) ∧
        Balanced (itemsJ M sys pre hdr (ci, 0) (projTuple1 (sys.circuits.getD ci default) w)) := by
  have hpmem : (ci, 0) ∈ (activeIndices hdr.active).zipIdx := by
    rw [hact]
    exact List.mem_singleton_self _
  -- The tuple of the Johnson ball that satisfies every constraint.
  have hw : ∃ w : Fin (w12 (sys.circuits.getD ci default)) → K[X],
      InBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit stage2 quot θ (ci, 0) w ∧
        ¬ CircCFail M sys hdr.logDegrees β γ acc0 accs (ci, 0)
          (colsOfTuple (sys.circuits.getD ci default)
            (qwOf M (sys.circuits.getD ci default)) w) := by
    by_contra hno
    refine hfail ⟨(ci, 0), hpmem, fun v hv => ?_⟩
    by_contra hv'
    exact hno ⟨v, hv, hv'⟩
  obtain ⟨w, hball, hcf⟩ := hw
  refine ⟨w, hball, hcf, ?_⟩
  -- Its stage-1 projection lies in the stage-1 ball, where neither lookup event happened.
  set s := projTuple1 (sys.circuits.getD ci default) w with hs_def
  have hs : InBall1 M sys com hdr.active hdr.logDegrees hdr.stage1Commit θ (ci, 0) s :=
    inBall1_projTuple1 hball
  by_contra hnb
  have hb0 : (balPoly (itemsJ M sys pre hdr (ci, 0) s)).eval (C β) ≠ 0 := fun hz =>
    hβ ⟨s, hs, hnb, hz⟩
  have hbc : ((balPoly (itemsJ M sys pre hdr (ci, 0) s)).eval (C β)).eval γ ≠ 0 := fun hz =>
    hγ ⟨s, hs, hnb, hb0, hz⟩
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero hbc
  -- The messages of the circuit are those of the stage-1 projection.
  obtain ⟨hpre, hmain⟩ := colsOfTuple_projTuple1 (sys.circuits.getD ci default) 0
    (qwOf M (sys.circuits.getD ci default)) w
  have hitems : colsItems M sys hdr.logDegrees (ci, 0)
      (colsOfTuple (sys.circuits.getD ci default) (qwOf M (sys.circuits.getD ci default)) w) =
      stage1Items M sys hdr (ci, 0) s :=
    (colsItems_congr hpre hmain).symm
  -- The lookup sum of the circuit, by the stage-2 constraints of the tuple.
  have hcirc := lookupSum_of_not_circCFail h2 hplain htwo hcf (fun it hit => hne it (by
    rw [hitems] at hit
    rw [itemsJ, List.mem_append, List.mem_append]
    exact .inl (.inr hit)))
  rw [hitems, show accIn acc0 accs (ci, 0).2 = acc0 from ite_eq_left rfl] at hcirc
  refine hsum ?_
  rw [itemsJ, lookupSum_append, lookupSum_append, ← hacc0, ← hcirc, ← hzero]
  show acc0 + (accOut accs 0 - acc0) + lookupSum β γ (msgItems M pre) =
    lookupSum β γ (msgItems M pre) + accOut accs 0
  ring

end Joint

/-! ## The lookup rounds of the Johnson state function -/

section LookupState

variable [Inhabited D] [DecidableEq D] {fslots slots width : ℕ}
  (M : StarkModel F EF K) (sys : System F D) (V : Variant F EF D) (θ : ℝ) (B : Bounds)

/-- **The lookup rounds of the Johnson state function.** For the preamble the
first message decodes to, within the size bounds, its first header `hdr`, and
the first active circuit `p` of that header, if its coset exists in the field:
from round `1` the lookup event at `β` did not happen, and from round `2` the
lookup event at `γ` did not happen, over the stage-1 ball of `p` under the
committed rows of the first message. -/
def LookupDoomedJ (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    ∀ hdr, pre.headers[0]? = some hdr → ∀ p, (activeIndices hdr.active).zipIdx[0]? = some p →
      hdr.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) →
        (1 ≤ msgs.length →
          ¬ LookupBetaFailJ M sys θ (M.baseRows (comAt msgs 0)) pre hdr p (tFieldAt chals 0)) ∧
        (2 ≤ msgs.length →
          ¬ LookupGammaFailJ M sys θ (M.baseRows (comAt msgs 0)) pre hdr p (tFieldAt chals 0)
            (tFieldAt chals 1))

/-- The errors of the lookup rounds: `L * 2 * itemBound / |K|` for `β`,
`L * 2 * itemBound * lenBound / |K|` for `γ`, and none for the other rounds. -/
noncomputable def lookupErrJ [Fintype K] (L i : ℕ) : ℝ :=
  if i = 0 then L * ((2 * itemBound sys B : ℕ) / Fintype.card K)
  else if i = 1 then L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)
  else 0

variable {M sys V θ B}

omit [Inhabited D] [DecidableEq D] in
/-- The empty transcript is doomed for the lookup rounds. -/
theorem lookupDoomedJ_nil :
    LookupDoomedJ M sys V θ B [] ([] : List (UTensorAns K fslots slots width)) :=
  fun _ _ _ _ _ _ _ _ => ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩

omit [Inhabited D] [DecidableEq D] in
/-- The round of `β`: the first message fixes the preamble, its first header,
its first active circuit and their stage-1 ball before `β` is drawn. -/
private theorem fractionLE_lookupDoomedJ_zero [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (m : IMsg F EF D K) :
    FractionLE (fun c : UTensorAns K fslots slots width => ¬ LookupDoomedJ M sys V θ B [m] [c])
      (L * ((2 * itemBound sys B : ℕ) / Fintype.card K)) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((2 * itemBound sys B : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  have hraw : rawAt [m] 0 = m.1 := rfl
  rcases hdec : V.dec0 m.1 with _ | pre
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
    exact absurd hpre' hpre
  rcases hh : pre.headers[0]? with _ | hdr
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' _ hdr' hh' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
    rw [hh] at hh'
    cases hh'
  rcases hpz : (activeIndices hdr.active).zipIdx[0]? with _ | p
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' _ hdr' hh' p' hpz' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
    rw [hh] at hh'
    cases hh'
    rw [hpz] at hpz'
    cases hpz'
  by_cases htwo : hdr.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)
  swap
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' _ hdr' hh' p' hpz' htwo' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
    rw [hh] at hh'
    cases hh'
    rw [hpz] at hpz'
    cases hpz'
    exact absurd htwo' htwo
  refine (fractionLE_tensorField hfpos (fractionLE_lookupBetaFailJ_bounds (M := M) (θ := θ)
    (com := M.baseRows m.2) hpre (Array.mem_of_getElem? hh) (List.mem_of_getElem? hpz)
    hθ0 hθ1 hgap hL htwo)).mono_left fun c hc => ?_
  by_contra hno
  refine hc fun pre' hdec' _ hdr' hh' p' hpz' _ => ?_
  rw [hraw, hdec] at hdec'
  cases hdec'
  rw [hh] at hh'
  cases hh'
  rw [hpz] at hpz'
  cases hpz'
  exact ⟨fun _ => hno, fun h => absurd h (by simp)⟩

omit [Inhabited D] [DecidableEq D] in
/-- The round of `γ`: the preamble, the header, the circuit and the stage-1 ball
are those of the round of `β`, and `β` is fixed. -/
private theorem fractionLE_lookupDoomedJ_one [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hd : LookupDoomedJ M sys V θ B msgs chals) (hm : msgs.length = 1) (hc : chals.length = 1)
    (m : IMsg F EF D K) :
    FractionLE (fun c : UTensorAns K fslots slots width =>
        ¬ LookupDoomedJ M sys V θ B (msgs ++ [m]) (chals ++ [c]))
      (L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltT m (by omega)
  have hcom : comAt (msgs ++ [m]) 0 = comAt msgs 0 := comAt_append_of_ltT m (by omega)
  have h0 : ∀ c : UTensorAns K fslots slots width, tFieldAt (chals ++ [c]) 0 = tFieldAt chals 0 :=
    fun c => tFieldAt_append_of_lt chals c (by omega)
  have h1 : ∀ c : UTensorAns K fslots slots width, tFieldAt (chals ++ [c]) 1 = c.field :=
    fun c => by
      have h := tFieldAt_append_length chals c
      rwa [hc] at h
  rcases hdec : V.dec0 (rawAt msgs 0) with _ | pre
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
    exact absurd hpre' hpre
  rcases hh : pre.headers[0]? with _ | hdr
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' _ hdr' hh' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
    rw [hh] at hh'
    cases hh'
  rcases hpz : (activeIndices hdr.active).zipIdx[0]? with _ | p
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' _ hdr' hh' p' hpz' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
    rw [hh] at hh'
    cases hh'
    rw [hpz] at hpz'
    cases hpz'
  by_cases htwo : hdr.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)
  swap
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' _ hdr' hh' p' hpz' htwo' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
    rw [hh] at hh'
    cases hh'
    rw [hpz] at hpz'
    cases hpz'
    exact absurd htwo' htwo
  have hβ := (hd pre hdec hpre hdr hh p hpz htwo).1 (by omega)
  refine (fractionLE_tensorField hfpos (fractionLE_lookupGammaFailJ_bounds (M := M) (θ := θ)
    (com := M.baseRows (comAt msgs 0)) hpre (Array.mem_of_getElem? hh)
    (List.mem_of_getElem? hpz) hθ0 hθ1 hgap hL htwo (tFieldAt chals 0))).mono_left
    fun c hc' => ?_
  by_contra hno
  refine hc' fun pre' hdec' _ hdr' hh' p' hpz' _ => ?_
  rw [hraw, hdec] at hdec'
  cases hdec'
  rw [hh] at hh'
  cases hh'
  rw [hpz] at hpz'
  cases hpz'
  rw [hcom, h0 c, h1 c]
  exact ⟨fun _ => hβ, fun _ => hno⟩

omit [Inhabited D] [DecidableEq D] in
/-- After the round of `γ` the lookup rounds stay doomed: they read only the
first message and the first two challenges. -/
private theorem lookupDoomedJ_append {msgs : List (IMsg F EF D K)}
    {chals : List (UTensorAns K fslots slots width)} (hd : LookupDoomedJ M sys V θ B msgs chals)
    (hm : 2 ≤ msgs.length) (hc : 2 ≤ chals.length) (m : IMsg F EF D K)
    (c : UTensorAns K fslots slots width) :
    LookupDoomedJ M sys V θ B (msgs ++ [m]) (chals ++ [c]) := by
  intro pre hdec hpre hdr hh p hpz htwo
  rw [rawAt_append_of_ltT m (show 0 < msgs.length by omega)] at hdec
  rw [comAt_append_of_ltT m (show 0 < msgs.length by omega),
    tFieldAt_append_of_lt chals c (show 0 < chals.length by omega),
    tFieldAt_append_of_lt chals c (show 1 < chals.length by omega)]
  obtain ⟨h1, h2⟩ := hd pre hdec hpre hdr hh p hpz htwo
  exact ⟨fun _ => h1 (by omega), fun _ => h2 hm⟩

omit [Inhabited D] [DecidableEq D] in
/-- **One round of the lookup rounds.** The error is `lookupErrJ`. -/
theorem fractionLE_lookupDoomedJ [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : LookupDoomedJ M sys V θ B msgs chals) :
    FractionLE (fun c : UTensorAns K fslots slots width =>
        ¬ LookupDoomedJ M sys V θ B (msgs ++ [m]) (chals ++ [c]))
      (lookupErrJ (K := K) sys B L msgs.length) := by
  unfold lookupErrJ
  split_ifs with h0 h1
  · obtain rfl : msgs = [] := List.eq_nil_of_length_eq_zero h0
    obtain rfl : chals = [] := List.eq_nil_of_length_eq_zero (hlen.trans h0)
    exact fractionLE_lookupDoomedJ_zero hfpos hθ0 hθ1 hgap hL m
  · exact fractionLE_lookupDoomedJ_one hfpos hθ0 hθ1 hgap hL hd h1 (hlen.trans h1) m
  · exact (FractionLE.false.mono_right le_rfl).mono_left fun c hc =>
      hc (lookupDoomedJ_append hd (by omega) (by omega) m c)

omit [Inhabited D] [DecidableEq D] in
/-- **A state function with the lookup rounds.** Conjoining the lookup rounds
to a state function `P` whose rounds have error at most `ε` gives a state
function whose rounds have error at most `lookupErrJ + ε`. -/
theorem fractionLE_and_lookupDoomedJ [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop} {ε : ℝ}
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : LookupDoomedJ M sys V θ B msgs chals)
    (hP : FractionLE (fun c : UTensorAns K fslots slots width =>
      ¬ P (msgs ++ [m]) (chals ++ [c])) ε) :
    FractionLE (fun c : UTensorAns K fslots slots width =>
        ¬ (LookupDoomedJ M sys V θ B (msgs ++ [m]) (chals ++ [c]) ∧
          P (msgs ++ [m]) (chals ++ [c])))
      (lookupErrJ (K := K) sys B L msgs.length + ε) :=
  ((fractionLE_lookupDoomedJ hfpos hθ0 hθ1 hgap hL hlen m hd).or hP).mono_left
    fun _ hc => not_and_or.mp hc

end LookupState

/-! ## The Johnson state functions with the lookup rounds -/

section JohnsonLookupState

open Cryptix.CertiFRI.PcsRbr OracleComp

variable [Inhabited D] [DecidableEq D] {fslots slots width : ℕ}
  (M : StarkModel F EF K) (sys : System F D) (V : Variant F EF D) (θ : ℝ) (B : Bounds)

/-- **The Johnson state function with the lookup rounds** (binary arity): the
lookup rounds and `sdoomedTensorJL` (`Exec/Stark/StateTensorJohnson.lean`). -/
def sdoomedTensorJBL (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  LookupDoomedJ M sys V θ B msgs chals ∧ sdoomedTensorJL M sys V θ B msgs chals

/-- **The multi-arity Johnson state function with the lookup rounds**: the
lookup rounds and `sdoomedTensorMultiJL` (`Exec/MultiArity/StarkState.lean`). -/
def sdoomedTensorMultiJBL (hcap : 0 < sys.fri.maxLogArity) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  LookupDoomedJ M sys V θ B msgs chals ∧ sdoomedTensorMultiJL M sys hcap V θ B msgs chals

/-- The round errors of the Johnson state functions with the lookup rounds:
`roundErrJ` raised by `lookupErrJ`, that is by `L * 2 * itemBound / |K|` at
round `0` (`β`) and by `L * 2 * itemBound * lenBound / |K|` at round `1`
(`γ`), where `roundErrJ` is zero. -/
noncomputable def roundErrJB [Fintype K] (L : ℕ) (εpcs : ℝ) (i : ℕ) : ℝ :=
  lookupErrJ (K := K) sys B L i + roundErrJ M sys L εpcs i

variable {M sys V θ B}

/-- The empty transcript is doomed (binary arity). -/
theorem sdoomedTensorJBL_nil :
    sdoomedTensorJBL (fslots := fslots) (slots := slots) (width := width) M sys V θ B [] [] :=
  ⟨lookupDoomedJ_nil, sdoomedTensorJL_nil⟩

/-- The empty transcript is doomed (multi-arity). -/
theorem sdoomedTensorMultiJBL_nil (hcap : 0 < sys.fri.maxLogArity) :
    sdoomedTensorMultiJBL (fslots := fslots) (slots := slots) (width := width) M sys V θ B hcap
      [] [] :=
  ⟨lookupDoomedJ_nil, sdoomedTensorMultiJL_nil⟩

/-- **One round of the Johnson state function with the lookup rounds (binary
arity).** The error is `roundErrJB`. -/
theorem fractionLE_sdoomedTensorJBL [Fintype K] {L : ℕ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorJBL M sys V θ B msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorJBL M sys V θ B (msgs ++ [m]) (chals ++ [c]))
      (roundErrJB M sys B L εpcs msgs.length) := by
  obtain ⟨hdL, hdJ⟩ := hd
  have h := fractionLE_and_lookupDoomedJ (M := M) (sys := sys) (V := V) (θ := θ) (B := B)
    (P := sdoomedTensorJL M sys V θ B)
    (lt_of_lt_of_le (pos_fslotsBound sys M.extData.d) hfslots) hθ0 hθ1 hgap hL hlen m hdL
    (fractionLE_sdoomedTensorJL hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs
      hlen m hdJ)
  exact h

/-- **One round of the Johnson state function with the lookup rounds
(multi-arity).** The error is `roundErrJB`. -/
theorem fractionLE_sdoomedTensorMultiJBL [Fintype K] (hcap : 0 < sys.fri.maxLogArity) {L : ℕ}
    {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorMultiJBL M sys V θ B hcap msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJBL M sys V θ B hcap (msgs ++ [m]) (chals ++ [c]))
      (roundErrJB M sys B L εpcs msgs.length) := by
  obtain ⟨hdL, hdJ⟩ := hd
  have h := fractionLE_and_lookupDoomedJ (M := M) (sys := sys) (V := V) (θ := θ) (B := B)
    (P := sdoomedTensorMultiJL M sys hcap V θ B)
    (lt_of_lt_of_le (pos_fslotsBound sys M.extData.d) hfslots) hθ0 hθ1 hgap hL hlen m hdL
    (fractionLE_sdoomedTensorMultiJL hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth
      hpcs hlen m hdJ)
  exact h

variable [DecidableEq F] [DecidableEq EF]

/-- **Bad sponge logs for the Johnson state function with the lookup rounds
(binary arity).** The probability that the final log of a computation of at
most `N` queries is not good is at most `N * εmax + 3 * N ^ 2 / (2 * |D|)`, for
any `εmax` above every round error `roundErrJB`. -/
theorem prob_not_goodLogTensorSpongeJBL_le [Fintype K] [Fintype D] [Nonempty D] (s₀ : D)
    (r : ℕ) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJB M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorJBL M sys V θ B) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorJBL hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs
        hlen m hd).mono_right (hε msgs.length))
    hc

/-- **Bad sponge logs for the Johnson state function with the lookup rounds
(multi-arity).** -/
theorem prob_not_goodLogTensorMultiSpongeJBL_le [Fintype K] [Fintype D] [Nonempty D] (s₀ : D)
    (hcap : 0 < sys.fri.maxLogArity) (r : ℕ) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJB M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorMultiJBL M sys V θ B hcap) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorMultiJBL hcap hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery
        hwidth hpcs hlen m hd).mono_right (hε msgs.length))
    hc

end JohnsonLookupState

end Cryptix.CertiFRI.Exec.Stark
