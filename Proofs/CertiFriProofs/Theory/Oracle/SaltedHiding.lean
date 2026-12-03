import CertiFriProofs.Theory.Oracle.FiatShamirZk

/-!
# Salted leaves hide their rows; proof-of-work search

Salted hash commitments in the lazily sampled random oracle of `Theory/Oracle/Program.lean`.

A salted leaf of a commitment to rows `r : Fin L → Row` with salts `s : Fin L → Salt` is the
oracle entry with key `leafKey (r i) (s i)`. The leaves that are never opened (`unopened`) are
hidden entries in the sense of `abs_avg_expect_hidden_sub_le`: for a fixed query `x`, at most a
fraction `unopened.length / card Salt` of the salt vectors put `x` among their keys, provided
`leafKey row` is injective in the salt (`frac_saltedLeaves_le`).

## Main results

* `abs_avg_expect_saltedLeaves_sub_le`: a computation with at most `Q` queries, run from the
  public log `V` followed by the unopened salted leaves, has (averaged over the salts) the
  expectation of the run from `V` alone, up to `Q * (unopened.length / card Salt)`. The rows of
  the unopened leaves do not matter.
* `abs_avg_expect_saltedLeaves_rows_le`: two row assignments (for example the witness rows and
  dummy rows of a simulator) give expectations within `Q * (2 * unopened.length / card Salt)`.
* `hvzkRom_of_saltedLeaves`: if the honest view is within `εalg` of a public proof and public
  log followed by salted leaves of the witness rows (`HonestSaltedDecomposition`), the simulator
  that appends salted leaves of its own rows meets `HvzkRom` with
  `εalg + Q2 * (L_u / card Salt + L_u / card Salt)`, `L_u = unopened.length`.
* `powSearch`, `queryBound_powSearch`: the proof-of-work search (query `key n` for
  `n = 0, 1, …` until an answer passes `ok`, at most `N` tries).
* `powSimulation`: from a log where its keys are fresh and distinct, the search has the
  distribution of the search against answers sampled uniformly by a simulator
  (`PowSimulation`). So the nonce and its log entries can be programmed by the simulator.

## Not proved here

* `HonestSaltedDecomposition` for the Merkle prover of the hiding STARK: that the honest run of a
  salted Merkle commitment from the empty log leaves the log `V ++ saltedLeaves …`, with the
  root, the opened paths and the inner digests in `V` distributed independently of the unopened
  rows. It needs the fact that all queries of the commitment are fresh (a collision term) and the
  layout of the Merkle tree of `Theory/Oracle/MerkleVerify.lean` (mixed matrix heights,
  compression of inner nodes), which this file does not model.
* `NodeHit` (proved in `nodeHit`): for the binary salted tree `commitTree` modelled here, both
  subtrees fresh, the root's node query is already present with probability at most
  `(Q + 2 ^ (k + 2)) / card D`. The key lemma is `expect_insert_le`: a run whose queries are all
  fresh never reads an entry inserted in the log before it, so the keys it leaves do not depend
  on that entry's answer (`prob_nodeHit_le`). From it, `saltedTreeFreshness_of_nodeHit` proves
  `SaltedTreeFreshness` (`saltedTreeFreshness`):
  the queries of the commitment are all fresh except with probability
  `2 ^ k * (Q + 2 ^ (k + 1)) / card Salt + 2 ^ (k + 1) * (Q + 2 ^ (k + 1)) / card D`, by
  induction on the depth (`avg_prob_notFresh_le`), splitting the salts into halves
  (`avg_halves`) and the run into left subtree, right subtree and root query
  (`prob_grow_bind3`). The remaining step to `HonestSaltedDecomposition` is that on the fresh event
  the final log is a permutation of the public part (root, inner nodes, opened leaves) followed
  by the unopened leaves, and that expectations from logs without repeated keys are invariant
  under permutation.
-/

namespace CertiFri.Oracle

open OracleComp Program

universe u v w

/-! ## Averages of a coordinate -/

/-- The value of a uniform function at a fixed point is uniform. -/
theorem avg_apply_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ c, Fintype (β c)] [∀ c, Nonempty (β c)] (c0 : ι) (φ : β c0 → ℝ) :
    avg (fun f : ∀ c, β c => φ (f c0)) = avg φ := by
  rw [← avg_equiv (Equiv.piSplitAt c0 β).symm, avg_prod]
  have h : ∀ p : β c0 × ∀ j : {j // j ≠ c0}, β j, ((Equiv.piSplitAt c0 β).symm p) c0 = p.1 :=
    fun p => congrArg Prod.fst ((Equiv.piSplitAt c0 β).apply_symm_apply p)
  simp only [h, avg_const]

/-- The value of a uniform function at a fixed point is uniform (non-dependent form). -/
theorem avg_apply_eval_fun {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β]
    (c0 : ι) (φ : β → ℝ) : avg (fun f : ι → β => φ (f c0)) = avg φ := by
  rw [← avg_equiv (Equiv.funSplitAt c0 β).symm, avg_prod]
  have h : ∀ p : β × ({j // j ≠ c0} → β), ((Equiv.funSplitAt c0 β).symm p) c0 = p.1 :=
    fun p => congrArg Prod.fst ((Equiv.funSplitAt c0 β).apply_symm_apply p)
  simp only [h, avg_const]

/-! ## Salted leaves -/

section Salted

variable {X : Type u} {Y : X → Type v} {α : Type w}
  [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
  {Row Salt : Type*} [Fintype Salt] [Nonempty Salt] {L : ℕ}

/-- The oracle entries of the salted leaves `unopened` of a commitment to the rows `r` with the
salts `s`; `dig i σ` is the digest of leaf `i` under the salt `σ`. -/
def saltedLeaves (leafKey : Row → Salt → X) (r : Fin L → Row)
    (dig : ∀ (i : Fin L) (σ : Salt), Y (leafKey (r i) σ)) (unopened : List (Fin L))
    (s : Fin L → Salt) : Log Y :=
  unopened.map fun i => ⟨leafKey (r i) (s i), dig i (s i)⟩

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype Salt] [Nonempty Salt] in
theorem mem_keys_saltedLeaves (leafKey : Row → Salt → X) (r : Fin L → Row)
    (dig : ∀ (i : Fin L) (σ : Salt), Y (leafKey (r i) σ)) (unopened : List (Fin L))
    (s : Fin L → Salt) (x : X) :
    x ∈ (saltedLeaves leafKey r dig unopened s).keys ↔
      ∃ i ∈ unopened, leafKey (r i) (s i) = x := by
  simp [saltedLeaves, List.keys]

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Nonempty Salt] in
/-- A salt injective key hits a fixed query for at most one salt. -/
theorem avg_salt_hit_le (key : Salt → X) (hinj : Function.Injective key) (x : X) :
    avg (fun σ : Salt => if key σ = x then (1 : ℝ) else 0) ≤ 1 / Fintype.card Salt := by
  rw [avg_indicator]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hle : (Finset.univ.filter fun σ => key σ = x).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hinj (ha.trans hb.symm)
  exact_mod_cast hle

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- The salt of one leaf hits a fixed query with probability at most `1 / card Salt`. -/
theorem frac_leaf_le (leafKey : Row → Salt → X) (hinj : ∀ row, Function.Injective (leafKey row))
    (r : Fin L → Row) (i : Fin L) (x : X) :
    ((Finset.univ.filter fun s : Fin L → Salt => leafKey (r i) (s i) = x).card : ℝ) /
      Fintype.card (Fin L → Salt) ≤ 1 / Fintype.card Salt := by
  rw [← avg_indicator]
  exact (le_of_eq (avg_apply_eval_fun i
    (fun σ => if leafKey (r i) σ = x then (1 : ℝ) else 0))).trans
    (avg_salt_hit_le (leafKey (r i)) (hinj (r i)) x)

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- **Unopened salted leaves are unpredictable.** A fixed query is a key of the unopened leaves
for at most a fraction `unopened.length / card Salt` of the salt vectors. -/
theorem frac_saltedLeaves_le (leafKey : Row → Salt → X)
    (hinj : ∀ row, Function.Injective (leafKey row)) (r : Fin L → Row)
    (dig : ∀ (i : Fin L) (σ : Salt), Y (leafKey (r i) σ)) (unopened : List (Fin L)) (x : X) :
    ((Finset.univ.filter fun s : Fin L → Salt =>
        x ∈ (saltedLeaves leafKey r dig unopened s).keys).card : ℝ) /
      Fintype.card (Fin L → Salt) ≤ unopened.length / Fintype.card Salt := by
  rw [← avg_indicator]
  have hpt : ∀ s : Fin L → Salt,
      (if x ∈ (saltedLeaves leafKey r dig unopened s).keys then (1 : ℝ) else 0) ≤
        if ∃ i ∈ unopened, leafKey (r i) (s i) = x then (1 : ℝ) else 0 := by
    intro s
    by_cases h : x ∈ (saltedLeaves leafKey r dig unopened s).keys
    · rw [ite_eq_left h,
        ite_eq_left ((mem_keys_saltedLeaves leafKey r dig unopened s x).mp h)]
    · rw [ite_eq_right h]
      split <;> norm_num
  have hex := avg_ind_exists_le (R := Fin L → Salt) unopened
    (fun i s => leafKey (r i) (s i) = x) fun i _ => frac_leaf_le leafKey hinj r i x
  have hring : (unopened.length : ℝ) * (1 / Fintype.card Salt) =
      unopened.length / Fintype.card Salt := by ring
  have hmono := avg_mono hpt
  rw [← hring]
  exact hmono.trans (le_trans (le_of_eq (congrArg avg (funext fun s => by congr))) hex)

/-- **Salted leaves hide their rows.** Averaged over the salts, a computation with at most `Q`
queries run from `V` followed by the unopened salted leaves has, on a test of its result, the
expectation of its run from `V`, up to `Q * (unopened.length / card Salt)`. -/
theorem abs_avg_expect_saltedLeaves_sub_le (leafKey : Row → Salt → X)
    (hinj : ∀ row, Function.Injective (leafKey row)) {g : α → ℝ} (hg0 : ∀ a, 0 ≤ g a)
    (hg1 : ∀ a, g a ≤ 1) (V : Log Y) (r : Fin L → Row)
    (dig : ∀ (i : Fin L) (σ : Salt), Y (leafKey (r i) σ)) (unopened : List (Fin L))
    {c : OracleComp Y α} {Q : ℕ} (hc : c.QueryBound Q) :
    |avg (fun s : Fin L → Salt =>
        expect (fun a _ => g a) c (V ++ saltedLeaves leafKey r dig unopened s)) -
      expect (fun a _ => g a) c V| ≤ Q * (unopened.length / Fintype.card Salt) :=
  abs_avg_expect_hidden_sub_le hg0 hg1 V (saltedLeaves leafKey r dig unopened) (by positivity)
    (frac_saltedLeaves_le leafKey hinj r dig unopened) hc

/-- **The unopened rows are hidden.** Two row assignments with their digests give, averaged
over the salts, expectations within `Q * (2 * unopened.length / card Salt)`. -/
theorem abs_avg_expect_saltedLeaves_rows_le (leafKey : Row → Salt → X)
    (hinj : ∀ row, Function.Injective (leafKey row)) {g : α → ℝ} (hg0 : ∀ a, 0 ≤ g a)
    (hg1 : ∀ a, g a ≤ 1) (V : Log Y) (r r' : Fin L → Row)
    (dig : ∀ (i : Fin L) (σ : Salt), Y (leafKey (r i) σ))
    (dig' : ∀ (i : Fin L) (σ : Salt), Y (leafKey (r' i) σ)) (unopened : List (Fin L))
    {c : OracleComp Y α} {Q : ℕ} (hc : c.QueryBound Q) :
    |avg (fun s : Fin L → Salt =>
        expect (fun a _ => g a) c (V ++ saltedLeaves leafKey r dig unopened s)) -
      avg (fun s : Fin L → Salt =>
        expect (fun a _ => g a) c (V ++ saltedLeaves leafKey r' dig' unopened s))| ≤
      Q * (2 * unopened.length / Fintype.card Salt) := by
  have h := abs_avg_expect_hidden_sub_avg_le hg0 hg1 V (saltedLeaves leafKey r dig unopened)
    (saltedLeaves leafKey r' dig' unopened) (by positivity) (by positivity)
    (frac_saltedLeaves_le leafKey hinj r dig unopened)
    (frac_saltedLeaves_le leafKey hinj r' dig' unopened) hc
  have e : (unopened.length : ℝ) / Fintype.card Salt + unopened.length / Fintype.card Salt =
      2 * unopened.length / Fintype.card Salt := by ring
  rwa [e] at h

/-! ## HVZK of a prover with salted commitments -/

variable {S Wt Pf R : Type*} [Fintype R] {U : Type*} [Fintype U] [Nonempty U]

/-- The honest view is within `εalg`, against every distinguisher with at most `Q2` queries, of
a public proof and public log `pub s u` (for a uniform `u`) followed by the unopened salted
leaves of the witness rows `rows s w u` (for uniform salts). This is the step a concrete
committing prover has to supply: its algebraic HVZK loss plus the probability that its own
queries are not all fresh. -/
def HonestSaltedDecomposition (Rel : S → Wt → Prop) (prove : S → Wt → R → OracleComp Y Pf)
    (leafKey : Row → Salt → X) (pub : S → U → Pf × Log Y) (rows : S → Wt → U → Fin L → Row)
    (dig : ∀ s w u (i : Fin L) (σ : Salt), Y (leafKey (rows s w u i) σ))
    (unopened : List (Fin L)) (Q2 : ℕ) (εalg : ℝ) : Prop :=
  ∀ s w, Rel s w → ∀ D : Pf → OracleComp Y Bool, (∀ π, (D π).QueryBound Q2) →
    |avg (fun r => expect (fun π P => expect accept (D π) P) (prove s w r) []) -
      avg (fun u => avg (fun σ : Fin L → Salt => expect accept (D (pub s u).1)
        ((pub s u).2 ++ saltedLeaves leafKey (rows s w u) (dig s w u) unopened σ)))| ≤ εalg

/-- **HVZK with salted commitments.** Under `HonestSaltedDecomposition`, the simulator that
outputs the public part followed by salted leaves of its own rows `simRows s u` (which do not
depend on the witness) meets `HvzkRom` with `εalg + Q2 * (L_u / card Salt + L_u / card Salt)`,
where `L_u` is the number of unopened leaves. -/
theorem hvzkRom_of_saltedLeaves (Rel : S → Wt → Prop) (prove : S → Wt → R → OracleComp Y Pf)
    (leafKey : Row → Salt → X) (hinj : ∀ row, Function.Injective (leafKey row))
    (pub : S → U → Pf × Log Y) (rows : S → Wt → U → Fin L → Row)
    (dig : ∀ s w u (i : Fin L) (σ : Salt), Y (leafKey (rows s w u i) σ))
    (simRows : S → U → Fin L → Row)
    (simDig : ∀ s u (i : Fin L) (σ : Salt), Y (leafKey (simRows s u i) σ))
    (unopened : List (Fin L)) {Q2 : ℕ} {εalg : ℝ}
    (halg : HonestSaltedDecomposition Rel prove leafKey pub rows dig unopened Q2 εalg) :
    HvzkRom Rel prove
      (fun s (r' : U × (Fin L → Salt)) => ((pub s r'.1).1,
        (pub s r'.1).2 ++ saltedLeaves leafKey (simRows s r'.1) (simDig s r'.1) unopened r'.2))
      Q2 (εalg + Q2 * (unopened.length / Fintype.card Salt +
        unopened.length / Fintype.card Salt)) :=
  hvzkRom_of_hidden Rel prove pub
    (fun s w u σ => saltedLeaves leafKey (rows s w u) (dig s w u) unopened σ)
    (fun s u σ => saltedLeaves leafKey (simRows s u) (simDig s u) unopened σ)
    (by positivity) (by positivity) halg
    (fun s w _ u x => frac_saltedLeaves_le leafKey hinj (rows s w u) (dig s w u) unopened x)
    (fun s u x => frac_saltedLeaves_le leafKey hinj (simRows s u) (simDig s u) unopened x)

end Salted

/-! ## Proof-of-work search -/

section Pow

variable {X : Type u} {Y : X → Type v} [DecidableEq X] [∀ x, Fintype (Y x)]

/-- The proof-of-work search: query `key n`, `key (n + 1)`, … and return the first `n` whose
answer passes `ok`, or `none` after `N` failed tries. -/
def powSearch (key : ℕ → X) (ok : ∀ n, Y (key n) → Bool) : ℕ → ℕ → OracleComp Y (Option ℕ)
  | _, 0 => .pure none
  | n, N + 1 => .queryBind (key n) fun y =>
      if ok n y then .pure (some n) else powSearch key ok (n + 1) N

omit [DecidableEq X] [∀ x, Fintype (Y x)] in
/-- The search makes at most `N` queries. -/
theorem queryBound_powSearch (key : ℕ → X) (ok : ∀ n, Y (key n) → Bool) :
    ∀ n N, (powSearch key ok n N).QueryBound N
  | _, 0 => trivial
  | n, N + 1 => fun y => by
    show (if ok n y then OracleComp.pure (some n) else powSearch key ok (n + 1) N).QueryBound N
    split
    · trivial
    · exact queryBound_powSearch key ok (n + 1) N

/-- The entries a simulator programs for the search with the answers `ds`: all `N` tries. -/
def powEntries (key : ℕ → X) (N : ℕ) (ds : ∀ n : Fin N, Y (key n)) : Log Y :=
  List.ofFn fun n => ⟨key n, ds n⟩

/-- The index of the first try whose answer passes `ok` (`N` if there is none). -/
def powIdx (key : ℕ → X) (ok : ∀ n, Y (key n) → Bool) (N : ℕ) (ds : ∀ n : Fin N, Y (key n)) :
    ℕ :=
  (List.ofFn fun n : Fin N => ok n (ds n)).findIdx id

/-- **Simulation of the proof-of-work search** (proved in `powSimulation`). From a log in which
the `N` keys of the search are fresh and distinct, the search has the distribution of the
following: sample the answers `ds` uniformly, return the first passing index, and append the
entries up to and including it. A simulator can therefore produce the search and its log
without the oracle; the keys `key n` contain the prover state, so their unpredictability is that
of the state. -/
def PowSimulation (key : ℕ → X) (ok : ∀ n, Y (key n) → Bool) (N : ℕ) : Prop :=
  ∀ l : Log Y, (∀ n < N, key n ∉ l.keys) → (∀ n m, n < N → m < N → key n = key m → n = m) →
    ∀ f : Option ℕ → Log Y → ℝ, expect f (powSearch key ok 0 N) l =
      avg (fun ds : ∀ n : Fin N, Y (key n) =>
        f (if powIdx key ok N ds < N then some (powIdx key ok N ds) else none)
          (l ++ (powEntries key N ds).take (powIdx key ok N ds + 1)))

end Pow

/-! ## The proof-of-work search against fresh keys -/

section PowProof

variable {X : Type u} {Y : X → Type v} [DecidableEq X] [∀ x, Fintype (Y x)]
  [∀ x, Nonempty (Y x)]

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- A search from try `m + 1` is the search over the shifted keys, with the index shifted. -/
theorem powSearch_succ (key : ℕ → X) (ok : ∀ n, Y (key n) → Bool) :
    ∀ m N, powSearch key ok (m + 1) N =
      (powSearch (fun n => key (n + 1)) (fun n => ok (n + 1)) m N).bind
        fun o => .pure (o.map Nat.succ)
  | _, 0 => rfl
  | m, N + 1 => by
    show OracleComp.queryBind (key (m + 1)) (fun y =>
        if ok (m + 1) y then OracleComp.pure (some (m + 1))
        else powSearch key ok (m + 1 + 1) N) =
      OracleComp.queryBind (key (m + 1)) fun y =>
        (if ok (m + 1) y then OracleComp.pure (some m)
          else powSearch (fun n => key (n + 1)) (fun n => ok (n + 1)) (m + 1) N).bind
          fun o => .pure (o.map Nat.succ)
    congr 1
    funext y
    cases ok (m + 1) y
    · exact powSearch_succ key ok (m + 1) N
    · rfl

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
theorem powSearch_one (key : ℕ → X) (ok : ∀ n, Y (key n) → Bool) (N : ℕ) :
    powSearch key ok 1 N =
      (powSearch (fun n => key (n + 1)) (fun n => ok (n + 1)) 0 N).bind
        fun o => .pure (o.map Nat.succ) :=
  powSearch_succ key ok 0 N

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
theorem powIdx_cons (key : ℕ → X) (ok : ∀ n, Y (key n) → Bool) (N : ℕ) (y : Y (key 0))
    (ds' : ∀ n : Fin N, Y (key (n + 1))) :
    powIdx key ok (N + 1) (Fin.cons (α := fun n : Fin (N + 1) => Y (key n)) y ds') =
      if ok 0 y then 0 else powIdx (fun n => key (n + 1)) (fun n => ok (n + 1)) N ds' + 1 := by
  unfold powIdx
  rw [List.ofFn_succ]
  change (ok 0 y :: List.ofFn fun n : Fin N => ok (n + 1) (ds' n)).findIdx id = _
  cases ok 0 y <;> simp [List.findIdx_cons]

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
theorem powEntries_cons (key : ℕ → X) (N : ℕ) (y : Y (key 0))
    (ds' : ∀ n : Fin N, Y (key (n + 1))) :
    powEntries key (N + 1) (Fin.cons (α := fun n : Fin (N + 1) => Y (key n)) y ds') =
      ⟨key 0, y⟩ :: powEntries (fun n => key (n + 1)) N ds' := by
  unfold powEntries
  rw [List.ofFn_succ]
  rfl

/-- **The proof-of-work search is simulatable.** From a log in which its keys are fresh and
distinct, the search has the distribution of the search against answers sampled uniformly by a
simulator, with the entries up to the first passing try appended. -/
theorem powSimulation (key : ℕ → X) (ok : ∀ n, Y (key n) → Bool) :
    ∀ N, PowSimulation key ok N
  | 0 => by
    intro l _ _ f
    show f none l = _
    refine (avg_const (R := ∀ n : Fin 0, Y (key n)) (f none l)).symm.trans
      (congrArg avg (funext fun ds => ?_))
    simp [powIdx, powEntries]
  | N + 1 => by
    intro l hfresh hdist f
    have h0 : l.dlookup (key 0) = none :=
      List.dlookup_eq_none.mpr (hfresh 0 (Nat.succ_pos N))
    have ih := powSimulation (fun n => key (n + 1)) (fun n => ok (n + 1)) N
    have hpt : ∀ y : Y (key 0),
        expect f (if ok 0 y then OracleComp.pure (some 0) else powSearch key ok (0 + 1) N)
            (l ++ [⟨key 0, y⟩]) =
          avg (fun ds' : ∀ n : Fin N, Y (key (n + 1)) =>
            f (if powIdx key ok (N + 1) (Fin.cons (α := fun n : Fin (N + 1) => Y (key n)) y ds')
                  < N + 1
                then some (powIdx key ok (N + 1)
                  (Fin.cons (α := fun n : Fin (N + 1) => Y (key n)) y ds'))
                else none)
              (l ++ (powEntries key (N + 1)
                (Fin.cons (α := fun n : Fin (N + 1) => Y (key n)) y ds')).take
                (powIdx key ok (N + 1)
                  (Fin.cons (α := fun n : Fin (N + 1) => Y (key n)) y ds') + 1))) := by
      intro y
      have hfr : ∀ n < N, key (n + 1) ∉ (l ++ [(⟨key 0, y⟩ : Sigma Y)]).keys := by
        intro n hn h
        rw [List.keys_append, List.mem_append] at h
        rcases h with h | h
        · exact hfresh (n + 1) (by omega) h
        · simp only [List.keys, List.map_cons, List.map_nil, List.mem_singleton] at h
          exact absurd (hdist (n + 1) 0 (by omega) (by omega) h) (by omega)
      have hdi : ∀ n m, n < N → m < N → key (n + 1) = key (m + 1) → n = m := by
        intro n m hn hm h
        have := hdist (n + 1) (m + 1) (by omega) (by omega) h
        omega
      simp only [powIdx_cons, powEntries_cons]
      cases ok 0 y with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add, powSearch_one, expect_bind,
          expect_pure]
        refine (ih (l ++ [⟨key 0, y⟩]) hfr hdi _).trans (congrArg avg (funext fun ds' => ?_))
        congr 1
        · split_ifs <;> first | rfl | omega
        · simp [List.take_succ_cons]
      | true =>
        refine (avg_const (R := ∀ n : Fin N, Y (key (n + 1))) _).symm.trans
          (congrArg avg (funext fun ds' => ?_))
        simp
    show expect f (OracleComp.queryBind (key 0) fun y =>
      if ok 0 y then OracleComp.pure (some 0) else powSearch key ok (0 + 1) N) l = _
    rw [expect_queryBind_of_fresh h0]
    refine (congrArg avg (funext hpt)).trans ?_
    rw [← avg_equiv (Fin.consEquiv fun n : Fin (N + 1) => Y (key n)), avg_prod]
    rfl

end PowProof


/-! ## A salted Merkle tree (model and residual) -/

section Tree

variable {X : Type u} {D : Type v} {Row Salt : Type*}

/-- The left half of `2 ^ (k + 1)` leaves. -/
def leftHalf {β : Type*} {k : ℕ} (ls : Fin (2 ^ (k + 1)) → β) : Fin (2 ^ k) → β :=
  fun i => ls ⟨i, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩

/-- The right half of `2 ^ (k + 1)` leaves. -/
def rightHalf {β : Type*} {k : ℕ} (ls : Fin (2 ^ (k + 1)) → β) : Fin (2 ^ k) → β :=
  fun i => ls ⟨i + 2 ^ k, by have := i.2; rw [Nat.pow_succ]; omega⟩

/-- The root of the salted binary Merkle tree of depth `k` over the leaves `ls` (a row and its
salt), computed with the oracle: a leaf is the answer to `leafKey row salt`, an inner node the
answer to `nodeKey left right`. All answers are digests in `D`. -/
def commitTree (leafKey : Row → Salt → X) (nodeKey : D → D → X) :
    (k : ℕ) → (Fin (2 ^ k) → Row × Salt) → OracleComp (fun _ : X => D) D
  | 0, ls => OracleComp.query (leafKey (ls ⟨0, by positivity⟩).1 (ls ⟨0, by positivity⟩).2)
  | k + 1, ls => (commitTree leafKey nodeKey k (leftHalf ls)).bind fun a =>
      (commitTree leafKey nodeKey k (rightHalf ls)).bind fun b => OracleComp.query (nodeKey a b)

/-- **Freshness of a salted Merkle commitment** (stated, not proved here). If leaf keys are
injective in the salt and node keys injective, then from a log of at most `Q` entries the
`2 ^ (k + 1) - 1` queries of the commitment are all fresh (equivalently, the log grows by
exactly that many entries) except with probability at most
`2 ^ k * (Q + 2 ^ (k + 1)) / card Salt + 2 ^ (k + 1) * (Q + 2 ^ (k + 1)) / card D`, averaged over
the salts: a leaf query is not fresh only if its uniform salt makes its key one of the at most
`Q + 2 ^ (k + 1)` keys present, a node query only if the uniform answer of its left child does.
The proof needs a bad-event argument in which the bad set of a query depends on the log (the
keys present), with the salts sampled outside the oracle. -/
def SaltedTreeFreshness [DecidableEq X] [Fintype D] [Nonempty D] [Fintype Salt]
    (leafKey : Row → Salt → X) (nodeKey : D → D → X) : Prop :=
  (∀ r, Function.Injective (leafKey r)) →
    (∀ a b a' b', nodeKey a b = nodeKey a' b' → a = a' ∧ b = b') →
    ∀ (k Q : ℕ) (rows : Fin (2 ^ k) → Row) (l : Log (fun _ : X => D)), l.length ≤ Q →
      avg (fun s : Fin (2 ^ k) → Salt =>
        prob (fun _ l' => l'.length ≠ l.length + (2 ^ (k + 1) - 1))
          (commitTree leafKey nodeKey k fun i => (rows i, s i)) l) ≤
        (2 ^ k * (Q + 2 ^ (k + 1)) : ℝ) / Fintype.card Salt +
          (2 ^ (k + 1) * (Q + 2 ^ (k + 1)) : ℝ) / Fintype.card D

end Tree


/-! ## Freshness of the salted tree, from the node step -/

section Fresh

variable {X : Type u} {D : Type v} {Row Salt : Type*}

/-- Splitting `2 ^ (k + 1)` values into the left and right halves. -/
def halvesEquiv (β : Type*) (k : ℕ) :
    (Fin (2 ^ k) → β) × (Fin (2 ^ k) → β) ≃ (Fin (2 ^ (k + 1)) → β) where
  toFun p i := if h : (i : ℕ) < 2 ^ k then p.1 ⟨i, h⟩
    else p.2 ⟨i - 2 ^ k, by have := i.2; have := Nat.pow_succ 2 k; omega⟩
  invFun s := (leftHalf s, rightHalf s)
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · dsimp only [leftHalf]
      exact dite_eq_left i.2
    · dsimp only [rightHalf]
      rw [dite_eq_right (by omega : ¬ ((i : ℕ) + 2 ^ k < 2 ^ k))]
      exact congrArg p.2 (Fin.ext (by simp))
  right_inv s := by
    funext i
    dsimp only [leftHalf, rightHalf]
    split_ifs with h
    · rfl
    · exact congrArg s (Fin.ext (Nat.sub_add_cancel (by omega)))

/-- An average over `2 ^ (k + 1)` values of a function of the two halves is the iterated
average over the halves. -/
theorem avg_halves {β : Type*} [Fintype β] {k : ℕ}
    (F : (Fin (2 ^ k) → β) → (Fin (2 ^ k) → β) → ℝ) :
    avg (fun s : Fin (2 ^ (k + 1)) → β => F (leftHalf s) (rightHalf s)) =
      avg (fun u => avg (fun v => F u v)) := by
  calc avg (fun s : Fin (2 ^ (k + 1)) → β => F (leftHalf s) (rightHalf s))
      = avg (fun p : (Fin (2 ^ k) → β) × (Fin (2 ^ k) → β) =>
          F (leftHalf (halvesEquiv β k p)) (rightHalf (halvesEquiv β k p))) :=
        (avg_equiv (halvesEquiv β k) (fun s => F (leftHalf s) (rightHalf s))).symm
    _ = avg (fun p : (Fin (2 ^ k) → β) × (Fin (2 ^ k) → β) => F p.1 p.2) := by
        refine congrArg avg (funext fun p => ?_)
        rw [show leftHalf (halvesEquiv β k p) = p.1 from
            congrArg Prod.fst ((halvesEquiv β k).symm_apply_apply p),
          show rightHalf (halvesEquiv β k p) = p.2 from
            congrArg Prod.snd ((halvesEquiv β k).symm_apply_apply p)]
    _ = avg (fun u => avg (fun v => F u v)) := avg_prod _

/-- The commitment to `2 ^ k` leaves makes `2 ^ (k + 1) - 1` queries. -/
theorem queryBound_commitTree (leafKey : Row → Salt → X) (nodeKey : D → D → X) :
    ∀ (k : ℕ) (ls : Fin (2 ^ k) → Row × Salt),
      (commitTree leafKey nodeKey k ls).QueryBound (2 ^ (k + 1) - 1)
  | 0, _ => queryBound_query _
  | k + 1, ls => by
    show ((commitTree leafKey nodeKey k (leftHalf ls)).bind fun a =>
      (commitTree leafKey nodeKey k (rightHalf ls)).bind fun b =>
        OracleComp.query (nodeKey a b)).QueryBound (2 ^ (k + 1 + 1) - 1)
    refine ((queryBound_commitTree leafKey nodeKey k (leftHalf ls)).bind fun a =>
      (queryBound_commitTree leafKey nodeKey k (rightHalf ls)).bind fun b =>
        queryBound_query (nodeKey a b)).mono ?_
    have h2 := Nat.pow_succ 2 (k + 1)
    have h3 : 0 < 2 ^ (k + 1) := pow_pos (by norm_num) _
    omega

/-- The indicator of a proposition. -/
noncomputable def indR (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem indR_of {p : Prop} (h : p) : indR p = 1 := by
  unfold indR
  rw [ite_eq_left h]

theorem indR_nonneg (p : Prop) : 0 ≤ indR p := by
  unfold indR
  split <;> norm_num

variable [DecidableEq X] [Fintype D] [Nonempty D]

/-- **Composition of freshness.** For a computation `cL`, then `cR`, then a query depending on
both results (each of `cL`, `cR` with at most `n` queries), the log fails to grow by
`2 n + 1` only if `cL` does not grow it by `n`, or `cR` then does not grow it by `n`, or both do
and the last query is already present. -/
theorem prob_grow_bind3 {A B : Type*} (cL : OracleComp (fun _ : X => D) A)
    (cR : OracleComp (fun _ : X => D) B) (x : A → B → X) {n : ℕ} (hL : cL.QueryBound n)
    (hR : cR.QueryBound n) (l : Log (fun _ : X => D)) :
    prob (fun _ l3 => l3.length ≠ l.length + (2 * n + 1))
        (cL.bind fun a => cR.bind fun b => OracleComp.query (x a b)) l ≤
      prob (fun _ l1 => l1.length ≠ l.length + n) cL l +
        expect (fun _ l1 => prob (fun _ l2 => l2.length ≠ l1.length + n) cR l1) cL l +
        prob (fun ab l2 => l2.length = l.length + 2 * n ∧ x ab.1 ab.2 ∈ l2.keys)
          (cL.bind fun a => cR.bind fun b => OracleComp.pure (a, b)) l := by
  calc prob (fun _ l3 => l3.length ≠ l.length + (2 * n + 1))
        (cL.bind fun a => cR.bind fun b => OracleComp.query (x a b)) l
      = expect (fun a l1 => prob (fun _ l3 => l3.length ≠ l.length + (2 * n + 1))
          (cR.bind fun b => OracleComp.query (x a b)) l1) cL l := prob_bind _ _ _ _
    _ ≤ expect (fun a l1 => (indR (l1.length ≠ l.length + n) +
          prob (fun _ l2 => l2.length ≠ l1.length + n) cR l1) +
          prob (fun ab l2 => l2.length = l.length + 2 * n ∧ x ab.1 ab.2 ∈ l2.keys)
            (cR.bind fun b => OracleComp.pure (a, b)) l1) cL l := by
        refine expect_mono_of_outcome fun a l1 h1 => ?_
        obtain ⟨t1, rfl, -⟩ := h1.exists_append hL
        rw [prob_bind, prob_bind]
        calc expect (fun b l2 => prob (fun _ l3 => l3.length ≠ l.length + (2 * n + 1))
              (OracleComp.query (x a b)) l2) cR (l ++ t1)
            ≤ expect (fun b l2 => (indR ((l ++ t1).length ≠ l.length + n) +
                indR (l2.length ≠ (l ++ t1).length + n)) +
                prob (fun ab l2 => l2.length = l.length + 2 * n ∧ x ab.1 ab.2 ∈ l2.keys)
                  (OracleComp.pure (a, b)) l2) cR (l ++ t1) := by
              refine expect_mono_of_outcome fun b l2 h2 => ?_
              obtain ⟨t2, rfl, -⟩ := h2.exists_append hR
              have hnode : prob (fun ab l2 => l2.length = l.length + 2 * n ∧ x ab.1 ab.2 ∈ l2.keys)
                  (OracleComp.pure (a, b)) (l ++ t1 ++ t2) =
                  indR ((l ++ t1 ++ t2).length = l.length + 2 * n ∧
                    x a b ∈ (l ++ t1 ++ t2).keys) := rfl
              rw [hnode]
              have hn1 := indR_nonneg ((l ++ t1).length ≠ l.length + n)
              have hn2 := indR_nonneg ((l ++ t1 ++ t2).length ≠ (l ++ t1).length + n)
              have hn3 := indR_nonneg ((l ++ t1 ++ t2).length = l.length + 2 * n ∧
                    x a b ∈ (l ++ t1 ++ t2).keys)
              have hle := prob_le_one (fun _ l3 => l3.length ≠ l.length + (2 * n + 1))
                (OracleComp.query (x a b)) (l ++ t1 ++ t2)
              by_cases hg : t1.length = n ∧ t2.length = n
              · obtain ⟨hg1, hg2⟩ := hg
                have hlen : (l ++ t1 ++ t2).length = l.length + 2 * n := by
                  simp only [List.length_append]
                  omega
                by_cases hx : x a b ∈ (l ++ t1 ++ t2).keys
                · rw [indR_of (And.intro hlen hx)]
                  linarith
                · rw [prob_eq_zero_of_outcome]
                  · linarith
                  · intro y l3 h3 hbad
                    rcases outcome_query.mp h3 with ⟨hl3, rfl⟩ | ⟨-, rfl⟩
                    · exact hx (List.mem_keys_of_mem
                        (List.of_mem_dlookup (Option.mem_def.mpr hl3)))
                    · apply hbad
                      simp only [List.length_append, List.length_singleton]
                      omega
              · have h1 : 1 ≤ indR ((l ++ t1).length ≠ l.length + n) +
                    indR ((l ++ t1 ++ t2).length ≠ (l ++ t1).length + n) := by
                  by_cases ht1 : t1.length = n
                  · have ht2 : t2.length ≠ n := fun h => hg ⟨ht1, h⟩
                    rw [indR_of (show (l ++ t1 ++ t2).length ≠ (l ++ t1).length + n by
                      simp only [List.length_append]
                      omega)]
                    linarith
                  · rw [indR_of (show (l ++ t1).length ≠ l.length + n by
                      simp only [List.length_append]
                      omega)]
                    linarith
                linarith
          _ = (indR ((l ++ t1).length ≠ l.length + n) +
                prob (fun _ l2 => l2.length ≠ (l ++ t1).length + n) cR (l ++ t1)) +
                expect (fun b l2 =>
                  prob (fun ab l2 => l2.length = l.length + 2 * n ∧ x ab.1 ab.2 ∈ l2.keys)
                    (OracleComp.pure (a, b)) l2) cR (l ++ t1) := by
              rw [expect_add, expect_add, expect_const]
              rfl
    _ = prob (fun _ l1 => l1.length ≠ l.length + n) cL l +
        expect (fun _ l1 => prob (fun _ l2 => l2.length ≠ l1.length + n) cR l1) cL l +
        prob (fun ab l2 => l2.length = l.length + 2 * n ∧ x ab.1 ab.2 ∈ l2.keys)
          (cL.bind fun a => cR.bind fun b => OracleComp.pure (a, b)) l := by
        rw [expect_add, expect_add, prob_bind (c := cL)]
        rfl

/-- **The node step** (proved in `nodeHit`). Both subtrees fresh, the node query of the
root is a key already present with probability at most `(Q + 2 ^ (k + 2)) / card D`, averaged
over the salts: the left child's answer is uniform, and the node key of a given present key
fixes it. The proof uses the independence of the right subtree's run from that answer. -/
def NodeHit [Fintype Salt]
    (leafKey : Row → Salt → X) (nodeKey : D → D → X) : Prop :=
  (∀ r, Function.Injective (leafKey r)) →
    (∀ a b a' b', nodeKey a b = nodeKey a' b' → a = a' ∧ b = b') →
    ∀ (k Q : ℕ) (rowsL rowsR : Fin (2 ^ k) → Row) (l : Log (fun _ : X => D)), l.length ≤ Q →
      avg (fun u : Fin (2 ^ k) → Salt => avg (fun v : Fin (2 ^ k) → Salt =>
        prob (fun ab l2 => l2.length = l.length + 2 * (2 ^ (k + 1) - 1) ∧
            nodeKey ab.1 ab.2 ∈ l2.keys)
          ((commitTree leafKey nodeKey k fun i => (rowsL i, u i)).bind fun a =>
            (commitTree leafKey nodeKey k fun i => (rowsR i, v i)).bind fun b =>
              OracleComp.pure (a, b)) l)) ≤ ((Q : ℝ) + 2 ^ (k + 2)) / Fintype.card D

/-- The bound of the induction. -/
noncomputable def freshBound (cS cD k : ℕ) (Q : ℝ) : ℝ :=
  (2 : ℝ) ^ k * (Q + 2 ^ (k + 1)) / cS + ((2 : ℝ) ^ k - 1) * (Q + 2 ^ (k + 1)) / cD

omit [DecidableEq X] [Fintype D] [Nonempty D] in
theorem freshBound_step (cS cD k : ℕ) (Q : ℝ) :
    freshBound cS cD k Q + freshBound cS cD k (Q + 2 ^ (k + 1)) + (Q + 2 ^ (k + 2)) / cD ≤
      freshBound cS cD (k + 1) Q := by
  unfold freshBound
  have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  set p : ℝ := 2 ^ k with hpdef
  have e1 : (2 : ℝ) ^ (k + 1) = 2 * p := by rw [pow_succ, hpdef]; ring
  have e2 : (2 : ℝ) ^ (k + 2) = 4 * p := by rw [pow_add, hpdef]; ring
  rw [e1, e2]
  have hS : p * (Q + 2 * p) + p * (Q + 2 * p + 2 * p) ≤ 2 * p * (Q + 4 * p) := by
    nlinarith [sq_nonneg p]
  have hD : (p - 1) * (Q + 2 * p) + (p - 1) * (Q + 2 * p + 2 * p) + (Q + 4 * p) ≤
      (2 * p - 1) * (Q + 4 * p) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p) (by linarith : (0 : ℝ) ≤ p - 1)]
  calc p * (Q + 2 * p) / cS + (p - 1) * (Q + 2 * p) / cD +
        (p * (Q + 2 * p + 2 * p) / cS + (p - 1) * (Q + 2 * p + 2 * p) / cD) +
        (Q + 4 * p) / cD
      = (p * (Q + 2 * p) + p * (Q + 2 * p + 2 * p)) / cS +
        ((p - 1) * (Q + 2 * p) + (p - 1) * (Q + 2 * p + 2 * p) + (Q + 4 * p)) / cD := by ring
    _ ≤ 2 * p * (Q + 4 * p) / cS + (2 * p - 1) * (Q + 4 * p) / cD :=
        add_le_add (div_le_div_of_nonneg_right hS (Nat.cast_nonneg _))
          (div_le_div_of_nonneg_right hD (Nat.cast_nonneg _))

/-- **Freshness by induction on the depth**, from the node step. -/
theorem avg_prob_notFresh_le [Fintype Salt] [Nonempty Salt] (leafKey : Row → Salt → X)
    (nodeKey : D → D → X) (hleaf : ∀ r, Function.Injective (leafKey r))
    (hnode : ∀ a b a' b', nodeKey a b = nodeKey a' b' → a = a' ∧ b = b')
    (hN : NodeHit leafKey nodeKey) :
    ∀ (k Q : ℕ) (rows : Fin (2 ^ k) → Row) (l : Log (fun _ : X => D)), l.length ≤ Q →
      avg (fun s : Fin (2 ^ k) → Salt =>
        prob (fun _ l' => l'.length ≠ l.length + (2 ^ (k + 1) - 1))
          (commitTree leafKey nodeKey k fun i => (rows i, s i)) l) ≤
        freshBound (Fintype.card Salt) (Fintype.card D) k Q
  | 0, Q, rows, l, hl => by
    let i0 : Fin (2 ^ 0) := ⟨0, by positivity⟩
    have hpt : ∀ s : Fin (2 ^ 0) → Salt,
        prob (fun _ l' => l'.length ≠ l.length + (2 ^ (0 + 1) - 1))
          (commitTree leafKey nodeKey 0 fun i => (rows i, s i)) l ≤
        if ∃ x ∈ l.keys, leafKey (rows i0) (s i0) = x then (1 : ℝ) else 0 := by
      intro s
      by_cases hm : leafKey (rows i0) (s i0) ∈ l.keys
      · rw [ite_eq_left ⟨_, hm, rfl⟩]
        exact prob_le_one _ _ _
      · rw [ite_eq_right (fun ⟨x, hx, he⟩ => hm (by subst he; exact hx)),
          prob_eq_zero_of_outcome]
        intro y l' h hbad
        rcases outcome_query.mp h with ⟨hl', rfl⟩ | ⟨-, rfl⟩
        · exact hm (List.mem_keys_of_mem (List.of_mem_dlookup (Option.mem_def.mpr hl')))
        · apply hbad
          simp
    have hex := avg_ind_exists_le (R := Fin (2 ^ 0) → Salt) l.keys
      (fun x s => leafKey (rows i0) (s i0) = x) fun x _ => frac_leaf_le leafKey hleaf rows i0 x
    have hk' : l.keys.length ≤ Q := by simpa [List.keys] using hl
    have hk : (l.keys.length : ℝ) ≤ Q := by exact_mod_cast hk'
    have e : freshBound (Fintype.card Salt) (Fintype.card D) 0 Q =
        ((Q : ℝ) + 2) / Fintype.card Salt := by
      unfold freshBound
      ring
    refine (avg_mono hpt).trans
      ((le_trans (le_of_eq (congrArg avg (funext fun s => by congr))) hex).trans ?_)
    rw [e, mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  | k + 1, Q, rows, l, hl => by
    have hN2 : 2 ^ (k + 1 + 1) - 1 = 2 * (2 ^ (k + 1) - 1) + 1 := by
      have h2 := Nat.pow_succ 2 (k + 1)
      have h3 : 0 < 2 ^ (k + 1) := pow_pos (by norm_num) _
      omega
    rw [hN2]
    have hqb := queryBound_commitTree leafKey nodeKey k
    have ih := avg_prob_notFresh_le leafKey nodeKey hleaf hnode hN k
    calc avg (fun s : Fin (2 ^ (k + 1)) → Salt =>
          prob (fun _ l' => l'.length ≠ l.length + (2 * (2 ^ (k + 1) - 1) + 1))
            (commitTree leafKey nodeKey (k + 1) fun i => (rows i, s i)) l)
        ≤ avg (fun s : Fin (2 ^ (k + 1)) → Salt =>
          prob (fun _ l1 => l1.length ≠ l.length + (2 ^ (k + 1) - 1))
              (commitTree leafKey nodeKey k fun i => (leftHalf rows i, leftHalf s i)) l +
            expect (fun _ l1 => prob (fun _ l2 => l2.length ≠ l1.length + (2 ^ (k + 1) - 1))
                (commitTree leafKey nodeKey k fun i => (rightHalf rows i, rightHalf s i)) l1)
              (commitTree leafKey nodeKey k fun i => (leftHalf rows i, leftHalf s i)) l +
            prob (fun ab l2 => l2.length = l.length + 2 * (2 ^ (k + 1) - 1) ∧
                nodeKey ab.1 ab.2 ∈ l2.keys)
              ((commitTree leafKey nodeKey k fun i => (leftHalf rows i, leftHalf s i)).bind
                fun a =>
                (commitTree leafKey nodeKey k fun i => (rightHalf rows i, rightHalf s i)).bind
                  fun b => OracleComp.pure (a, b)) l) :=
          avg_mono fun s => prob_grow_bind3 _ _ nodeKey (hqb _) (hqb _) l
      _ = avg (fun u : Fin (2 ^ k) → Salt => avg (fun v : Fin (2 ^ k) → Salt =>
          prob (fun _ l1 => l1.length ≠ l.length + (2 ^ (k + 1) - 1))
              (commitTree leafKey nodeKey k fun i => (leftHalf rows i, u i)) l +
            expect (fun _ l1 => prob (fun _ l2 => l2.length ≠ l1.length + (2 ^ (k + 1) - 1))
                (commitTree leafKey nodeKey k fun i => (rightHalf rows i, v i)) l1)
              (commitTree leafKey nodeKey k fun i => (leftHalf rows i, u i)) l +
            prob (fun ab l2 => l2.length = l.length + 2 * (2 ^ (k + 1) - 1) ∧
                nodeKey ab.1 ab.2 ∈ l2.keys)
              ((commitTree leafKey nodeKey k fun i => (leftHalf rows i, u i)).bind fun a =>
                (commitTree leafKey nodeKey k fun i => (rightHalf rows i, v i)).bind
                  fun b => OracleComp.pure (a, b)) l)) :=
          avg_halves (fun u v =>
            prob (fun _ l1 => l1.length ≠ l.length + (2 ^ (k + 1) - 1))
              (commitTree leafKey nodeKey k fun i => (leftHalf rows i, u i)) l +
            expect (fun _ l1 => prob (fun _ l2 => l2.length ≠ l1.length + (2 ^ (k + 1) - 1))
                (commitTree leafKey nodeKey k fun i => (rightHalf rows i, v i)) l1)
              (commitTree leafKey nodeKey k fun i => (leftHalf rows i, u i)) l +
            prob (fun ab l2 => l2.length = l.length + 2 * (2 ^ (k + 1) - 1) ∧
                nodeKey ab.1 ab.2 ∈ l2.keys)
              ((commitTree leafKey nodeKey k fun i => (leftHalf rows i, u i)).bind fun a =>
                (commitTree leafKey nodeKey k fun i => (rightHalf rows i, v i)).bind
                  fun b => OracleComp.pure (a, b)) l)
      _ ≤ freshBound (Fintype.card Salt) (Fintype.card D) (k + 1) Q := by
          simp only [avg_add, avg_const]
          have h1 := ih Q (leftHalf rows) l hl
          have h2 : avg (fun u : Fin (2 ^ k) → Salt => avg (fun v : Fin (2 ^ k) → Salt =>
              expect (fun _ l1 => prob (fun _ l2 => l2.length ≠ l1.length + (2 ^ (k + 1) - 1))
                  (commitTree leafKey nodeKey k fun i => (rightHalf rows i, v i)) l1)
                (commitTree leafKey nodeKey k fun i => (leftHalf rows i, u i)) l)) ≤
              freshBound (Fintype.card Salt) (Fintype.card D) k ((Q : ℝ) + 2 ^ (k + 1)) := by
            refine (avg_mono (g := fun _ => freshBound (Fintype.card Salt) (Fintype.card D) k
              ((Q : ℝ) + 2 ^ (k + 1))) fun u => ?_).trans (avg_const _).le
            · rw [← expect_avg]
              refine expect_le_of_outcome fun _ l1 h => ?_
              have hl1 : l1.length ≤ Q + 2 ^ (k + 1) := by
                have := h.length_le (hqb _)
                omega
              have := ih (Q + 2 ^ (k + 1)) (rightHalf rows) l1 hl1
              push_cast at this
              exact this
          have h3 := hN hleaf hnode k Q (leftHalf rows) (rightHalf rows) l hl
          have hst := freshBound_step (Fintype.card Salt) (Fintype.card D) k
            (Q : ℝ)
          linarith

/-- **Freshness of the salted Merkle commitment**, from the node step. -/
theorem saltedTreeFreshness_of_nodeHit [Fintype Salt] [Nonempty Salt] (leafKey : Row → Salt → X)
    (nodeKey : D → D → X) (hN : NodeHit leafKey nodeKey) :
    SaltedTreeFreshness leafKey nodeKey := by
  intro hleaf hnode k Q rows l hl
  refine (avg_prob_notFresh_le leafKey nodeKey hleaf hnode hN k Q rows l hl).trans ?_
  unfold freshBound
  have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hle : (2 : ℝ) ^ k - 1 ≤ 2 ^ (k + 1) := by rw [pow_succ]; linarith
  have hQ : (0 : ℝ) ≤ Q + 2 ^ (k + 1) := by positivity
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle hQ) (Nat.cast_nonneg _))

end Fresh


/-! ## The node step -/

section NodeStep

theorem indR_of_not {p : Prop} (h : ¬ p) : indR p = 0 := by
  unfold indR
  rw [ite_eq_right h]

theorem indR_le_one (p : Prop) : indR p ≤ 1 := by
  unfold indR
  split <;> norm_num

theorem indR_and (p q : Prop) : indR (p ∧ q) = indR p * indR q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [indR_of, indR_of_not, hp, hq]

variable {X : Type u} {Y : X → Type v} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]

/-- **An entry the run never reads.** Inserting the entry `⟨x, v⟩` after `L` in the log, where
`x` is not a key of the log: on the event that a run with at most `n` queries makes them all
fresh, it never reads `x`, so it is the run without the entry, with the entry inserted after `L`
in the final log. -/
theorem expect_insert_le {β : Type*} (f : β → Log Y → ℝ) (hf : ∀ b l, 0 ≤ f b l)
    (L : Log Y) (x : X) (v : Y x) (c : OracleComp Y β) :
    ∀ (n : ℕ) (t : Log Y), c.QueryBound n → x ∉ (L ++ t).keys →
      expect (fun b l2 => indR (l2.length = (L ++ ⟨x, v⟩ :: t).length + n) * f b l2) c
          (L ++ ⟨x, v⟩ :: t) ≤
        expect (fun b l2 => indR (l2.length = (L ++ t).length + n) *
          f b (L ++ ⟨x, v⟩ :: l2.drop L.length)) c (L ++ t) := by
  induction c with
  | pure b =>
    intro n t _ _
    simp only [expect_pure]
    by_cases hn : n = 0
    · subst hn
      rw [List.drop_left,
        indR_of (p := (L ++ ⟨x, v⟩ :: t).length = (L ++ ⟨x, v⟩ :: t).length + 0) rfl,
        indR_of (p := (L ++ t).length = (L ++ t).length + 0) rfl]
    · rw [indR_of_not (p := (L ++ ⟨x, v⟩ :: t).length = (L ++ ⟨x, v⟩ :: t).length + n)
        (by omega), indR_of_not (p := (L ++ t).length = (L ++ t).length + n) (by omega),
        zero_mul, zero_mul]
  | queryBind y k ih =>
    intro n t hc hx
    cases n with
    | zero => exact absurd hc (queryBound_queryBind_zero y k)
    | succ n =>
      have hR0 : 0 ≤ expect (fun b l2 => indR (l2.length = (L ++ t).length + (n + 1)) *
          f b (L ++ ⟨x, v⟩ :: l2.drop L.length)) (OracleComp.queryBind y k) (L ++ t) :=
        le_expect_of_outcome fun b l2 _ => mul_nonneg (indR_nonneg _) (hf _ _)
      have hL0 : ∀ z, expect (fun b l2 => indR (l2.length = (L ++ ⟨x, v⟩ :: t).length + (n + 1)) *
          f b l2) (k z) (L ++ ⟨x, v⟩ :: t) ≤ 0 := fun z =>
        expect_le_of_outcome fun b l2 h => by
          have := h.length_le (hc z)
          rw [indR_of_not (p := l2.length = (L ++ ⟨x, v⟩ :: t).length + (n + 1)) (by omega),
            zero_mul]
      have hxL : x ∉ L.keys := fun h =>
        hx (by rw [List.keys_append]; exact List.mem_append_left _ h)
      cases hM : (L ++ t).dlookup y with
      | some z =>
        have hyx : y ≠ x := by
          rintro rfl
          exact hx (List.mem_keys_of_mem (List.of_mem_dlookup (Option.mem_def.mpr hM)))
        have hM' : (L ++ ⟨x, v⟩ :: t).dlookup y = some z := by
          rw [List.dlookup_append] at hM ⊢
          rw [List.dlookup_cons_ne _ _ hyx]
          exact hM
        rw [expect_queryBind_of_lookup hM']
        exact (hL0 z).trans hR0
      | none =>
        by_cases hyx : y = x
        · subst hyx
          have hM' : (L ++ ⟨y, v⟩ :: t).dlookup y = some v := by
            rw [List.dlookup_append, List.dlookup_eq_none.mpr hxL, Option.none_or,
              List.dlookup_cons_eq]
          rw [expect_queryBind_of_lookup hM']
          exact (hL0 v).trans hR0
        · have hM' : (L ++ ⟨x, v⟩ :: t).dlookup y = none := by
            rw [List.dlookup_append] at hM ⊢
            rw [List.dlookup_cons_ne _ _ hyx]
            exact hM
          rw [expect_queryBind_of_fresh hM', expect_queryBind_of_fresh hM]
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => ?_)
            (Nat.cast_nonneg _)
          have hx' : x ∉ (L ++ (t ++ [(⟨y, z⟩ : Sigma Y)])).keys := by
            intro h
            rw [← List.append_assoc, List.keys_append, List.mem_append] at h
            rcases h with h | h
            · exact hx h
            · simp only [List.keys, List.map_cons, List.map_nil, List.mem_singleton] at h
              exact hyx h.symm
          have e1 : L ++ ⟨x, v⟩ :: t ++ [⟨y, z⟩] = L ++ ⟨x, v⟩ :: (t ++ [⟨y, z⟩]) := by simp
          have e2 : L ++ t ++ [⟨y, z⟩] = L ++ (t ++ [⟨y, z⟩]) := by simp
          have e3 : (L ++ ⟨x, v⟩ :: t).length + (n + 1) =
              (L ++ ⟨x, v⟩ :: (t ++ [(⟨y, z⟩ : Sigma Y)])).length + n := by
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          have e4 : (L ++ t).length + (n + 1) = (L ++ (t ++ [(⟨y, z⟩ : Sigma Y)])).length + n := by
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          rw [e1, e2, e3, e4]
          exact ih z n _ (hc z) hx'

end NodeStep

section NodeHitProof

variable {X : Type u} {D : Type v} {Row Salt : Type*} [DecidableEq X] [Fintype D] [Nonempty D]

/-- **The node query after a fresh root query.** After `cL0` and the query of `rk z`, the run
`cR` makes all its queries fresh and then the node key `nk a b` of the answer `a` is present with
probability at most `(l.length + T) / card D`: the run of `cR` does not read the fresh answer
`a`, so the present keys do not depend on it, and `nk · b` is injective. -/
theorem prob_nodeHit_le {Z B : Type*} (cL0 : OracleComp (fun _ : X => D) Z) (rk : Z → X)
    (cR : OracleComp (fun _ : X => D) B) (nk : D → B → X)
    (hnk : ∀ a b a' b', nk a b = nk a' b' → a = a') {m n T : ℕ} (hT : m + 1 + n = T)
    (h0 : cL0.QueryBound m) (hR : cR.QueryBound n) (l : Log (fun _ : X => D)) :
    prob (fun ab l2 => l2.length = l.length + T ∧ nk ab.1 ab.2 ∈ l2.keys)
      (cL0.bind fun z => (OracleComp.query (rk z)).bind fun a =>
        cR.bind fun b => OracleComp.pure (a, b)) l ≤
      ((l.length + T : ℕ) : ℝ) / Fintype.card D := by
  have hD : (0 : ℝ) ≤ ((l.length + T : ℕ) : ℝ) / Fintype.card D := by positivity
  have hRp : ∀ a : D, (cR.bind fun b => OracleComp.pure (a, b)).QueryBound (n + 0) :=
    fun _ => hR.bind fun _ => queryBound_pure _ 0
  rw [prob_bind]
  refine expect_le_of_outcome fun z l1 h1 => ?_
  obtain ⟨t1, rfl, ht1⟩ := h1.exists_append h0
  show prob (fun ab l2 => l2.length = l.length + T ∧ nk ab.1 ab.2 ∈ l2.keys)
    (OracleComp.queryBind (rk z) fun a => cR.bind fun b => OracleComp.pure (a, b)) (l ++ t1) ≤ _
  cases hx : (l ++ t1).dlookup (rk z) with
  | some a =>
    rw [prob_queryBind_of_lookup hx]
    refine le_trans (le_of_eq (prob_eq_zero_of_outcome ?_)) hD
    rintro ab l2 h2 ⟨hlen, -⟩
    have := h2.length_le (hRp a)
    simp only [List.length_append] at this
    omega
  | none =>
    rw [prob_queryBind_of_fresh hx]
    by_cases ht : t1.length = m
    · show avg (fun a : D => prob (fun ab l2 => l2.length = l.length + T ∧ nk ab.1 ab.2 ∈ l2.keys)
        (cR.bind fun b => OracleComp.pure (a, b)) (l ++ t1 ++ [⟨rk z, a⟩])) ≤ _
      have hx' : rk z ∉ (l ++ t1 ++ []).keys := by
        rw [List.append_nil]
        exact List.dlookup_eq_none.mp hx
      have hA : ∀ a : D, prob (fun ab l2 => l2.length = l.length + T ∧ nk ab.1 ab.2 ∈ l2.keys)
          (cR.bind fun b => OracleComp.pure (a, b)) (l ++ t1 ++ [⟨rk z, a⟩]) ≤
          expect (fun b l2 => indR (l2.length = (l ++ t1 ++ []).length + n) *
            indR (nk a b ∈ (l ++ t1 ++ ⟨rk z, a⟩ :: l2.drop (l ++ t1).length).keys)) cR
            (l ++ t1 ++ []) := by
        intro a
        have hlenEq : (l ++ t1 ++ ⟨rk z, a⟩ :: ([] : Log (fun _ : X => D))).length + n =
            l.length + T := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        have hfun : (fun (b : B) (l2 : Log (fun _ : X => D)) =>
            prob (fun ab l2 => l2.length = l.length + T ∧ nk ab.1 ab.2 ∈ l2.keys)
              (OracleComp.pure (a, b)) l2) =
            fun (b : B) (l2 : Log (fun _ : X => D)) =>
              indR (l2.length = (l ++ t1 ++ (⟨rk z, a⟩ : Sigma fun _ : X => D) :: []).length + n) *
              indR (nk a b ∈ l2.keys) := by
          funext b l2
          show indR (_ ∧ _) = _
          rw [indR_and, hlenEq]
        rw [prob_bind]
        refine le_trans (le_of_eq (congrArg (fun F => expect F cR _) hfun)) ?_
        exact expect_insert_le (fun b l2 => indR (nk a b ∈ l2.keys)) (fun _ _ => indR_nonneg _)
          (l ++ t1) (rk z) a cR n [] hR hx'
      refine (avg_mono hA).trans ?_
      rw [← expect_avg]
      refine expect_le_of_outcome fun b l2 h2 => ?_
      have hl2 := h2.length_le hR
      let K : List X := (l ++ t1).keys ++ rk z :: (l2.drop (l ++ t1).length).keys
      have hkeys : ∀ a : D,
          (l ++ t1 ++ (⟨rk z, a⟩ : Sigma fun _ : X => D) :: l2.drop (l ++ t1).length).keys = K :=
        fun a => by simp [K, List.keys]
      have hpt : ∀ a : D, indR (l2.length = (l ++ t1 ++ []).length + n) *
            indR (nk a b ∈ (l ++ t1 ++ ⟨rk z, a⟩ :: l2.drop (l ++ t1).length).keys) ≤
          if ∃ k ∈ K, nk a b = k then (1 : ℝ) else 0 := by
        intro a
        rw [hkeys a]
        by_cases hm : nk a b ∈ K
        · rw [ite_eq_left ⟨_, hm, rfl⟩]
          have := indR_le_one (l2.length = (l ++ t1 ++ []).length + n)
          have := indR_le_one (nk a b ∈ K)
          have := indR_nonneg (nk a b ∈ K)
          nlinarith
        · rw [indR_of_not hm, mul_zero]
          split <;> norm_num
      have hex := avg_ind_exists_le (R := D) K (fun k a => nk a b = k) fun k _ =>
        (avg_indicator (fun a => nk a b = k)).symm.trans_le
          (avg_salt_hit_le (fun a => nk a b) (fun a a' h => hnk a b a' b h) k)
      have hK : K.length ≤ l.length + T := by
        simp only [K, List.length_append, List.length_cons, List.keys, List.length_map,
          List.length_drop]
        simp only [List.length_append, List.length_nil] at hl2
        omega
      refine (avg_mono hpt).trans
        ((le_trans (le_of_eq (congrArg avg (funext fun a => by congr))) hex).trans ?_)
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hK) (Nat.cast_nonneg _)
    · have h0' : ∀ a : D, prob (fun ab l2 => l2.length = l.length + T ∧ nk ab.1 ab.2 ∈ l2.keys)
          (cR.bind fun b => OracleComp.pure (a, b)) (l ++ t1 ++ [⟨rk z, a⟩]) = 0 := by
        intro a
        refine prob_eq_zero_of_outcome ?_
        rintro ab l2 h2 ⟨hlen, -⟩
        have := h2.length_le (hRp a)
        simp only [List.length_append, List.length_singleton] at this
        omega
      simp only [h0', Finset.sum_const_zero, zero_div]
      exact hD

/-- **The node step.** -/
theorem nodeHit [Fintype Salt] [Nonempty Salt] (leafKey : Row → Salt → X)
    (nodeKey : D → D → X) : NodeHit leafKey nodeKey := by
  intro _ hnode k Q rowsL rowsR l hl
  have hnk : ∀ a b a' b', nodeKey a b = nodeKey a' b' → a = a' :=
    fun a b a' b' h => (hnode a b a' b' h).1
  set B : ℝ := ((Q : ℝ) + 2 ^ (k + 2)) / Fintype.card D with hB
  refine (avg_mono (g := fun _ => B) fun u =>
    (avg_mono (g := fun _ => B) fun v => ?_).trans (avg_const B).le).trans (avg_const B).le
  have hqR := queryBound_commitTree leafKey nodeKey k fun i => (rowsR i, v i)
  have hfin : ((l.length + 2 * (2 ^ (k + 1) - 1) : ℕ) : ℝ) / Fintype.card D ≤ B := by
    rw [hB]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ 2 (k + 1)
    have h3 : 0 < 2 ^ (k + 1) := pow_pos (by norm_num) _
    have hle : l.length + 2 * (2 ^ (k + 1) - 1) ≤ Q + 2 ^ (k + 2) := by omega
    exact_mod_cast hle
  cases k with
  | zero =>
    exact (prob_nodeHit_le (OracleComp.pure ())
      (fun _ => leafKey (rowsL ⟨0, by positivity⟩) (u ⟨0, by positivity⟩))
      _ nodeKey hnk (m := 0) (T := 2 * (2 ^ (0 + 1) - 1)) (by norm_num)
      (queryBound_pure _ 0) hqR l).trans hfin
  | succ k =>
    have hsplit : (commitTree leafKey nodeKey (k + 1) fun i => (rowsL i, u i)) =
        ((commitTree leafKey nodeKey k (leftHalf fun i => (rowsL i, u i))).bind fun a' =>
          (commitTree leafKey nodeKey k (rightHalf fun i => (rowsL i, u i))).bind fun b' =>
            OracleComp.pure (a', b')).bind fun z => OracleComp.query (nodeKey z.1 z.2) := by
      simp only [commitTree, OracleComp.bind_assoc, OracleComp.pure_bind]
    rw [hsplit, OracleComp.bind_assoc]
    have hq0 : ((commitTree leafKey nodeKey k (leftHalf fun i => (rowsL i, u i))).bind fun a' =>
        (commitTree leafKey nodeKey k (rightHalf fun i => (rowsL i, u i))).bind fun b' =>
          OracleComp.pure (a', b')).QueryBound ((2 ^ (k + 1) - 1) + ((2 ^ (k + 1) - 1) + 0)) :=
      (queryBound_commitTree leafKey nodeKey k (leftHalf fun i => (rowsL i, u i))).bind
        fun _ => (queryBound_commitTree leafKey nodeKey k
          (rightHalf fun i => (rowsL i, u i))).bind fun _ => queryBound_pure _ 0
    refine (prob_nodeHit_le _ (fun z => nodeKey z.1 z.2) _ nodeKey hnk
      (T := 2 * (2 ^ (k + 1 + 1) - 1)) ?_ hq0 hqR l).trans hfin
    have h2 := Nat.pow_succ 2 (k + 1)
    have h3 : 0 < 2 ^ (k + 1) := pow_pos (by norm_num) _
    omega

/-- **Freshness of the salted Merkle commitment.** -/
theorem saltedTreeFreshness [Fintype Salt] [Nonempty Salt] (leafKey : Row → Salt → X)
    (nodeKey : D → D → X) : SaltedTreeFreshness leafKey nodeKey :=
  saltedTreeFreshness_of_nodeHit leafKey nodeKey (nodeHit leafKey nodeKey)

end NodeHitProof


/-! ## Permuting a log without repeated keys -/

section Perm

variable {X : Type u} {Y : X → Type v} [DecidableEq X] [∀ x, Fintype (Y x)]

/-- **Expectations from permuted logs.** If the log has no repeated key, a run reads the same
answers from any permutation of it; so the expectation of a test that does not see the order of
the final log is the same from both logs. -/
theorem expect_perm {β : Type*} (f : β → Log Y → ℝ)
    (hf : ∀ a (l l' : Log Y), l.NodupKeys → l.Perm l' → f a l = f a l') (c : OracleComp Y β) :
    ∀ l l' : Log Y, l.NodupKeys → l.Perm l' → expect f c l = expect f c l' := by
  induction c with
  | pure a => exact fun l l' hl hp => hf a l l' hl hp
  | queryBind x k ih =>
    intro l l' hl hp
    have hd := List.perm_dlookup x hl hp
    cases h : l.dlookup x with
    | some y =>
      rw [expect_queryBind_of_lookup h, expect_queryBind_of_lookup (hd.symm.trans h)]
      exact ih y l l' hl hp
    | none =>
      rw [expect_queryBind_of_fresh h, expect_queryBind_of_fresh (hd.symm.trans h)]
      congr 1
      exact Finset.sum_congr rfl fun y _ =>
        ih y _ _ (nodupKeys_concat y hl h) (hp.append_right _)

/-- A test of the result only does not see the order of the log. -/
theorem expect_perm_result {β : Type*} (g : β → ℝ) (c : OracleComp Y β) (l l' : Log Y)
    (hl : l.NodupKeys) (hp : l.Perm l') :
    expect (fun a _ => g a) c l = expect (fun a _ => g a) c l' :=
  expect_perm _ (fun _ _ _ _ _ => rfl) c l l' hl hp

/-- The expectation of a distinguisher run after `c`, from the final log of `c`, does not see
the order of the log either. -/
theorem expect_perm_nested {β γ : Type*} (g : γ → ℝ) (D : β → OracleComp Y γ)
    (c : OracleComp Y β) (l l' : Log Y) (hl : l.NodupKeys) (hp : l.Perm l') :
    expect (fun a P => expect (fun b _ => g b) (D a) P) c l =
      expect (fun a P => expect (fun b _ => g b) (D a) P) c l' :=
  expect_perm _ (fun a _ _ hl hp => expect_perm_result g (D a) _ _ hl hp) c l l' hl hp

end Perm


/-! ## Lazy sampling against a stream of answers -/

section Stream

variable {X : Type u} {D : Type v} [DecidableEq X] [Fintype D] [Nonempty D]

/-- Run `c` from the log `l`, answering every query, fresh or not, with the next element of the
list `ds` (or `d0` when it is exhausted) and appending the entry. -/
def streamRun {Z : Type*} (d0 : D) :
    OracleComp (fun _ : X => D) Z → List D → Log (fun _ : X => D) → Z × Log (fun _ : X => D)
  | .pure a, _, l => (a, l)
  | .queryBind x k, ds, l => streamRun d0 (k (ds.headD d0)) ds.tail (l ++ [⟨x, ds.headD d0⟩])

/-- **Lazy sampling is stream sampling while the queries are fresh.** A computation with at most
`N` queries, run from `l`, and the run that answers its queries with `N` uniform answers in
order, give expectations of a test in `[0, 1]` within the probability that the lazily sampled
run does not make `N` fresh queries. -/
theorem abs_expect_sub_avg_stream {Z : Type*} (d0 : D) (f : Z → Log (fun _ : X => D) → ℝ)
    (hf0 : ∀ a l, 0 ≤ f a l) (hf1 : ∀ a l, f a l ≤ 1) (c : OracleComp (fun _ : X => D) Z) :
    ∀ (N : ℕ) (l : Log (fun _ : X => D)), c.QueryBound N →
      |expect f c l - avg (fun ds : Fin N → D =>
          f (streamRun d0 c (List.ofFn ds) l).1 (streamRun d0 c (List.ofFn ds) l).2)| ≤
        prob (fun _ l' => l'.length ≠ l.length + N) c l := by
  induction c with
  | pure a =>
    intro N l _
    simp only [expect_pure, streamRun]
    rw [avg_const, sub_self, abs_zero]
    exact prob_nonneg _ _ _
  | queryBind x k ih =>
    intro N l hc
    cases N with
    | zero => exact absurd hc (queryBound_queryBind_zero (Y := fun _ : X => D) x k)
    | succ M =>
      have hA : avg (fun ds : Fin (M + 1) → D =>
            f (streamRun d0 (.queryBind x k) (List.ofFn ds) l).1
              (streamRun d0 (.queryBind x k) (List.ofFn ds) l).2) =
          avg (fun y : D => avg (fun ds' : Fin M → D =>
            f (streamRun d0 (k y) (List.ofFn ds') (l ++ [⟨x, y⟩])).1
              (streamRun d0 (k y) (List.ofFn ds') (l ++ [⟨x, y⟩])).2)) := by
        rw [← avg_equiv (Fin.consEquiv fun _ : Fin (M + 1) => D), avg_prod]
        simp [streamRun, List.ofFn_succ]
      cases h : l.dlookup x with
      | some y0 =>
        rw [expect_queryBind_of_lookup h, prob_queryBind_of_lookup h,
          prob_eq_one_of_outcome fun a l' ho => by
            have := ho.length_le (hc y0)
            omega]
        have h1 := expect_nonneg_of hf0 (k y0) l
        have h2 := expect_le_one_of hf1 (k y0) l
        have h3 := le_avg_of_le (f := fun ds : Fin (M + 1) → D =>
            f (streamRun d0 (.queryBind x k) (List.ofFn ds) l).1
              (streamRun d0 (.queryBind x k) (List.ofFn ds) l).2) fun ds => hf0 _ _
        have h4 := avg_le_of_le (f := fun ds : Fin (M + 1) → D =>
            f (streamRun d0 (.queryBind x k) (List.ofFn ds) l).1
              (streamRun d0 (.queryBind x k) (List.ofFn ds) l).2) fun ds => hf1 _ _
        rw [abs_le]
        constructor <;> linarith
      | none =>
        rw [expect_queryBind_of_fresh h, prob_queryBind_of_fresh h, hA]
        show |avg (fun y : D => expect f (k y) (l ++ [⟨x, y⟩])) - _| ≤
          avg (fun y : D => prob (fun _ l' => l'.length ≠ l.length + (M + 1)) (k y)
            (l ++ [⟨x, y⟩]))
        refine (abs_avg_sub_le_avg _ _).trans (avg_mono fun y => ?_)
        have := ih y M (l ++ [⟨x, y⟩]) (hc y)
        have e : (l ++ [(⟨x, y⟩ : Sigma fun _ : X => D)]).length + M = l.length + (M + 1) := by
          simp only [List.length_append, List.length_singleton]
          omega
        rw [e] at this
        exact this

end Stream

/-! ## The honest decomposition from stream sampling -/

section Decomposition

variable {X : Type u} {D : Type v} [DecidableEq X] [Fintype D] [Nonempty D]
  {S Wt Pf R : Type*} [Fintype R] {U : Type*} [Fintype U]
  {Row Salt : Type*} [Fintype Salt] {L : ℕ}

/-- **The combinatorial decomposition** of a committing prover. With its `N` queries answered by
uniform answers in order (`streamRun`) and its final log rearranged by `reorder`, the honest
prover's proof and log have the law of a public proof and log `pub s u` (for uniform `u`)
followed by the unopened salted leaves of the rows `rows s w u` (for uniform salts). For a salted
Merkle commitment, `u` holds the digests and the salts of the opened leaves, and `reorder` moves
the unopened leaf entries, at their fixed positions in the stream, to the end. -/
def StreamDecomposition (d0 : D) (Rel : S → Wt → Prop)
    (prove : S → Wt → R → OracleComp (fun _ : X => D) Pf) (N : ℕ)
    (reorder : Log (fun _ : X => D) → Log (fun _ : X => D)) (leafKey : Row → Salt → X)
    (pub : S → U → Pf × Log (fun _ : X => D)) (rows : S → Wt → U → Fin L → Row)
    (dig : S → Wt → U → Fin L → Salt → D) (unopened : List (Fin L)) : Prop :=
  ∀ s w, Rel s w → ∀ G : Pf → Log (fun _ : X => D) → ℝ,
    avg (fun r => avg (fun ds : Fin N → D =>
      G (streamRun d0 (prove s w r) (List.ofFn ds) []).1
        (reorder (streamRun d0 (prove s w r) (List.ofFn ds) []).2))) =
    avg (fun u => avg (fun σ : Fin L → Salt => G (pub s u).1
      ((pub s u).2 ++ saltedLeaves leafKey (rows s w u) (dig s w u) unopened σ)))

/-- **The honest decomposition of a committing prover.** If the prover makes at most `N`
queries, `reorder` only permutes logs, the stream decomposition holds, and the prover's queries
are all fresh except with average probability `εfresh`, then `HonestSaltedDecomposition` holds
with `εalg = εfresh`. -/
theorem honestSaltedDecomposition_of_stream (d0 : D) (Rel : S → Wt → Prop)
    (prove : S → Wt → R → OracleComp (fun _ : X => D) Pf) {N : ℕ}
    (hq : ∀ s w r, (prove s w r).QueryBound N)
    (reorder : Log (fun _ : X => D) → Log (fun _ : X => D))
    (hperm : ∀ P, (reorder P).Perm P) (leafKey : Row → Salt → X)
    (pub : S → U → Pf × Log (fun _ : X => D)) (rows : S → Wt → U → Fin L → Row)
    (dig : S → Wt → U → Fin L → Salt → D) (unopened : List (Fin L)) {εfresh : ℝ}
    (hstruct : StreamDecomposition d0 Rel prove N reorder leafKey pub rows dig unopened)
    (hfresh : ∀ s w, Rel s w →
      avg (fun r => prob (fun _ l' => l'.length ≠ N) (prove s w r) []) ≤ εfresh)
    (Q2 : ℕ) :
    HonestSaltedDecomposition Rel prove leafKey pub rows dig unopened Q2 εfresh := by
  intro s w hR D' _
  let G : Pf → Log (fun _ : X => D) → ℝ := fun π P => expect accept (D' π) P
  have hG0 : ∀ π P, 0 ≤ G π P := fun _ _ => expect_nonneg_of accept_nonneg _ _
  have hG1 : ∀ π P, G π P ≤ 1 := fun _ _ => expect_le_one_of accept_le_one _ _
  have hre : ∀ r, expect (fun π P => expect accept (D' π) P) (prove s w r) [] =
      expect (fun π P => G π (reorder P)) (prove s w r) [] := fun r =>
    expect_congr_of_outcome fun π P hP =>
      expect_perm_result (fun b => if b then (1 : ℝ) else 0) (D' π) P (reorder P)
        (hP.nodupKeys List.nodupKeys_nil) (hperm P).symm
  rw [← hstruct s w hR G]
  refine (abs_avg_sub_le_avg _ _).trans ((avg_mono fun r => ?_).trans (hfresh s w hR))
  rw [hre r]
  have := abs_expect_sub_avg_stream d0 (fun π P => G π (reorder P)) (fun _ _ => hG0 _ _)
    (fun _ _ => hG1 _ _) (prove s w r) N [] (hq s w r)
  simp only [List.length_nil, zero_add] at this
  exact this

end Decomposition


/-! ## Hidden entries anywhere in the log -/

section Agree

variable {X : Type u} {Y : X → Type v} {α : Type w}
  [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]

/-- **Logs that agree outside a set of keys.** If `A` and `C` give the same answer to every
query outside `Hk` (for instance, `A` is `C` with entries of keys in `Hk` inserted anywhere), a
run with a test of its result has the same expectation from both, followed by any `T`, up to the
probability that the final log of the run from `C ++ T` holds a key in `Hk`. -/
theorem abs_expect_agree_sub_le_prob {g : α → ℝ} (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1)
    (A C : Log Y) (Hk : X → Prop) (hAC : ∀ x, ¬ Hk x → A.dlookup x = C.dlookup x)
    (c : OracleComp Y α) (T : Log Y) :
    |expect (fun a _ => g a) c (A ++ T) - expect (fun a _ => g a) c (C ++ T)| ≤
      prob (fun _ L => ∃ x ∈ L.keys, Hk x) c (C ++ T) := by
  induction c generalizing T with
  | pure a =>
    rw [expect_pure, expect_pure, sub_self, abs_zero]
    exact prob_nonneg _ _ _
  | queryBind x k ih =>
    by_cases hx : Hk x
    · have hmem : ∀ a l', Outcome (.queryBind x k) (C ++ T) a l' → x ∈ l'.keys := by
        intro a l' h
        cases hl : (C ++ T).dlookup x with
        | some y =>
          have hm : x ∈ (C ++ T).keys :=
            List.mem_keys_of_mem (List.of_mem_dlookup (Option.mem_def.mpr hl))
          obtain ⟨t, rfl⟩ := h.prefix
          rw [List.keys_append]
          exact List.mem_append_left _ hm
        | none => exact mem_keys_of_outcome_fresh hl h
      rw [prob_eq_one_of_outcome fun a l' h => ⟨x, hmem a l' h, hx⟩, abs_le]
      have := expect_nonneg_of (f := fun a (_ : Log Y) => g a) (fun a _ => hg0 a)
        (.queryBind x k) (A ++ T)
      have := expect_le_one_of (f := fun a (_ : Log Y) => g a) (fun a _ => hg1 a)
        (.queryBind x k) (A ++ T)
      have := expect_nonneg_of (f := fun a (_ : Log Y) => g a) (fun a _ => hg0 a)
        (.queryBind x k) (C ++ T)
      have := expect_le_one_of (f := fun a (_ : Log Y) => g a) (fun a _ => hg1 a)
        (.queryBind x k) (C ++ T)
      constructor <;> linarith
    · have hd : (A ++ T).dlookup x = (C ++ T).dlookup x := by
        rw [List.dlookup_append, List.dlookup_append, hAC x hx]
      cases h : (C ++ T).dlookup x with
      | some y =>
        rw [expect_queryBind_of_lookup (hd.trans h), expect_queryBind_of_lookup h,
          prob_queryBind_of_lookup h]
        exact ih y T
      | none =>
        have hcard : (0 : ℝ) < Fintype.card (Y x) := Nat.cast_pos.mpr Fintype.card_pos
        rw [expect_queryBind_of_fresh (hd.trans h), expect_queryBind_of_fresh h,
          prob_queryBind_of_fresh h, ← sub_div, abs_div, abs_of_pos hcard]
        refine div_le_div_of_nonneg_right ?_ hcard.le
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        have := ih y (T ++ [⟨x, y⟩])
        simp only [List.append_assoc] at this ⊢
        exact this

end Agree

end CertiFri.Oracle
