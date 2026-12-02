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
* `SaltedTreeFreshness`: for the binary salted tree `commitTree` modelled here, the queries of
  the commitment are all fresh except with probability
  `2 ^ k * (Q + 2 ^ (k + 1)) / card Salt + 2 ^ (k + 1) * (Q + 2 ^ (k + 1)) / card D`. Stated as
  a `Prop`. With it, the remaining step to `HonestSaltedDecomposition` is that on the fresh event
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

end CertiFri.Oracle
