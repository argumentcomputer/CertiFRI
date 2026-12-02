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

## Not proved here

* `HonestSaltedDecomposition` for the Merkle prover of the hiding STARK: that the honest run of a
  salted Merkle commitment from the empty log leaves the log `V ++ saltedLeaves …`, with the
  root, the opened paths and the inner digests in `V` distributed independently of the unopened
  rows. It needs the fact that all queries of the commitment are fresh (a collision term) and the
  layout of the Merkle tree of `Theory/Oracle/MerkleVerify.lean` (mixed matrix heights,
  compression of inner nodes), which this file does not model.
* `PowSimulation`: that the search, from a log where its keys are fresh and distinct, has the
  distribution of the search against uniform answers sampled by a simulator. Stated as a `Prop`.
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

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype Salt] [Nonempty Salt] in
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
  exact_mod_cast Finset.card_le_one.mpr fun a ha b hb =>
    hinj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- The salt of one leaf hits a fixed query with probability at most `1 / card Salt`. -/
theorem frac_leaf_le (leafKey : Row → Salt → X) (hinj : ∀ row, Function.Injective (leafKey row))
    (r : Fin L → Row) (i : Fin L) (x : X) :
    ((Finset.univ.filter fun s : Fin L → Salt => leafKey (r i) (s i) = x).card : ℝ) /
      Fintype.card (Fin L → Salt) ≤ 1 / Fintype.card Salt := by
  rw [← avg_indicator]
  exact (le_of_eq (avg_apply_eval (β := fun _ : Fin L => Salt) i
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
  refine (avg_mono hpt).trans ((avg_ind_exists_le unopened
    (fun i s => leafKey (r i) (s i) = x) fun i _ => frac_leaf_le leafKey hinj r i x).trans
    (le_of_eq ?_))
  ring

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

/-- **Simulation of the proof-of-work search** (stated, not proved here). From a log in which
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

end CertiFri.Oracle
