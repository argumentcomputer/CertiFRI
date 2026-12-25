import CryptixProofs.CertiFRI.Theory.Oracle.SaltedHiding

/-!
# HVZK of a salted Merkle commitment with openings

The honest prover commits to rows with a salted binary Merkle tree (`commitTree` of
`Theory/Oracle/SaltedHiding.lean`) and opens the leaves `i` with `op i = true`: its proof is the
list of all digests it received (in query order) together with the opened rows and their salts.
The simulator runs the same prover against a stream of uniform answers (`streamRun`), with rows
that agree with simulated rows at the opened leaves and are a fixed dummy row elsewhere; it
outputs that proof and the log of the stream run as its programmed entries.

## Main results

* `QueryExact c n`: `c` makes exactly `n` queries on every path. `streamRun_bind` splits a stream
  run along `bind`, `streamRun_recAns` runs the prover that also returns its answers.
* `streamRun_commitTree`: the stream run of `commitTree` from `l` leaves the log
  `l ++ (treeLogF …).map Prod.snd`, where `treeLogF` marks every leaf entry with a flag.
* `LabelledStreamLog`: the interface a committer has to meet. The stream log is a labelled log;
  the flagged entries have unopened salted leaf keys `leafKey (r i) (σ i)`; the unflagged part
  (`pubLog`) depends on rows and salts only at opened indices. `labelledStreamLog_tree` proves
  it for `commitTree`.
* `abs_avg_expect_agree_sub_le`: a hidden family of keys anywhere in a log, averaged over its
  salts, changes the expectation of a test by at most `(Q + |C|) * δ`.
* `hvzkRom_openProve`: for every committer meeting the interface, with freshness loss `εfresh`
  and the law of the opened rows matched by the simulator (`OpenedRowsLaw`), the simulator
  `openSim` meets `HvzkRom` with `εfresh + 2 * ((Q2 + N) * (|U| / card Salt))`, `U` the unopened
  leaves and `N` the number of queries of the commitment.
* `hvzkRom_proveTree`: for the binary salted tree, with `εfresh` from `saltedTreeFreshness`,
  `HvzkRom Rel proveTree fsSimTree Q2 (εfresh + 2 * ((Q2 + 2 ^ (k + 1)) * (|U| / card Salt)))`.

## The interface and Plonky3's mixed-height MMCS

`hvzkRom_openProve` only uses `LabelledStreamLog` and a freshness bound. For the mixed-height
MMCS of Plonky3 the commitment differs (rows of shorter matrices are hashed and injected at inner
levels, the root may be a cap), so a new `commit`, its exact query count `N` and a new labelled
log `lab` have to be supplied; `Fin L` then indexes every salted hash input (one per height and
row index, `Row` the concatenated rows hashed together with one salt), and `op` the opened ones.
The fields `flag` and `pub` keep their statements. The freshness bound has to be proved again
for that shape (`saltedTreeFreshness` is specific to `commitTree`). The proof format `OpenPf` and
the simulator do not change.
-/

namespace Cryptix.CertiFRI.Oracle

open OracleComp Program

universe u v w w'

/-! ## Exact query counts -/

section Exact

variable {X : Type u} {Y : X → Type v} {α : Type w} {β : Type w'}

/-- `c` makes exactly `n` queries on every path; a repeated query counts each time. -/
def QueryExact : OracleComp Y α → ℕ → Prop
  | .pure _, n => n = 0
  | .queryBind _ _, 0 => False
  | .queryBind _ k, n + 1 => ∀ y, QueryExact (k y) n

theorem QueryExact.queryBound {c : OracleComp Y α} {n : ℕ} (h : QueryExact c n) :
    c.QueryBound n := by
  induction c generalizing n with
  | pure a => trivial
  | queryBind x k ih =>
    cases n with
    | zero => exact (h : False).elim
    | succ n => exact fun y => ih y (h y)

theorem QueryExact.bind {c : OracleComp Y α} {g : α → OracleComp Y β} {n m : ℕ}
    (hc : QueryExact c n) (hg : ∀ a, QueryExact (g a) m) : QueryExact (c.bind g) (n + m) := by
  induction c generalizing n with
  | pure a =>
    have hn : n = 0 := hc
    subst hn
    rw [Nat.zero_add]
    exact hg a
  | queryBind x k ih =>
    cases n with
    | zero => exact (hc : False).elim
    | succ n =>
      rw [queryBind_bind, Nat.add_right_comm]
      exact fun y => ih y (hc y)

theorem queryExact_query (x : X) : QueryExact (query x : OracleComp Y (Y x)) 1 :=
  fun _ => rfl

end Exact

/-! ## Stream runs along `bind` -/

section RecAns

variable {X : Type u} {D : Type v} {Z : Type w}

/-- Run `c` and also return the list of its answers, in query order. -/
def recAns : OracleComp (fun _ : X => D) Z → OracleComp (fun _ : X => D) (Z × List D)
  | .pure a => .pure (a, [])
  | .queryBind x k => .queryBind x fun y => (recAns (k y)).bind fun p => .pure (p.1, y :: p.2)

theorem queryExact_recAns {c : OracleComp (fun _ : X => D) Z} {n : ℕ} (h : QueryExact c n) :
    QueryExact (recAns c) n := by
  induction c generalizing n with
  | pure a => exact h
  | queryBind x k ih =>
    cases n with
    | zero => exact (h : False).elim
    | succ n =>
      exact fun y => QueryExact.bind (g := fun p => OracleComp.pure (p.1, y :: p.2)) (m := 0)
        (ih y (h y)) fun _ => rfl

end RecAns

section Stream

variable {X : Type u} {D : Type v}

/-- A stream run never reads its starting log. -/
theorem streamRun_log {Z : Type w} (d0 : D) (c : OracleComp (fun _ : X => D) Z) :
    ∀ (ds : List D) (l : Log (fun _ : X => D)),
      streamRun d0 c ds l = ((streamRun d0 c ds []).1, l ++ (streamRun d0 c ds []).2) := by
  induction c with
  | pure a => intro ds l; simp [streamRun]
  | queryBind x k ih =>
    intro ds l
    show streamRun d0 (k (ds.headD d0)) ds.tail (l ++ [⟨x, ds.headD d0⟩]) =
      ((streamRun d0 (k (ds.headD d0)) ds.tail ([] ++ [⟨x, ds.headD d0⟩])).1,
        l ++ (streamRun d0 (k (ds.headD d0)) ds.tail ([] ++ [⟨x, ds.headD d0⟩])).2)
    rw [ih _ _ (l ++ _), ih _ _ ([] ++ _)]
    simp

theorem streamRun_bind_pure {Z : Type w} {W : Type w'} (d0 : D)
    (c : OracleComp (fun _ : X => D) Z) (f : Z → W) :
    ∀ (ds : List D) (l : Log (fun _ : X => D)),
      streamRun d0 (c.bind fun a => .pure (f a)) ds l =
        (f (streamRun d0 c ds l).1, (streamRun d0 c ds l).2) := by
  induction c with
  | pure a => intro ds l; rfl
  | queryBind x k ih => intro ds l; exact ih _ _ _

/-- **A stream run along `bind`.** After a computation with exactly `n` queries, the
continuation runs on the stream without its first `n` answers. -/
theorem streamRun_bind {Z : Type w} {W : Type w'} (d0 : D) {c : OracleComp (fun _ : X => D) Z}
    {n : ℕ} (hc : QueryExact c n) (g : Z → OracleComp (fun _ : X => D) W) (ds : List D)
    (l : Log (fun _ : X => D)) :
    streamRun d0 (c.bind g) ds l =
      streamRun d0 (g (streamRun d0 c ds l).1) (ds.drop n) (streamRun d0 c ds l).2 := by
  induction c generalizing n ds l with
  | pure a =>
    have hn : n = 0 := hc
    subst hn
    rfl
  | queryBind x k ih =>
    cases n with
    | zero => exact (hc : False).elim
    | succ n =>
      have hd : ds.drop (n + 1) = ds.tail.drop n := by cases ds <;> simp
      rw [hd]
      exact ih _ (hc _) _ _

/-- A stream run of a computation with exactly `n` queries appends `n` entries. -/
theorem length_streamRun {Z : Type w} (d0 : D) {c : OracleComp (fun _ : X => D) Z} {n : ℕ}
    (hc : QueryExact c n) (ds : List D) (l : Log (fun _ : X => D)) :
    (streamRun d0 c ds l).2.length = l.length + n := by
  induction c generalizing n ds l with
  | pure a =>
    have hn : n = 0 := hc
    subst hn
    rfl
  | queryBind x k ih =>
    cases n with
    | zero => exact (hc : False).elim
    | succ n =>
      show (streamRun d0 (k (ds.headD d0)) ds.tail (l ++ [⟨x, ds.headD d0⟩])).2.length = _
      rw [ih _ (hc _), List.length_append, List.length_singleton]
      omega

/-- With a stream of exactly `n` answers, the answers returned by `recAns c` are the stream. -/
theorem streamRun_recAns {Z : Type w} (d0 : D) {c : OracleComp (fun _ : X => D) Z} {n : ℕ}
    (hc : QueryExact c n) (ds : List D) (hds : ds.length = n) (l : Log (fun _ : X => D)) :
    streamRun d0 (recAns c) ds l = (((streamRun d0 c ds l).1, ds), (streamRun d0 c ds l).2) := by
  induction c generalizing n ds l with
  | pure a =>
    have hn : n = 0 := hc
    subst hn
    rw [List.eq_nil_of_length_eq_zero hds]
    rfl
  | queryBind x k ih =>
    cases n with
    | zero => exact (hc : False).elim
    | succ n =>
      cases ds with
      | nil => simp at hds
      | cons d ds =>
        have hds' : ds.length = n := by simpa using hds
        show streamRun d0 ((recAns (k d)).bind fun p => .pure (p.1, d :: p.2)) ds
          (l ++ [⟨x, d⟩]) = _
        rw [streamRun_bind_pure, ih d (hc d) ds hds']
        rfl

/-- `recAns` does not change the law of the result and the log. -/
theorem expect_recAns [DecidableEq X] [Fintype D] {Z : Type w} (f : Z → Log (fun _ : X => D) → ℝ)
    (c : OracleComp (fun _ : X => D) Z) (l : Log (fun _ : X => D)) :
    expect (fun p l' => f p.1 l') (recAns c) l = expect f c l := by
  induction c generalizing l with
  | pure a => rfl
  | queryBind x k ih =>
    have hk : ∀ (y : D) (l' : Log (fun _ : X => D)),
        expect (fun p l'' => f p.1 l'')
          ((recAns (k y)).bind fun p => .pure (p.1, y :: p.2)) l' = expect f (k y) l' := by
      intro y l'
      rw [expect_bind]
      exact ih y l'
    show expect (fun p l' => f p.1 l')
      (OracleComp.queryBind x fun y => (recAns (k y)).bind fun p => .pure (p.1, y :: p.2)) l =
        expect f (.queryBind x k) l
    cases h : l.dlookup x with
    | some y =>
      rw [expect_queryBind_of_lookup h, expect_queryBind_of_lookup h]
      exact hk y l
    | none =>
      rw [expect_queryBind_of_fresh h, expect_queryBind_of_fresh h]
      congr 1
      exact Finset.sum_congr rfl fun y _ => hk y _

end Stream

/-! ## The labelled stream log of the salted tree -/

section TreeLog

variable {X : Type u} {D : Type v} {Row Salt : Type*}

/-- The root of the tree of depth `k` in a stream run: the answer to its last query. -/
def treeRoot (d0 : D) (k : ℕ) (ds : List D) : D := (ds.drop (2 ^ (k + 1) - 2)).headD d0

/-- The log of the stream run of `commitTree k ls` on the answers `ds`, each entry with a flag:
a leaf entry carries the flag `fl` of its leaf, a node entry the flag `false`. -/
def treeLogF (d0 : D) (leafKey : Row → Salt → X) (nodeKey : D → D → X) :
    (k : ℕ) → (Fin (2 ^ k) → Row × Salt) → (Fin (2 ^ k) → Bool) → List D →
      List (Bool × Sigma fun _ : X => D)
  | 0, ls, fl, ds =>
    [(fl ⟨0, by positivity⟩,
      ⟨leafKey (ls ⟨0, by positivity⟩).1 (ls ⟨0, by positivity⟩).2, ds.headD d0⟩)]
  | k + 1, ls, fl, ds =>
    treeLogF d0 leafKey nodeKey k (leftHalf ls) (leftHalf fl) ds ++
      treeLogF d0 leafKey nodeKey k (rightHalf ls) (rightHalf fl) (ds.drop (2 ^ (k + 1) - 1)) ++
      [(false, ⟨nodeKey (treeRoot d0 k ds) (treeRoot d0 k (ds.drop (2 ^ (k + 1) - 1))),
        (ds.drop (2 * (2 ^ (k + 1) - 1))).headD d0⟩)]

/-- The commitment to `2 ^ k` leaves makes exactly `2 ^ (k + 1) - 1` queries. -/
theorem queryExact_commitTree (leafKey : Row → Salt → X) (nodeKey : D → D → X) :
    ∀ (k : ℕ) (ls : Fin (2 ^ k) → Row × Salt),
      QueryExact (commitTree leafKey nodeKey k ls) (2 ^ (k + 1) - 1)
  | 0, _ => queryExact_query _
  | k + 1, ls => by
    have h := (queryExact_commitTree leafKey nodeKey k (leftHalf ls)).bind fun a =>
      (queryExact_commitTree leafKey nodeKey k (rightHalf ls)).bind fun b =>
        queryExact_query (Y := fun _ : X => D) (nodeKey a b)
    have e : 2 ^ (k + 1) - 1 + (2 ^ (k + 1) - 1 + 1) = 2 ^ (k + 1 + 1) - 1 := by
      have h2 := Nat.pow_succ 2 (k + 1)
      have h3 : 0 < 2 ^ (k + 1) := pow_pos (by norm_num) _
      omega
    rw [← e]
    exact h

/-- Every flagged entry of the labelled log is the entry of a flagged leaf. -/
theorem flag_treeLogF (d0 : D) (leafKey : Row → Salt → X) (nodeKey : D → D → X) :
    ∀ (k : ℕ) (ls : Fin (2 ^ k) → Row × Salt) (fl : Fin (2 ^ k) → Bool) (ds : List D),
      ∀ e ∈ treeLogF d0 leafKey nodeKey k ls fl ds, e.1 = true →
        ∃ i, fl i = true ∧ e.2.1 = leafKey (ls i).1 (ls i).2
  | 0, ls, fl, ds, e, he, h1 => by
    simp only [treeLogF, List.mem_singleton] at he
    subst he
    exact ⟨_, h1, rfl⟩
  | k + 1, ls, fl, ds, e, he, h1 => by
    simp only [treeLogF, List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | he
    · obtain ⟨i, hi, hk⟩ := flag_treeLogF d0 leafKey nodeKey k _ _ _ e he h1
      exact ⟨_, hi, hk⟩
    · obtain ⟨i, hi, hk⟩ := flag_treeLogF d0 leafKey nodeKey k _ _ _ e he h1
      exact ⟨_, hi, hk⟩
    · subst he
      exact absurd h1 (by simp)

/-- The unflagged part of the labelled log depends on the leaves only at unflagged indices. -/
theorem filter_treeLogF_congr (d0 : D) (leafKey : Row → Salt → X) (nodeKey : D → D → X) :
    ∀ (k : ℕ) (ls ls' : Fin (2 ^ k) → Row × Salt) (fl : Fin (2 ^ k) → Bool) (ds : List D),
      (∀ i, fl i = false → ls i = ls' i) →
      (treeLogF d0 leafKey nodeKey k ls fl ds).filter (fun e => !e.1) =
        (treeLogF d0 leafKey nodeKey k ls' fl ds).filter (fun e => !e.1)
  | 0, ls, ls', fl, ds, h => by
    simp only [treeLogF]
    cases hf : fl ⟨0, by positivity⟩
    · rw [h _ hf]
    · rfl
  | k + 1, ls, ls', fl, ds, h => by
    simp only [treeLogF, List.filter_append]
    rw [filter_treeLogF_congr d0 leafKey nodeKey k (leftHalf ls) (leftHalf ls') (leftHalf fl) ds
        (fun i hi => h _ hi),
      filter_treeLogF_congr d0 leafKey nodeKey k (rightHalf ls) (rightHalf ls') (rightHalf fl) _
        (fun i hi => h _ hi)]

/-- **The stream run of the salted tree.** Its result is `treeRoot`, and it appends the entries
of the labelled log `treeLogF`, for any flags. -/
theorem streamRun_commitTree (d0 : D) (leafKey : Row → Salt → X) (nodeKey : D → D → X) :
    ∀ (k : ℕ) (ls : Fin (2 ^ k) → Row × Salt) (fl : Fin (2 ^ k) → Bool) (ds : List D)
      (l : Log (fun _ : X => D)),
      streamRun d0 (commitTree leafKey nodeKey k ls) ds l =
        (treeRoot d0 k ds, l ++ (treeLogF d0 leafKey nodeKey k ls fl ds).map Prod.snd)
  | 0, ls, fl, ds, l => by
    simp [commitTree, OracleComp.query, streamRun, treeRoot, treeLogF]
  | k + 1, ls, fl, ds, l => by
    have hdd : (ds.drop (2 ^ (k + 1) - 1)).drop (2 ^ (k + 1) - 1) =
        ds.drop (2 * (2 ^ (k + 1) - 1)) := by
      rw [List.drop_drop]
      congr 1
      omega
    have hroot : treeRoot d0 (k + 1) ds = (ds.drop (2 * (2 ^ (k + 1) - 1))).headD d0 := by
      unfold treeRoot
      have h2 := Nat.pow_succ 2 (k + 1)
      have h3 : 0 < 2 ^ (k + 1) := pow_pos (by norm_num) _
      congr 2
      omega
    simp only [commitTree]
    rw [streamRun_bind d0 (queryExact_commitTree leafKey nodeKey k (leftHalf ls)),
      streamRun_commitTree d0 leafKey nodeKey k (leftHalf ls) (leftHalf fl) ds l]
    dsimp only
    rw [streamRun_bind d0 (queryExact_commitTree leafKey nodeKey k (rightHalf ls)),
      streamRun_commitTree d0 leafKey nodeKey k (rightHalf ls) (rightHalf fl)]
    dsimp only
    rw [hdd, hroot]
    simp [OracleComp.query, streamRun, treeLogF]

end TreeLog

/-! ## Labelled logs -/

section Labelled

variable {X : Type u} {Y : X → Type v} [DecidableEq X]

/-- The public part of a labelled log: its unflagged entries. -/
def pubLog (E : List (Bool × Sigma Y)) : Log Y := (E.filter fun e => !e.1).map Prod.snd

/-- A labelled log and its public part answer a query the same way, unless a flagged entry has
that key. -/
theorem dlookup_map_snd_filter (E : List (Bool × Sigma Y)) (x : X)
    (hx : ∀ e ∈ E, e.1 = true → e.2.1 ≠ x) :
    (E.map Prod.snd).dlookup x = (pubLog E).dlookup x := by
  unfold pubLog
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨b, ⟨a, y⟩⟩ := e
    have ih' := ih fun e he => hx e (List.mem_cons_of_mem _ he)
    cases b with
    | true =>
      have hne : a ≠ x := hx _ List.mem_cons_self rfl
      simp only [List.map_cons, List.filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [List.dlookup_cons_ne _ _ (Ne.symm hne)]
      exact ih'
    | false =>
      simp only [List.map_cons, List.filter_cons, Bool.not_false, ↓reduceIte]
      by_cases hax : x = a
      · subst hax
        rw [List.dlookup_cons_eq, List.dlookup_cons_eq]
      · rw [List.dlookup_cons_ne _ _ hax, List.dlookup_cons_ne _ _ hax]
        exact ih'

variable [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {α : Type w}

/-- **Hidden keys anywhere in a log, averaged.** Let `A s` agree with `C` outside the keys of
`H s`, and let every fixed query be a key of `H s` for at most a fraction `δ` of the `s`. A
computation with at most `Q` queries and a test of its result have, averaged over `s`, the
expectation from `A s` within `(Q + |C|) * δ` of the one from `C`. -/
theorem abs_avg_expect_agree_sub_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {g : α → ℝ}
    (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1) (A : Ω → Log Y) (C : Log Y) (H : Ω → Log Y)
    (hAC : ∀ s x, x ∉ (H s).keys → (A s).dlookup x = C.dlookup x) {δ : ℝ} (hδ : 0 ≤ δ)
    (hH : ∀ x, ((Finset.univ.filter fun s => x ∈ (H s).keys).card : ℝ) / Fintype.card Ω ≤ δ)
    {c : OracleComp Y α} {Q : ℕ} (hc : c.QueryBound Q) :
    |avg (fun s => expect (fun a _ => g a) c (A s)) - expect (fun a _ => g a) c C| ≤
      (Q + C.length) * δ := by
  rw [← avg_const (R := Ω) (expect (fun a _ => g a) c C)]
  refine (abs_avg_sub_le_avg _ _).trans ?_
  have hpt : ∀ s, |expect (fun a _ => g a) c (A s) - expect (fun a _ => g a) c C| ≤
      prob (fun _ L => ∃ x ∈ L.keys, x ∈ (H s).keys) c C := by
    intro s
    have := abs_expect_agree_sub_le_prob hg0 hg1 (A s) C (fun x => x ∈ (H s).keys)
      (fun x hx => hAC s x hx) c []
    simpa only [List.append_nil] using this
  refine (avg_mono hpt).trans ?_
  unfold prob
  rw [← expect_avg]
  refine expect_le_of_outcome fun a L hout => ?_
  obtain ⟨T, rfl, hTlen⟩ := hout.exists_append hc
  refine (avg_mono (g := fun s => if ∃ x ∈ (C ++ T).keys, x ∈ (H s).keys then (1 : ℝ) else 0)
    fun s => ?_).trans ?_
  · by_cases hE : ∃ x ∈ (C ++ T).keys, x ∈ (H s).keys
    · simp only [hE, ↓reduceIte, le_refl]
    · simp only [hE, ↓reduceIte, le_refl]
  · refine (avg_ind_exists_le (C ++ T).keys (fun x s => x ∈ (H s).keys)
      fun x _ => hH x).trans ?_
    have hT : (T.length : ℝ) ≤ Q := by exact_mod_cast hTlen
    have hk : ((C ++ T).keys.length : ℝ) ≤ Q + C.length := by
      have e : (C ++ T).keys.length = C.length + T.length := by simp [List.keys]
      rw [e]
      push_cast
      linarith
    exact mul_le_mul_of_nonneg_right hk hδ

end Labelled

/-! ## Opening provers -/

section OpenDefs

variable {Row Salt : Type*} {L : ℕ}

/-- The salts of the leaves: `sO i` at an opened leaf, `sU i` at an unopened one. -/
def mixSalt (op : Fin L → Bool) (sO sU : Fin L → Salt) : Fin L → Salt :=
  fun i => if op i then sO i else sU i

/-- The opened rows with their salts. -/
def openedData (op : Fin L → Bool) (rows : Fin L → Row) (sO : Fin L → Salt) :
    Fin L → Option (Row × Salt) :=
  fun i => if op i then some (rows i, sO i) else none

/-- The opened rows. -/
def openedRows (op : Fin L → Bool) (rows : Fin L → Row) : Fin L → Option Row :=
  fun i => if op i then some (rows i) else none

/-- The rows at the opened leaves, and `dummy` at the others. -/
def maskRows (op : Fin L → Bool) (dummy : Row) (rows : Fin L → Row) : Fin L → Row :=
  fun i => if op i then rows i else dummy

/-- The unopened leaves. -/
def unopenedIdx (op : Fin L → Bool) : List (Fin L) := (List.finRange L).filter fun i => !op i

theorem mixSalt_mixSalt (op : Fin L → Bool) (a b : Fin L → Salt) :
    mixSalt op (mixSalt op a b) (mixSalt op b a) = a := funext fun i => by
  unfold mixSalt
  cases op i <;> rfl

/-- An average over the salts of the opened and of the unopened leaves, of a function of the
mixed salts, is the average over all salts: `(sO, sU) ↦ (mix sO sU, mix sU sO)` is an
involution. -/
theorem avg_mixSalt [Fintype Salt] [Nonempty Salt] (op : Fin L → Bool)
    (F : (Fin L → Salt) → ℝ) :
    avg (fun sO : Fin L → Salt => avg (fun sU : Fin L → Salt => F (mixSalt op sO sU))) =
      avg F := by
  let f : (Fin L → Salt) × (Fin L → Salt) → (Fin L → Salt) × (Fin L → Salt) :=
    fun p => (mixSalt op p.1 p.2, mixSalt op p.2 p.1)
  have hinv : ∀ p, f (f p) = p := fun p =>
    Prod.ext (mixSalt_mixSalt op p.1 p.2) (mixSalt_mixSalt op p.2 p.1)
  let e : (Fin L → Salt) × (Fin L → Salt) ≃ (Fin L → Salt) × (Fin L → Salt) :=
    ⟨f, f, hinv, hinv⟩
  have h1 := avg_prod (fun p : (Fin L → Salt) × (Fin L → Salt) => F (mixSalt op p.1 p.2))
  have h2 := avg_equiv e (fun q : (Fin L → Salt) × (Fin L → Salt) => F q.1)
  have h3 := avg_prod (fun q : (Fin L → Salt) × (Fin L → Salt) => F q.1)
  have h4 : avg (fun sO : Fin L → Salt => avg (fun _ : Fin L → Salt => F sO)) = avg F :=
    congrArg avg (funext fun sO => avg_const (F sO))
  exact h1.symm.trans (h2.trans (h3.trans h4))

end OpenDefs

section Open

variable {X : Type u} {D : Type v} [DecidableEq X] [Fintype D] [Nonempty D]
  {Row Salt : Type*} [Fintype Salt] [Nonempty Salt] {L : ℕ} {Z : Type w}

/-- The proof of an opening prover: all digests in query order, and the opened rows and salts. -/
abbrev OpenPf (D Row Salt : Type*) (L : ℕ) := List D × (Fin L → Option (Row × Salt))

/-- Commit to `rows` with the mixed salts and open the leaves `op`. -/
def openProver (commit : (Fin L → Row) → (Fin L → Salt) → OracleComp (fun _ : X => D) Z)
    (op : Fin L → Bool) (rows : Fin L → Row) (sO sU : Fin L → Salt) :
    OracleComp (fun _ : X => D) (OpenPf D Row Salt L) :=
  (recAns (commit rows (mixSalt op sO sU))).bind fun p => .pure (p.2, openedData op rows sO)

/-- The honest prover: rows from the statement, the witness and `ρ`, then `openProver`. -/
def openProve {S Wt Rho : Type*}
    (commit : (Fin L → Row) → (Fin L → Salt) → OracleComp (fun _ : X => D) Z)
    (op : Fin L → Bool) (rowsOf : S → Wt → Rho → Fin L → Row) (s : S) (w : Wt)
    (r : Rho × (Fin L → Salt) × (Fin L → Salt)) :
    OracleComp (fun _ : X => D) (OpenPf D Row Salt L) :=
  openProver commit op (rowsOf s w r.1) r.2.1 r.2.2

/-- The simulator: the stream run of `openProver` on the simulated opened rows (the dummy row at
unopened leaves), with `N` uniform answers; the log of the run is the programmed log. -/
def openSim {S Rho' : Type*} (d0 : D)
    (commit : (Fin L → Row) → (Fin L → Salt) → OracleComp (fun _ : X => D) Z)
    (op : Fin L → Bool) (dummy : Row) (simRows : S → Rho' → Fin L → Row) (N : ℕ) (s : S)
    (r' : Rho' × (Fin L → Salt) × (Fin L → Salt) × (Fin N → D)) :
    OpenPf D Row Salt L × Log (fun _ : X => D) :=
  streamRun d0 (openProver commit op (maskRows op dummy (simRows s r'.1)) r'.2.1 r'.2.2.1)
    (List.ofFn r'.2.2.2) []

/-- **The algebraic link.** For a statement with a witness, the opened rows of the honest prover
(uniform `ρ`) have the law of the opened simulated rows (uniform `ρ'`). -/
def OpenedRowsLaw {S Wt Rho Rho' : Type*} [Fintype Rho] [Fintype Rho'] (Rel : S → Wt → Prop)
    (op : Fin L → Bool) (rowsOf : S → Wt → Rho → Fin L → Row)
    (simRows : S → Rho' → Fin L → Row) : Prop :=
  ∀ s w, Rel s w → ∀ Φ : (Fin L → Option Row) → ℝ,
    avg (fun ρ => Φ (openedRows op (rowsOf s w ρ))) =
      avg (fun ρ' => Φ (openedRows op (simRows s ρ')))

/-- **A committer with a labelled stream log.** `commit` makes exactly `N` queries; its stream
run on `N` answers leaves the log `(lab r σ ds).map Prod.snd`; every flagged entry is the entry
of an unopened salted leaf; and the unflagged entries depend on rows and salts only at the
opened leaves. -/
structure LabelledStreamLog (d0 : D) (leafKey : Row → Salt → X) (op : Fin L → Bool)
    (commit : (Fin L → Row) → (Fin L → Salt) → OracleComp (fun _ : X => D) Z) (N : ℕ)
    (lab : (Fin L → Row) → (Fin L → Salt) → List D → List (Bool × Sigma fun _ : X => D)) :
    Prop where
  exact : ∀ r σ, QueryExact (commit r σ) N
  log : ∀ r σ (ds : List D), ds.length = N →
    (streamRun d0 (commit r σ) ds []).2 = (lab r σ ds).map Prod.snd
  flag : ∀ r σ ds, ∀ e ∈ lab r σ ds, e.1 = true →
    ∃ i, op i = false ∧ e.2.1 = leafKey (r i) (σ i)
  pub : ∀ r r' σ σ' ds, (∀ i, op i = true → r i = r' i ∧ σ i = σ' i) →
    (lab r σ ds).filter (fun e => !e.1) = (lab r' σ' ds).filter (fun e => !e.1)

variable {d0 : D} {leafKey : Row → Salt → X} {op : Fin L → Bool}
  {commit : (Fin L → Row) → (Fin L → Salt) → OracleComp (fun _ : X => D) Z} {N : ℕ}
  {lab : (Fin L → Row) → (Fin L → Salt) → List D → List (Bool × Sigma fun _ : X => D)}

omit [DecidableEq X] [Fintype D] [Nonempty D] [Fintype Salt] [Nonempty Salt] in
theorem LabelledStreamLog.length_lab (hlay : LabelledStreamLog d0 leafKey op commit N lab)
    (r : Fin L → Row) (σ : Fin L → Salt) (ds : List D) (hds : ds.length = N) :
    (lab r σ ds).length = N := by
  have h := length_streamRun d0 (hlay.exact r σ) ds []
  rw [hlay.log r σ ds hds, List.length_map] at h
  simpa using h

omit [DecidableEq X] [Fintype D] [Nonempty D] [Fintype Salt] [Nonempty Salt] in
theorem LabelledStreamLog.streamRun_openProver
    (hlay : LabelledStreamLog d0 leafKey op commit N lab) (rows : Fin L → Row)
    (sO sU : Fin L → Salt) (ds : List D) (hds : ds.length = N) :
    streamRun d0 (openProver commit op rows sO sU) ds [] =
      ((ds, openedData op rows sO), (lab rows (mixSalt op sO sU) ds).map Prod.snd) := by
  unfold openProver
  rw [streamRun_bind_pure, streamRun_recAns d0 (hlay.exact _ _) ds hds, hlay.log _ _ ds hds]

omit [Nonempty D] [Fintype Salt] [Nonempty Salt] in
/-- The prover's log has the law of the commitment's log. -/
theorem expect_openProver_log (rows : Fin L → Row) (sO sU : Fin L → Salt)
    (h : Log (fun _ : X => D) → ℝ) (l : Log (fun _ : X => D)) :
    expect (fun _ l' => h l') (openProver commit op rows sO sU) l =
      expect (fun _ l' => h l') (commit rows (mixSalt op sO sU)) l := by
  unfold openProver
  rw [expect_bind]
  exact expect_recAns (fun _ l' => h l') _ l

omit [DecidableEq X] [Fintype D] [Nonempty D] [Fintype Salt] [Nonempty Salt] in
theorem queryBound_openProver (hex : ∀ r σ, QueryExact (commit r σ) N) (rows : Fin L → Row)
    (sO sU : Fin L → Salt) : (openProver commit op rows sO sU).QueryBound N :=
  ((queryExact_recAns (hex _ _)).queryBound.bind fun _ => queryBound_pure _ 0).mono le_rfl

/-- The stream world: the stream run of the prover on `rows`, averaged over its salts and the
`N` answers, under the test `G`. -/
noncomputable def streamWorld (d0 : D)
    (commit : (Fin L → Row) → (Fin L → Salt) → OracleComp (fun _ : X => D) Z)
    (op : Fin L → Bool) (N : ℕ) (G : OpenPf D Row Salt L → Log (fun _ : X => D) → ℝ)
    (rows : Fin L → Row) : ℝ :=
  avg fun sO : Fin L → Salt => avg fun sU : Fin L → Salt => avg fun ds : Fin N → D =>
    G (streamRun d0 (openProver commit op rows sO sU) (List.ofFn ds) []).1
      (streamRun d0 (openProver commit op rows sO sU) (List.ofFn ds) []).2

/-- The public world: the proof with the public log only. -/
noncomputable def pubWorld (op : Fin L → Bool) (N : ℕ)
    (lab : (Fin L → Row) → (Fin L → Salt) → List D → List (Bool × Sigma fun _ : X => D))
    (G : OpenPf D Row Salt L → Log (fun _ : X => D) → ℝ) (rows : Fin L → Row) : ℝ :=
  avg fun sO : Fin L → Salt => avg fun ds : Fin N → D =>
    G (List.ofFn ds, openedData op rows sO) (pubLog (lab rows sO (List.ofFn ds)))

omit [DecidableEq X] [Nonempty D] [Nonempty Salt] in
/-- The public world depends on the rows only at the opened leaves. -/
theorem pubWorld_congr (hlay : LabelledStreamLog d0 leafKey op commit N lab)
    (G : OpenPf D Row Salt L → Log (fun _ : X => D) → ℝ) (r r' : Fin L → Row)
    (h : ∀ i, op i = true → r i = r' i) :
    pubWorld op N lab G r = pubWorld op N lab G r' := by
  unfold pubWorld
  have hd : ∀ sO : Fin L → Salt, openedData op r sO = openedData op r' sO := fun sO =>
    funext fun i => by
      unfold openedData
      split_ifs with hi
      · rw [h i hi]
      · rfl
  have hp : ∀ (sO : Fin L → Salt) (ds : List D),
      pubLog (lab r sO ds) = pubLog (lab r' sO ds) := fun sO ds => by
    unfold pubLog
    rw [hlay.pub r r' sO sO ds fun i hi => ⟨h i hi, rfl⟩]
  simp only [hd, hp]

/-- **Swapping the unopened leaves out.** Averaged over the salts of the unopened leaves, the
stream world and the public world differ by at most `(Q2 + N) * (|U| / card Salt)`. -/
theorem abs_streamWorld_sub_pubWorld_le (hlay : LabelledStreamLog d0 leafKey op commit N lab)
    (hinj : ∀ row, Function.Injective (leafKey row))
    (Dis : OpenPf D Row Salt L → OracleComp (fun _ : X => D) Bool) {Q2 : ℕ}
    (hDis : ∀ π, (Dis π).QueryBound Q2) (rows : Fin L → Row) :
    |streamWorld d0 commit op N (fun π P => expect accept (Dis π) P) rows -
        pubWorld op N lab (fun π P => expect accept (Dis π) P) rows| ≤
      ((Q2 : ℝ) + N) * ((unopenedIdx op).length / Fintype.card Salt) := by
  unfold streamWorld pubWorld
  refine abs_avg_sub_le fun sO => ?_
  rw [avg_comm]
  refine abs_avg_sub_le fun ds => ?_
  have hds : (List.ofFn ds).length = N := List.length_ofFn
  simp only [hlay.streamRun_openProver rows sO _ _ hds]
  have hδ : (0 : ℝ) ≤ (unopenedIdx op).length / Fintype.card Salt := by positivity
  let H : (Fin L → Salt) → Log (fun _ : X => D) := fun sU =>
    saltedLeaves (Y := fun _ : X => D) leafKey rows (fun _ _ => d0) (unopenedIdx op) sU
  have hAC : ∀ sU x, x ∉ (H sU).keys →
      ((lab rows (mixSalt op sO sU) (List.ofFn ds)).map Prod.snd).dlookup x =
        (pubLog (lab rows sO (List.ofFn ds))).dlookup x := by
    intro sU x hx
    have hpub : pubLog (lab rows sO (List.ofFn ds)) =
        pubLog (lab rows (mixSalt op sO sU) (List.ofFn ds)) := by
      unfold pubLog
      rw [hlay.pub rows rows (mixSalt op sO sU) sO _ fun i hi => ⟨rfl, by simp [mixSalt, hi]⟩]
    rw [hpub]
    refine dlookup_map_snd_filter _ x fun e he h1 hex => hx ?_
    obtain ⟨i, hi, hk⟩ := hlay.flag _ _ _ e he h1
    rw [mem_keys_saltedLeaves]
    refine ⟨i, ?_, ?_⟩
    · simp [unopenedIdx, hi]
    · rw [← hex, hk]
      simp [mixSalt, hi]
  have hcore := abs_avg_expect_agree_sub_le (g := fun b => if b then (1 : ℝ) else 0)
    (fun b => by split <;> norm_num) (fun b => by split <;> norm_num)
    (fun sU => (lab rows (mixSalt op sO sU) (List.ofFn ds)).map Prod.snd)
    (pubLog (lab rows sO (List.ofFn ds))) H hAC hδ
    (fun x => frac_saltedLeaves_le leafKey hinj rows _ (unopenedIdx op) x)
    (hDis (List.ofFn ds, openedData op rows sO))
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  have hlen : (pubLog (lab rows sO (List.ofFn ds))).length ≤ N := by
    unfold pubLog
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (hlay.length_lab rows sO _ hds).le
  have : ((pubLog (lab rows sO (List.ofFn ds))).length : ℝ) ≤ N := by exact_mod_cast hlen
  linarith

/-- **HVZK of an opening prover.** For a committer with a labelled stream log whose queries are
fresh except with average probability `εfresh`, and a simulator whose opened rows have the law
of the honest ones, the stream simulator meets `HvzkRom` with
`εfresh + 2 * ((Q2 + N) * (|U| / card Salt))`. -/
theorem hvzkRom_openProve {S Wt Rho Rho' : Type*} [Fintype Rho] [Nonempty Rho] [Fintype Rho']
    [Nonempty Rho'] (Rel : S → Wt → Prop) (hlay : LabelledStreamLog d0 leafKey op commit N lab)
    (hinj : ∀ row, Function.Injective (leafKey row)) (rowsOf : S → Wt → Rho → Fin L → Row)
    (simRows : S → Rho' → Fin L → Row) (dummy : Row)
    (hlaw : OpenedRowsLaw Rel op rowsOf simRows) {εfresh : ℝ}
    (hfresh : ∀ rows : Fin L → Row,
      avg (fun σ : Fin L → Salt => prob (fun _ l' => l'.length ≠ N) (commit rows σ) []) ≤
        εfresh)
    (Q2 : ℕ) :
    HvzkRom Rel (openProve commit op rowsOf) (openSim d0 commit op dummy simRows N) Q2
      (εfresh + 2 * (((Q2 : ℝ) + N) * ((unopenedIdx op).length / Fintype.card Salt))) := by
  intro s w hR Dis hDis
  have hG0 : ∀ π P, 0 ≤ expect accept (Dis π) P := fun _ _ => expect_nonneg_of accept_nonneg _ _
  have hG1 : ∀ π P, expect accept (Dis π) P ≤ 1 := fun _ _ => expect_le_one_of accept_le_one _ _
  set B : ℝ := ((Q2 : ℝ) + N) * ((unopenedIdx op).length / Fintype.card Salt) with hB
  -- The honest prover against the stream run, with the freshness loss.
  have h1 : |avg (fun r => expect (fun π P => expect accept (Dis π) P)
        (openProve commit op rowsOf s w r) []) -
      avg (fun ρ => streamWorld d0 commit op N (fun π P => expect accept (Dis π) P)
        (rowsOf s w ρ))| ≤ εfresh := by
    have e : avg (fun ρ => streamWorld d0 commit op N (fun π P => expect accept (Dis π) P)
        (rowsOf s w ρ)) = avg (fun r : Rho × (Fin L → Salt) × (Fin L → Salt) =>
          avg (fun ds : Fin N → D => expect accept
            (Dis (streamRun d0 (openProve commit op rowsOf s w r) (List.ofFn ds) []).1)
            (streamRun d0 (openProve commit op rowsOf s w r) (List.ofFn ds) []).2)) := by
      unfold streamWorld
      rw [avg_prod]
      refine congrArg avg (funext fun ρ => ?_)
      rw [avg_prod]
      exact congrArg avg (funext fun sO => congrArg avg (funext fun sU =>
        congrArg avg (funext fun ds => rfl)))
    rw [e]
    refine (abs_avg_sub_le_avg _ _).trans ?_
    calc _ ≤ avg (fun r : Rho × (Fin L → Salt) × (Fin L → Salt) =>
          prob (fun _ l' => l'.length ≠ N) (openProve commit op rowsOf s w r) []) :=
          avg_mono fun r => by
            have := abs_expect_sub_avg_stream d0 (fun π P => expect accept (Dis π) P)
              hG0 hG1 (openProve commit op rowsOf s w r) N []
              (queryBound_openProver hlay.exact _ _ _)
            simp only [List.length_nil, zero_add] at this
            exact this
      _ = avg (fun ρ => avg (fun sO : Fin L → Salt => avg (fun sU : Fin L → Salt =>
          prob (fun _ l' => l'.length ≠ N) (commit (rowsOf s w ρ) (mixSalt op sO sU)) []))) := by
          rw [avg_prod]
          refine congrArg avg (funext fun ρ => ?_)
          rw [avg_prod]
          refine congrArg avg (funext fun sO => congrArg avg (funext fun sU => ?_))
          unfold prob
          exact expect_openProver_log _ _ _ _ []
      _ = avg (fun ρ => avg (fun σ : Fin L → Salt =>
          prob (fun _ l' => l'.length ≠ N) (commit (rowsOf s w ρ) σ) [])) :=
          congrArg avg (funext fun ρ => avg_mixSalt op (fun σ =>
            prob (fun _ l' => l'.length ≠ N) (commit (rowsOf s w ρ) σ) []))
      _ ≤ εfresh := avg_le_of_le fun ρ => hfresh _
  -- The simulator is the stream world of the masked simulated rows.
  have h3 : avg (fun r' => expect accept (Dis (openSim d0 commit op dummy simRows N s r').1)
        (openSim d0 commit op dummy simRows N s r').2) =
      avg (fun ρ' => streamWorld d0 commit op N (fun π P => expect accept (Dis π) P)
        (maskRows op dummy (simRows s ρ'))) := by
    unfold streamWorld
    rw [avg_prod]
    refine congrArg avg (funext fun ρ' => ?_)
    rw [avg_prod]
    refine congrArg avg (funext fun sO => ?_)
    rw [avg_prod]
    exact congrArg avg (funext fun sU => congrArg avg (funext fun ds => rfl))
  -- The public worlds of the honest and the simulated rows agree.
  have h4 : avg (fun ρ => pubWorld op N lab (fun π P => expect accept (Dis π) P)
        (rowsOf s w ρ)) =
      avg (fun ρ' => pubWorld op N lab (fun π P => expect accept (Dis π) P)
        (maskRows op dummy (simRows s ρ'))) := by
    have ea : ∀ r : Fin L → Row,
        pubWorld op N lab (fun π P => expect accept (Dis π) P) r =
          pubWorld op N lab (fun π P => expect accept (Dis π) P)
            (fun i => (openedRows op r i).getD dummy) :=
      fun r => pubWorld_congr hlay _ _ _ fun i hi => by simp [openedRows, hi]
    have eb : ∀ r : Fin L → Row, (fun i => (openedRows op r i).getD dummy) = maskRows op dummy r :=
      fun r => funext fun i => by
        unfold openedRows maskRows
        split_ifs <;> rfl
    calc avg (fun ρ => pubWorld op N lab (fun π P => expect accept (Dis π) P) (rowsOf s w ρ))
        = avg (fun ρ => (fun o : Fin L → Option Row =>
            pubWorld op N lab (fun π P => expect accept (Dis π) P) (fun i => (o i).getD dummy))
              (openedRows op (rowsOf s w ρ))) := congrArg avg (funext fun ρ => ea _)
      _ = avg (fun ρ' => (fun o : Fin L → Option Row =>
            pubWorld op N lab (fun π P => expect accept (Dis π) P) (fun i => (o i).getD dummy))
              (openedRows op (simRows s ρ'))) := hlaw s w hR (fun o : Fin L → Option Row =>
            pubWorld op N lab (fun π P => expect accept (Dis π) P) (fun i => (o i).getD dummy))
      _ = _ := congrArg avg (funext fun ρ' => by
            show pubWorld op N lab _ (fun i => (openedRows op (simRows s ρ') i).getD dummy) = _
            rw [eb])
  have hA := abs_avg_sub_le (R := Rho) (ε := B) fun ρ =>
    abs_streamWorld_sub_pubWorld_le hlay hinj Dis hDis (rowsOf s w ρ)
  have hB' := abs_avg_sub_le (R := Rho') (ε := B) fun ρ' =>
    abs_streamWorld_sub_pubWorld_le hlay hinj Dis hDis (maskRows op dummy (simRows s ρ'))
  rw [h4] at hA
  rw [abs_sub_comm] at hB'
  rw [h3]
  have t1 := abs_sub_le
    (avg (fun r => expect (fun π P => expect accept (Dis π) P)
      (openProve commit op rowsOf s w r) []))
    (avg (fun ρ => streamWorld d0 commit op N (fun π P => expect accept (Dis π) P)
      (rowsOf s w ρ)))
    (avg (fun ρ' => streamWorld d0 commit op N (fun π P => expect accept (Dis π) P)
      (maskRows op dummy (simRows s ρ'))))
  have t2 := abs_sub_le
    (avg (fun ρ => streamWorld d0 commit op N (fun π P => expect accept (Dis π) P)
      (rowsOf s w ρ)))
    (avg (fun ρ' => pubWorld op N lab (fun π P => expect accept (Dis π) P)
      (maskRows op dummy (simRows s ρ'))))
    (avg (fun ρ' => streamWorld d0 commit op N (fun π P => expect accept (Dis π) P)
      (maskRows op dummy (simRows s ρ'))))
  linarith

omit [Nonempty D] in
theorem HvzkRom.mono {S Wt Pf R R' : Type*} [Fintype R] [Fintype R'] {Rel : S → Wt → Prop}
    {prove : S → Wt → R → OracleComp (fun _ : X => D) Pf}
    {sim : S → R' → Pf × Log (fun _ : X => D)} {Q2 : ℕ} {ε ε' : ℝ}
    (h : HvzkRom Rel prove sim Q2 ε) (hε : ε ≤ ε') : HvzkRom Rel prove sim Q2 ε' :=
  fun s w hR D hD => (h s w hR D hD).trans hε

end Open

/-! ## The salted binary tree -/

section TreeZk

variable {X : Type u} {D : Type v} [DecidableEq X] [Fintype D] [Nonempty D]
  {Row Salt : Type*} [Fintype Salt] [Nonempty Salt]

/-- The salted tree commitment to the rows `r` with the salts `σ`. -/
def treeCommit (leafKey : Row → Salt → X) (nodeKey : D → D → X) (k : ℕ)
    (r : Fin (2 ^ k) → Row) (σ : Fin (2 ^ k) → Salt) : OracleComp (fun _ : X => D) D :=
  commitTree leafKey nodeKey k fun i => (r i, σ i)

/-- The labelled log of the salted tree: the unopened leaves are flagged. -/
def treeLab (d0 : D) (leafKey : Row → Salt → X) (nodeKey : D → D → X) (k : ℕ)
    (op : Fin (2 ^ k) → Bool) (r : Fin (2 ^ k) → Row) (σ : Fin (2 ^ k) → Salt) (ds : List D) :
    List (Bool × Sigma fun _ : X => D) :=
  treeLogF d0 leafKey nodeKey k (fun i => (r i, σ i)) (fun i => !op i) ds

omit [DecidableEq X] [Fintype D] [Nonempty D] [Fintype Salt] [Nonempty Salt] in
/-- The salted tree has a labelled stream log. -/
theorem labelledStreamLog_tree (d0 : D) (leafKey : Row → Salt → X) (nodeKey : D → D → X)
    (k : ℕ) (op : Fin (2 ^ k) → Bool) :
    LabelledStreamLog d0 leafKey op (treeCommit leafKey nodeKey k) (2 ^ (k + 1) - 1)
      (treeLab d0 leafKey nodeKey k op) where
  exact _ _ := queryExact_commitTree leafKey nodeKey k _
  log r σ ds _ := by
    rw [treeCommit, streamRun_commitTree d0 leafKey nodeKey k _ (fun i => !op i) ds [],
      List.nil_append]
    rfl
  flag r σ ds e he h1 := by
    obtain ⟨i, hi, hk⟩ := flag_treeLogF d0 leafKey nodeKey k _ _ ds e he h1
    exact ⟨i, by simpa using hi, hk⟩
  pub r r' σ σ' ds h := filter_treeLogF_congr d0 leafKey nodeKey k _ _ _ ds fun i hi => by
    have hi' : op i = true := by simpa using hi
    obtain ⟨h1, h2⟩ := h i hi'
    simp [h1, h2]

/-- The honest prover of the salted tree: commit to the rows, open the leaves `op`. -/
def proveTree {S Wt Rho : Type*} (leafKey : Row → Salt → X) (nodeKey : D → D → X) (k : ℕ)
    (op : Fin (2 ^ k) → Bool) (rowsOf : S → Wt → Rho → Fin (2 ^ k) → Row) :
    S → Wt → Rho × (Fin (2 ^ k) → Salt) × (Fin (2 ^ k) → Salt) →
      OracleComp (fun _ : X => D) (OpenPf D Row Salt (2 ^ k)) :=
  openProve (treeCommit leafKey nodeKey k) op rowsOf

/-- The simulator of the salted tree: the stream run of the tree on the simulated opened rows
and dummy unopened rows. -/
def fsSimTree {S Rho' : Type*} (d0 : D) (leafKey : Row → Salt → X) (nodeKey : D → D → X)
    (k : ℕ) (op : Fin (2 ^ k) → Bool) (dummy : Row)
    (simRows : S → Rho' → Fin (2 ^ k) → Row) :
    S → Rho' × (Fin (2 ^ k) → Salt) × (Fin (2 ^ k) → Salt) × (Fin (2 ^ (k + 1) - 1) → D) →
      OpenPf D Row Salt (2 ^ k) × Log (fun _ : X => D) :=
  openSim d0 (treeCommit leafKey nodeKey k) op dummy simRows (2 ^ (k + 1) - 1)

/-- **HVZK of the salted Merkle tree with openings.** With leaf keys injective in the salt and
node keys injective, and the opened rows of the simulator distributed as the honest ones, the
stream simulator meets `HvzkRom` with loss
`εfresh + 2 * ((Q2 + 2 ^ (k + 1)) * (|U| / card Salt))`, where
`εfresh = 2 ^ k * 2 ^ (k + 1) / card Salt + 2 ^ (k + 1) * 2 ^ (k + 1) / card D` is the
freshness loss of the commitment from the empty log. -/
theorem hvzkRom_proveTree {S Wt Rho Rho' : Type*} [Fintype Rho] [Nonempty Rho] [Fintype Rho']
    [Nonempty Rho'] (Rel : S → Wt → Prop) (d0 : D) (leafKey : Row → Salt → X)
    (nodeKey : D → D → X) (hinj : ∀ row, Function.Injective (leafKey row))
    (hnode : ∀ a b a' b', nodeKey a b = nodeKey a' b' → a = a' ∧ b = b') (k : ℕ)
    (op : Fin (2 ^ k) → Bool) (rowsOf : S → Wt → Rho → Fin (2 ^ k) → Row)
    (simRows : S → Rho' → Fin (2 ^ k) → Row) (dummy : Row)
    (hlaw : OpenedRowsLaw Rel op rowsOf simRows) (Q2 : ℕ) :
    HvzkRom Rel (proveTree leafKey nodeKey k op rowsOf)
      (fsSimTree d0 leafKey nodeKey k op dummy simRows) Q2
      ((2 ^ k * 2 ^ (k + 1) : ℝ) / Fintype.card Salt +
          (2 ^ (k + 1) * 2 ^ (k + 1) : ℝ) / Fintype.card D +
        2 * (((Q2 : ℝ) + 2 ^ (k + 1)) * ((unopenedIdx op).length / Fintype.card Salt))) := by
  have hfresh : ∀ rows : Fin (2 ^ k) → Row,
      avg (fun σ : Fin (2 ^ k) → Salt => prob (fun _ l' => l'.length ≠ 2 ^ (k + 1) - 1)
        (treeCommit leafKey nodeKey k rows σ) []) ≤
      (2 ^ k * 2 ^ (k + 1) : ℝ) / Fintype.card Salt +
        (2 ^ (k + 1) * 2 ^ (k + 1) : ℝ) / Fintype.card D := fun rows => by
    have := saltedTreeFreshness leafKey nodeKey hinj hnode k 0 rows [] le_rfl
    simp only [List.length_nil, zero_add, Nat.cast_zero] at this
    exact this
  refine HvzkRom.mono (hvzkRom_openProve Rel (labelledStreamLog_tree d0 leafKey nodeKey k op)
    hinj rowsOf simRows dummy hlaw hfresh Q2) ?_
  have hN : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    have : 2 ^ (k + 1) - 1 ≤ 2 ^ (k + 1) := Nat.sub_le _ _
    exact_mod_cast this
  have hδ : (0 : ℝ) ≤ (unopenedIdx op).length / Fintype.card Salt := by positivity
  gcongr

end TreeZk

end Cryptix.CertiFRI.Oracle
