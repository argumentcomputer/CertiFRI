import CryptixProofs.CertiFRI.Theory.Oracle.SaltedTreeZk
import CryptixProofs.CertiFRI.Merkle.Tree
import CryptixProofs.CertiFRI.Exec.Stark.HidingMmcs

/-!
# HVZK of Plonky3's salted mixed-height Merkle commitment

`hvzkRom_openProve` of `Theory/Oracle/SaltedTreeZk.lean`, instantiated for the commitment of
`hidingMmcs (prunedMmcs H)`: the Merkle tree of `Cryptix.CertiFRI.Merkle` over the matrices of a batch
(entries `Sum.inl`) followed by one salt matrix of width one per height group, tallest first
(`saltedMs`). Since `Merkle.Tree.groupAt` concatenates the rows of one height in batch order, a
leaf of the tallest group, and the injection at every shorter height, hashes the rows of the
matrices of that height followed by one salt.

## The tree as an oracle computation

Node `j` of the layer with `2 ^ h` nodes, `d` layers below the leaves (`mmcsNodeG`):

* `d = 0`: the query `lk h j` (the salted hash input of row `j` of the group of height `h`);
* `d + 1`: both children (`pairG`), the compression `nk a b` of their digests `a, b`, and, if a
  matrix has log-height `h` (`has h`), the hash `s` of the query `lk h j` and the compression
  `nk c s` of the previous digest `c` with it (`injG`), as in `Merkle.Tree.injectAt`.

The salted hash input of node `(h, j)` is indexed by `pos h j : Fin L`; the committer
`mmcsCommit leafKey nodeKey has top pos` takes rows and salts indexed by `Fin L`. The positions
read by a subtree are `Reads`.

## Main results

* `run_mmcsCommit`: against a fixed oracle `f`, the committer computes `Merkle.root` of the
  salted matrices `saltedMs ms tape` for the hasher `keyHasher f rowKey nodeKey`, with salt tape
  `tape h j = σ (pos h j)`, when the row at `pos x` is the group row of `ms` at `x` for every read
  node `x`. With `rowKey row = sep.leafInput (enc row)` and `nodeKey = sep.nodeInput` the hasher
  is `saltedHasherOf sep enc f` of `Exec/Zk/HidingProverMmcs.lean`, and `saltedMs` is its
  `saltedMats` (both by `rfl`).
* `queryExact_mmcsCommit`: exactly `mmcsQ has top 0` queries, with `mmcsQ = mmcsLs + mmcsNn`
  (`mmcsQ_eq`): `mmcsLs` salted hash inputs (one per leaf, one per injected node) and `mmcsNn`
  compressions (one per inner node, one more per injected node).
* `labelledStreamLog_mmcs`: the `LabelledStreamLog` instance, the entries of unopened salted
  inputs flagged. The log is that of a tagged computation (`mmcsTagged`) with the tags erased
  (`mapKey`); the `pub` field follows from `SimT`, a relation between tagged computations that
  agree on the keys of their unflagged queries.
* `avg_prob_notFresh_mmcs`: **freshness.** From a log with `l.length + mmcsQ ≤ M`, the queries
  of a subtree are all fresh except with probability
  `mmcsLs * (M / card Salt) + mmcsNn * (M / card D)`, averaged over the salts, if `pos` is
  injective on the nodes the subtree reads. Each salted query hits a present key with probability
  at most `M / card Salt` (its salt is uniform and read by nothing before it, `avg_expect_mix_le`);
  each compression `nk a b` and each injected compression `nk c s` hits one with probability at
  most `M / card D` (`prob_nodeHit_le`: the digest `a`, resp. `c`, is a fresh uniform answer that
  the queries after it do not read).
* `hvzkRom_mmcs`: `HvzkRom` for every `pos` injective on the read nodes, with loss
  `mmcsLs * (N / card Salt) + mmcsNn * (N / card D) + 2 * ((Q2 + N) * (|U| / card Salt))`,
  `N = mmcsQ has top 0`.
* `hvzkRom_hidingMmcs`: the same for the layout of a batch of dimensions `dims`
  (`has = Merkle.hasHeight dims`, `top = Merkle.maxLogHeight dims`), with the salted leaf key
  `saltedKey rowKey` and the canonical positions `mmcsPos` (the salted inputs numbered by height,
  `mmcsSize` of them).
-/

namespace Cryptix.CertiFRI.Oracle

open OracleComp Program
open Cryptix.CertiFRI
open Cryptix.CertiFRI.Stark (saltGroups)

universe u v w w'

/-! ## Relabelling queries -/

section MapKey

variable {K K' : Type u} {D : Type v} {Z : Type w} {W : Type w'}

/-- Replace every query key `x` by `φ x`. -/
def mapKey (φ : K → K') : OracleComp (fun _ : K => D) Z → OracleComp (fun _ : K' => D) Z
  | .pure a => .pure a
  | .queryBind x k => .queryBind (φ x) fun y => mapKey φ (k y)

theorem mapKey_bind (φ : K → K') (c : OracleComp (fun _ : K => D) Z)
    (g : Z → OracleComp (fun _ : K => D) W) :
    mapKey φ (c.bind g) = (mapKey φ c).bind fun a => mapKey φ (g a) := by
  induction c with
  | pure a => rfl
  | queryBind x k ih => simp only [OracleComp.queryBind_bind, mapKey, ih]

/-- A stream run of the relabelled computation is the relabelled stream run. -/
theorem streamRun_mapKey (d0 : D) (φ : K → K') (c : OracleComp (fun _ : K => D) Z) :
    ∀ (ds : List D) (l : Log (fun _ : K => D)),
      streamRun d0 (mapKey φ c) ds (l.map fun e => ⟨φ e.1, e.2⟩) =
        ((streamRun d0 c ds l).1, (streamRun d0 c ds l).2.map fun e => ⟨φ e.1, e.2⟩) := by
  induction c with
  | pure a => intro ds l; rfl
  | queryBind x k ih =>
    intro ds l
    have h := ih (ds.headD d0) ds.tail (l ++ [⟨x, ds.headD d0⟩])
    rw [List.map_append] at h
    exact h

end MapKey

/-! ## Computations whose queries satisfy a predicate -/

section AllQ

variable {K : Type u} {D : Type v} {Z : Type w} {W : Type w'}

/-- Every query key of `c`, on every path, satisfies `P`. -/
def AllQ (P : K → Prop) : OracleComp (fun _ : K => D) Z → Prop
  | .pure _ => True
  | .queryBind x k => P x ∧ ∀ y, AllQ P (k y)

theorem allQ_queryBind {P : K → Prop} {x : K} {k : D → OracleComp (fun _ : K => D) Z} :
    AllQ P (.queryBind x k) ↔ P x ∧ ∀ y, AllQ P (k y) := Iff.rfl

theorem AllQ.bind {P : K → Prop} {c : OracleComp (fun _ : K => D) Z}
    {g : Z → OracleComp (fun _ : K => D) W} (hc : AllQ P c) (hg : ∀ a, AllQ P (g a)) :
    AllQ P (c.bind g) := by
  induction c with
  | pure a => exact hg a
  | queryBind x k ih =>
    exact allQ_queryBind.mpr ⟨(allQ_queryBind.mp hc).1, fun y => ih y ((allQ_queryBind.mp hc).2 y)⟩

theorem allQ_query {P : K → Prop} {x : K} (hx : P x) :
    AllQ P (OracleComp.query x : OracleComp (fun _ : K => D) D) :=
  allQ_queryBind.mpr ⟨hx, fun _ => trivial⟩

/-- A stream run of a computation whose keys satisfy `P` appends only entries with such keys. -/
theorem mem_streamRun_of_allQ (d0 : D) {P : K → Prop}
    {c : OracleComp (fun _ : K => D) Z} (hc : AllQ P c) :
    ∀ (ds : List D) (l : Log (fun _ : K => D)), ∀ e ∈ (streamRun d0 c ds l).2, e ∈ l ∨ P e.1 := by
  induction c with
  | pure a => intro ds l e he; exact Or.inl he
  | queryBind x k ih =>
    intro ds l e he
    have hc' := allQ_queryBind.mp hc
    have he' : e ∈ (streamRun d0 (k (ds.headD d0)) ds.tail
        (l ++ [(⟨x, ds.headD d0⟩ : Sigma fun _ : K => D)])).2 := he
    rcases ih (ds.headD d0) (hc'.2 _) ds.tail _ e he' with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · rw [List.mem_singleton] at h
        subst h
        exact Or.inr hc'.1
    · exact Or.inr h

end AllQ

/-! ## Tagged computations that agree on their unflagged queries -/

section SimT

variable {X : Type u} {D : Type v} {Z : Type w} {W : Type w'}

/-- Two tagged computations of the same shape whose queries carry the same tags, and the same keys
when the tag is `false`. -/
def SimT : OracleComp (fun _ : Bool × X => D) Z → OracleComp (fun _ : Bool × X => D) Z → Prop
  | .pure a, .pure a' => a = a'
  | .queryBind x k, .queryBind x' k' => x.1 = x'.1 ∧ (x.1 = false → x = x') ∧ ∀ y, SimT (k y) (k' y)
  | _, _ => False

theorem simT_queryBind {x x' : Bool × X} {k k' : D → OracleComp (fun _ : Bool × X => D) Z} :
    SimT (.queryBind x k) (.queryBind x' k') ↔
      x.1 = x'.1 ∧ (x.1 = false → x = x') ∧ ∀ y, SimT (k y) (k' y) := Iff.rfl

theorem SimT.bind {c c' : OracleComp (fun _ : Bool × X => D) Z}
    {g g' : Z → OracleComp (fun _ : Bool × X => D) W} (hc : SimT c c')
    (hg : ∀ a, SimT (g a) (g' a)) : SimT (c.bind g) (c'.bind g') := by
  induction c generalizing c' with
  | pure a =>
    cases c' with
    | pure a' =>
      obtain rfl : a = a' := hc
      exact hg a
    | queryBind _ _ => exact (hc : False).elim
  | queryBind x k ih =>
    cases c' with
    | pure _ => exact (hc : False).elim
    | queryBind x' k' =>
      obtain ⟨h1, h2, h3⟩ := simT_queryBind.mp hc
      exact simT_queryBind.mpr ⟨h1, h2, fun y => ih y (h3 y)⟩

theorem simT_query {x x' : Bool × X} (h1 : x.1 = x'.1) (h2 : x.1 = false → x = x') :
    SimT (OracleComp.query x : OracleComp (fun _ : Bool × X => D) D) (OracleComp.query x') :=
  simT_queryBind.mpr ⟨h1, h2, fun _ => rfl⟩

theorem simT_pure (a : Z) : SimT (.pure a : OracleComp (fun _ : Bool × X => D) Z) (.pure a) := rfl

/-- Stream runs of two tagged computations that agree on their unflagged queries leave the same
unflagged entries. -/
theorem filter_streamRun_simT (d0 : D) :
    ∀ (c c' : OracleComp (fun _ : Bool × X => D) Z), SimT c c' → ∀ ds : List D,
      (streamRun d0 c ds []).2.filter (fun e => !e.1.1) =
        (streamRun d0 c' ds []).2.filter (fun e => !e.1.1)
  | .pure _, .pure _, _, _ => rfl
  | .pure _, .queryBind _ _, h, _ => (h : False).elim
  | .queryBind _ _, .pure _, h, _ => (h : False).elim
  | .queryBind x k, .queryBind x' k', h, ds => by
    obtain ⟨h1, h2, h3⟩ := simT_queryBind.mp h
    have e : ∀ (x : Bool × X) (k : D → OracleComp (fun _ : Bool × X => D) Z),
        (streamRun d0 (.queryBind x k) ds []).2 =
          [⟨x, ds.headD d0⟩] ++ (streamRun d0 (k (ds.headD d0)) ds.tail []).2 := fun x k => by
      show (streamRun d0 (k (ds.headD d0)) ds.tail ([] ++ [⟨x, ds.headD d0⟩])).2 = _
      rw [streamRun_log]
      simp
    rw [e x k, e x' k', List.filter_append, List.filter_append,
      filter_streamRun_simT d0 (k _) (k' _) (h3 _) ds.tail]
    congr 1
    cases hb : x.1
    · rw [h2 hb]
    · simp [hb, ← h1]

end SimT

/-! ## The mixed-height tree as an oracle computation -/

section Node

variable {K : Type u} {D : Type v} (has : ℕ → Bool) (lk : ℕ → ℕ → K) (nk : D → D → K)

/-- The injection at node `j` of the layer of height `h` into the digest `c`: if a matrix has
log-height `h`, the hash `s` of the salted input `lk h j`, then the compression `nk c s`. -/
def injG (h j : ℕ) (c : D) : OracleComp (fun _ : K => D) D :=
  if has h then (OracleComp.query (lk h j)).bind fun s => OracleComp.query (nk c s)
  else .pure c

/-- **Node `j` of the layer with `2 ^ h` nodes, `d` layers below the leaves**, in the query order
of `Merkle.Tree.nodeFrom`: left child, right child, their compression, the injection. -/
def mmcsNodeG : ℕ → ℕ → ℕ → OracleComp (fun _ : K => D) D
  | 0, h, j => OracleComp.query (lk h j)
  | d + 1, h, j =>
    ((mmcsNodeG d (h + 1) (2 * j)).bind fun a => (mmcsNodeG d (h + 1) (2 * j + 1)).bind
      fun b => OracleComp.pure (a, b)).bind fun z =>
        (OracleComp.query (nk z.1 z.2)).bind fun c => injG has lk nk h j c

/-- The two children of a node. -/
def pairG (d h j : ℕ) : OracleComp (fun _ : K => D) (D × D) :=
  (mmcsNodeG has lk nk d (h + 1) (2 * j)).bind fun a =>
    (mmcsNodeG has lk nk d (h + 1) (2 * j + 1)).bind fun b => OracleComp.pure (a, b)

theorem mmcsNodeG_succ (d h j : ℕ) :
    mmcsNodeG has lk nk (d + 1) h j = (pairG has lk nk d h j).bind fun z =>
      (OracleComp.query (nk z.1 z.2)).bind fun c => injG has lk nk h j c := rfl

theorem mmcsNodeG_succ_false {d h : ℕ} (j : ℕ) (hh : has h = false) :
    mmcsNodeG has lk nk (d + 1) h j =
      (pairG has lk nk d h j).bind fun z => OracleComp.query (nk z.1 z.2) := by
  rw [mmcsNodeG_succ]
  congr 1
  funext z
  simp only [injG, hh, Bool.false_eq_true, ↓reduceIte]
  exact OracleComp.bind_pure _

theorem mmcsNodeG_succ_true {d h : ℕ} (j : ℕ) (hh : has h = true) :
    mmcsNodeG has lk nk (d + 1) h j =
      (((pairG has lk nk d h j).bind fun z => OracleComp.query (nk z.1 z.2)).bind fun c =>
        (OracleComp.query (lk h j)).bind fun s => OracleComp.pure (c, s)).bind fun cs =>
          OracleComp.query (nk cs.1 cs.2) := by
  rw [mmcsNodeG_succ]
  simp only [injG, hh, ↓reduceIte, OracleComp.bind_assoc,
    OracleComp.pure_bind]

/-- The number of queries of a subtree `d` layers deep whose top layer has height `h`. -/
def mmcsQ : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, h => 2 * mmcsQ d (h + 1) + 1 + (if has h then 2 else 0)

/-- The number of salted hash inputs of a subtree: its leaves and its injected nodes. -/
def mmcsLs : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, h => 2 * mmcsLs d (h + 1) + (if has h then 1 else 0)

/-- The number of compressions of a subtree: one per inner node, one more per injected node. -/
def mmcsNn : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, h => 2 * mmcsNn d (h + 1) + 1 + (if has h then 1 else 0)

theorem mmcsQ_eq : ∀ d h, mmcsQ has d h = mmcsLs has d h + mmcsNn has d h
  | 0, _ => rfl
  | d + 1, h => by
    simp only [mmcsQ, mmcsLs, mmcsNn, mmcsQ_eq d (h + 1)]
    cases has h <;> simp <;> omega

theorem one_le_mmcsQ : ∀ d h, 1 ≤ mmcsQ has d h
  | 0, _ => le_rfl
  | d + 1, h => by simp only [mmcsQ]; omega

theorem queryExact_injG (h j : ℕ) (c : D) :
    QueryExact (injG has lk nk h j c) (if has h then 2 else 0) := by
  cases hh : has h
  · simp only [injG, hh, Bool.false_eq_true, ↓reduceIte]
    exact rfl
  · simp only [injG, hh, ↓reduceIte]
    have := QueryExact.bind (queryExact_query (Y := fun _ : K => D) (lk h j))
      fun s => queryExact_query (Y := fun _ : K => D) (nk c s)
    exact this

theorem queryExact_pairG {d : ℕ}
    (hq : ∀ h j, QueryExact (mmcsNodeG has lk nk d h j) (mmcsQ has d h)) (h j : ℕ) :
    QueryExact (pairG has lk nk d h j) (mmcsQ has d (h + 1) + mmcsQ has d (h + 1)) :=
  (hq (h + 1) (2 * j)).bind fun a => (hq (h + 1) (2 * j + 1)).bind
    (g := fun b => (OracleComp.pure (a, b) : OracleComp (fun _ : K => D) (D × D))) (m := 0)
    fun _ => rfl

/-- **The exact query count** of a subtree. -/
theorem queryExact_mmcsNodeG : ∀ d h j, QueryExact (mmcsNodeG has lk nk d h j) (mmcsQ has d h)
  | 0, h, j => queryExact_query _
  | d + 1, h, j => by
    have hp := queryExact_pairG has lk nk (queryExact_mmcsNodeG d) h j
    have hq := hp.bind fun z => (queryExact_query (Y := fun _ : K => D) (nk z.1 z.2)).bind
      fun c => queryExact_injG has lk nk h j c
    have e : mmcsQ has d (h + 1) + mmcsQ has d (h + 1) + (1 + (if has h then 2 else 0)) =
        mmcsQ has (d + 1) h := by
      simp only [mmcsQ]
      omega
    rw [← e, mmcsNodeG_succ]
    exact hq

/-- **The last query of a node**: every node is a computation followed by one query. -/
theorem mmcsNodeG_last [Nonempty D] : ∀ d h j, ∃ (cL0 : OracleComp (fun _ : K => D) (D × D))
    (rk : D × D → K), QueryExact cL0 (mmcsQ has d h - 1) ∧
      mmcsNodeG has lk nk d h j = cL0.bind fun z => OracleComp.query (rk z)
  | 0, h, j => ⟨.pure (Classical.arbitrary D, Classical.arbitrary D), fun _ => lk h j,
      show mmcsQ has 0 h - 1 = 0 from rfl, rfl⟩
  | d + 1, h, j => by
    have hp := queryExact_pairG has lk nk (queryExact_mmcsNodeG has lk nk d) h j
    cases hh : has h
    · refine ⟨pairG has lk nk d h j, fun z => nk z.1 z.2, ?_, mmcsNodeG_succ_false has lk nk j hh⟩
      have e : mmcsQ has d (h + 1) + mmcsQ has d (h + 1) = mmcsQ has (d + 1) h - 1 := by
        simp only [mmcsQ, hh, Bool.false_eq_true, ↓reduceIte]
        omega
      rw [← e]
      exact hp
    · refine ⟨((pairG has lk nk d h j).bind fun z => OracleComp.query (nk z.1 z.2)).bind fun c =>
        (OracleComp.query (lk h j)).bind fun s => OracleComp.pure (c, s), fun z => nk z.1 z.2, ?_,
        mmcsNodeG_succ_true has lk nk j hh⟩
      have hq := (hp.bind fun z => queryExact_query (Y := fun _ : K => D) (nk z.1 z.2)).bind
        fun c => (queryExact_query (Y := fun _ : K => D) (lk h j)).bind
          (g := fun s => (OracleComp.pure (c, s) : OracleComp (fun _ : K => D) (D × D)))
          (m := 0) fun _ => rfl
      have e : mmcsQ has d (h + 1) + mmcsQ has d (h + 1) + 1 + (1 + 0) =
          mmcsQ has (d + 1) h - 1 := by
        simp only [mmcsQ, hh, ↓reduceIte]
        omega
      rw [← e]
      exact hq

/-- The nodes `(h', j')` whose salted inputs a subtree reads. -/
def Reads : ℕ → ℕ → ℕ → ℕ × ℕ → Prop
  | 0, h, j, x => x = (h, j)
  | d + 1, h, j, x =>
    Reads d (h + 1) (2 * j) x ∨ Reads d (h + 1) (2 * j + 1) x ∨ (has h = true ∧ x = (h, j))

theorem reads_succ {d h j : ℕ} {x : ℕ × ℕ} :
    Reads has (d + 1) h j x ↔
      Reads has d (h + 1) (2 * j) x ∨ Reads has d (h + 1) (2 * j + 1) x ∨
        (has h = true ∧ x = (h, j)) := Iff.rfl

/-- A node read by a subtree lies in it, and is a leaf or injected. -/
theorem reads_bounds : ∀ {d h j : ℕ} {x : ℕ × ℕ}, Reads has d h j x →
    h ≤ x.1 ∧ x.1 ≤ h + d ∧ x.2 / 2 ^ (x.1 - h) = j ∧ (has x.1 = true ∨ x.1 = h + d)
  | 0, h, j, x, hx => by
    obtain rfl : x = (h, j) := hx
    simp
  | d + 1, h, j, x, hx => by
    rcases (reads_succ has).mp hx with hx | hx | ⟨hh, rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := reads_bounds hx
      refine ⟨by omega, by omega, ?_, h4.imp id fun e => by omega⟩
      have e : x.1 - h = (x.1 - (h + 1)) + 1 := by omega
      rw [e, pow_succ, ← Nat.div_div_eq_div_mul, h3]
      omega
    · obtain ⟨h1, h2, h3, h4⟩ := reads_bounds hx
      refine ⟨by omega, by omega, ?_, h4.imp id fun e => by omega⟩
      have e : x.1 - h = (x.1 - (h + 1)) + 1 := by omega
      rw [e, pow_succ, ← Nat.div_div_eq_div_mul, h3]
      omega
    · simp [hh]

theorem reads_left_right {d h j : ℕ} {x : ℕ × ℕ} (h1 : Reads has d (h + 1) (2 * j) x)
    (h2 : Reads has d (h + 1) (2 * j + 1) x) : False := by
  have e1 := (reads_bounds has h1).2.2.1
  have e2 := (reads_bounds has h2).2.2.1
  rw [e1] at e2
  omega

theorem reads_child_ne {d h j j' : ℕ} {x : ℕ × ℕ} (hx : Reads has d (h + 1) j' x) :
    x ≠ (h, j) := by
  rintro rfl
  have := (reads_bounds has hx).1
  simp at this

/-- A subtree depends on the salted inputs only at the nodes it reads. -/
theorem mmcsNodeG_congr {lk lk' : ℕ → ℕ → K} : ∀ d h j,
    (∀ x, Reads has d h j x → lk x.1 x.2 = lk' x.1 x.2) →
      mmcsNodeG has lk nk d h j = mmcsNodeG has lk' nk d h j
  | 0, h, j, H => by
    show (OracleComp.query (lk h j) : OracleComp (fun _ : K => D) D) =
      OracleComp.query (lk' h j)
    rw [(H (h, j) rfl : lk h j = lk' h j)]
  | d + 1, h, j, H => by
    have h1 := mmcsNodeG_congr d (h + 1) (2 * j) fun x hx => H x (Or.inl hx)
    have h2 := mmcsNodeG_congr d (h + 1) (2 * j + 1) fun x hx => H x (Or.inr (Or.inl hx))
    have h3 : ∀ c, injG has lk nk h j c = injG has lk' nk h j c := fun c => by
      cases hh : has h
      · simp only [injG, hh, Bool.false_eq_true, ↓reduceIte]
      · simp only [injG, hh, ↓reduceIte]
        rw [(H (h, j) (Or.inr (Or.inr ⟨hh, rfl⟩)) : lk h j = lk' h j)]
    simp only [mmcsNodeG_succ, pairG, h1, h2, h3]

/-- The tree with relabelled keys is the relabelled tree. -/
theorem mapKey_mmcsNodeG {K' : Type u} (φ : K → K') : ∀ d h j,
    mapKey φ (mmcsNodeG has lk nk d h j) =
      mmcsNodeG has (fun h j => φ (lk h j)) (fun a b => φ (nk a b)) d h j
  | 0, _, _ => rfl
  | d + 1, h, j => by
    have hi : ∀ c, mapKey φ (injG has lk nk h j c) =
        injG has (fun h j => φ (lk h j)) (fun a b => φ (nk a b)) h j c := fun c => by
      cases hh : has h
      · simp only [injG, hh, Bool.false_eq_true, ↓reduceIte]
        rfl
      · simp only [injG, hh, ↓reduceIte, mapKey_bind]
        rfl
    simp only [mmcsNodeG_succ, pairG, mapKey_bind, mapKey_mmcsNodeG φ d, hi]
    rfl

/-- Every query of the tree is a salted input or a compression. -/
theorem allQ_mmcsNodeG {P : K → Prop} (hlk : ∀ h j, P (lk h j)) (hnk : ∀ a b, P (nk a b)) :
    ∀ d h j, AllQ P (mmcsNodeG has lk nk d h j)
  | 0, h, j => allQ_query (hlk h j)
  | d + 1, h, j => by
    rw [mmcsNodeG_succ]
    refine AllQ.bind ((allQ_mmcsNodeG hlk hnk d _ _).bind fun a =>
      (allQ_mmcsNodeG hlk hnk d _ _).bind fun b => trivial) fun z =>
        (allQ_query (hnk _ _)).bind fun c => ?_
    cases hh : has h
    · simp only [injG, hh, Bool.false_eq_true, ↓reduceIte]
      trivial
    · simp only [injG, hh, ↓reduceIte]
      exact (allQ_query (hlk h j)).bind fun s => allQ_query (hnk c s)

end Node

section NodeSim

variable {X : Type u} {D : Type v} (has : ℕ → Bool)

/-- Two tagged trees whose salted inputs carry the same tags, and the same keys when untagged,
agree on their unflagged queries. -/
theorem simT_mmcsNodeG {lk lk' : ℕ → ℕ → Bool × X} (nk : D → D → Bool × X)
    (hlk : ∀ h j, (lk h j).1 = (lk' h j).1 ∧ ((lk h j).1 = false → lk h j = lk' h j)) :
    ∀ d h j, SimT (mmcsNodeG has lk nk d h j) (mmcsNodeG has lk' nk d h j)
  | 0, h, j => simT_query (hlk h j).1 (hlk h j).2
  | d + 1, h, j => by
    rw [mmcsNodeG_succ, mmcsNodeG_succ]
    refine SimT.bind ((simT_mmcsNodeG nk hlk d _ _).bind fun a =>
      (simT_mmcsNodeG nk hlk d _ _).bind fun b => simT_pure _) fun z =>
        (simT_query rfl fun _ => rfl).bind fun c => ?_
    cases hh : has h
    · simp only [injG, hh, Bool.false_eq_true, ↓reduceIte]
      exact simT_pure _
    · simp only [injG, hh, ↓reduceIte]
      exact (simT_query (hlk h j).1 (hlk h j).2).bind fun s => simT_query rfl fun _ => rfl

end NodeSim

/-! ## The committer and its labelled stream log -/

section Commit

variable {X : Type u} {D : Type v} {Row Salt : Type*} {L : ℕ}

/-- The salted hash inputs of the rows `r` with the salts `σ`, node `(h, j)` at `pos h j`. -/
def mmcsLk (leafKey : Row → Salt → X) (pos : ℕ → ℕ → Fin L) (r : Fin L → Row)
    (σ : Fin L → Salt) : ℕ → ℕ → X :=
  fun h j => leafKey (r (pos h j)) (σ (pos h j))

/-- **The salted mixed-height commitment** to the rows `r` with the salts `σ`. -/
def mmcsCommit (leafKey : Row → Salt → X) (nodeKey : D → D → X) (has : ℕ → Bool) (top : ℕ)
    (pos : ℕ → ℕ → Fin L) (r : Fin L → Row) (σ : Fin L → Salt) : OracleComp (fun _ : X => D) D :=
  mmcsNodeG has (mmcsLk leafKey pos r σ) nodeKey top 0 0

/-- The commitment with every query tagged: salted inputs of unopened positions by `true`. -/
def mmcsTagged (leafKey : Row → Salt → X) (nodeKey : D → D → X) (has : ℕ → Bool) (top : ℕ)
    (pos : ℕ → ℕ → Fin L) (op : Fin L → Bool) (r : Fin L → Row) (σ : Fin L → Salt) :
    OracleComp (fun _ : Bool × X => D) D :=
  mmcsNodeG has (fun h j => (!op (pos h j), mmcsLk leafKey pos r σ h j))
    (fun a b => (false, nodeKey a b)) top 0 0

/-- **The labelled stream log** of the commitment: the stream log of the tagged commitment. -/
def mmcsLab (d0 : D) (leafKey : Row → Salt → X) (nodeKey : D → D → X) (has : ℕ → Bool)
    (top : ℕ) (pos : ℕ → ℕ → Fin L) (op : Fin L → Bool) (r : Fin L → Row) (σ : Fin L → Salt)
    (ds : List D) : List (Bool × Sigma fun _ : X => D) :=
  (streamRun d0 (mmcsTagged leafKey nodeKey has top pos op r σ) ds []).2.map
    fun e => (e.1.1, ⟨e.1.2, e.2⟩)

/-- **The exact query count** of the commitment. -/
theorem queryExact_mmcsCommit (leafKey : Row → Salt → X) (nodeKey : D → D → X)
    (has : ℕ → Bool) (top : ℕ) (pos : ℕ → ℕ → Fin L) (r : Fin L → Row) (σ : Fin L → Salt) :
    QueryExact (mmcsCommit leafKey nodeKey has top pos r σ) (mmcsQ has top 0) :=
  queryExact_mmcsNodeG has _ nodeKey top 0 0

/-- **The commitment has a labelled stream log**, the unopened salted inputs flagged. -/
theorem labelledStreamLog_mmcs (d0 : D) (leafKey : Row → Salt → X) (nodeKey : D → D → X)
    (has : ℕ → Bool) (top : ℕ) (pos : ℕ → ℕ → Fin L) (op : Fin L → Bool) :
    LabelledStreamLog d0 leafKey op (mmcsCommit leafKey nodeKey has top pos) (mmcsQ has top 0)
      (mmcsLab d0 leafKey nodeKey has top pos op) where
  exact r σ := queryExact_mmcsCommit leafKey nodeKey has top pos r σ
  log r σ ds _ := by
    have e : mmcsCommit leafKey nodeKey has top pos r σ =
        mapKey Prod.snd (mmcsTagged leafKey nodeKey has top pos op r σ) :=
      (mapKey_mmcsNodeG has (fun h j => (!op (pos h j), mmcsLk leafKey pos r σ h j))
        (fun a b => (false, nodeKey a b)) Prod.snd top 0 0).symm
    have h := streamRun_mapKey d0 Prod.snd (mmcsTagged leafKey nodeKey has top pos op r σ) ds []
    rw [e]
    simp only [List.map_nil] at h
    rw [h, mmcsLab, List.map_map]
    try rfl
  flag r σ ds e he h1 := by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    have hall : AllQ (fun x : Bool × X => x.1 = true → ∃ i, op i = false ∧
        x.2 = leafKey (r i) (σ i)) (mmcsTagged leafKey nodeKey has top pos op r σ) :=
      allQ_mmcsNodeG has (fun h j => (!op (pos h j), mmcsLk leafKey pos r σ h j))
        (fun a b => (false, nodeKey a b)) (fun h j hb => ⟨pos h j, by simpa using hb, rfl⟩)
        (fun _ _ hb => absurd hb (by simp)) top 0 0
    rcases mem_streamRun_of_allQ d0 hall ds [] e' he' with h | h
    · simp at h
    · exact h h1
  pub r r' σ σ' ds h := by
    have hs : SimT (mmcsTagged leafKey nodeKey has top pos op r σ)
        (mmcsTagged leafKey nodeKey has top pos op r' σ') := by
      refine simT_mmcsNodeG (lk := fun h j => (!op (pos h j), mmcsLk leafKey pos r σ h j))
        (lk' := fun h j => (!op (pos h j), mmcsLk leafKey pos r' σ' h j)) has
        (fun a b => (false, nodeKey a b)) (fun h' j' => ⟨rfl, fun hb => ?_⟩) top 0 0
      have ho : op (pos h' j') = true := by simpa using hb
      obtain ⟨h1, h2⟩ := h _ ho
      simp only [mmcsLk, h1, h2]
    unfold mmcsLab
    rw [List.filter_map, List.filter_map]
    exact congrArg (List.map _) (filter_streamRun_simT d0 _ _ hs ds)

end Commit

/-! ## Freshness -/

section Fresh

variable {X : Type u} {D : Type v} [DecidableEq X] [Fintype D] [Nonempty D]

/-- **Composition of freshness along `bind`.** -/
theorem prob_grow_bind {A B : Type*} (c : OracleComp (fun _ : X => D) A)
    (g : A → OracleComp (fun _ : X => D) B) {n m T : ℕ} (hT : n + m = T)
    (l : Log (fun _ : X => D)) :
    prob (fun _ l' => l'.length ≠ l.length + T) (c.bind g) l ≤
      prob (fun _ l1 => l1.length ≠ l.length + n) c l +
        expect (fun a l1 => prob (fun _ l2 => l2.length ≠ l1.length + m) (g a) l1) c l := by
  rw [prob_bind]
  calc expect (fun a l1 => prob (fun _ l' => l'.length ≠ l.length + T) (g a) l1) c l
      ≤ expect (fun a l1 => indR (l1.length ≠ l.length + n) +
          prob (fun _ l2 => l2.length ≠ l1.length + m) (g a) l1) c l := by
        refine expect_mono (fun a l1 => ?_) c l
        by_cases e : l1.length = l.length + n
        · rw [indR_of_not (not_not.mpr e), zero_add, show l.length + T = l1.length + m by omega]
        · rw [indR_of e]
          have := prob_le_one (fun _ l2 => l2.length ≠ l.length + T) (g a) l1
          have := prob_nonneg (fun _ l2 => l2.length ≠ l1.length + m) (g a) l1
          linarith
    _ = _ := by rw [expect_add]; rfl

/-- **A final query is fresh** unless the run before it does not grow the log, or grows it and
the query is a key already present. -/
theorem prob_grow_bind_query {A : Type*} (c : OracleComp (fun _ : X => D) A) (x : A → X)
    {n T : ℕ} (hT : n + 1 = T) (l : Log (fun _ : X => D)) :
    prob (fun _ l' => l'.length ≠ l.length + T) (c.bind fun z => OracleComp.query (x z)) l ≤
      prob (fun _ l1 => l1.length ≠ l.length + n) c l +
        prob (fun z l1 => l1.length = l.length + n ∧ x z ∈ l1.keys) c l := by
  rw [prob_bind]
  calc expect (fun z l1 => prob (fun _ l' => l'.length ≠ l.length + T)
        (OracleComp.query (x z) : OracleComp (fun _ : X => D) D) l1) c l
      ≤ expect (fun z l1 => indR (l1.length ≠ l.length + n) +
          indR (l1.length = l.length + n ∧ x z ∈ l1.keys)) c l := by
        refine expect_mono (fun z l1 => ?_) c l
        have hp1 := prob_le_one (fun _ l' => l'.length ≠ l.length + T)
          (OracleComp.query (x z) : OracleComp (fun _ : X => D) D) l1
        have i1 := indR_nonneg (l1.length ≠ l.length + n)
        have i2 := indR_nonneg (l1.length = l.length + n ∧ x z ∈ l1.keys)
        by_cases e : l1.length = l.length + n
        · by_cases hx : x z ∈ l1.keys
          · rw [indR_of (show l1.length = l.length + n ∧ x z ∈ l1.keys from ⟨e, hx⟩)]
            linarith
          · rw [prob_eq_zero_of_outcome]
            · linarith
            · intro y l' h hbad
              rcases outcome_query.mp h with ⟨hl', rfl⟩ | ⟨-, rfl⟩
              · exact hx (List.mem_keys_of_mem (List.of_mem_dlookup (Option.mem_def.mpr hl')))
              · apply hbad
                simp only [List.length_append, List.length_singleton]
                omega
        · rw [indR_of e]
          linarith
    _ = _ := by rw [expect_add]; rfl

/-- A single query is fresh unless its key is present. -/
theorem prob_query_notFresh_le (x : X) (l : Log (fun _ : X => D)) :
    prob (fun _ l' => l'.length ≠ l.length + 1)
      (OracleComp.query x : OracleComp (fun _ : X => D) D) l ≤ indR (x ∈ l.keys) := by
  by_cases hx : x ∈ l.keys
  · rw [indR_of hx]
    exact prob_le_one _ _ _
  · rw [indR_of_not hx]
    refine (prob_eq_zero_of_outcome ?_).le
    intro y l' h hbad
    rcases outcome_query.mp h with ⟨hl', rfl⟩ | ⟨-, rfl⟩
    · exact hx (List.mem_keys_of_mem (List.of_mem_dlookup (Option.mem_def.mpr hl')))
    · apply hbad
      simp

variable {Row Salt : Type*} [Fintype Salt] [Nonempty Salt] {L : ℕ}

/-- The salted input at `p` is among the keys `ks` for at most `|ks|` salts at `p`. -/
theorem avg_indR_salt_mem_le (leafKey : Row → Salt → X)
    (hleaf : ∀ row, Function.Injective (leafKey row)) (r : Fin L → Row) (p : Fin L)
    (ks : List X) :
    avg (fun σ : Fin L → Salt => indR (leafKey (r p) (σ p) ∈ ks)) ≤
      ks.length * (1 / Fintype.card Salt) := by
  refine le_trans (avg_mono fun σ => ?_) (avg_ind_exists_le (R := Fin L → Salt) ks
    (fun x σ => leafKey (r p) (σ p) = x) fun x _ => frac_leaf_le leafKey hleaf r p x)
  by_cases hm : leafKey (r p) (σ p) ∈ ks
  · rw [indR_of hm, ite_eq_left ⟨_, hm, rfl⟩]
  · rw [indR_of_not hm]
    split <;> norm_num

/-- **Independent salts.** If `c` reads the salts only off the positions `P`, and `g` only at
them, the average of the expectation of `g` after `c` is the expectation, after `c`, of the
average of `g`. -/
theorem avg_expect_mix_le {A : Type*} (P : Fin L → Bool)
    (c : (Fin L → Salt) → OracleComp (fun _ : X => D) A)
    (g : (Fin L → Salt) → A → Log (fun _ : X => D) → ℝ) (l : Log (fun _ : X => D)) {β : ℝ}
    (hc : ∀ σ σ', (∀ i, P i = false → σ i = σ' i) → c σ = c σ')
    (hg : ∀ σ σ', (∀ i, P i = true → σ i = σ' i) → g σ = g σ')
    (hb : ∀ σ0 a l1, Outcome (c σ0) l a l1 → avg (fun σ => g σ a l1) ≤ β) :
    avg (fun σ => expect (g σ) (c σ) l) ≤ β := by
  rw [← avg_mixSalt (fun i => !P i) (fun σ => expect (g σ) (c σ) l)]
  have e : ∀ sO sU : Fin L → Salt,
      expect (g (mixSalt (fun i => !P i) sO sU)) (c (mixSalt (fun i => !P i) sO sU)) l =
        expect (g sU) (c sO) l := by
    intro sO sU
    rw [hc (mixSalt (fun i => !P i) sO sU) sO fun i hi => by simp [mixSalt, hi],
      hg (mixSalt (fun i => !P i) sO sU) sU fun i hi => by simp [mixSalt, hi]]
  simp only [e]
  refine avg_le_of_le fun sO => ?_
  rw [← expect_avg]
  exact expect_le_of_outcome fun a l1 h => hb sO a l1 h

/-- **Freshness of the salted mixed-height commitment.** If `pos` is injective on the nodes a
subtree reads, salted inputs are injective in the salt and compressions in their left digest,
then from a log with `l.length + mmcsQ ≤ M` the queries of the subtree are all fresh except
with probability `mmcsLs * (M / card Salt) + mmcsNn * (M / card D)`, averaged over the salts. -/
theorem avg_prob_notFresh_mmcs (leafKey : Row → Salt → X)
    (hleaf : ∀ row, Function.Injective (leafKey row)) (nodeKey : D → D → X)
    (hnode : ∀ a b a' b', nodeKey a b = nodeKey a' b' → a = a') (has : ℕ → Bool)
    (pos : ℕ → ℕ → Fin L) (r : Fin L → Row) (M : ℕ) :
    ∀ d h j, (∀ x y, Reads has d h j x → Reads has d h j y → pos x.1 x.2 = pos y.1 y.2 → x = y) →
      ∀ l : Log (fun _ : X => D), l.length + mmcsQ has d h ≤ M →
        avg (fun σ : Fin L → Salt => prob (fun _ l' => l'.length ≠ l.length + mmcsQ has d h)
          (mmcsNodeG has (mmcsLk leafKey pos r σ) nodeKey d h j) l) ≤
        (mmcsLs has d h : ℝ) * ((M : ℝ) / Fintype.card Salt) +
          (mmcsNn has d h : ℝ) * ((M : ℝ) / Fintype.card D)
  | 0, h, j, _, l, hl => by
    have hpt : ∀ σ : Fin L → Salt, prob (fun _ l' => l'.length ≠ l.length + mmcsQ has 0 h)
        (mmcsNodeG has (mmcsLk leafKey pos r σ) nodeKey 0 h j) l ≤
        indR (leafKey (r (pos h j)) (σ (pos h j)) ∈ l.keys) :=
      fun σ => prob_query_notFresh_le _ l
    refine (avg_mono hpt).trans ((avg_indR_salt_mem_le leafKey hleaf r (pos h j) l.keys).trans ?_)
    have hk : (l.keys.length : ℝ) ≤ M := by
      have : l.keys.length ≤ M := by
        simp only [List.keys, List.length_map]
        simp only [mmcsQ] at hl
        omega
      exact_mod_cast this
    simp only [mmcsLs, mmcsNn, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hk (Nat.cast_nonneg _)
  | d + 1, h, j, hinj, l, hl => by
    set n := mmcsQ has d (h + 1) with hn
    set a : ℝ := (M : ℝ) / Fintype.card Salt with ha
    set b : ℝ := (M : ℝ) / Fintype.card D with hb
    have hn1 : 1 ≤ n := one_le_mmcsQ has d (h + 1)
    let Lc : (Fin L → Salt) → OracleComp (fun _ : X => D) D := fun σ =>
      mmcsNodeG has (mmcsLk leafKey pos r σ) nodeKey d (h + 1) (2 * j)
    let Rc : (Fin L → Salt) → OracleComp (fun _ : X => D) D := fun σ =>
      mmcsNodeG has (mmcsLk leafKey pos r σ) nodeKey d (h + 1) (2 * j + 1)
    let Pc : (Fin L → Salt) → OracleComp (fun _ : X => D) (D × D) := fun σ =>
      (Lc σ).bind fun a' => (Rc σ).bind fun b' => OracleComp.pure (a', b')
    let Fc : (Fin L → Salt) → OracleComp (fun _ : X => D) D := fun σ =>
      (Pc σ).bind fun z => OracleComp.query (nodeKey z.1 z.2)
    have hinjL : ∀ x y, Reads has d (h + 1) (2 * j) x → Reads has d (h + 1) (2 * j) y →
        pos x.1 x.2 = pos y.1 y.2 → x = y := fun x y hx hy => hinj x y (Or.inl hx) (Or.inl hy)
    have hinjR : ∀ x y, Reads has d (h + 1) (2 * j + 1) x → Reads has d (h + 1) (2 * j + 1) y →
        pos x.1 x.2 = pos y.1 y.2 → x = y := fun x y hx hy =>
      hinj x y (Or.inr (Or.inl hx)) (Or.inr (Or.inl hy))
    have hQ : n + n + 1 ≤ mmcsQ has (d + 1) h := by
      simp only [mmcsQ, hn]
      omega
    have hqL : ∀ σ, (Lc σ).QueryBound n := fun σ =>
      (queryExact_mmcsNodeG has (mmcsLk leafKey pos r σ) nodeKey d (h + 1) (2 * j)).queryBound
    have hqR : ∀ σ, (Rc σ).QueryBound n := fun σ =>
      (queryExact_mmcsNodeG has (mmcsLk leafKey pos r σ) nodeKey d (h + 1)
        (2 * j + 1)).queryBound
    have hqP : ∀ σ, (Pc σ).QueryBound (n + n) := fun σ =>
      (queryExact_pairG has (mmcsLk leafKey pos r σ) nodeKey
        (queryExact_mmcsNodeG has (mmcsLk leafKey pos r σ) nodeKey d) h j).queryBound
    -- The left subtree.
    have T1 : avg (fun σ => prob (fun _ l1 => l1.length ≠ l.length + n) (Lc σ) l) ≤
        (mmcsLs has d (h + 1) : ℝ) * a + (mmcsNn has d (h + 1) : ℝ) * b :=
      avg_prob_notFresh_mmcs leafKey hleaf nodeKey hnode has pos r M d (h + 1) (2 * j) hinjL l
        (by omega)
    -- The right subtree, after the left one: its salts are not read by the left one.
    have T2 : avg (fun σ => expect (fun z l1 => prob (fun _ l2 => l2.length ≠ l1.length + n)
        ((Rc σ).bind fun b' => OracleComp.pure (z, b')) l1) (Lc σ) l) ≤
        (mmcsLs has d (h + 1) : ℝ) * a + (mmcsNn has d (h + 1) : ℝ) * b := by
      have hR : ∀ σ (z : D) (l1 : Log (fun _ : X => D)),
          prob (fun _ l2 => l2.length ≠ l1.length + n)
            ((Rc σ).bind fun b' => OracleComp.pure (z, b')) l1 =
          prob (fun _ l2 => l2.length ≠ l1.length + n) (Rc σ) l1 := fun σ z l1 =>
        prob_bind_pure _ _ _ _
      simp only [hR]
      classical
      refine avg_expect_mix_le
        (fun i => decide (∃ x, Reads has d (h + 1) (2 * j + 1) x ∧ pos x.1 x.2 = i)) Lc
        (fun σ _ l1 => prob (fun _ l2 => l2.length ≠ l1.length + n) (Rc σ) l1) l ?_ ?_ ?_
      · intro σ σ' hσ
        refine mmcsNodeG_congr has nodeKey d (h + 1) (2 * j) fun x hx => ?_
        have hP : decide (∃ y, Reads has d (h + 1) (2 * j + 1) y ∧ pos y.1 y.2 = pos x.1 x.2) =
            false := by
          rw [decide_eq_false_iff_not]
          rintro ⟨y, hy, hxy⟩
          have := hinj y x (Or.inr (Or.inl hy)) (Or.inl hx) hxy
          subst this
          exact reads_left_right has hx hy
        simp only [mmcsLk, hσ _ hP]
      · intro σ σ' hσ
        funext _ l1
        show prob (fun _ l2 => l2.length ≠ l1.length + n) (Rc σ) l1 =
          prob (fun _ l2 => l2.length ≠ l1.length + n) (Rc σ') l1
        have hRe : Rc σ = Rc σ' :=
          mmcsNodeG_congr has nodeKey d (h + 1) (2 * j + 1) fun x hx => by
            simp only [mmcsLk, hσ _ (decide_eq_true ⟨x, hx, rfl⟩)]
        rw [hRe]
      · intro σ0 z l1 hout
        have hl1 := hout.length_le (hqL σ0)
        exact avg_prob_notFresh_mmcs leafKey hleaf nodeKey hnode has pos r M d (h + 1)
          (2 * j + 1) hinjR l1 (by omega)
    -- The compression of the two children: the left digest is a fresh uniform answer.
    have T3 : ∀ σ, prob (fun z l1 => l1.length = l.length + (n + n) ∧ nodeKey z.1 z.2 ∈ l1.keys)
        (Pc σ) l ≤ b := by
      intro σ
      obtain ⟨cL0, rk, hq0, heq⟩ :=
        mmcsNodeG_last has (mmcsLk leafKey pos r σ) nodeKey d (h + 1) (2 * j)
      have hP0 : Pc σ = (cL0.bind fun z => OracleComp.query (rk z)).bind fun a' =>
          (Rc σ).bind fun b' => OracleComp.pure (a', b') := by
        show (Lc σ).bind (fun a' => (Rc σ).bind fun b' => OracleComp.pure (a', b')) = _
        rw [show Lc σ = _ from heq]
      have hP : Pc σ = cL0.bind fun z => (OracleComp.query (rk z)).bind fun a' =>
          (Rc σ).bind fun b' => OracleComp.pure (a', b') := by
        rw [hP0, OracleComp.bind_assoc]
      rw [hP]
      refine (prob_nodeHit_le cL0 rk (Rc σ) nodeKey hnode (m := n - 1) (n := n) (T := n + n)
        (by omega) hq0.queryBound (hqR σ) l).trans ?_
      rw [hb]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast (by omega : l.length + (n + n) ≤ M)
    have hF : ∀ σ, prob (fun _ l1 => l1.length ≠ l.length + (n + n + 1)) (Fc σ) l ≤
        prob (fun _ l1 => l1.length ≠ l.length + n) (Lc σ) l +
          expect (fun z l1 => prob (fun _ l2 => l2.length ≠ l1.length + n)
            ((Rc σ).bind fun b' => OracleComp.pure (z, b')) l1) (Lc σ) l +
          prob (fun z l1 => l1.length = l.length + (n + n) ∧ nodeKey z.1 z.2 ∈ l1.keys)
            (Pc σ) l := fun σ =>
      (prob_grow_bind_query (Pc σ) (fun z => nodeKey z.1 z.2) (n := n + n) rfl l).trans
        (add_le_add (prob_grow_bind (Lc σ) _ rfl l) le_rfl)
    have hT3 : avg (fun σ => prob (fun z l1 => l1.length = l.length + (n + n) ∧
        nodeKey z.1 z.2 ∈ l1.keys) (Pc σ) l) ≤ b := avg_le_of_le T3
    cases hh : has h
    · have hQ' : mmcsQ has (d + 1) h = n + n + 1 := by
        simp only [mmcsQ, hh, hn, Bool.false_eq_true, ↓reduceIte]
        omega
      have hpt : ∀ σ, prob (fun _ l' => l'.length ≠ l.length + mmcsQ has (d + 1) h)
          (mmcsNodeG has (mmcsLk leafKey pos r σ) nodeKey (d + 1) h j) l ≤
          prob (fun _ l1 => l1.length ≠ l.length + n) (Lc σ) l +
            expect (fun z l1 => prob (fun _ l2 => l2.length ≠ l1.length + n)
              ((Rc σ).bind fun b' => OracleComp.pure (z, b')) l1) (Lc σ) l +
            prob (fun z l1 => l1.length = l.length + (n + n) ∧ nodeKey z.1 z.2 ∈ l1.keys)
              (Pc σ) l := fun σ => by
        rw [mmcsNodeG_succ_false has _ nodeKey j hh, hQ']
        exact hF σ
      refine (avg_mono hpt).trans ?_
      rw [avg_add, avg_add]
      refine le_trans (b := ((mmcsLs has d (h + 1) : ℝ) * a + (mmcsNn has d (h + 1) : ℝ) * b) +
        ((mmcsLs has d (h + 1) : ℝ) * a + (mmcsNn has d (h + 1) : ℝ) * b) + b) ?_ ?_
      · linarith
      · simp only [mmcsLs, mmcsNn, hh, Bool.false_eq_true, ↓reduceIte]
        push_cast
        apply le_of_eq
        ring
    · have hQ' : mmcsQ has (d + 1) h = n + n + 1 + 1 + 1 := by
        simp only [mmcsQ, hh, hn, ↓reduceIte]
        omega
      let Gc : (Fin L → Salt) → OracleComp (fun _ : X => D) (D × D) := fun σ =>
        (Fc σ).bind fun c => (OracleComp.query (mmcsLk leafKey pos r σ h j)).bind fun s =>
          OracleComp.pure (c, s)
      have hqF : ∀ σ, (Fc σ).QueryBound (n + n + 1) := fun σ =>
        (hqP σ).bind fun _ => queryBound_query _
      have hroot : Reads has (d + 1) h j (h, j) := Or.inr (Or.inr ⟨hh, rfl⟩)
      -- The salted input of the node: its salt is read by nothing before it.
      have T4 : avg (fun σ => expect (fun _ l1 =>
          indR (leafKey (r (pos h j)) (σ (pos h j)) ∈ l1.keys)) (Fc σ) l) ≤ a := by
        classical
        refine avg_expect_mix_le (fun i => decide (i = pos h j)) Fc
          (fun σ _ l1 => indR (leafKey (r (pos h j)) (σ (pos h j)) ∈ l1.keys)) l ?_ ?_ ?_
        · intro σ σ' hσ
          have hoff : ∀ x, Reads has (d + 1) h j x → x ≠ (h, j) →
              σ (pos x.1 x.2) = σ' (pos x.1 x.2) := fun x hx hne =>
            hσ _ (decide_eq_false_iff_not.mpr fun hpx => hne (hinj x (h, j) hx hroot hpx))
          have hLe : Lc σ = Lc σ' := mmcsNodeG_congr has nodeKey d (h + 1) (2 * j) fun x hx => by
            simp only [mmcsLk, hoff x (Or.inl hx) (reads_child_ne has hx)]
          have hRe : Rc σ = Rc σ' :=
            mmcsNodeG_congr has nodeKey d (h + 1) (2 * j + 1) fun x hx => by
              simp only [mmcsLk, hoff x (Or.inr (Or.inl hx)) (reads_child_ne has hx)]
          show ((Lc σ).bind fun a' => (Rc σ).bind fun b' => OracleComp.pure (a', b')).bind
              (fun z => OracleComp.query (nodeKey z.1 z.2)) =
            ((Lc σ').bind fun a' => (Rc σ').bind fun b' => OracleComp.pure (a', b')).bind
              (fun z => OracleComp.query (nodeKey z.1 z.2))
          rw [hLe, hRe]
        · intro σ σ' hσ
          funext _ l1
          show indR (leafKey (r (pos h j)) (σ (pos h j)) ∈ l1.keys) =
            indR (leafKey (r (pos h j)) (σ' (pos h j)) ∈ l1.keys)
          rw [hσ (pos h j) (decide_eq_true rfl)]
        · intro σ0 _ l1 hout
          have hl1 := hout.length_le (hqF σ0)
          refine (avg_indR_salt_mem_le leafKey hleaf r (pos h j) l1.keys).trans ?_
          rw [ha, mul_one_div]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have : l1.keys.length ≤ M := by
            simp only [List.keys, List.length_map]
            omega
          exact_mod_cast this
      -- The injected compression: its left digest is a fresh uniform answer.
      have T5 : ∀ σ, prob (fun cs l1 => l1.length = l.length + (n + n + 1 + 1) ∧
          nodeKey cs.1 cs.2 ∈ l1.keys) (Gc σ) l ≤ b := by
        intro σ
        have hG : Gc σ = (Pc σ).bind fun z => (OracleComp.query (nodeKey z.1 z.2)).bind
            fun c => (OracleComp.query (mmcsLk leafKey pos r σ h j)).bind fun s =>
              OracleComp.pure (c, s) := by
          show ((Pc σ).bind fun z => OracleComp.query (nodeKey z.1 z.2)).bind
            (fun c => (OracleComp.query (mmcsLk leafKey pos r σ h j)).bind fun s =>
              OracleComp.pure (c, s)) = _
          rw [OracleComp.bind_assoc]
        rw [hG]
        refine (prob_nodeHit_le (Pc σ) (fun z => nodeKey z.1 z.2)
          (OracleComp.query (mmcsLk leafKey pos r σ h j)) nodeKey hnode (m := n + n) (n := 1)
          (T := n + n + 1 + 1) rfl (hqP σ) (queryBound_query _) l).trans ?_
        rw [hb]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast (by omega : l.length + (n + n + 1 + 1) ≤ M)
      have hpt : ∀ σ, prob (fun _ l' => l'.length ≠ l.length + mmcsQ has (d + 1) h)
          (mmcsNodeG has (mmcsLk leafKey pos r σ) nodeKey (d + 1) h j) l ≤
          prob (fun _ l1 => l1.length ≠ l.length + n) (Lc σ) l +
            expect (fun z l1 => prob (fun _ l2 => l2.length ≠ l1.length + n)
              ((Rc σ).bind fun b' => OracleComp.pure (z, b')) l1) (Lc σ) l +
            prob (fun z l1 => l1.length = l.length + (n + n) ∧ nodeKey z.1 z.2 ∈ l1.keys)
              (Pc σ) l +
            expect (fun _ l1 => indR (leafKey (r (pos h j)) (σ (pos h j)) ∈ l1.keys)) (Fc σ) l +
            prob (fun cs l1 => l1.length = l.length + (n + n + 1 + 1) ∧
              nodeKey cs.1 cs.2 ∈ l1.keys) (Gc σ) l := fun σ => by
        rw [mmcsNodeG_succ_true has _ nodeKey j hh, hQ']
        have h1 := prob_grow_bind_query (Gc σ) (fun cs => nodeKey cs.1 cs.2)
          (n := n + n + 1 + 1) rfl l
        have h2 := prob_grow_bind (Fc σ)
          (fun c => (OracleComp.query (mmcsLk leafKey pos r σ h j)).bind fun s =>
            OracleComp.pure (c, s)) (n := n + n + 1) (m := 1) rfl l
        have h3 : expect (fun c l1 => prob (fun _ l2 => l2.length ≠ l1.length + 1)
            ((OracleComp.query (mmcsLk leafKey pos r σ h j)).bind fun s =>
              OracleComp.pure (c, s)) l1) (Fc σ) l ≤
            expect (fun _ l1 => indR (leafKey (r (pos h j)) (σ (pos h j)) ∈ l1.keys))
              (Fc σ) l := by
          refine expect_mono (fun c l1 => ?_) _ l
          rw [prob_bind_pure]
          exact prob_query_notFresh_le _ l1
        exact le_trans h1 (add_le_add (le_trans h2 (add_le_add (hF σ) h3)) le_rfl)
      refine (avg_mono hpt).trans ?_
      rw [avg_add, avg_add, avg_add, avg_add]
      have hT5 : avg (fun σ => prob (fun cs l1 => l1.length = l.length + (n + n + 1 + 1) ∧
          nodeKey cs.1 cs.2 ∈ l1.keys) (Gc σ) l) ≤ b := avg_le_of_le T5
      refine le_trans (b := ((mmcsLs has d (h + 1) : ℝ) * a + (mmcsNn has d (h + 1) : ℝ) * b) +
        ((mmcsLs has d (h + 1) : ℝ) * a + (mmcsNn has d (h + 1) : ℝ) * b) + b + a + b) ?_ ?_
      · linarith
      · simp only [mmcsLs, mmcsNn, hh, ↓reduceIte]
        push_cast
        apply le_of_eq
        ring

/-- **Freshness of the commitment** from the empty log: all `N = mmcsQ has top 0` queries are
fresh except with probability `mmcsLs * (N / card Salt) + mmcsNn * (N / card D)`. -/
theorem avg_prob_notFresh_mmcsCommit (leafKey : Row → Salt → X)
    (hleaf : ∀ row, Function.Injective (leafKey row)) (nodeKey : D → D → X)
    (hnode : ∀ a b a' b', nodeKey a b = nodeKey a' b' → a = a') (has : ℕ → Bool) (top : ℕ)
    (pos : ℕ → ℕ → Fin L)
    (hpos : ∀ x y, Reads has top 0 0 x → Reads has top 0 0 y → pos x.1 x.2 = pos y.1 y.2 → x = y)
    (r : Fin L → Row) :
    avg (fun σ : Fin L → Salt => prob (fun _ l' => l'.length ≠ mmcsQ has top 0)
      (mmcsCommit leafKey nodeKey has top pos r σ) []) ≤
      (mmcsLs has top 0 : ℝ) * ((mmcsQ has top 0 : ℝ) / Fintype.card Salt) +
        (mmcsNn has top 0 : ℝ) * ((mmcsQ has top 0 : ℝ) / Fintype.card D) := by
  have h := avg_prob_notFresh_mmcs leafKey hleaf nodeKey hnode has pos r (mmcsQ has top 0) top 0 0
    hpos [] (by simp)
  simp only [List.length_nil, zero_add] at h
  exact h

end Fresh

/-! ## HVZK -/

section Hvzk

variable {X : Type u} {D : Type v} [DecidableEq X] [Fintype D] [Nonempty D]
  {Row Salt : Type*} [Fintype Salt] [Nonempty Salt] {L : ℕ}

/-- **HVZK of the salted mixed-height Merkle commitment with openings.** With salted inputs
injective in the salt, compressions injective in their left digest, `pos` injective on the read
nodes, and the opened rows of the simulator distributed as the honest ones, the stream simulator
meets `HvzkRom` with loss
`mmcsLs * (N / card Salt) + mmcsNn * (N / card D) + 2 * ((Q2 + N) * (|U| / card Salt))`, where
`N = mmcsQ has top 0` is the number of queries of the commitment. -/
theorem hvzkRom_mmcs {S Wt Rho Rho' : Type*} [Fintype Rho] [Nonempty Rho] [Fintype Rho']
    [Nonempty Rho'] (Rel : S → Wt → Prop) (d0 : D) (leafKey : Row → Salt → X)
    (hleaf : ∀ row, Function.Injective (leafKey row)) (nodeKey : D → D → X)
    (hnode : ∀ a b a' b', nodeKey a b = nodeKey a' b' → a = a') (has : ℕ → Bool) (top : ℕ)
    (pos : ℕ → ℕ → Fin L)
    (hpos : ∀ x y, Reads has top 0 0 x → Reads has top 0 0 y → pos x.1 x.2 = pos y.1 y.2 → x = y)
    (op : Fin L → Bool) (rowsOf : S → Wt → Rho → Fin L → Row) (simRows : S → Rho' → Fin L → Row)
    (dummy : Row) (hlaw : OpenedRowsLaw Rel op rowsOf simRows) (Q2 : ℕ) :
    HvzkRom Rel (openProve (mmcsCommit leafKey nodeKey has top pos) op rowsOf)
      (openSim d0 (mmcsCommit leafKey nodeKey has top pos) op dummy simRows (mmcsQ has top 0)) Q2
      ((mmcsLs has top 0 : ℝ) * ((mmcsQ has top 0 : ℝ) / Fintype.card Salt) +
          (mmcsNn has top 0 : ℝ) * ((mmcsQ has top 0 : ℝ) / Fintype.card D) +
        2 * (((Q2 : ℝ) + mmcsQ has top 0) * ((unopenedIdx op).length / Fintype.card Salt))) :=
  hvzkRom_openProve Rel (labelledStreamLog_mmcs d0 leafKey nodeKey has top pos op) hleaf rowsOf
    simRows dummy hlaw
    (fun rows => avg_prob_notFresh_mmcsCommit leafKey hleaf nodeKey hnode has top pos hpos rows) Q2

end Hvzk

/-! ## The layout of the hiding STARK -/

section Layout

variable {T S : Type}

/-- The salted hash input of a group row and its salt: the row as left entries, then the salt. -/
def saltedKey {K : Type*} (rowKey : Array (T ⊕ S) → K) (row : Array T) (s : S) : K :=
  rowKey (row.map Sum.inl ++ #[Sum.inr s])

theorem saltedKey_injective {K : Type*} {rowKey : Array (T ⊕ S) → K}
    (hrow : Function.Injective rowKey) (row : Array T) :
    Function.Injective (saltedKey rowKey row) := fun s s' h => by
  have h1 := congrArg Array.toList (hrow h)
  simpa using h1

/-- A matrix with its entries as left entries. -/
def liftMat (M : Merkle.Matrix T) : Merkle.Matrix (T ⊕ S) :=
  { logHeight := M.logHeight, width := M.width, row := fun i => (M.row i).map Sum.inl }

/-- The salt matrix of the height group `h`: width one, row `j` the salt `tape h j`. -/
def saltMat (tape : ℕ → ℕ → S) (h : ℕ) : Merkle.Matrix (T ⊕ S) :=
  { logHeight := h, width := 1, row := fun j => #[Sum.inr (tape h j)] }

/-- **The matrices of a salted tree**: those of `ms` as left entries, then one salt matrix per
height group of `ms`, tallest first. -/
def saltedMs (ms : List (Merkle.Matrix T)) (tape : ℕ → ℕ → S) : List (Merkle.Matrix (T ⊕ S)) :=
  ms.map liftMat ++ (saltGroups (Merkle.dimsOf ms).toList).map (saltMat tape)

/-- The hasher answering leaf hashes and compressions by the oracle `f`. -/
def keyHasher {A K D : Type} (f : K → D) (rowKey : Array A → K) (nk : D → D → K) :
    MerkleHasher A D where
  hashRows xs := f (rowKey xs)
  compress a b := f (nk a b)

/-- **A subtree against a fixed oracle** is the node of `Merkle.Tree.nodeFrom`, when every read
salted input is the hash input of its group. -/
theorem run_mmcsNodeG {K D A : Type} (has : ℕ → Bool) (lk : ℕ → ℕ → K) (nk : D → D → K)
    (f : K → D) (rowKey : Array A → K) (ms : List (Merkle.Matrix A))
    (hhas : ∀ h, has h = ms.any fun M => M.logHeight = h) :
    ∀ d h j, (∀ x, Reads has d h j x →
        lk x.1 x.2 = rowKey (Merkle.Tree.groupAt ms x.1 x.2).toArray) →
      (mmcsNodeG has lk nk d h j).run f = Merkle.Tree.nodeFrom (keyHasher f rowKey nk) ms d h j
  | 0, h, j, H => by
    show f (lk h j) = f (rowKey _)
    rw [(H (h, j) rfl : lk h j = rowKey (Merkle.Tree.groupAt ms h j).toArray)]
  | d + 1, h, j, H => by
    have e1 := run_mmcsNodeG has lk nk f rowKey ms hhas d (h + 1) (2 * j) fun x hx =>
      H x (Or.inl hx)
    have e2 := run_mmcsNodeG has lk nk f rowKey ms hhas d (h + 1) (2 * j + 1) fun x hx =>
      H x (Or.inr (Or.inl hx))
    rw [mmcsNodeG_succ, Merkle.Tree.nodeFrom, Merkle.Tree.injectAt, ← hhas h]
    simp only [pairG, OracleComp.run_bind, OracleComp.run_pure, OracleComp.run_query, e1, e2]
    cases hh : has h
    · simp only [injG, hh, Bool.false_eq_true, ↓reduceIte, OracleComp.run_pure]
      rfl
    · simp only [injG, hh, ↓reduceIte, OracleComp.run_bind,
        OracleComp.run_query]
      rw [(H (h, j) (Or.inr (Or.inr ⟨hh, rfl⟩)) :
        lk h j = rowKey (Merkle.Tree.groupAt ms h j).toArray)]
      rfl

theorem mem_saltGroups {dims : List Dimensions} {h : ℕ} :
    h ∈ saltGroups dims ↔ h ≤ Merkle.maxLogHeight dims ∧ Merkle.hasHeight dims h = true := by
  simp [saltGroups, List.mem_filter, List.mem_reverse, List.mem_range]

theorem filter_eq_singleton {h : ℕ} :
    ∀ {l : List ℕ}, l.Nodup → h ∈ l → l.filter (fun g => decide (g = h)) = [h]
  | [], _, hm => absurd hm List.not_mem_nil
  | a :: l, hnd, hm => by
    obtain ⟨ha, hnd⟩ := List.nodup_cons.mp hnd
    by_cases e : a = h
    · subst e
      rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.mpr fun g hg => by
        simp only [decide_eq_true_eq]
        rintro rfl
        exact ha hg]
    · rw [List.filter_cons_of_neg (by simpa using e)]
      exact filter_eq_singleton hnd ((List.mem_cons.mp hm).resolve_left (Ne.symm e))

theorem dimsOf_saltedMs (ms : List (Merkle.Matrix T)) (tape : ℕ → ℕ → S) :
    Merkle.dimsOf (saltedMs ms tape) = Merkle.dimsOf ms ++
      ((saltGroups (Merkle.dimsOf ms).toList).map fun h =>
        ({ width := 1, logHeight := h } : Dimensions)).toArray := by
  simp only [Merkle.dimsOf, saltedMs, List.map_append, List.map_map, Function.comp_def, liftMat,
    saltMat, List.append_toArray]

theorem maxLogHeight_saltedMs (ms : List (Merkle.Matrix T)) (tape : ℕ → ℕ → S) :
    Merkle.maxLogHeight (Merkle.dimsOf (saltedMs ms tape)).toList =
      Merkle.maxLogHeight (Merkle.dimsOf ms).toList := by
  rw [dimsOf_saltedMs]
  exact Exec.Stark.maxLogHeight_append_saltDims 1 (Merkle.dimsOf ms)

theorem any_saltedMs (ms : List (Merkle.Matrix T)) (tape : ℕ → ℕ → S) (h : ℕ) :
    ((saltedMs ms tape).any fun M => M.logHeight = h) = ms.any fun M => M.logHeight = h := by
  have hl : ((ms.map liftMat).any fun M : Merkle.Matrix (T ⊕ S) => M.logHeight = h) =
      ms.any fun M => M.logHeight = h := by
    rw [List.any_map]
    rfl
  have hs : (((saltGroups (Merkle.dimsOf ms).toList).map (saltMat tape)).any
      fun M : Merkle.Matrix (T ⊕ S) => M.logHeight = h) = true →
        (ms.any fun M => M.logHeight = h) = true := by
    intro hx
    obtain ⟨M, hM, hMh⟩ := List.any_eq_true.mp hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hM
    have hgh : g = h := of_decide_eq_true hMh
    subst hgh
    have := (mem_saltGroups.mp hg).2
    rwa [Merkle.hasHeight_dimsOf] at this
  unfold saltedMs
  rw [List.any_append, hl, Bool.eq_iff_iff, Bool.or_eq_true]
  exact ⟨fun h1 => h1.elim id hs, Or.inl⟩

/-- **A group of a salted tree**: the group rows of `ms` as left entries, then the salt. -/
theorem groupAt_saltedMs (ms : List (Merkle.Matrix T)) (tape : ℕ → ℕ → S) {h : ℕ}
    (hh : (ms.any fun M => M.logHeight = h) = true)
    (hle : h ≤ Merkle.maxLogHeight (Merkle.dimsOf ms).toList) (j : ℕ) :
    Merkle.Tree.groupAt (saltedMs ms tape) h j =
      (Merkle.Tree.groupAt ms h j).map Sum.inl ++ [Sum.inr (tape h j)] := by
  have hmem : h ∈ saltGroups (Merkle.dimsOf ms).toList :=
    mem_saltGroups.mpr ⟨hle, by rw [Merkle.hasHeight_dimsOf]; exact hh⟩
  have hnd : (saltGroups (Merkle.dimsOf ms).toList).Nodup := by
    unfold saltGroups
    exact (List.nodup_reverse.mpr
      List.nodup_range).filter _
  have hf := filter_eq_singleton hnd hmem
  unfold Merkle.Tree.groupAt saltedMs
  rw [List.filter_append, List.flatMap_append, List.filter_map, List.filter_map]
  have hc : ((fun M : Merkle.Matrix (T ⊕ S) => decide (M.logHeight = h)) ∘ saltMat tape) =
      fun g => decide (g = h) := rfl
  rw [hc, hf]
  simp [liftMat, saltMat, Function.comp_def, List.map_flatMap, List.flatMap_map]
  all_goals rfl

/-- The tallest height has a matrix. -/
theorem any_maxLogHeight {ms : List (Merkle.Matrix T)} (hne : ms ≠ []) :
    (ms.any fun M => M.logHeight = Merkle.maxLogHeight (Merkle.dimsOf ms).toList) = true := by
  obtain ⟨M, hM, hMh⟩ := Merkle.exists_logHeight_eq_maxLogHeight hne
  exact List.any_eq_true.mpr ⟨M, hM, by simpa using hMh⟩

/-- **What the committer computes against a fixed oracle**: the root of the Merkle tree over the
salted matrices, with the salt tape read at the positions `pos`. -/
theorem run_mmcsCommit {K D : Type} (f : K → D) (rowKey : Array (T ⊕ S) → K) (nodeKey : D → D → K)
    (ms : List (Merkle.Matrix T)) (hne : ms ≠ []) {L : ℕ} (pos : ℕ → ℕ → Fin L)
    (r : Fin L → Array T) (σ : Fin L → S)
    (hr : ∀ x, Reads (Merkle.hasHeight (Merkle.dimsOf ms).toList)
      (Merkle.maxLogHeight (Merkle.dimsOf ms).toList) 0 0 x →
        r (pos x.1 x.2) = (Merkle.Tree.groupAt ms x.1 x.2).toArray) :
    (mmcsCommit (saltedKey rowKey) nodeKey (Merkle.hasHeight (Merkle.dimsOf ms).toList)
      (Merkle.maxLogHeight (Merkle.dimsOf ms).toList) pos r σ).run f =
      Merkle.root (keyHasher f rowKey nodeKey) (saltedMs ms fun h j => σ (pos h j)) := by
  have hhas : ∀ h, Merkle.hasHeight (Merkle.dimsOf ms).toList h =
      (saltedMs ms fun h j => σ (pos h j)).any fun M => M.logHeight = h := fun h => by
    rw [any_saltedMs, Merkle.hasHeight_dimsOf]
  rw [Merkle.root, Merkle.node, maxLogHeight_saltedMs, Nat.sub_zero]
  refine run_mmcsNodeG _ _ _ f rowKey _ hhas _ 0 0 fun x hx => ?_
  obtain ⟨-, hle, -, hx1⟩ := reads_bounds _ hx
  have hh : (ms.any fun M => M.logHeight = x.1) = true := by
    rcases hx1 with hx1 | hx1
    · rwa [Merkle.hasHeight_dimsOf] at hx1
    · rw [hx1, zero_add]
      exact any_maxLogHeight hne
  rw [groupAt_saltedMs ms _ hh (by omega)]
  simp only [mmcsLk, saltedKey, hr x hx]
  congr 1
  simp

end Layout

/-! ## Canonical positions -/

section Pos

/-- The number of salted inputs of the injected heights below `h`. -/
def cntB (has : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | h + 1 => cntB has h + if has h then 2 ^ h else 0

/-- The number of salted inputs of a tree of depth `top`: the injected nodes, then the leaves. -/
def mmcsSize (has : ℕ → Bool) (top : ℕ) : ℕ := cntB has top + 2 ^ top

theorem mmcsSize_pos (has : ℕ → Bool) (top : ℕ) : 0 < mmcsSize has top := by
  unfold mmcsSize
  positivity

/-- The salted inputs numbered by height, shortest first, then by index within a height. -/
def mmcsPos (has : ℕ → Bool) (top h j : ℕ) : Fin (mmcsSize has top) :=
  ⟨(cntB has h + j) % mmcsSize has top, Nat.mod_lt _ (mmcsSize_pos has top)⟩

theorem cntB_mono (has : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) : cntB has a ≤ cntB has b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp only [cntB]; omega)

theorem cntB_succ_of {has : ℕ → Bool} {h : ℕ} (hh : has h = true) :
    cntB has (h + 1) = cntB has h + 2 ^ h := by
  simp only [cntB, hh, ↓reduceIte]

/-- A node read by the tree is a salted input of an injected height or of the leaves. -/
theorem reads_valid {has : ℕ → Bool} {top : ℕ} (htop : has top = true) {x : ℕ × ℕ}
    (hx : Reads has top 0 0 x) : x.1 ≤ top ∧ x.2 < 2 ^ x.1 ∧ has x.1 = true := by
  obtain ⟨-, h2, h3, h4⟩ := reads_bounds has hx
  refine ⟨by omega, ?_, ?_⟩
  · by_contra hc
    have hpos := Nat.div_pos (not_lt.mp hc) (pow_pos (by norm_num : 0 < 2) x.1)
    rw [Nat.sub_zero] at h3
    rw [h3] at hpos
    exact absurd hpos (lt_irrefl 0)
  · rcases h4 with h4 | h4
    · exact h4
    · rw [h4, zero_add]
      exact htop

theorem cntB_add_lt {has : ℕ → Bool} {top : ℕ} (htop : has top = true) {x : ℕ × ℕ}
    (hx : Reads has top 0 0 x) : cntB has x.1 + x.2 < mmcsSize has top := by
  obtain ⟨h1, h2, h3⟩ := reads_valid htop hx
  unfold mmcsSize
  rcases h1.lt_or_eq with hlt | heq
  · have e := cntB_succ_of h3
    have hm := cntB_mono has (show x.1 + 1 ≤ top by omega)
    have := pow_pos (by norm_num : 0 < 2) top
    omega
  · rw [heq] at h2 ⊢
    omega

/-- **The canonical positions are injective on the read nodes.** -/
theorem mmcsPos_injOn {has : ℕ → Bool} {top : ℕ} (htop : has top = true) :
    ∀ x y, Reads has top 0 0 x → Reads has top 0 0 y →
      mmcsPos has top x.1 x.2 = mmcsPos has top y.1 y.2 → x = y := by
  intro x y hx hy hxy
  have e : cntB has x.1 + x.2 = cntB has y.1 + y.2 := by
    have h := congrArg Fin.val hxy
    simp only [mmcsPos, Nat.mod_eq_of_lt (cntB_add_lt htop hx),
      Nat.mod_eq_of_lt (cntB_add_lt htop hy)] at h
    exact h
  have key : ∀ x y : ℕ × ℕ, Reads has top 0 0 x → x.1 < y.1 →
      cntB has x.1 + x.2 < cntB has y.1 + y.2 := by
    intro x y hx hlt
    obtain ⟨-, hx2, hx3⟩ := reads_valid htop hx
    have := cntB_succ_of hx3
    have := cntB_mono has (show x.1 + 1 ≤ y.1 from hlt)
    omega
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · exact absurd e (key x y hx hlt).ne
  · refine Prod.ext heq ?_
    rw [heq] at e
    omega
  · exact absurd e (key y x hy hgt).ne'

theorem mmcsLs_mul_add_cntB (has : ℕ → Bool) :
    ∀ d h, mmcsLs has d h * 2 ^ h + cntB has h = 2 ^ (h + d) + cntB has (h + d)
  | 0, h => by simp [mmcsLs]
  | d + 1, h => by
    have ih := mmcsLs_mul_add_cntB has d (h + 1)
    rw [show h + 1 + d = h + (d + 1) by omega] at ih
    rw [← ih]
    simp only [mmcsLs, cntB, pow_succ]
    cases has h
    · simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    · simp only [↓reduceIte]
      ring

/-- **The positions are exactly the salted inputs**: `mmcsSize` is the number of salted inputs
of the tree. -/
theorem mmcsLs_eq_mmcsSize (has : ℕ → Bool) (top : ℕ) : mmcsLs has top 0 = mmcsSize has top := by
  have h := mmcsLs_mul_add_cntB has top 0
  simp only [pow_zero, mul_one, zero_add] at h
  have h0 : cntB has 0 = 0 := rfl
  unfold mmcsSize
  omega

theorem hasHeight_maxLogHeight_of_ne_nil :
    ∀ {dims : List Dimensions}, dims ≠ [] → Merkle.hasHeight dims (Merkle.maxLogHeight dims) = true
  | [], h => absurd rfl h
  | d :: ds, _ => by
    by_cases hds : ds = []
    · subst hds
      simp [Merkle.hasHeight, Merkle.maxLogHeight]
    · have ih := hasHeight_maxLogHeight_of_ne_nil hds
      simp only [Merkle.hasHeight, List.any_cons, Merkle.maxLogHeight] at ih ⊢
      by_cases hle : Merkle.maxLogHeight ds ≤ d.logHeight
      · simp [Nat.max_eq_left hle]
      · simp [Nat.max_eq_right (Nat.le_of_not_le hle), ih]

variable {T : Type}

open Classical in
/-- The rows of the salted inputs of the matrices `ms`: at the position of a read node, the
group row of `ms` there. -/
noncomputable def mmcsRows (ms : List (Merkle.Matrix T)) {L : ℕ} (pos : ℕ → ℕ → Fin L)
    (i : Fin L) : Array T :=
  if hi : ∃ x, Reads (Merkle.hasHeight (Merkle.dimsOf ms).toList)
      (Merkle.maxLogHeight (Merkle.dimsOf ms).toList) 0 0 x ∧ pos x.1 x.2 = i
  then (Merkle.Tree.groupAt ms hi.choose.1 hi.choose.2).toArray else #[]

theorem mmcsRows_pos (ms : List (Merkle.Matrix T)) {L : ℕ} (pos : ℕ → ℕ → Fin L)
    (hpos : ∀ x y, Reads (Merkle.hasHeight (Merkle.dimsOf ms).toList)
      (Merkle.maxLogHeight (Merkle.dimsOf ms).toList) 0 0 x →
      Reads (Merkle.hasHeight (Merkle.dimsOf ms).toList)
        (Merkle.maxLogHeight (Merkle.dimsOf ms).toList) 0 0 y → pos x.1 x.2 = pos y.1 y.2 → x = y)
    (x : ℕ × ℕ) (hx : Reads (Merkle.hasHeight (Merkle.dimsOf ms).toList)
      (Merkle.maxLogHeight (Merkle.dimsOf ms).toList) 0 0 x) :
    mmcsRows ms pos (pos x.1 x.2) = (Merkle.Tree.groupAt ms x.1 x.2).toArray := by
  have hi : ∃ y, Reads (Merkle.hasHeight (Merkle.dimsOf ms).toList)
      (Merkle.maxLogHeight (Merkle.dimsOf ms).toList) 0 0 y ∧ pos y.1 y.2 = pos x.1 x.2 :=
    ⟨x, hx, rfl⟩
  rw [mmcsRows, dite_eq_left hi, hpos _ _ hi.choose_spec.1 hx hi.choose_spec.2]

/-- **The canonical committer computes the root of the salted tree** of a nonempty batch `ms`,
its rows read off `ms` (`mmcsRows`) and its salt tape off `σ`. -/
theorem run_mmcsCommit_canonical {S K D : Type} (f : K → D) (rowKey : Array (T ⊕ S) → K)
    (nodeKey : D → D → K) (ms : List (Merkle.Matrix T)) (hne : ms ≠ [])
    (σ : Fin (mmcsSize (Merkle.hasHeight (Merkle.dimsOf ms).toList)
      (Merkle.maxLogHeight (Merkle.dimsOf ms).toList)) → S) :
    (mmcsCommit (saltedKey rowKey) nodeKey (Merkle.hasHeight (Merkle.dimsOf ms).toList)
      (Merkle.maxLogHeight (Merkle.dimsOf ms).toList)
      (mmcsPos (Merkle.hasHeight (Merkle.dimsOf ms).toList)
        (Merkle.maxLogHeight (Merkle.dimsOf ms).toList))
      (mmcsRows ms (mmcsPos (Merkle.hasHeight (Merkle.dimsOf ms).toList)
        (Merkle.maxLogHeight (Merkle.dimsOf ms).toList))) σ).run f =
      Merkle.root (keyHasher f rowKey nodeKey) (saltedMs ms fun h j =>
        σ (mmcsPos (Merkle.hasHeight (Merkle.dimsOf ms).toList)
          (Merkle.maxLogHeight (Merkle.dimsOf ms).toList) h j)) := by
  have htop := hasHeight_maxLogHeight_of_ne_nil (dims := (Merkle.dimsOf ms).toList) (by
    intro h
    exact hne (List.length_eq_zero_iff.mp (by simpa using congrArg List.length h)))
  exact run_mmcsCommit f rowKey nodeKey ms hne _ _ σ fun x hx =>
    mmcsRows_pos ms _ (mmcsPos_injOn htop) x hx

end Pos

/-! ## HVZK of the hiding STARK's commitment -/

section HidingHvzk

variable {X : Type u} {D : Type v} [DecidableEq X] [Fintype D] [Nonempty D]
  {T S : Type} [Fintype S] [Nonempty S]

/-- **HVZK of `hidingMmcs` commitments with openings.** For a nonempty batch of dimensions `dims`,
the committer of the salted tree of `hidingMmcs` (salted inputs `saltedKey rowKey`, canonical
positions `mmcsPos`) with an injective `rowKey` and compressions injective in their left digest
meets `HvzkRom` with loss
`mmcsLs * (N / card S) + mmcsNn * (N / card D) + 2 * ((Q2 + N) * (|U| / card S))`,
`N = mmcsQ (hasHeight dims) (maxLogHeight dims) 0`. -/
theorem hvzkRom_hidingMmcs {St Wt Rho Rho' : Type*} [Fintype Rho] [Nonempty Rho] [Fintype Rho']
    [Nonempty Rho'] (Rel : St → Wt → Prop) (d0 : D) (rowKey : Array (T ⊕ S) → X)
    (hrow : Function.Injective rowKey) (nodeKey : D → D → X)
    (hnode : ∀ a b a' b', nodeKey a b = nodeKey a' b' → a = a') (dims : List Dimensions)
    (hdims : dims ≠ [])
    (op : Fin (mmcsSize (Merkle.hasHeight dims) (Merkle.maxLogHeight dims)) → Bool)
    (rowsOf : St → Wt → Rho →
      Fin (mmcsSize (Merkle.hasHeight dims) (Merkle.maxLogHeight dims)) → Array T)
    (simRows : St → Rho' →
      Fin (mmcsSize (Merkle.hasHeight dims) (Merkle.maxLogHeight dims)) → Array T)
    (dummy : Array T) (hlaw : OpenedRowsLaw Rel op rowsOf simRows) (Q2 : ℕ) :
    HvzkRom Rel
      (openProve (mmcsCommit (saltedKey rowKey) nodeKey (Merkle.hasHeight dims)
        (Merkle.maxLogHeight dims) (mmcsPos (Merkle.hasHeight dims) (Merkle.maxLogHeight dims)))
        op rowsOf)
      (openSim d0 (mmcsCommit (saltedKey rowKey) nodeKey (Merkle.hasHeight dims)
        (Merkle.maxLogHeight dims) (mmcsPos (Merkle.hasHeight dims) (Merkle.maxLogHeight dims)))
        op dummy simRows (mmcsQ (Merkle.hasHeight dims) (Merkle.maxLogHeight dims) 0)) Q2
      ((mmcsLs (Merkle.hasHeight dims) (Merkle.maxLogHeight dims) 0 : ℝ) *
          ((mmcsQ (Merkle.hasHeight dims) (Merkle.maxLogHeight dims) 0 : ℝ) / Fintype.card S) +
        (mmcsNn (Merkle.hasHeight dims) (Merkle.maxLogHeight dims) 0 : ℝ) *
          ((mmcsQ (Merkle.hasHeight dims) (Merkle.maxLogHeight dims) 0 : ℝ) / Fintype.card D) +
        2 * (((Q2 : ℝ) + mmcsQ (Merkle.hasHeight dims) (Merkle.maxLogHeight dims) 0) *
          ((unopenedIdx op).length / Fintype.card S))) :=
  hvzkRom_mmcs Rel d0 (saltedKey rowKey) (saltedKey_injective hrow) nodeKey hnode _ _ _
    (mmcsPos_injOn (hasHeight_maxLogHeight_of_ne_nil hdims)) op rowsOf simRows dummy hlaw Q2

end HidingHvzk

end Cryptix.CertiFRI.Oracle
