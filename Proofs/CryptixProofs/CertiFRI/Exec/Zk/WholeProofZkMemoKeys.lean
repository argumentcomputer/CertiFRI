import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoUnpred

/-!
# Unpredictability from where the queried keys come from

A fixed key `x` ends in the log of a run only if the run queries it. If every key the run
queries either carries, at a position fixed by the key, a digest that is an answer of the log
before the query, or carries one of the run's uniform salts, then `x` is logged only if one of at
most `|W x|` fixed digests is an answer of the log, or one of the salts is the salt `x` carries.
The first event has probability at most `N · |W x| / |Digest|` over a lazily sampled oracle (each
fresh answer is uniform, `prob_hasBad_le`) and over the `B` programmed answers of a stream; the
second at most `(nF + 3) · H · L / |Salt|` over the salt table. Neither counts collisions of the
run's own queries.

* `QOK Q c l`: every query of every outcome of `c` from `l` satisfies `Q` at the log before it.
* `prob_mem_keys_le_of_QOK`, `avg_ind_mem_keys_progRun_le`: the lazily sampled and the stream
  bounds.
* `avg_saltHit_le`: the salt bound.
* `CodeKeysFrom pk fuel W` (named): every query of the memoized code on a statement whose table
  covers the fixed tree, for an algebraic part whose trees fit the salt table, carries an answer
  digest at a position of `W st x`, or a salt of the table.
* `proverUnpredictable_of_keys`, `simUnpredictable_of_keys`: `ProverUnpredictable` and
  `SimUnpredictable` of the whole prover and of the simulator from `CodeKeysFrom`, at
  `N · w / |Digest| + (nF + 3) · H · L / |Salt|` (`N ≤ B` the query bound, `w` a bound on
  `|W st x|`), the shape of `unpredLossK`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.P3.ByteZk (progRun progRun_queryBind_of_lookup progRun_queryBind_of_fresh)
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-! ## Queries that satisfy a condition at the log before them -/

section QOK

universe u v w

variable {X : Type u} {Ans : Type v} [DecidableEq X]

/-- Every query of every outcome of `c` from `l` satisfies `Q` at the log before it. -/
def QOK (Q : Log (fun _ : X => Ans) → X → Prop) {α : Type w} :
    OracleComp (fun _ : X => Ans) α → Log (fun _ : X => Ans) → Prop
  | .pure _, _ => True
  | .queryBind x k, l => Q l x ∧ ∀ y, (l.dlookup x = some y → QOK Q (k y) l) ∧
      (l.dlookup x = none → QOK Q (k y) (l ++ [⟨x, y⟩]))

variable {Q : Log (fun _ : X => Ans) → X → Prop}

/-- `QOK` along `bind`. -/
theorem QOK.bind {α β : Type w} {c : OracleComp (fun _ : X => Ans) α}
    {g : α → OracleComp (fun _ : X => Ans) β} {l : Log (fun _ : X => Ans)} (hc : QOK Q c l)
    (hg : ∀ a l', Outcome c l a l' → QOK Q (g a) l') : QOK Q (c.bind g) l := by
  induction c generalizing l with
  | pure a => exact hg a l ⟨rfl, rfl⟩
  | queryBind x k ih =>
    refine ⟨hc.1, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · exact ih y ((hc.2 y).1 hy) fun a l' ho =>
        hg a l' ((outcome_queryBind_of_lookup hy k a l').mpr ho)
    · exact ih y ((hc.2 y).2 hy) fun a l' ho =>
        hg a l' ((outcome_queryBind_of_fresh hy k a l').mpr ⟨y, ho⟩)

/-- **A logged key satisfies the condition at a prefix of the final log**, or was logged
already. -/
theorem QOK.keys {α : Type w} {c : OracleComp (fun _ : X => Ans) α}
    {l l' : Log (fun _ : X => Ans)} {a : α} (hc : QOK Q c l) (ho : Outcome c l a l')
    {x : X} (hx : x ∈ l'.keys) : x ∈ l.keys ∨ ∃ l₀, l₀ <+: l' ∧ Q l₀ x := by
  induction c generalizing l with
  | pure a' =>
    obtain ⟨-, rfl⟩ := ho
    exact Or.inl hx
  | queryBind z k ih =>
    cases hz : l.dlookup z with
    | some y =>
      exact ih y ((hc.2 y).1 hz) ((outcome_queryBind_of_lookup hz k a l').mp ho)
    | none =>
      obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh hz k a l').mp ho
      rcases ih y ((hc.2 y).2 hz) hy with h | h
      · rw [List.keys_append, List.mem_append] at h
        rcases h with h | h
        · exact Or.inl h
        · simp only [List.keys, List.map_cons, List.map_nil, List.mem_singleton] at h
          subst h
          exact Or.inr ⟨l, (List.prefix_append l _).trans hy.prefix, hc.1⟩
      · exact Or.inr h

omit [DecidableEq X] in
/-- An entry of a prefix of the final log is an entry of it. -/
theorem mem_of_prefix_mem {l₀ l' : Log (fun _ : X => Ans)} (h : l₀ <+: l')
    {e : Σ _ : X, Ans} (he : e ∈ l₀) : e ∈ l' :=
  h.subset he

end QOK

/-! ## The bound over a lazily sampled oracle -/

section Lazy

variable {X : Type} {Ans : Type} [DecidableEq X] [Fintype Ans] [Nonempty Ans]

/-- The condition: some entry of the log answers a digest of `W x`, or `S x`. -/
def AnsOr (W : X → Finset Ans) (S : X → Prop) (l : Log (fun _ : X => Ans)) (x : X) : Prop :=
  (∃ e ∈ l, e.2 ∈ W x) ∨ S x

/-- **A fixed key is logged** with probability at most `N · |W x| / |Ans|` unless `S x`. -/
theorem prob_mem_keys_le_of_QOK (W : X → Finset Ans) (S : X → Prop) {α : Type}
    {c : OracleComp (fun _ : X => Ans) α} {N : ℕ} (hc : c.QueryBound N)
    (hq : QOK (AnsOr W S) c []) (x : X) :
    prob (fun _ P => x ∈ P.keys) c [] ≤
      N * (((W x).card : ℝ) / Fintype.card Ans) + DecodeZk.ind (S x) := by
  by_cases hS : S x
  · rw [show DecodeZk.ind (S x) = 1 by unfold DecodeZk.ind; simp [hS]]
    have := prob_le_one (fun _ P => x ∈ P.keys) c []
    have : (0 : ℝ) ≤ N * (((W x).card : ℝ) / Fintype.card Ans) := by positivity
    linarith
  rw [DecodeZk.ind_of_not hS, add_zero]
  have hmono : prob (fun _ P => x ∈ P.keys) c [] ≤
      prob (fun _ P => HasBad (fun _ _ y => y ∈ W x) P) c [] := by
    refine prob_mono_of_outcome fun a P ho hx => ?_
    rcases hq.keys ho hx with h | ⟨l₀, hl₀, h⟩
    · simp [List.keys] at h
    · rcases h with ⟨e, he, hW⟩ | h
      · obtain ⟨l₁, l₂, hP⟩ := List.append_of_mem (mem_of_prefix_mem hl₀ he)
        exact ⟨l₁, e, l₂, hP, Nat.zero_le _, hW⟩
      · exact absurd h hS
  refine hmono.trans ((prob_hasBad_le (ε := fun _ => ((W x).card : ℝ) / Fintype.card Ans)
    (fun _ => by positivity) (fun l z _ => ?_) hc).trans (le_of_eq ?_))
  · refine ⟨W x, le_of_eq ?_, fun y hy => hy⟩
    have : (Fintype.card Ans : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  · simp

end Lazy

/-! ## The bound over a stream of answers -/

section Stream

variable {X : Type} {Ans : Type} [DecidableEq X] [Fintype Ans] [Inhabited Ans]

omit [Fintype Ans] in
/-- The answers of a programmed run with at most as many queries as the stream holds are entries
of the start log or of the stream. -/
theorem mem_progRun_of {α : Type} :
    ∀ (c : OracleComp (fun _ : X => Ans) α) {N : ℕ}, c.QueryBound N →
      ∀ (l : Log (fun _ : X => Ans)) (ω : List Ans), N ≤ ω.length →
        ∀ e ∈ (progRun c l ω).2, e ∈ l ∨ e.2 ∈ ω
  | .pure _, _, _, l, ω, _ => fun e he => Or.inl he
  | .queryBind z k, N, hc, l, ω, hN => by
    cases N with
    | zero => exact absurd hc (queryBound_queryBind_zero (Y := fun _ : X => Ans) z k)
    | succ N =>
      cases hz : l.dlookup z with
      | some y =>
        rw [progRun_queryBind_of_lookup hz]
        exact mem_progRun_of (k y) ((hc y).mono (Nat.le_succ N)) l ω (by omega)
      | none =>
        cases ω with
        | nil => simp at hN
        | cons y ω =>
          rw [progRun_queryBind_of_fresh hz]
          intro e he
          rcases mem_progRun_of (k y) (hc y) _ ω (by simp at hN; omega) e he with h | h
          · rcases List.mem_append.mp h with h | h
            · exact Or.inl h
            · rw [List.mem_singleton] at h
              subst h
              exact Or.inr List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem _ h)

omit [Fintype Ans] in
/-- **A fixed key is logged by a programmed run** for at most a fraction `B · |W x| / |Ans|` of
the streams of `B` answers, unless `S x`. -/
theorem ind_mem_keys_progRun_le (W : X → Finset Ans) (S : X → Prop) {α : Type}
    {c : OracleComp (fun _ : X => Ans) α} {N B : ℕ} (hc : c.QueryBound N) (hNB : N ≤ B)
    (hq : QOK (AnsOr W S) c []) (x : X) (ω : Fin B → Ans) :
    DecodeZk.ind (x ∈ (progRun c [] (List.ofFn ω)).2.keys) ≤
      DecodeZk.ind (∃ i, ω i ∈ W x) + DecodeZk.ind (S x) := by
  refine (DecodeZk.ind_mono fun hx => ?_).trans (DecodeZk.ind_or_le _ _)
  rcases hq.keys (outcome_progRun c [] (List.ofFn ω)) hx with h | ⟨l₀, hl₀, h⟩
  · simp [List.keys] at h
  · rcases h with ⟨e, he, hW⟩ | h
    · rcases mem_progRun_of c hc [] (List.ofFn ω) (by simpa using hNB) e
        (mem_of_prefix_mem hl₀ he) with h | h
      · simp at h
      · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
        exact Or.inl ⟨i, hi ▸ hW⟩
    · exact Or.inr h

/-- The fraction of streams of `B` answers with an answer in `W`. -/
theorem avg_ind_exists_mem_le (W : Finset Ans) (B : ℕ) :
    avg (fun ω : Fin B → Ans => DecodeZk.ind (∃ i, ω i ∈ W)) ≤
      B * ((W.card : ℝ) / Fintype.card Ans) := by
  classical
  have key := avg_ind_exists_le (List.finRange B)
    (fun (i : Fin B) (ω : Fin B → Ans) => ω i ∈ W)
    (δ := (W.card : ℝ) / Fintype.card Ans) fun i _ => by
      rw [← avg_indicator,
        avg_pi_eval (F := fun _ => Ans) i (fun a => if a ∈ W then (1 : ℝ) else 0),
        avg_indicator]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_le_card
        (fun a ha => (Finset.mem_filter.mp ha).2))) (Nat.cast_nonneg _)
  rw [List.length_finRange] at key
  refine le_of_eq_of_le (congrArg avg (funext fun ω => ?_)) key
  unfold DecodeZk.ind
  simp

end Stream

/-! ## The salts -/

section Salts

variable {nF H L : ℕ}

/-- Some salt of the table is the last sixteen bytes of the payload of `x`. -/
def SaltHit (σ : SaltRnd nF H L) (x : DomainSep.KeyedInput) : Prop :=
  ∃ t h j, (σ t h j).toBytes.data.toList <:+ x.payload.data.toList

theorem salt_eq_of_suffix {s₁ s₂ : Wire.Salt} {p : List UInt8}
    (h₁ : s₁.toBytes.data.toList <:+ p) (h₂ : s₂.toBytes.data.toList <:+ p) : s₁ = s₂ := by
  have hl : s₁.toBytes.data.toList.length = s₂.toBytes.data.toList.length := by
    rw [DomainSep.salt_toBytes_length, DomainSep.salt_toBytes_length]
  have hs := (List.suffix_of_suffix_length_le h₁ h₂ hl.le).eq_of_length hl
  refine DomainSep.salt_toBytes_injective ?_
  cases h1 : s₁.toBytes
  cases h2 : s₂.toBytes
  rw [h1, h2] at hs
  simp only at hs
  rw [Array.toList_inj] at hs
  rw [hs]

theorem ind_eq_ite (p : Prop) [Decidable p] : DecodeZk.ind p = if p then (1 : ℝ) else 0 := by
  unfold DecodeZk.ind
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem avg_ite_eq_avg_ind {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    avg (fun a => if p a then (1 : ℝ) else 0) = avg (fun a => DecodeZk.ind (p a)) :=
  congrArg avg (funext fun _ => (ind_eq_ite _).symm)

/-- A predicate that holds at most once has average indicator at most `1 / |α|`. -/
theorem avg_ind_le_of_unique {α : Type*} [Fintype α] (p : α → Prop)
    (hp : ∀ a b, p a → p b → a = b) :
    avg (fun a => DecodeZk.ind (p a)) ≤ 1 / Fintype.card α := by
  classical
  rw [← avg_ite_eq_avg_ind, avg_indicator]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have : (Finset.univ.filter p).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      hp a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  exact_mod_cast this

/-- **A fixed key carries a salt of the table** for at most a fraction
`(nF + 3) · H · L / |Salt|` of the salt tables. -/
theorem avg_saltHit_le (x : DomainSep.KeyedInput) :
    avg (fun σ : SaltRnd nF H L => DecodeZk.ind (SaltHit σ x)) ≤
      ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) := by
  classical
  let P : List UInt8 := x.payload.data.toList
  let xs : List (Fin (nF + 3) × Fin H × Fin L) := Finset.univ.toList
  have key := avg_ind_exists_le xs
    (fun (c : Fin (nF + 3) × Fin H × Fin L) (σ : SaltRnd nF H L) =>
      (σ c.1 c.2.1 c.2.2).toBytes.data.toList <:+ P)
    (δ := 1 / (Fintype.card Wire.Salt : ℝ)) fun c _ => by
      rw [← avg_indicator, avg_ite_eq_avg_ind]
      rw [avg_pi_eval (F := fun _ => Fin H → Fin L → Wire.Salt) c.1
        (fun τ => DecodeZk.ind ((τ c.2.1 c.2.2).toBytes.data.toList <:+ P))]
      rw [avg_pi_eval (F := fun _ => Fin L → Wire.Salt) c.2.1
        (fun τ => DecodeZk.ind ((τ c.2.2).toBytes.data.toList <:+ P))]
      rw [avg_pi_eval (F := fun _ => Wire.Salt) c.2.2
        (fun s => DecodeZk.ind (s.toBytes.data.toList <:+ P))]
      exact avg_ind_le_of_unique _ fun a b ha hb => salt_eq_of_suffix ha hb
  have hlen : (xs.length : ℝ) = ((nF + 3) * H * L : ℕ) := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.mul_assoc]
  rw [hlen] at key
  refine le_of_eq_of_le (congrArg avg (funext fun σ => ?_)) key
  rw [ind_eq_ite]
  refine if_congr ⟨fun ⟨t, h, j, hs⟩ => ⟨(t, h, j), Finset.mem_toList.mpr (Finset.mem_univ _), hs⟩,
    fun ⟨c, _, hs⟩ => ⟨c.1, c.2.1, c.2.2, hs⟩⟩ rfl rfl

end Salts

/-! ## Unpredictability of the keyed prover and of the simulator -/

section Unpred

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

/-- **Where the keys of the memoized code come from** (named, deterministic). For every
statement whose table covers the fixed tree, every algebraic part with `Ok` (trees that fit the
salt table) and every salt table: every query of every outcome of the memoized code from the
empty log carries, at a position `W st x` fixes, a digest answered earlier in the log (node
inputs: the left child; transcript inputs: the state's leading digest, or the stage-1 root in
the first message), or a salt of the table (salted leaf inputs). -/
def CodeKeysFrom (pk : ProvingKey) (fuel : ℕ) (W : KStmt → DomainSep.KeyedInput → Finset Digest)
    (Ok : HidingAlg → Prop) (nF H L : ℕ) : Prop :=
  ∀ (st : KStmt) (alg : HidingAlg) (σ : SaltRnd nF H L),
    Cover (saltedMats pk.fixed pk.fixedSalt) st.2 → Ok alg →
      QOK (AnsOr (W st) (SaltHit σ)) (codeK pk fuel st alg (saltsOf σ)) []

/-- **`ProverUnpredictable` of the whole prover from `CodeKeysFrom`**, for any relation whose
statements carry a covering table, at `N · w / |Digest| + (nF + 3) · H · L / |Salt|`. -/
theorem proverUnpredictable_of_keys (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    {W : KStmt → DomainSep.KeyedInput → Finset Digest} {Ok : HidingAlg → Prop} {N wd : ℕ}
    (hK : CodeKeysFrom pk fuel W Ok nF H L) (hok : ∀ wt r, Ok (algOf wt r))
    (hq : ∀ st wt ρ, (wholeProve C₀ pk fuel algOf nF H L st wt ρ).QueryBound N)
    (hw : ∀ st x, (W st x).card ≤ wd) :
    ProverUnpredictable Rel (wholeProve C₀ pk fuel algOf nF H L)
      (N * ((wd : ℝ) / Fintype.card Digest) +
        ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) := by
  intro st wt hR x
  have hpt : ∀ ρ : Rand C₀ WR × SaltRnd nF H L,
      prob (fun _ P => x ∈ P.keys) (wholeProve C₀ pk fuel algOf nF H L st wt ρ) [] ≤
        N * ((wd : ℝ) / Fintype.card Digest) + DecodeZk.ind (SaltHit ρ.2 x) := fun ρ => by
    refine (prob_mem_keys_le_of_QOK (W st) (SaltHit ρ.2) (hq st wt ρ)
      (hK st (algOf wt ρ.1) ρ.2 (hcov st wt hR) (hok wt ρ.1)) x).trans (add_le_add ?_ le_rfl)
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
    exact_mod_cast hw st x
  have hs : avg (fun ρ : Rand C₀ WR × SaltRnd nF H L => DecodeZk.ind (SaltHit ρ.2 x)) =
      avg (fun σ : SaltRnd nF H L => DecodeZk.ind (SaltHit σ x)) := by
    rw [avg_prod]
    show avg (fun _ : Rand C₀ WR => avg (fun σ : SaltRnd nF H L => DecodeZk.ind (SaltHit σ x))) =
      _
    exact avg_const _
  refine (avg_mono hpt).trans ?_
  rw [avg_add, avg_const, hs]
  exact add_le_add le_rfl (avg_saltHit_le x)

/-- **`SimUnpredictable` of the simulator from `CodeKeysFrom`**, at
`B · w / |Digest| + (nF + 3) · H · L / |Salt|`. -/
theorem simUnpredictable_of_keys (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2)
    (fuel : ℕ) (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) {β : Type}
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    {W : KStmt → DomainSep.KeyedInput → Finset Digest} {Ok : HidingAlg → Prop} {N wd : ℕ}
    (hK : CodeKeysFrom pk fuel W Ok nF H L) (hok : ∀ cl c v, Ok (lay cl c v))
    (hq : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound N) (hNB : N ≤ B)
    (hw : ∀ st x, (W st x).card ≤ wd) :
    SimUnpredictable Rel (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec V lay nF H L B)
      (B * ((wd : ℝ) / Fintype.card Digest) +
        ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) := by
  classical
  intro st wt hR x
  rw [← avg_indicator, avg_ite_eq_avg_ind]
  have hpt : ∀ ρ' : (∀ y : Cf, HCoreM rd (dec y)) × SaltRnd nF H L × (Fin B → Digest),
      DecodeZk.ind (x ∈ (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec V lay nF H L B st
        ρ').2.keys) ≤
        DecodeZk.ind (∃ i, ρ'.2.2 i ∈ W st x) + DecodeZk.ind (SaltHit ρ'.2.1 x) := fun ρ' =>
    ind_mem_keys_progRun_le (W st) (SaltHit ρ'.2.1) (hq st _ _ ρ'.2.1) hNB
      (hK st _ ρ'.2.1 (hcov st wt hR) (hok _ _ _)) x ρ'.2.2
  refine (avg_mono hpt).trans ?_
  have e1 : avg (fun ρ' : (∀ y : Cf, HCoreM rd (dec y)) × SaltRnd nF H L × (Fin B → Digest) =>
      DecodeZk.ind (∃ i, ρ'.2.2 i ∈ W st x)) =
      avg (fun ω : Fin B → Digest => DecodeZk.ind (∃ i, ω i ∈ W st x)) := by
    rw [avg_prod]
    show avg (fun _ : ∀ y : Cf, HCoreM rd (dec y) =>
      avg (fun q : SaltRnd nF H L × (Fin B → Digest) => DecodeZk.ind (∃ i, q.2 i ∈ W st x))) = _
    rw [avg_const, avg_prod]
    show avg (fun _ : SaltRnd nF H L =>
      avg (fun ω : Fin B → Digest => DecodeZk.ind (∃ i, ω i ∈ W st x))) = _
    exact avg_const _
  have e2 : avg (fun ρ' : (∀ y : Cf, HCoreM rd (dec y)) × SaltRnd nF H L × (Fin B → Digest) =>
      DecodeZk.ind (SaltHit ρ'.2.1 x)) =
      avg (fun σ : SaltRnd nF H L => DecodeZk.ind (SaltHit σ x)) := by
    rw [avg_prod]
    show avg (fun _ : ∀ y : Cf, HCoreM rd (dec y) =>
      avg (fun q : SaltRnd nF H L × (Fin B → Digest) => DecodeZk.ind (SaltHit q.1 x))) = _
    rw [avg_const, avg_prod]
    show avg (fun σ : SaltRnd nF H L =>
      avg (fun _ : Fin B → Digest => DecodeZk.ind (SaltHit σ x))) = _
    exact congrArg avg (funext fun σ => avg_const _)
  rw [avg_add, e1, e2]
  exact add_le_add (avg_ind_exists_mem_le (W st x) B |>.trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hw st x)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))) (avg_saltHit_le x)

end Unpred

end Cryptix.CertiFRI.Zk.WholeProof
