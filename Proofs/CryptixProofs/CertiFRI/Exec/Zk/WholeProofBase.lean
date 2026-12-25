import CryptixProofs.CertiFRI.Exec.Zk.HidingProverComplete
import CryptixProofs.CertiFRI.Exec.Zk.HidingHeightsAveraged
import CryptixProofs.CertiFRI.P3.ByteZkObligations
import CryptixProofs.CertiFRI.P3.DecodeZk

/-!
# Whole-proof zero knowledge: the common objects

The objects of whole-proof zero knowledge that do not depend on the prover's code: lazily
sampled hybrids, the uniform salt tables, the witness, the challenges of a stream run, the
bad-challenge bound and the law of the algebraic sample, programmed runs and hidden keys.

## Hybrids and salts

* `LazyClose`, `HvzkRom.of_lazyClose`: two witness-dependent lazily sampled runs that every
  bounded distinguisher separates by at most `ε`; HVZK transfers along them.
* `SaltRnd nF H L`, `tapeOf`, `saltsOf`: finitely many uniform salts read as the prover's tapes.
* `Wit n w P`: the traces and the initial accumulators of the batch model.

## Challenges and bad records

* `logOracle`, `streamChal`: the challenges of the honest run answered by a stream `ω`, read
  from the oracle its programmed log defines.
* `WholeBadBound`: the challenge record of the stream run on `dummy` fails `Good` with
  probability at most `ε`. The record map reads the claims (`toC cl c`): the numerators of the
  batch circuit read the lookup sum of the claims.
* `StreamAlgLaw`, `wholeBadBound_of_law`: the bad-challenge bound from the law of the algebraic
  sample and `avg_algBad_betaBad_le`.

## Programmed runs

* `outcome_progRun`: a programmed run is an outcome of the lazily sampled run.
* `progRun_fst_eq_run`: the result of a programmed run is the run against the oracle of its
  own final log (a repeated query reads the logged answer, the first entry of its key).
* `ProgFresh c l ω`: every query of the programmed run is fresh. `streamRun_eq_progRun` (with
  fresh queries the stream run is the programmed run) and `avg_not_progFresh_le` (the stream
  probability of a repeated query is at most the lazily sampled probability that the final log
  is shorter than `N` new entries).

## Hidden keys

`abs_avg_accept_sub_le`: two families of outputs whose proofs agree and whose logs agree with a
common middle log outside hidden keys, except on a bad event, are separated by every
distinguisher by at most the bad probability plus the probabilities that the distinguisher,
run from the middle log, queries a hidden key.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.P3.ByteZk (progRun progRun_pure progRun_queryBind_of_lookup
  progRun_queryBind_of_fresh expect_eq_avg_progRun algBad rejBad chainBad)
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Merkle (dimsOf)
open Polynomial

/-! ## Hybrids of lazily sampled runs -/

section Hybrid

universe u v

variable {X : Type u} {Y : X → Type v} [DecidableEq X] [∀ x, Fintype (Y x)]
variable {St Wt Pf R₁ R₂ R₃ R' : Type*} [Fintype R₁] [Fintype R₂] [Fintype R₃] [Fintype R']

/-- Two witness-dependent lazily sampled runs, each followed by a distinguisher with at most `Q2`
queries from the final log, accept with probabilities within `ε`. -/
def LazyClose (Rel : St → Wt → Prop) (p₁ : St → Wt → R₁ → OracleComp Y Pf)
    (p₂ : St → Wt → R₂ → OracleComp Y Pf) (Q2 : ℕ) (ε : ℝ) : Prop :=
  ∀ s w, Rel s w → ∀ D : Pf → OracleComp Y Bool, (∀ π, (D π).QueryBound Q2) →
    |avg (fun r => expect (fun π P => expect accept (D π) P) (p₁ s w r) []) -
      avg (fun r => expect (fun π P => expect accept (D π) P) (p₂ s w r) [])| ≤ ε

theorem LazyClose.trans {Rel : St → Wt → Prop} {p₁ : St → Wt → R₁ → OracleComp Y Pf}
    {p₂ : St → Wt → R₂ → OracleComp Y Pf} {p₃ : St → Wt → R₃ → OracleComp Y Pf} {Q2 : ℕ}
    {ε₁ ε₂ : ℝ} (h₁ : LazyClose Rel p₁ p₂ Q2 ε₁) (h₂ : LazyClose Rel p₂ p₃ Q2 ε₂) :
    LazyClose Rel p₁ p₃ Q2 (ε₁ + ε₂) := fun s w hR D hD =>
  (abs_sub_le _ _ _).trans (add_le_add (h₁ s w hR D hD) (h₂ s w hR D hD))

/-- A hybrid followed by a simulator: `HvzkRom` of the hybrid transfers to every prover that is
`LazyClose` to it. -/
theorem HvzkRom.of_lazyClose {Rel : St → Wt → Prop} {p₁ : St → Wt → R₁ → OracleComp Y Pf}
    {p₂ : St → Wt → R₂ → OracleComp Y Pf} {sim : St → R' → Pf × Log Y} {Q2 : ℕ} {ε₁ ε₂ : ℝ}
    (h₁ : LazyClose Rel p₁ p₂ Q2 ε₁) (h₂ : HvzkRom Rel p₂ sim Q2 ε₂) :
    HvzkRom Rel p₁ sim Q2 (ε₁ + ε₂) := fun s w hR D hD =>
  (abs_sub_le _ _ _).trans (add_le_add (h₁ s w hR D hD) (h₂ s w hR D hD))

end Hybrid

/-! ## Finite salt randomness -/

section Salts

/-- Uniform salts: `nF + 3` tapes (stage 1, stage 2, quotient, `nF` folding rounds), each
holding a salt for every log height `< H` and every row `< L`. -/
abbrev SaltRnd (nF H L : ℕ) : Type := Fin (nF + 3) → Fin H → Fin L → Wire.Salt

/-- A finite salt table read as a tape; the default salt outside the table. -/
def tapeOf {H L : ℕ} (σ : Fin H → Fin L → Wire.Salt) : SaltTape := fun h j =>
  if hh : h < H then if hj : j < L then σ ⟨h, hh⟩ ⟨j, hj⟩ else default else default

/-- The salt tapes of the prover. -/
def saltsOf {nF H L : ℕ} (σ : SaltRnd nF H L) : HidingSalts where
  stage1 := tapeOf (σ ⟨0, by omega⟩)
  stage2 := tapeOf (σ ⟨1, by omega⟩)
  quotient := tapeOf (σ ⟨2, by omega⟩)
  fri i := if hi : i < nF then tapeOf (σ ⟨i + 3, by omega⟩) else fun _ _ => default

end Salts

/-! ## The witness -/

/-- The witness: the traces and the initial accumulators. -/
abbrev Wit (n w P : ℕ) : Type := (Fin n → Fin w → GoldilocksField[X]) × (Fin P → Fp3Model)

/-! ## Challenges of the stream run and bad records -/

section Chal

variable {nF H L : ℕ} {Cf : Type}

/-- The oracle a log answers: the entry of the first query of `x`, a default digest if none. -/
def logOracle (l : Log ByteAns) : DomainSep.KeyedInput → Digest :=
  l.toFun fun _ => default

/-- The challenges of the honest run on the algebraic part `alg`, answered by the stream `ω`:
the run's challenges against the oracle its programmed log defines. -/
def streamChal (pk : ProvingKey) (fuel : ℕ) (alg : HidingAlg) (cl : ByteZk.Claims)
    (σ : SaltRnd nF H L) {B : ℕ} (ω : Fin B → Digest) : RunChal :=
  runChalOf (logOracle (progRun (hidingSingleProofO pk alg (saltsOf σ) cl fuel) []
    (List.ofFn ω)).2) pk alg (saltsOf σ) cl fuel

/-- **The bad-challenge bound of the stream run**: for every claims `cl`, the challenge record
`toC cl c` of the stream run on `dummy` (uniform salts and answers) fails `Good` with probability
at most `ε`. -/
def WholeBadBound (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (Good : Cf → Prop) (nF H L B : ℕ) (ε : ℝ) : Prop :=
  ∀ cl : ByteZk.Claims, avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
    DecodeZk.ind (¬ Good (toC cl (streamChal pk fuel dummy cl σω.1 σω.2)))) ≤ ε

/-- **The law of the algebraic sample of the stream run is close to uniform**: for every claims
and every test `f` with values in `[0, 1]`, the expectation of `f` at the algebraic sample
`toAlg (toC c)` of the stream run's challenges is at most its uniform average plus `δ`. This is
`ByteZk.AlgLawClose` for the whole transcript (`δ = chainBad nT + rejBad nBase` expected). -/
def StreamAlgLaw {kOpen : ℕ} (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (toC : RunChal → Cf) (toAlg : Cf → DecodeZk.AlgSample kOpen) (nF H L B : ℕ) (δ : ℝ) : Prop :=
  ∀ (cl : ByteZk.Claims) (f : DecodeZk.AlgSample kOpen → ℝ), (∀ a, 0 ≤ f a) → (∀ a, f a ≤ 1) →
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
      f (toAlg (toC (streamChal pk fuel dummy cl σω.1 σω.2)))) ≤ avg f + δ

/-- **`WholeBadBound` from the law of the algebraic sample**: if every record whose algebraic
sample is not bad is good, the stream run's record fails `Good` with probability at most
`algBad kOpen + 2 / p³ + δ`. -/
theorem wholeBadBound_of_law {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (pk : ProvingKey) (fuel : ℕ)
    (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (toAlg : Cf → DecodeZk.AlgSample kOpen) (Good : Cf → Prop)
    (hgood : ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) → Good x)
    {B : ℕ} {δ : ℝ} (hlaw : ∀ cl, StreamAlgLaw pk fuel dummy (toC cl) toAlg nF H L B δ) :
    WholeBadBound pk fuel dummy toC Good nF H L B
      (algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 + δ) := by
  intro cl
  let f : DecodeZk.AlgSample kOpen → ℝ := fun a =>
    DecodeZk.ind (DecodeZk.AlgBad oR a ∨ DecodeZk.BetaBad a)
  have hf0 : ∀ a, 0 ≤ f a := fun a => DecodeZk.ind_nonneg _
  have hf1 : ∀ a, f a ≤ 1 := fun a => by
    show DecodeZk.ind _ ≤ 1
    unfold DecodeZk.ind
    split <;> norm_num
  have hpt : ∀ σω : SaltRnd nF H L × (Fin B → Digest),
      DecodeZk.ind (¬ Good (toC cl (streamChal pk fuel dummy cl σω.1 σω.2))) ≤
        f (toAlg (toC cl (streamChal pk fuel dummy cl σω.1 σω.2))) := fun σω =>
    DecodeZk.ind_mono fun hng => by
      by_contra hb
      exact hng (hgood _ hb)
  calc _ ≤ avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
          f (toAlg (toC cl (streamChal pk fuel dummy cl σω.1 σω.2)))) := avg_mono hpt
    _ ≤ avg f + δ := hlaw cl cl f hf0 hf1
    _ ≤ algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 + δ := by
        have := DecodeZk.avg_algBad_betaBad_le oR
        linarith

end Chal

/-! ## The algebraic view of a FRI record -/

section View

variable {R : ℕ} {Cf : Type}

/-- The multi-arity FRI view at the record `x`, read through `er x`. -/
noncomputable def friV {β : Type} (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model)
    (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model) (s : Cf → Fin R → Fp3Model)
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β) (x : Cf) :
    Fp3Model[X] → (Fin R → Fp3Model[X]) → β :=
  fun G W => er x (friMap (rs x) (cw x) (Q x) (Pq x) (s x) G W)

end View

/-! ## The shipped hiding presets -/

/-- The FRI parameters the hiding verifier ships with: `ultraCompact400KBZk` (the hiding profile
`Profile.ultraCompact400KBZk`), and `compact400KBBalanced`, `compact400KBFast`, at which the hiding
soundness theorems are also stated. The third entry is the record of `FriParams.compact400KBFast`
(`P3/UnpinnedMultiFast.lean`). -/
def hidingPresets : List FriParams :=
  [FriParams.ultraCompact400KBZk, FriParams.compact400KBBalanced,
    { logBlowup := 4, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 62,
      commitPowBits := 0, queryPowBits := 24 }]

/-! ## Programmed runs -/

section ProgRun

universe u v w w'

variable {X : Type u} {Ans : Type v} {α : Type w} [DecidableEq X] [Inhabited Ans]

theorem progRun_queryBind_of_fresh_nil {x : X} {l : Log (fun _ : X => Ans)}
    (h : l.dlookup x = none) (k : Ans → OracleComp (fun _ : X => Ans) α) :
    progRun (.queryBind x k) l [] = progRun (k default) (l ++ [⟨x, default⟩]) [] := by
  simp only [progRun, h]

/-- A programmed run is an outcome of the lazily sampled run. -/
theorem outcome_progRun (c : OracleComp (fun _ : X => Ans) α) :
    ∀ (l : Log (fun _ : X => Ans)) (ω : List Ans),
      Outcome c l (progRun c l ω).1 (progRun c l ω).2 := by
  induction c with
  | pure a => exact fun l ω => ⟨rfl, rfl⟩
  | queryBind x k ih =>
    intro l ω
    cases hx : l.dlookup x with
    | some y =>
      rw [progRun_queryBind_of_lookup hx, outcome_queryBind_of_lookup hx]
      exact ih y l ω
    | none =>
      rw [outcome_queryBind_of_fresh hx]
      cases ω with
      | nil =>
        rw [progRun_queryBind_of_fresh_nil hx]
        exact ⟨default, ih default _ []⟩
      | cons y ω =>
        rw [progRun_queryBind_of_fresh hx]
        exact ⟨y, ih y _ ω⟩

/-- **The programmed run is the run against the oracle of its log.** The result of
`progRun c l ω` is the result of `c` against the function its final log defines, completed by
any `f`: a query found in the log reads the logged answer, a fresh one appends the answer it
gets, and a key's first entry is the answer the function gives. -/
theorem progRun_fst_eq_run (c : OracleComp (fun _ : X => Ans) α) (l : Log (fun _ : X => Ans))
    (ω : List Ans) (f : X → Ans) :
    (progRun c l ω).1 = c.run (Log.toFun (progRun c l ω).2 f) :=
  ((outcome_progRun c l ω).run_toFun f).symm

/-- A programmed run appends at most the query bound to the log. -/
theorem progRun_length_le {c : OracleComp (fun _ : X => Ans) α} {N : ℕ} (hc : c.QueryBound N)
    (l : Log (fun _ : X => Ans)) (ω : List Ans) :
    (progRun c l ω).2.length ≤ l.length + N :=
  (outcome_progRun c l ω).length_le hc

/-- A programmed run followed by a function of its result. -/
theorem progRun_bind_pure {β : Type w'} (c : OracleComp (fun _ : X => Ans) α) (g : α → β) :
    ∀ (l : Log (fun _ : X => Ans)) (ω : List Ans),
      progRun (c.bind fun a => .pure (g a)) l ω = (g (progRun c l ω).1, (progRun c l ω).2) := by
  induction c with
  | pure a => exact fun l ω => rfl
  | queryBind x k ih =>
    intro l ω
    rw [queryBind_bind]
    cases hx : l.dlookup x with
    | some y =>
      rw [progRun_queryBind_of_lookup hx, progRun_queryBind_of_lookup hx]
      exact ih y l ω
    | none =>
      cases ω with
      | nil =>
        rw [progRun_queryBind_of_fresh_nil hx, progRun_queryBind_of_fresh_nil hx]
        exact ih default _ []
      | cons y ω =>
        rw [progRun_queryBind_of_fresh hx, progRun_queryBind_of_fresh hx]
        exact ih y _ ω

/-- Every query of the programmed run `progRun c l ω` is fresh: none finds its key in the log. -/
def ProgFresh : OracleComp (fun _ : X => Ans) α → Log (fun _ : X => Ans) → List Ans → Prop
  | .pure _, _, _ => True
  | .queryBind x k, l, ω => l.dlookup x = none ∧
      ProgFresh (k (ω.headD default)) (l ++ [⟨x, ω.headD default⟩]) ω.tail

/-- **With fresh queries the stream run is the programmed run**: the stream run answers every
query, fresh or not, by the next answer of the stream, the programmed run only the fresh ones. -/
theorem streamRun_eq_progRun [Fintype Ans] (c : OracleComp (fun _ : X => Ans) α) :
    ∀ (l : Log (fun _ : X => Ans)) (ω : List Ans), ProgFresh c l ω →
      streamRun default c ω l = progRun c l ω := by
  induction c with
  | pure a => exact fun l ω _ => rfl
  | queryBind x k ih =>
    intro l ω hf
    obtain ⟨hx, hk⟩ := hf
    cases ω with
    | nil =>
      rw [progRun_queryBind_of_fresh_nil hx]
      exact ih default _ [] hk
    | cons y ω =>
      rw [progRun_queryBind_of_fresh hx]
      exact ih y _ ω hk

/-- A programmed run with at most `N` queries that appends `N` entries has fresh queries only:
the log grows by one entry at each fresh query and by none at a repeated one. -/
theorem progFresh_of_length {c : OracleComp (fun _ : X => Ans) α} :
    ∀ {N : ℕ}, c.QueryBound N → ∀ (l : Log (fun _ : X => Ans)) (ω : List Ans),
      (progRun c l ω).2.length = l.length + N → ProgFresh c l ω := by
  induction c with
  | pure a => exact fun _ _ _ _ => trivial
  | queryBind x k ih =>
    intro N hc l ω hlen
    cases N with
    | zero => exact absurd hc (queryBound_queryBind_zero (Y := fun _ : X => Ans) x k)
    | succ M =>
      cases hx : l.dlookup x with
      | some y =>
        rw [progRun_queryBind_of_lookup hx] at hlen
        have := progRun_length_le (hc y) l ω
        omega
      | none =>
        refine ⟨hx, ?_⟩
        cases ω with
        | nil =>
          rw [progRun_queryBind_of_fresh_nil hx] at hlen
          show ProgFresh (k default) (l ++ [⟨x, default⟩]) []
          refine ih default (hc default) _ [] ?_
          simp only [List.length_append, List.length_singleton] at hlen ⊢
          omega
        | cons y ω =>
          rw [progRun_queryBind_of_fresh hx] at hlen
          show ProgFresh (k y) (l ++ [⟨x, y⟩]) ω
          refine ih y (hc y) _ ω ?_
          simp only [List.length_append, List.length_singleton] at hlen ⊢
          omega

/-- **Stream freshness from lazily sampled freshness.** For a computation with at most `N ≤ B`
queries, the probability over `B` uniform answers that the programmed run repeats a query is at
most the lazily sampled probability that the run does not append `N` entries to the log. -/
theorem avg_not_progFresh_le [Fintype Ans] (c : OracleComp (fun _ : X => Ans) α) {N B : ℕ}
    (hc : c.QueryBound N) (hNB : N ≤ B) (l : Log (fun _ : X => Ans)) :
    avg (fun ω : Fin B → Ans => DecodeZk.ind (¬ ProgFresh c l (List.ofFn ω))) ≤
      prob (fun _ l' => l'.length ≠ l.length + N) c l := by
  unfold prob
  rw [expect_eq_avg_progRun _ c N B hc hNB l]
  refine avg_mono fun ω => ?_
  by_cases hf : ProgFresh c l (List.ofFn ω)
  · rw [DecodeZk.ind_of_not (not_not.mpr hf)]
    split <;> norm_num
  · have hne : (progRun c l (List.ofFn ω)).2.length ≠ l.length + N := fun h =>
      hf (progFresh_of_length hc l _ h)
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
    unfold DecodeZk.ind
    split <;> norm_num

end ProgRun

/-! ## The programmed honest run -/

section Honest

/-- **The programmed honest run reads one oracle.** The bytes of the programmed run of
`hidingSingleProve` are the encoding of `hidingSingleProofOf G`, for `G` the oracle of its log;
`streamChal` reads its challenges `runChalOf G` from the same oracle. -/
theorem progRun_hidingSingleProve (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (cl : ByteZk.Claims) (fuel : ℕ) (l : Log ByteAns) (ω : List Digest) :
    progRun (hidingSingleProve pk alg salts cl fuel) l ω =
      (Wire.encodeZkSingle (hidingSingleProofOf
          (logOracle (progRun (hidingSingleProofO pk alg salts cl fuel) l ω).2) pk alg salts cl
          fuel),
        (progRun (hidingSingleProofO pk alg salts cl fuel) l ω).2) := by
  unfold hidingSingleProve
  rw [progRun_bind_pure]
  congr 2
  rw [progRun_fst_eq_run _ l ω (fun _ => default), run_hidingSingleProofO]
  rfl

/-- The challenges of the stream run are those of its programmed log. -/
theorem streamChal_eq {nF H L B : ℕ} (pk : ProvingKey) (fuel : ℕ) (alg : HidingAlg)
    (cl : ByteZk.Claims) (σ : SaltRnd nF H L) (ω : Fin B → Digest) :
    streamChal pk fuel alg cl σ ω =
      runChalOf (logOracle (progRun (hidingSingleProve pk alg (saltsOf σ) cl fuel) []
        (List.ofFn ω)).2) pk alg (saltsOf σ) cl fuel := by
  rw [progRun_hidingSingleProve]
  rfl

end Honest

/-! ## Averages -/

section Avg

/-- The average of a function of one coordinate of a uniform family is its uniform average. -/
theorem avg_pi_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)] (i : ι) (f : F i → ℝ) :
    avg (fun ρ : (∀ j, F j) => f (ρ i)) = avg f := by
  rw [← avg_equiv (Equiv.piSplitAt i F).symm (fun ρ => f (ρ i)), avg_prod]
  have e : ∀ a : F i, avg (fun b : ∀ j : {j // j ≠ i}, F j =>
      f ((Equiv.piSplitAt i F).symm (a, b) i)) = f a := fun a => by
    have h : ∀ b : ∀ j : {j // j ≠ i}, F j, (Equiv.piSplitAt i F).symm (a, b) i = a := fun b =>
      congrArg Prod.fst ((Equiv.piSplitAt i F).apply_symm_apply (a, b))
    simp only [h]
    exact avg_const _
  exact congrArg avg (funext e)

/-- Three averages, regrouped. -/
theorem avg_swap3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    avg (fun p : A × B => avg (fun c => f p.1 p.2 c)) =
      avg (fun q : B × C => avg (fun a => f a q.1 q.2)) :=
  calc _ = avg (fun a => avg (fun b => avg (fun c => f a b c))) :=
        avg_prod (fun p : A × B => avg (fun c => f p.1 p.2 c))
    _ = avg (fun b => avg (fun a => avg (fun c => f a b c))) :=
        avg_comm (fun a b => avg (fun c => f a b c))
    _ = avg (fun b => avg (fun c => avg (fun a => f a b c))) :=
        congrArg avg (funext fun b => avg_comm (fun a c => f a b c))
    _ = _ := (avg_prod (fun q : B × C => avg (fun a => f a q.1 q.2))).symm

end Avg

/-! ## Hidden keys -/

section Hidden

universe u v

variable {X : Type u} {Y : X → Type v} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]

/-- **Logs that agree with a middle log outside hidden keys.** If `A₁` and `A₂` agree with `M`
outside the keys `H₁`, resp. `H₂`, a distinguisher accepts from them with probabilities within
the probabilities that, run from `M`, it ends with a key of `H₁`, resp. `H₂`, in its log. -/
theorem abs_expect_accept_sub_le {Pf : Type*} (D : Pf → OracleComp Y Bool) (π : Pf)
    (A₁ A₂ M : Log Y) (H₁ H₂ : X → Prop) (h₁ : ∀ x, ¬ H₁ x → A₁.dlookup x = M.dlookup x)
    (h₂ : ∀ x, ¬ H₂ x → A₂.dlookup x = M.dlookup x) :
    |expect accept (D π) A₁ - expect accept (D π) A₂| ≤
      prob (fun _ L => ∃ x ∈ L.keys, H₁ x) (D π) M +
        prob (fun _ L => ∃ x ∈ L.keys, H₂ x) (D π) M := by
  have g0 : ∀ b : Bool, (0 : ℝ) ≤ if b then 1 else 0 := fun b => by split <;> norm_num
  have g1 : ∀ b : Bool, (if b then (1 : ℝ) else 0) ≤ 1 := fun b => by split <;> norm_num
  have e₁ := abs_expect_agree_sub_le_prob (g := fun b : Bool => if b then (1 : ℝ) else 0)
    g0 g1 A₁ M H₁ h₁ (D π) []
  have e₂ := abs_expect_agree_sub_le_prob (g := fun b : Bool => if b then (1 : ℝ) else 0)
    g0 g1 A₂ M H₂ h₂ (D π) []
  simp only [List.append_nil] at e₁ e₂
  have e₁' : |expect accept (D π) A₁ - expect accept (D π) M| ≤
      prob (fun _ L => ∃ x ∈ L.keys, H₁ x) (D π) M := e₁
  have e₂' : |expect accept (D π) A₂ - expect accept (D π) M| ≤
      prob (fun _ L => ∃ x ∈ L.keys, H₂ x) (D π) M := e₂
  rw [abs_sub_comm] at e₂'
  exact (abs_sub_le _ _ _).trans (add_le_add e₁' e₂')

/-- **Two families of outputs that agree outside hidden keys.** Over a finite space `Ω`, if on
the event `Good` the two outputs carry the same proof and logs that agree with the middle log
`M s` outside the keys `H₁ s`, resp. `H₂ s`, every distinguisher accepts with average
probabilities within the probability of `¬ Good` plus the average probability that, run on the
second proof from `M s`, it ends with a hidden key in its log. -/
theorem abs_avg_accept_sub_le {Ω Pf : Type*} [Fintype Ω] (D : Pf → OracleComp Y Bool)
    (o₁ o₂ : Ω → Pf × Log Y) (M : Ω → Log Y) (H₁ H₂ : Ω → X → Prop) (Good : Ω → Prop)
    (hag : ∀ s, Good s → (o₁ s).1 = (o₂ s).1 ∧
      (∀ x, ¬ H₁ s x → (o₁ s).2.dlookup x = (M s).dlookup x) ∧
      (∀ x, ¬ H₂ s x → (o₂ s).2.dlookup x = (M s).dlookup x)) :
    |avg (fun s => expect accept (D (o₁ s).1) (o₁ s).2) -
        avg (fun s => expect accept (D (o₂ s).1) (o₂ s).2)| ≤
      avg (fun s => DecodeZk.ind (¬ Good s)) +
        avg (fun s => prob (fun _ L => ∃ x ∈ L.keys, H₁ s x) (D (o₂ s).1) (M s) +
          prob (fun _ L => ∃ x ∈ L.keys, H₂ s x) (D (o₂ s).1) (M s)) := by
  rw [← avg_add]
  refine (abs_avg_sub_le_avg _ _).trans (avg_mono fun s => ?_)
  have p₁ := prob_nonneg (fun _ L => ∃ x ∈ L.keys, H₁ s x) (D (o₂ s).1) (M s)
  have p₂ := prob_nonneg (fun _ L => ∃ x ∈ L.keys, H₂ s x) (D (o₂ s).1) (M s)
  by_cases hg : Good s
  · obtain ⟨hπ, h₁, h₂⟩ := hag s hg
    rw [DecodeZk.ind_of_not (not_not.mpr hg), zero_add, hπ]
    exact abs_expect_accept_sub_le D (o₂ s).1 _ _ (M s) (H₁ s) (H₂ s) h₁ h₂
  · have hi : DecodeZk.ind (¬ Good s) = 1 := by unfold DecodeZk.ind; simp [hg]
    rw [hi]
    have a0 := expect_nonneg_of accept_nonneg (D (o₁ s).1) (o₁ s).2
    have a1 := expect_le_one_of accept_le_one (D (o₁ s).1) (o₁ s).2
    have b0 := expect_nonneg_of accept_nonneg (D (o₂ s).1) (o₂ s).2
    have b1 := expect_le_one_of accept_le_one (D (o₂ s).1) (o₂ s).2
    rw [abs_le]
    constructor <;> linarith

/-- `abs_avg_accept_sub_le` over a product space, as iterated averages. -/
theorem abs_avg_accept_sub_le₂ {Ω₁ Ω₂ Pf : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (D : Pf → OracleComp Y Bool) (o₁ o₂ : Ω₁ → Ω₂ → Pf × Log Y) (M : Ω₁ → Ω₂ → Log Y)
    (H₁ H₂ : Ω₁ → Ω₂ → X → Prop) (Good : Ω₁ → Ω₂ → Prop)
    (hag : ∀ a b, Good a b → (o₁ a b).1 = (o₂ a b).1 ∧
      (∀ x, ¬ H₁ a b x → (o₁ a b).2.dlookup x = (M a b).dlookup x) ∧
      (∀ x, ¬ H₂ a b x → (o₂ a b).2.dlookup x = (M a b).dlookup x)) :
    |avg (fun a => avg (fun b => expect accept (D (o₁ a b).1) (o₁ a b).2)) -
        avg (fun a => avg (fun b => expect accept (D (o₂ a b).1) (o₂ a b).2))| ≤
      avg (fun a => avg (fun b => DecodeZk.ind (¬ Good a b))) +
        avg (fun a => avg (fun b =>
          prob (fun _ L => ∃ x ∈ L.keys, H₁ a b x) (D (o₂ a b).1) (M a b) +
            prob (fun _ L => ∃ x ∈ L.keys, H₂ a b x) (D (o₂ a b).1) (M a b))) := by
  have h := abs_avg_accept_sub_le D (fun s : Ω₁ × Ω₂ => o₁ s.1 s.2) (fun s => o₂ s.1 s.2)
    (fun s => M s.1 s.2) (fun s => H₁ s.1 s.2) (fun s => H₂ s.1 s.2) (fun s => Good s.1 s.2)
    (fun s hs => hag s.1 s.2 hs)
  simpa only [avg_prod] using h

end Hidden

/-- The indicator of a failed conjunction, averaged: the union bound. -/
theorem avg_ind_and3_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (p q r : Ω₁ → Ω₂ → Prop) {a b c : ℝ}
    (hp : avg (fun x => avg (fun y => DecodeZk.ind (¬ p x y))) ≤ a)
    (hq : avg (fun x => avg (fun y => DecodeZk.ind (¬ q x y))) ≤ b)
    (hr : avg (fun x => avg (fun y => DecodeZk.ind (¬ r x y))) ≤ c) :
    avg (fun x => avg (fun y => DecodeZk.ind (¬ (p x y ∧ q x y ∧ r x y)))) ≤ a + b + c := by
  have hpt : ∀ x y, DecodeZk.ind (¬ (p x y ∧ q x y ∧ r x y)) ≤
      DecodeZk.ind (¬ p x y) + DecodeZk.ind (¬ q x y) + DecodeZk.ind (¬ r x y) := fun x y => by
    refine (DecodeZk.ind_mono fun h => ?_).trans
      ((DecodeZk.ind_or_le _ _).trans (add_le_add (DecodeZk.ind_or_le _ _) le_rfl))
    by_cases hx : p x y
    · by_cases hy : q x y
      · exact Or.inr fun hz => h ⟨hx, hy, hz⟩
      · exact Or.inl (Or.inr hy)
    · exact Or.inl (Or.inl hx)
  refine (avg_mono fun x => avg_mono fun y => hpt x y).trans ?_
  simp only [avg_add]
  linarith

end Cryptix.CertiFRI.Zk.WholeProof
