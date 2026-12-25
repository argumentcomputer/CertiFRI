import CryptixProofs.CertiFRI.Exec.Zk.WholeProofHybrid

/-!
# Unpredictability of the keyed prover at non-transcript keys, from counted freshness

A fixed key `x` ends in the log of a run from the empty log exactly when the run queries `x`. Run
from the log `[⟨x, y⟩]` instead, the same run repeats a query at that point, so it is not fresh:

* `length_le_of_outcome_withCount_count`: a counted run grows its log by at most its count;
* `prob_mem_keys_le_nfP`: `Pr[x ∈ keys]` from `[]` is at most `nfP c [⟨x, y⟩]`, for every
  answer `y`;
* `avg_prob_mem_keys_wholeProve_le`: for a key `x` that is not a single-proof transcript input
  (`NonT`), the keyed prover logs `x` with probability at most `epsMemoAt 1 …`, the counted
  freshness loss of the memoized code from a log of one entry
  (`avg_nfP_hidingSingleProveMOWith_total`, whose start log must have no transcript query);
* `proverUnpredictable_of_nonT`: `ProverUnpredictable` at `max (epsMemoAt 1 …) δT` from that
  and `ProverUnpredictableT … δT`, the bound at the transcript keys (named, open).

The bound at non-transcript keys holds at the scale of the freshness loss of the whole run
(`epsMemoAt 1` contains the collisions of the run's own queries), not at the scale of
`unpredLossK`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Logged keys and repeated queries -/

section Generic

universe u v w

variable {X : Type u} {Ans : Type v} [DecidableEq X]

/-- A counted run grows its log by at most the number of queries it made. -/
theorem length_le_of_outcome_withCount_count {α : Type w} :
    ∀ (c : OracleComp (fun _ : X => Ans) α) (L L' : Log (fun _ : X => Ans)) (r : α × ℕ),
      Outcome (withCount c) L r L' → L'.length ≤ L.length + r.2
  | .pure a, L, L', r, h => by
    obtain ⟨rfl, rfl⟩ := h
    simp
  | .queryBind z k, L, L', r, h => by
    have key : ∀ (L₀ : Log (fun _ : X => Ans)) (y : Ans),
        Outcome ((withCount (k y)).bind fun p => .pure (p.1, p.2 + 1)) L₀ r L' →
          L'.length ≤ L₀.length + r.2 - 1 ∧ 1 ≤ r.2 := by
      intro L₀ y ho
      obtain ⟨p, L₁, h1, ⟨rfl, rfl⟩⟩ := outcome_bind.mp ho
      have := length_le_of_outcome_withCount_count (k y) L₀ L' p h1
      dsimp only
      omega
    cases hz : L.dlookup z with
    | some y =>
      have h' : Outcome (.queryBind z fun y => (withCount (k y)).bind
          fun p => .pure (p.1, p.2 + 1)) L r L' := h
      rw [outcome_queryBind_of_lookup hz] at h'
      have := key L y h'
      omega
    | none =>
      have h' : Outcome (.queryBind z fun y => (withCount (k y)).bind
          fun p => .pure (p.1, p.2 + 1)) L r L' := h
      rw [outcome_queryBind_of_fresh hz] at h'
      obtain ⟨y, h'⟩ := h'
      have := key _ y h'
      simp only [List.length_append, List.length_singleton] at this
      omega

/-- A counted run that repeats its first query ends with a log shorter than its start plus its
count. -/
theorem prob_not_fresh_queryBind_of_lookup [Fintype Ans] [Nonempty Ans] {α : Type w} {z : X}
    {y : Ans}
    {L : Log (fun _ : X => Ans)} (hz : L.dlookup z = some y)
    (k : Ans → OracleComp (fun _ : X => Ans) α) :
    prob (fun r L' => L'.length ≠ L.length + r.2) (withCount (.queryBind z k)) L = 1 := by
  refine prob_eq_one_of_outcome fun r L' ho => ?_
  have h' : Outcome (.queryBind z fun y => (withCount (k y)).bind
      fun p => .pure (p.1, p.2 + 1)) L r L' := ho
  rw [outcome_queryBind_of_lookup hz] at h'
  obtain ⟨p, L₁, h1, ⟨rfl, rfl⟩⟩ := outcome_bind.mp h'
  have := length_le_of_outcome_withCount_count (k y) L L' p h1
  dsimp only
  omega

/-- **A run that logs `x` from `T` repeats a query when `x` is logged first.** -/
theorem prob_mem_keys_le_count [Fintype Ans] [Nonempty Ans] [Inhabited Ans] {α : Type w} (x : X)
    (y : Ans) :
    ∀ (c : OracleComp (fun _ : X => Ans) α) (T : Log (fun _ : X => Ans)), x ∉ T.keys →
      prob (fun _ P => x ∈ P.keys) c T ≤
        prob (fun r L' => L'.length ≠ (⟨x, y⟩ :: T).length + r.2) (withCount c) (⟨x, y⟩ :: T)
  | .pure a, T, hx => by
    rw [prob_pure, ite_eq_right hx]
    exact prob_nonneg _ _ _
  | .queryBind z k, T, hx => by
    by_cases hzx : z = x
    · subst hzx
      have hl : (⟨z, y⟩ :: T : Log (fun _ : X => Ans)).dlookup z = some y := by
        simp [List.dlookup_cons_eq]
      rw [prob_not_fresh_queryBind_of_lookup hl]
      exact prob_le_one _ _ _
    · cases hz : T.dlookup z with
      | some y' =>
        have hl : (⟨x, y⟩ :: T : Log (fun _ : X => Ans)).dlookup z = some y' := by
          rw [List.dlookup_cons_ne _ _ (Ne.symm (Ne.symm hzx))]
          exact hz
        rw [prob_not_fresh_queryBind_of_lookup hl]
        exact prob_le_one _ _ _
      | none =>
        have hl : (⟨x, y⟩ :: T : Log (fun _ : X => Ans)).dlookup z = none := by
          rw [List.dlookup_cons_ne _ _ (Ne.symm (Ne.symm hzx))]
          exact hz
        rw [prob_queryBind_of_fresh hz]
        have e : withCount (.queryBind z k) = .queryBind z fun y' =>
            (withCount (k y')).bind fun p => .pure (p.1, p.2 + 1) := rfl
        rw [e, prob_queryBind_of_fresh hl]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y' _ => ?_) (Nat.cast_nonneg _)
        rw [prob_bind_pure]
        have hx' : x ∉ (T ++ [⟨z, y'⟩] : Log (fun _ : X => Ans)).keys := by
          rw [List.keys_append, List.mem_append]
          rintro (h | h)
          · exact hx h
          · simp only [List.keys, List.map_cons, List.map_nil, List.mem_singleton] at h
            exact hzx h.symm
        refine (prob_mem_keys_le_count x y (k y') (T ++ [⟨z, y'⟩]) hx').trans
          (le_of_eq (prob_congr_of_outcome fun p L' _ => ?_))
        simp only [List.length_cons, List.length_append, List.length_nil]
        constructor <;> intro h <;> omega

end Generic

/-- **A fixed key is logged with at most the probability that the run from a log holding it is
not fresh.** -/
theorem prob_mem_keys_le_nfP {α : Type} (c : OracleComp ByteAns α) (x : DomainSep.KeyedInput)
    (y : Digest) : prob (fun _ P => x ∈ P.keys) c [] ≤ nfP c [⟨x, y⟩] :=
  prob_mem_keys_le_count x y c [] (by simp)

/-! ## The keyed prover -/

section Prover

variable {n w S P R WR nF H L : ℕ}

/-- The counted freshness loss of the memoized code from a log of `m` entries. -/
noncomputable def epsMemoAt (m q fuel h LS NN hF LSF NNF nR TS : ℕ) : ℝ :=
  epsStark m h LS NN + epsFri m h LSF NNF hF nR TS fuel q

theorem epsMemoAt_nonneg (m q fuel h LS NN hF LSF NNF nR TS : ℕ) :
    0 ≤ epsMemoAt m q fuel h LS NN hF LSF NNF nR TS :=
  add_nonneg (epsStark_nonneg _ _ _ _) (epsFri_nonneg _ _ _ _ _ _ _ _ _)

/-- **The keyed prover logs a non-transcript key** with probability at most `epsMemoAt 1 …`,
averaged over its randomness, for a statement whose table covers the fixed tree. -/
theorem avg_prob_mem_keys_wholeProve_le (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C WR → HidingAlg)
    {h LS NN hF LSF NNF nR TS : ℕ} (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L)
    (hs : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (st : KStmt) (wt : WitBG n w P) (hcov : Cover (saltedMats pk.fixed pk.fixedSalt) st.2)
    (x : DomainSep.KeyedInput) (hx : NonT .v6ZkSingle x) :
    avg (fun ρ : Rand C WR × SaltRnd nF H L =>
      prob (fun _ P => x ∈ P.keys) (wholeProve C pk fuel algOf nF H L st wt ρ) []) ≤
      epsMemoAt 1 pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS := by
  have hl₀ : NoTranscript [⟨x, (default : Digest)⟩] := by
    intro e he
    rw [List.mem_singleton] at he
    subst he
    exact hx
  rw [avg_prod]
  refine (avg_mono fun r => ?_).trans (le_of_eq (avg_const _))
  refine (avg_mono fun σ => prob_mem_keys_le_nfP _ x default).trans ?_
  have hsr := hs wt r
  exact avg_nfP_hidingSingleProveMOWith_total pk (algOf wt r) st.1 fuel st.2
    [⟨x, default⟩]
    (starkPhaseFresh_total pk (algOf wt r) st.1 [⟨x, default⟩] hH hL hsr.stark hl₀)
    (friPhaseFresh_total pk (algOf wt r) st.1 fuel hfuel [⟨x, default⟩] hH hL hsr.stark hsr.fri
      hnR hsr.shape hsr.sh hl₀) hsr.inputs hsr.rounds hcov

/-- **Unpredictability of the keyed prover at the transcript keys** (named, open): every
single-proof transcript input is logged with probability at most `δ`. -/
def ProverUnpredictableT (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (Rel : KStmt → WitBG n w P → Prop)
    (prove : KStmt → WitBG n w P → Rand C WR × SaltRnd nF H L → OracleComp ByteAns ByteArray)
    (δ : ℝ) : Prop :=
  ∀ st wt, Rel st wt → ∀ x : DomainSep.KeyedInput, ¬ NonT .v6ZkSingle x →
    avg (fun ρ => prob (fun _ P => x ∈ P.keys) (prove st wt ρ) []) ≤ δ

/-- **`ProverUnpredictable` of the keyed prover** from the non-transcript bound and the transcript
bound. -/
theorem proverUnpredictable_of_nonT (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : WitBG n w P → ByteZk.Claims) (εL : ℝ) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) {h LS NN hF LSF NNF nR TS : ℕ} {δT : ℝ}
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L)
    (hs : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hT : ProverUnpredictableT C (relK C claimsOf pk εL) (wholeProve C pk fuel algOf nF H L) δT) :
    ProverUnpredictable (relK C claimsOf pk εL) (wholeProve C pk fuel algOf nF H L)
      (max (epsMemoAt 1 pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS) δT) := by
  intro st wt hR x
  by_cases hx : NonT .v6ZkSingle x
  · exact (avg_prob_mem_keys_wholeProve_le C pk fuel algOf hfuel hH hL hs hnR st wt hR.2.1 x
      hx).trans (le_max_left _ _)
  · exact (hT st wt hR x hx).trans (le_max_right _ _)

end Prover

end Cryptix.CertiFRI.Zk.WholeProof
