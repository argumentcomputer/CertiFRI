import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzk
import CryptixProofs.CertiFRI.Theory.Oracle.FiatShamirZk

/-!
# Zero knowledge of the Fiat–Shamir hiding STARK, with ideal commitments

The honest-verifier zero knowledge of the hiding prover (`hiding_hvzk`) is turned into zero
knowledge of its Fiat–Shamir transformation (`nizk_fiatShamir`), in the following model.

* Commitments are ideal hiding commitments: each commitment is a fresh uniform handle in a finite
  type `H`, independent of the committed data. (Their realisation by salted Merkle trees is not
  covered here.)
* The protocol has `k + 1` rounds, `k ≥ 1`. In round `i < k` the prover sends a handle (its
  randomness holds `k` handles) and the verifier answers a challenge in `Ch i`. In round `k` the
  prover sends the algebraic view `realView C (dec cs) t rand` of `HidingHvzk.lean`, where `cs` are
  the first `k` challenges and `dec` a public decoding of challenges into the challenges `ζ`,
  `xs`, weights of the view; the last challenge (in `Ch k`) is not used.
* The statement is the public circuit `C` (`Unit` as statement type), the witness a trace `t`,
  and the relation `Honest C t`.
* The honest-verifier simulator draws the handles and, for each challenge vector `c`, a core
  sample `Core C (dec c)`, and sends `assemble (dec c) core` in round `k`. It does not see `t`.

## Main results

* `hdist_hiding`: for challenges with `Good C (dec cs)`, the simulator's transcript has the
  distribution of the interactive transcript (from `hiding_hvzk`).
* `hiding_nizk`: for an adversary whose phases make at most `Q1` and `Q2` queries,
  `|realGame − simGame| ≤ εbad + Q1 * (2 / card H)`, where `εbad` is the fraction of challenge
  vectors `cs` with `¬ Good C (dec cs)`. The loss `2 / card H` is the probability that a fixed
  oracle query holds the first handle of the prover, plus the same for the simulator.
-/

namespace Cryptix.CertiFRI.Zk.Hiding

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Polynomial

/-! ## Challenges of a transcript -/

section Generic

variable {Msg : Type} {Ch : ℕ → Type}

/-- The challenges of a transcript. -/
def chals : {i : ℕ} → Transcript Msg Ch i → ∀ j : Fin i, Ch j
  | _, .nil => fun j => j.elim0
  | _, @Transcript.snoc _ _ i t _ c => Fin.snoc (α := fun j : Fin (i + 1) => Ch j) (chals t) c

theorem chals_ipTranscript (next : (i : ℕ) → Transcript Msg Ch i → Msg) :
    ∀ (i : ℕ) (cs : ∀ j : Fin i, Ch j), chals (ipTranscript next cs) = cs
  | 0, _ => funext fun j => j.elim0
  | i + 1, cs => by
    rw [ipTranscript, chals, chals_ipTranscript next i]
    exact Fin.snoc_init_self (α := fun j : Fin (i + 1) => Ch j) cs

/-- The message function of a prover that sends the handle `hs i` in round `i < k`, and from
round `k` on the view `V` of the first `k` challenges. -/
def hNext {H V0 : Type} (k : ℕ) (hs : Fin k → H) (V : (∀ j : Fin k, Ch j) → V0) :
    (i : ℕ) → Transcript (H ⊕ V0) Ch i → H ⊕ V0 :=
  fun i t => if h : i < k then .inl (hs ⟨i, h⟩)
    else .inr (V fun j => chals t (Fin.castLE (Nat.le_of_not_lt h) j))

variable {H V0 : Type}

/-- The first `i ≤ k` rounds do not depend on the view. -/
theorem ipTranscript_hNext_prefix {k : ℕ} (hs : Fin k → H) (V V' : (∀ j : Fin k, Ch j) → V0) :
    ∀ (i : ℕ), i ≤ k → ∀ cs : ∀ j : Fin i, Ch j,
      ipTranscript (hNext k hs V) cs = ipTranscript (hNext k hs V') cs
  | 0, _, _ => rfl
  | i + 1, h, cs => by
    rw [ipTranscript, ipTranscript, ipTranscript_hNext_prefix hs V V' i (by omega)]
    have hm : ∀ t : Transcript (H ⊕ V0) Ch i, hNext k hs V i t = hNext k hs V' i t := by
      intro t
      simp only [hNext, dite_eq_left (show i < k by omega)]
    rw [hm]

/-- The interactive transcript of `k + 1` rounds: the handles, then the view of the first `k`
challenges. -/
theorem ipTranscript_hNext {k : ℕ} (hs : Fin k → H) (V : (∀ j : Fin k, Ch j) → V0)
    (cs : ∀ j : Fin (k + 1), Ch j) :
    ipTranscript (hNext k hs V) cs =
      (ipTranscript (hNext k hs fun _ => V (Fin.init cs)) (Fin.init cs)).snoc
        (.inr (V (Fin.init cs))) (cs (Fin.last k)) := by
  show (ipTranscript (hNext k hs V) (Fin.init cs)).snoc
      (hNext k hs V k (ipTranscript (hNext k hs V) (Fin.init cs))) (cs (Fin.last k)) = _
  rw [ipTranscript_hNext_prefix hs V (fun _ => V (Fin.init cs)) k le_rfl]
  have hm : hNext k hs V k (ipTranscript (hNext k hs fun _ => V (Fin.init cs)) (Fin.init cs)) =
      .inr (V (Fin.init cs)) := by
    unfold hNext
    rw [dite_eq_right (lt_irrefl k), chals_ipTranscript]
    rfl
  rw [hm]

/-- The first message of a prover of the form `hNext` is its first handle. -/
theorem msgs_head_hNext {k : ℕ} (hk : 0 < k) (hs : Fin k → H) (V : (∀ j : Fin k, Ch j) → V0)
    (cs : ∀ j : Fin (k + 1), Ch j) :
    (ipTranscript (hNext k hs V) cs).msgs.head? = some (.inl (hs ⟨0, hk⟩)) := by
  rw [msgs_head_ipTranscript]
  simp only [hNext, dite_eq_left hk]

end Generic

/-! ## Averages -/

section Avg

/-- The value of a uniform function at a fixed point is uniform. -/
theorem avg_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ c, Fintype (β c)]
    [∀ c, Nonempty (β c)] (c0 : ι) (φ : β c0 → ℝ) :
    avg (fun f : ∀ c, β c => φ (f c0)) = avg φ := by
  rw [← avg_equiv (Equiv.piSplitAt c0 β).symm, avg_prod]
  have h : ∀ p : β c0 × ∀ j : {j // j ≠ c0}, β j, ((Equiv.piSplitAt c0 β).symm p) c0 = p.1 :=
    fun p => congrArg Prod.fst ((Equiv.piSplitAt c0 β).apply_symm_apply p)
  simp only [h, avg_const]

/-- The average of a test of a pushforward is the sum of the test against the masses, over any
finite set holding the image. -/
theorem avg_comp_eq_sum_mass {Ω α : Type*} [Fintype Ω] (F : Ω → α) (G : α → ℝ) (S : Finset α)
    (hS : ∀ ω, F ω ∈ S) : avg (fun ω => G (F ω)) = ∑ y ∈ S, G y * unifMass F y := by
  classical
  simp only [avg, unifMass, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (F ω)]
  · rw [ite_eq_left rfl, mul_one]
  · intro y _ hy
    rw [ite_eq_right (Ne.symm hy), mul_zero]
  · intro h
    exact absurd (hS ω) h

/-- Equal masses give equal averages of every test. -/
theorem avg_comp_eq_of_unifMass {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂] {F₁ : Ω₁ → α}
    {F₂ : Ω₂ → α} (hF : ∀ y, unifMass F₁ y = unifMass F₂ y) (G : α → ℝ) :
    avg (fun ω => G (F₁ ω)) = avg (fun ω => G (F₂ ω)) := by
  classical
  let S := Finset.univ.image F₁ ∪ Finset.univ.image F₂
  rw [avg_comp_eq_sum_mass F₁ G S
      fun ω => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω)),
    avg_comp_eq_sum_mass F₂ G S
      fun ω => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω))]
  exact Finset.sum_congr rfl fun y _ => by rw [hF y]

/-- A uniform family of handles takes any fixed first message with probability at most
`1 / card H`. -/
theorem avg_first_handle_le {H V0 : Type} [Fintype H] [DecidableEq H] [Nonempty H]
    [DecidableEq V0] {k : ℕ} (i0 : Fin k) (msg : H ⊕ V0) :
    avg (fun hs : Fin k → H => if (Sum.inl (hs i0) : H ⊕ V0) = msg then (1 : ℝ) else 0) ≤
      1 / Fintype.card H := by
  cases msg with
  | inl h0 =>
    have h1 : avg (fun hs : Fin k → H => if hs i0 = h0 then (1 : ℝ) else 0) =
        avg (fun h : H => if h = h0 then (1 : ℝ) else 0) :=
      avg_eval (β := fun _ : Fin k => H) i0 (fun h => if h = h0 then (1 : ℝ) else 0)
    simp only [Sum.inl.injEq]
    rw [h1, avg_indicator, Finset.filter_eq']
    simp
  | inr v =>
    simp only [reduceCtorEq, ite_false]
    rw [avg_zero]
    positivity

end Avg

/-! ## The prover and the simulator -/

variable {F K : Type} [Field F] [Field K] [Algebra F K] {d WR m : ℕ}
  [DecidableEq F] [Fintype F] [Fintype K]
  {Ch : ℕ → Type} [∀ i, Fintype (Ch i)] [∀ i, Nonempty (Ch i)] [∀ i, DecidableEq (Ch i)]
  {H : Type} [Fintype H] [Nonempty H] [DecidableEq H] {k : ℕ}

/-- The honest prover: handles in rounds `i < k`, then the algebraic view of the hiding prover
at the decoded challenges. -/
noncomputable def hidingNext (C : Circuit F K d) (dec : (∀ j : Fin k, Ch j) → Chal C WR m)
    (t : Fin C.w → F[X]) (ρ : (Fin k → H) × Rand C WR) :
    (i : ℕ) → Transcript (H ⊕ View C WR m) Ch i → H ⊕ View C WR m :=
  hNext k ρ.1 fun c => realView C (dec c) t ρ.2

/-- A core sample exists. -/
instance instNonemptyCore (C : Circuit F K d) (ch : Chal C WR m) : Nonempty (Core C ch) :=
  ⟨(fun _ => (0, 0, fun _ => 0), fun _ _ => (0, fun _ => 0), (fun _ => 0, fun _ _ => 0),
    fun _ => 0)⟩

/-- The randomness of the honest-verifier simulator: the handles and a core sample for every
challenge vector. -/
abbrev SimRand (C : Circuit F K d) (dec : (∀ j : Fin k, Ch j) → Chal C WR m) (H : Type) : Type :=
  (Fin k → H) × ∀ c : (∀ j : Fin k, Ch j), Core C (dec c)

/-- The honest-verifier simulator: it reads the circuit, the challenges and its randomness, not
the witness. -/
noncomputable def hidingSim (C : Circuit F K d) (dec : (∀ j : Fin k, Ch j) → Chal C WR m)
    (_ : Unit) (ρ : SimRand C dec H) (cs : ∀ j : Fin (k + 1), Ch j) :
    Transcript (H ⊕ View C WR m) Ch (k + 1) :=
  ipTranscript (hNext k ρ.1 fun c => assemble (dec c) (ρ.2 c)) cs

omit [∀ i, Nonempty (Ch i)] [Nonempty H] [DecidableEq H] in
/-- **The distributions agree on good challenges.** -/
theorem hdist_hiding {C : Circuit F K d} (hC : ShapeOk C) (dec : (∀ j : Fin k, Ch j) → Chal C WR m)
    {t : Fin C.w → F[X]} (hon : Honest C t) (cs : ∀ j : Fin (k + 1), Ch j)
    (hG : Good C (dec (Fin.init cs))) (G : Transcript (H ⊕ View C WR m) Ch (k + 1) → ℝ) :
    avg (fun ρ : (Fin k → H) × Rand C WR => G (ipTranscript (hidingNext C dec t ρ) cs)) =
      avg (fun ρ'' : SimRand C dec H => G (hidingSim C dec () ρ'' cs)) := by
  let Ψ : (Fin k → H) → View C WR m → Transcript (H ⊕ View C WR m) Ch (k + 1) := fun hs v =>
    (ipTranscript (hNext k hs fun _ => v) (Fin.init cs)).snoc (.inr v) (cs (Fin.last k))
  have hreal : ∀ ρ : (Fin k → H) × Rand C WR, ipTranscript (hidingNext C dec t ρ) cs =
      Ψ ρ.1 (realView C (dec (Fin.init cs)) t ρ.2) :=
    fun ρ => ipTranscript_hNext ρ.1 _ cs
  have hsim : ∀ ρ'' : SimRand C dec H, hidingSim C dec () ρ'' cs =
      Ψ ρ''.1 (assemble (dec (Fin.init cs)) (ρ''.2 (Fin.init cs))) :=
    fun ρ'' => ipTranscript_hNext ρ''.1 _ cs
  simp only [hreal, hsim]
  rw [avg_prod (R := Fin k → H) (R' := Rand C WR),
    avg_prod (R := Fin k → H) (R' := ∀ c : (∀ j : Fin k, Ch j), Core C (dec c))]
  refine congrArg avg (funext fun hs => ?_)
  have hm := hiding_hvzk hC hG hon
  have hstep := avg_comp_eq_of_unifMass hm (fun v => G (Ψ hs v))
  rw [hstep]
  exact (avg_eval (β := fun c : (∀ j : Fin k, Ch j) => Core C (dec c)) (Fin.init cs)
    (fun core => G (Ψ hs (assemble (dec (Fin.init cs)) core)))).symm

/-- The view has decidable equality (classically). -/
@[instance_reducible] noncomputable def decEqView (C : Circuit F K d) : DecidableEq (View C WR m) :=
  Classical.decEq _

attribute [local instance] decEqView

variable {X' : Type} {Y' : X' → Type} [DecidableEq X'] [∀ x, Fintype (Y' x)]
  [∀ x, Nonempty (Y' x)]

/-- **Zero knowledge of the Fiat–Shamir hiding STARK** with ideal commitments. Against an
adversary whose first phase makes at most `Q1` queries and whose second phase at most `Q2`, the
real game with the Fiat–Shamir hiding prover and the simulated game with the simulator built from
`hidingSim` (which does not see the witness) differ by at most `εbad + Q1 * (2 / card H)`, where
`εbad` is the fraction of the challenge vectors whose decoding is not `Good`. -/
theorem hiding_nizk {C : Circuit F K d} (hC : ShapeOk C) (hk : 0 < k)
    (dec : (∀ j : Fin k, Ch j) → Chal C WR m) [∀ ch : Chal C WR m, Decidable (Good C ch)]
    [∀ t : Fin C.w → F[X], Decidable (Honest C t)] {St : Type}
    (A1 : OracleComp (FSAnswer (Msg := H ⊕ View C WR m) Ch Y')
      (Unit × (Fin C.w → F[X]) × St))
    (A2 : St → Transcript (H ⊕ View C WR m) Ch (k + 1) →
      OracleComp (FSAnswer (Msg := H ⊕ View C WR m) Ch Y') Bool)
    {Q1 Q2 : ℕ} (hA1 : A1.QueryBound Q1) (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (fun _ t => Honest C t) A1 A2
        (fun _ t ρ => fsProve Y' (hidingNext (H := H) C dec t ρ) (k + 1)) -
      simGame (fun _ t => Honest C t) A1 A2 (fsSim Y' (k + 1) (hidingSim (H := H) C dec))| ≤
      ((Finset.univ.filter fun cs : (∀ j : Fin (k + 1), Ch j) =>
          ¬ Good C (dec (Fin.init cs))).card : ℝ) / Fintype.card (∀ j : Fin (k + 1), Ch j) +
        Q1 * (2 / Fintype.card H) := by
  have hH : (0 : ℝ) ≤ 1 / Fintype.card H := by positivity
  have h2 : (1 : ℝ) / Fintype.card H + 1 / Fintype.card H = 2 / Fintype.card H := by ring
  rw [← h2]
  refine nizk_fiatShamir (k + 1) (fun _ t => Honest C t) (fun _ t ρ => hidingNext C dec t ρ)
    (hidingSim C dec) (fun _ cs => Good C (dec (Fin.init cs))) A1 A2 hA1 hA2
    (fun _ t hon cs hG G => hdist_hiding hC dec hon cs hG G) (fun _ => le_rfl)
    (fun _ t _ msg => ?_) (fun _ cs msg => ?_) (by positivity) hH
  · rw [← avg_indicator, avg_prod (R := Fin k → H) (R' := Rand C WR)]
    refine le_trans (le_of_eq ?_) (avg_first_handle_le ⟨0, hk⟩ msg)
    congr 1
    funext hs
    simp only [hidingNext, hNext, dite_eq_left hk, avg_const]
    try congr 1
  · rw [← avg_indicator,
      avg_prod (R := Fin k → H) (R' := ∀ c : (∀ j : Fin k, Ch j), Core C (dec c))]
    refine le_trans (le_of_eq ?_) (avg_first_handle_le ⟨0, hk⟩ msg)
    congr 1
    funext hs
    simp only [hidingSim, msgs_head_hNext hk, Option.some.injEq, avg_const]
    try congr 1

end Cryptix.CertiFRI.Zk.Hiding
