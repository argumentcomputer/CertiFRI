import CryptixProofs.CertiFRI.Theory.Oracle.FiatShamir
import CryptixProofs.CertiFRI.Theory.Oracle.Program

/-!
# Zero knowledge of the Fiat–Shamir transformation

A public-coin protocol with `r` rounds, in the chained Fiat–Shamir oracle of
`Theory/Oracle/FiatShamir.lean`: the challenge of round `i` is the answer to the query
`FSQuery.chal t m`, where `t` is the transcript of the first `i` rounds and `m` the message of
round `i`. The honest prover sends `next i t` in round `i` after the transcript `t`
(`next = nextMsg s w ρ` for a statement, a witness and prover randomness `ρ`).

* `fsProve Y' next r` is the Fiat–Shamir prover: it queries the oracle for each challenge.
* `ipTranscript next cs` is the interactive transcript for the challenge vector
  `cs : ∀ j : Fin r, Chal j`, and `fsLog Y' τ` the oracle entries that a transcript `τ`
  programs: `⟨chal t_i m_i, c_i⟩` along `τ`.

## Main results

* `expect_fsProve` (honest run): from the empty log, the prover queries `r` distinct fresh points,
  so its result and final log are distributed as `(ipTranscript next cs, fsLog Y' (…))` for a
  uniform challenge vector `cs`.
* `hvzkRom_fsProve`: if, for every challenge vector `cs` outside a set of density at most `εbad`,
  the honest-verifier simulator `hsim s · cs` (which does not see the witness) has the
  distribution of the interactive transcript `ipTranscript (nextMsg s w ·) cs`, then the
  non-interactive simulator `fsSim`, which draws `cs` and runs `hsim`, and programs the entries of
  its transcript, meets `HvzkRom` with `εbad`, for every bound on the distinguisher's queries.
* `proverUnpredictable_fsProve`, `simUnpredictable_fsSim`: every challenge query holds the first
  prover message, so if the first message (of the prover, resp. of the simulator for every `cs`)
  takes any fixed value with probability at most `δ0`, every fixed query is a key of the
  programmed log with probability at most `δ0`.
* `nizk_fiatShamir`: for an adversary whose phases make at most `Q1` and `Q2` queries, the real
  and simulated games of `Theory/Oracle/Program.lean` differ by at most `εbad + Q1 * (δ0 + δ0)`.
-/

namespace Cryptix.CertiFRI.Oracle

open OracleComp Program

universe u v u'

variable {Msg : Type u} {Chal : ℕ → Type v} {X' : Type u'}

/-! ## The programmed log of a transcript -/

/-- The round of a challenge query (and `0` for a query of the second kind). -/
def FSQuery.round : FSQuery Msg Chal X' → ℕ
  | .chal (i := i) _ _ => i
  | .other _ => 0

/-- The first prover message held by a challenge query. -/
def FSQuery.firstMsg : FSQuery Msg Chal X' → Option Msg
  | .chal t m => (t.msgs ++ [m]).head?
  | .other _ => none

/-- The oracle entries a transcript programs: the challenge query of each round, answered with
the challenge of the round. -/
def fsLog (Y' : X' → Type v) :
    {i : ℕ} → Transcript Msg Chal i → Log (FSAnswer (Msg := Msg) Chal Y')
  | _, .nil => []
  | _, .snoc t m c => fsLog Y' t ++ [⟨.chal t m, c⟩]

variable {Y' : X' → Type v}

theorem length_fsLog : ∀ {i : ℕ} (t : Transcript Msg Chal i), (fsLog Y' t).length = i
  | _, .nil => rfl
  | _, .snoc t m c => by
    rw [fsLog, List.length_append, length_fsLog t, List.length_singleton]

/-- The queries programmed by a transcript of `i` rounds are of rounds below `i`. -/
theorem round_lt_of_mem_keys_fsLog :
    ∀ {i : ℕ} (t : Transcript Msg Chal i) {x : FSQuery Msg Chal X'},
      x ∈ (fsLog Y' t).keys → x.round < i
  | _, .nil, _, h => by simp [fsLog, List.keys] at h
  | _, .snoc t m c, x, h => by
    rw [fsLog, List.keys_append, List.mem_append] at h
    rcases h with h | h
    · exact Nat.lt_succ_of_lt (round_lt_of_mem_keys_fsLog t h)
    · simp only [List.keys, List.map_cons, List.map_nil, List.mem_singleton] at h
      subst h
      exact Nat.lt_succ_self _

/-- Every query programmed by a transcript holds its first message. -/
theorem firstMsg_of_mem_keys_fsLog :
    ∀ {i : ℕ} (t : Transcript Msg Chal i) {x : FSQuery Msg Chal X'},
      x ∈ (fsLog Y' t).keys → x.firstMsg = t.msgs.head?
  | _, .nil, _, h => by simp [fsLog, List.keys] at h
  | _, .snoc t m c, x, h => by
    rw [fsLog, List.keys_append, List.mem_append] at h
    rcases h with h | h
    · have hne : t.msgs ≠ [] := by
        intro h0
        have hlen := congrArg List.length h0
        rw [Transcript.length_msgs, List.length_nil] at hlen
        subst hlen
        have := round_lt_of_mem_keys_fsLog t h
        omega
      rw [firstMsg_of_mem_keys_fsLog t h, Transcript.msgs_snoc,
        List.head?_append_of_ne_nil _ hne]
    · simp only [List.keys, List.map_cons, List.map_nil, List.mem_singleton] at h
      subst h
      rfl

section Run

variable [DecidableEq (FSQuery Msg Chal X')]

/-- The challenge query of a transcript is fresh in the log the transcript programs. -/
theorem dlookup_fsLog_chal {i : ℕ} (t : Transcript Msg Chal i) (m : Msg) :
    (fsLog Y' t).dlookup (FSQuery.chal (X' := X') t m) = none :=
  List.dlookup_eq_none.mpr fun h => lt_irrefl i (round_lt_of_mem_keys_fsLog t h)

end Run

/-! ## The prover and the interactive transcript -/

/-- The first `i` rounds of the Fiat–Shamir prover that sends `next j t` in round `j` after the
transcript `t`: the challenge of each round is the oracle's answer to the transcript so far and
the new message. -/
def fsProve (Y' : X' → Type v) (next : (i : ℕ) → Transcript Msg Chal i → Msg) :
    (i : ℕ) → OracleComp (FSAnswer (Msg := Msg) Chal Y') (Transcript Msg Chal i)
  | 0 => .pure .nil
  | i + 1 => (fsProve Y' next i).bind fun t =>
      .queryBind (.chal t (next i t)) fun c => .pure (t.snoc (next i t) c)

/-- The interactive transcript of the first `i` rounds with the challenges `cs`. -/
def ipTranscript (next : (i : ℕ) → Transcript Msg Chal i → Msg) :
    {i : ℕ} → (∀ j : Fin i, Chal j) → Transcript Msg Chal i
  | 0, _ => .nil
  | i + 1, cs =>
    (ipTranscript next (i := i) fun j => cs j.castSucc).snoc
      (next i (ipTranscript next (i := i) fun j => cs j.castSucc)) (cs (Fin.last i))

/-- The interactive transcript of at least one round starts with the first message. -/
theorem msgs_head_ipTranscript (next : (i : ℕ) → Transcript Msg Chal i → Msg) :
    ∀ (i : ℕ) (cs : ∀ j : Fin (i + 1), Chal j),
      (ipTranscript next cs).msgs.head? = some (next 0 .nil)
  | 0, _ => rfl
  | i + 1, cs => by
    rw [ipTranscript, Transcript.msgs_snoc, List.head?_append,
      msgs_head_ipTranscript next i, Option.some_or]

/-- Every query programmed by an interactive transcript holds the first message. -/
theorem firstMsg_of_mem_keys_ip (next : (i : ℕ) → Transcript Msg Chal i → Msg) {i : ℕ}
    (cs : ∀ j : Fin i, Chal j) {x : FSQuery Msg Chal X'}
    (h : x ∈ (fsLog Y' (ipTranscript next cs)).keys) : x.firstMsg = some (next 0 .nil) := by
  rw [firstMsg_of_mem_keys_fsLog _ h]
  cases i with
  | zero =>
    have := round_lt_of_mem_keys_fsLog _ h
    omega
  | succ i => exact msgs_head_ipTranscript next i cs

/-! ## Averages over challenge vectors -/

theorem avg_equiv {R R₂ : Type*} [Fintype R] [Fintype R₂] (e : R ≃ R₂) (f : R₂ → ℝ) :
    avg (fun r => f (e r)) = avg f := by
  simp only [avg]
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

theorem avg_comm {R R₂ : Type*} [Fintype R] [Fintype R₂] (f : R → R₂ → ℝ) :
    avg (fun a => avg (fun b => f a b)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

theorem avg_le_of_le {R : Type*} [Fintype R] [Nonempty R] {f : R → ℝ} {c : ℝ}
    (h : ∀ r, f r ≤ c) : avg f ≤ c :=
  (avg_mono h).trans (avg_const c).le

theorem le_avg_of_le {R : Type*} [Fintype R] [Nonempty R] {f : R → ℝ} {c : ℝ}
    (h : ∀ r, c ≤ f r) : c ≤ avg f :=
  (avg_const c).ge.trans (avg_mono h)

variable [∀ i, Fintype (Chal i)] [∀ i, Nonempty (Chal i)]

omit [∀ i, Nonempty (Chal i)] in
/-- An average over the challenge vectors of `i + 1` rounds is the average over those of `i`
rounds and the challenge of round `i`. -/
theorem avg_chalVec_succ {i : ℕ} (f : (∀ j : Fin (i + 1), Chal j) → ℝ) :
    avg f = avg (fun cs : ∀ j : Fin i, Chal j => avg (fun c : Chal i =>
      f (Fin.snoc (α := fun j : Fin (i + 1) => Chal j) cs c))) := by
  rw [← avg_equiv (Fin.snocEquiv fun j : Fin (i + 1) => Chal j) f, avg_prod, avg_comm]
  rfl

section Honest

variable [DecidableEq (FSQuery Msg Chal X')] [∀ x, Fintype (Y' x)] [∀ x, Nonempty (Y' x)]

omit [∀ x, Nonempty (Y' x)] in
/-- **The honest run.** From the empty log, the prover's transcript and final log are the
interactive transcript for a uniform challenge vector and the entries it programs. -/
theorem expect_fsProve (next : (i : ℕ) → Transcript Msg Chal i → Msg) :
    ∀ (i : ℕ) (F : Transcript Msg Chal i → Log (FSAnswer (Msg := Msg) Chal Y') → ℝ),
      expect F (fsProve Y' next i) [] =
        avg (fun cs : ∀ j : Fin i, Chal j =>
          F (ipTranscript next cs) (fsLog Y' (ipTranscript next cs)))
  | 0, F => by
    rw [fsProve, expect_pure]
    exact (avg_const _).symm
  | i + 1, F => by
    rw [fsProve, expect_bind, expect_fsProve next i, avg_chalVec_succ]
    congr 1
    funext cs
    rw [expect_queryBind_of_fresh (dlookup_fsLog_chal _ _)]
    simp only [ipTranscript, Fin.snoc_castSucc, Fin.snoc_last, expect_pure]
    rfl

end Honest

/-! ## Zero knowledge -/

variable {S Wt R R'' : Type*} [Fintype R] [Fintype R''] [Nonempty R] [Nonempty R'']
  [DecidableEq (FSQuery Msg Chal X')] [∀ x, Fintype (Y' x)] [∀ x, Nonempty (Y' x)]

/-- The non-interactive simulator: draw a challenge vector `cs` and the randomness `ρ''` of the
honest-verifier simulator, output its transcript and program the oracle along it. -/
def fsSim (Y' : X' → Type v) (r : ℕ)
    (hsim : S → R'' → (∀ j : Fin r, Chal j) → Transcript Msg Chal r) (s : S)
    (p : (∀ j : Fin r, Chal j) × R'') :
    Transcript Msg Chal r × Log (FSAnswer (Msg := Msg) Chal Y') :=
  (hsim s p.2 p.1, fsLog Y' (hsim s p.2 p.1))

/-- **HVZK of the Fiat–Shamir prover in the random oracle model.** If, for every challenge
vector `cs` with `good s cs`, the simulator's transcript for `cs` has the distribution of the
interactive transcript for `cs`, and at most a fraction `εbad` of the challenge vectors is not
good, then `fsSim` meets `HvzkRom` with `εbad`. -/
theorem hvzkRom_fsProve (r : ℕ) (Rel : S → Wt → Prop)
    (nextMsg : S → Wt → R → (i : ℕ) → Transcript Msg Chal i → Msg)
    (hsim : S → R'' → (∀ j : Fin r, Chal j) → Transcript Msg Chal r)
    (good : S → (∀ j : Fin r, Chal j) → Prop) [∀ s, DecidablePred (good s)] {εbad : ℝ}
    (hdist : ∀ s w, Rel s w → ∀ cs, good s cs → ∀ G : Transcript Msg Chal r → ℝ,
      avg (fun ρ => G (ipTranscript (nextMsg s w ρ) cs)) = avg (fun ρ'' => G (hsim s ρ'' cs)))
    (hbad : ∀ s, ((Finset.univ.filter fun cs => ¬ good s cs).card : ℝ) /
      Fintype.card (∀ j : Fin r, Chal j) ≤ εbad) (Q2 : ℕ) :
    HvzkRom Rel (fun s w ρ => fsProve Y' (nextMsg s w ρ) r) (fsSim Y' r hsim) Q2 εbad := by
  intro s w hR D _
  let G : Transcript Msg Chal r → ℝ := fun τ => expect accept (D τ) (fsLog Y' τ)
  have hG0 : ∀ τ, 0 ≤ G τ := fun τ => expect_nonneg_of accept_nonneg _ _
  have hG1 : ∀ τ, G τ ≤ 1 := fun τ => expect_le_one_of accept_le_one _ _
  have hreal : avg (fun ρ => expect (fun π P => expect accept (D π) P)
      (fsProve Y' (nextMsg s w ρ) r) []) =
      avg (fun cs : ∀ j : Fin r, Chal j => avg (fun ρ => G (ipTranscript (nextMsg s w ρ) cs))) := by
    rw [← avg_comm]
    congr 1
    funext ρ
    exact expect_fsProve (nextMsg s w ρ) r _
  have hsimeq : avg (fun p : (∀ j : Fin r, Chal j) × R'' =>
      expect accept (D (fsSim Y' r hsim s p).1) (fsSim Y' r hsim s p).2) =
      avg (fun cs : ∀ j : Fin r, Chal j => avg (fun ρ'' => G (hsim s ρ'' cs))) :=
    avg_prod _
  rw [hreal, hsimeq]
  refine (abs_avg_sub_le_avg _ _).trans ?_
  refine (avg_mono (g := fun cs => if ¬ good s cs then (1 : ℝ) else 0) fun cs => ?_).trans ?_
  · by_cases hg : good s cs
    · rw [hdist s w hR cs hg G, sub_self, abs_zero]
      split <;> norm_num
    · rw [ite_eq_left hg, abs_le]
      have := le_avg_of_le (f := fun ρ => G (ipTranscript (nextMsg s w ρ) cs)) fun ρ => hG0 _
      have := avg_le_of_le (f := fun ρ => G (ipTranscript (nextMsg s w ρ) cs)) fun ρ => hG1 _
      have := le_avg_of_le (f := fun ρ'' => G (hsim s ρ'' cs)) fun ρ'' => hG0 _
      have := avg_le_of_le (f := fun ρ'' => G (hsim s ρ'' cs)) fun ρ'' => hG1 _
      constructor <;> linarith
  · rw [avg_indicator]
    exact hbad s

omit [Nonempty R] [∀ x, Nonempty (Y' x)] in
/-- **The prover's programmed queries are unpredictable.** Every challenge query holds the first
message; if it takes any fixed value for at most a fraction `δ0` of the prover's randomness,
every fixed query is a key of the prover's final log with probability at most `δ0`. -/
theorem proverUnpredictable_fsProve [DecidableEq Msg] (r : ℕ) (Rel : S → Wt → Prop)
    (nextMsg : S → Wt → R → (i : ℕ) → Transcript Msg Chal i → Msg) {δ0 : ℝ} (hδ0 : 0 ≤ δ0)
    (hfirst : ∀ s w, Rel s w → ∀ m : Msg,
      ((Finset.univ.filter fun ρ => nextMsg s w ρ 0 .nil = m).card : ℝ) / Fintype.card R ≤ δ0) :
    ProverUnpredictable Rel (fun s w ρ => fsProve Y' (nextMsg s w ρ) r) δ0 := by
  intro s w hR x
  unfold prob
  simp only [expect_fsProve]
  rw [avg_comm]
  refine avg_le_of_le fun cs => ?_
  cases hx : x.firstMsg with
  | none =>
    refine (avg_mono (g := fun _ => (0 : ℝ)) fun ρ => ?_).trans (avg_zero.trans_le hδ0)
    rw [ite_eq_right]
    intro h
    rw [firstMsg_of_mem_keys_ip _ cs h] at hx
    exact absurd hx (by simp)
  | some m =>
    refine (avg_mono (g := fun ρ => if nextMsg s w ρ 0 .nil = m then (1 : ℝ) else 0)
      fun ρ => ?_).trans ((avg_indicator _).trans_le (hfirst s w hR m))
    by_cases h : x ∈ (fsLog Y' (ipTranscript (nextMsg s w ρ) cs)).keys
    · rw [firstMsg_of_mem_keys_ip _ cs h, Option.some.injEq] at hx
      rw [ite_eq_left h, ite_eq_left hx]
    · rw [ite_eq_right h]
      split <;> norm_num

omit [Nonempty R''] [∀ x, Fintype (Y' x)] [∀ x, Nonempty (Y' x)] in
/-- **The simulator's programmed queries are unpredictable**, when the first message of its
transcript takes any fixed value for at most a fraction `δ0` of its randomness, for every
challenge vector. -/
theorem simUnpredictable_fsSim [DecidableEq Msg] (r : ℕ) (Rel : S → Wt → Prop)
    (hsim : S → R'' → (∀ j : Fin r, Chal j) → Transcript Msg Chal r) {δ0 : ℝ} (hδ0 : 0 ≤ δ0)
    (hfirst : ∀ s cs (m : Msg),
      ((Finset.univ.filter fun ρ'' => (hsim s ρ'' cs).msgs.head? = some m).card : ℝ) /
        Fintype.card R'' ≤ δ0) :
    SimUnpredictable Rel (fsSim Y' r hsim) δ0 := by
  intro s _ _ x
  rw [← avg_indicator, avg_prod]
  refine avg_le_of_le fun cs => ?_
  cases hx : x.firstMsg with
  | none =>
    refine (avg_mono (g := fun _ => (0 : ℝ)) fun ρ'' => ?_).trans (avg_zero.trans_le hδ0)
    rw [ite_eq_right]
    intro h0
    have h : x ∈ (fsLog Y' (hsim s ρ'' cs)).keys := h0
    have h1 := firstMsg_of_mem_keys_fsLog _ h
    rw [hx] at h1
    have hne : (hsim s ρ'' cs).msgs ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [Transcript.length_msgs, List.length_nil] at hlen
      subst hlen
      have := round_lt_of_mem_keys_fsLog _ h
      omega
    exact absurd h1.symm (by simpa [List.head?_eq_none_iff] using hne)
  | some m =>
    refine (avg_mono (g := fun ρ'' => if (hsim s ρ'' cs).msgs.head? = some m then (1 : ℝ) else 0)
      fun ρ'' => ?_).trans ((avg_indicator _).trans_le (hfirst s cs m))
    by_cases h0 : x ∈ (fsSim Y' r hsim s (cs, ρ'')).2.keys
    · have h : x ∈ (fsLog Y' (hsim s ρ'' cs)).keys := h0
      have h1 := firstMsg_of_mem_keys_fsLog _ h
      rw [hx] at h1
      rw [ite_eq_left h0, ite_eq_left h1.symm]
    · rw [ite_eq_right h0]
      split <;> norm_num

/-- **Fiat–Shamir of an HVZK public-coin protocol is zero knowledge.** Against an adversary
whose phases make at most `Q1` and `Q2` queries, the real game with the Fiat–Shamir prover and
the simulated game with `fsSim` differ by at most `εbad + Q1 * (δ0 + δ0)`. -/
theorem nizk_fiatShamir [DecidableEq Msg] {St : Type*} (r : ℕ) (Rel : S → Wt → Prop)
    [DecidableRel Rel]
    (nextMsg : S → Wt → R → (i : ℕ) → Transcript Msg Chal i → Msg)
    (hsim : S → R'' → (∀ j : Fin r, Chal j) → Transcript Msg Chal r)
    (good : S → (∀ j : Fin r, Chal j) → Prop) [∀ s, DecidablePred (good s)]
    (A1 : OracleComp (FSAnswer (Msg := Msg) Chal Y') (S × Wt × St))
    (A2 : St → Transcript Msg Chal r → OracleComp (FSAnswer (Msg := Msg) Chal Y') Bool)
    {Q1 Q2 : ℕ} {εbad δ0 : ℝ}
    (hA1 : A1.QueryBound Q1) (hA2 : ∀ st π, (A2 st π).QueryBound Q2)
    (hdist : ∀ s w, Rel s w → ∀ cs, good s cs → ∀ G : Transcript Msg Chal r → ℝ,
      avg (fun ρ => G (ipTranscript (nextMsg s w ρ) cs)) = avg (fun ρ'' => G (hsim s ρ'' cs)))
    (hbad : ∀ s, ((Finset.univ.filter fun cs => ¬ good s cs).card : ℝ) /
      Fintype.card (∀ j : Fin r, Chal j) ≤ εbad)
    (hfirstP : ∀ s w, Rel s w → ∀ m : Msg,
      ((Finset.univ.filter fun ρ => nextMsg s w ρ 0 .nil = m).card : ℝ) / Fintype.card R ≤ δ0)
    (hfirstS : ∀ s cs (m : Msg),
      ((Finset.univ.filter fun ρ'' => (hsim s ρ'' cs).msgs.head? = some m).card : ℝ) /
        Fintype.card R'' ≤ δ0)
    (hεbad : 0 ≤ εbad) (hδ0 : 0 ≤ δ0) :
    |realGame Rel A1 A2 (fun s w ρ => fsProve Y' (nextMsg s w ρ) r) -
        simGame Rel A1 A2 (fsSim Y' r hsim)| ≤ εbad + Q1 * (δ0 + δ0) :=
  nizk_of_hvzkRom Rel A1 A2 _ _ hA1 hA2
    (hvzkRom_fsProve r Rel nextMsg hsim good hdist hbad Q2)
    (proverUnpredictable_fsProve r Rel nextMsg hδ0 hfirstP)
    (simUnpredictable_fsSim r Rel hsim hδ0 hfirstS) hεbad hδ0 hδ0

end Cryptix.CertiFRI.Oracle
