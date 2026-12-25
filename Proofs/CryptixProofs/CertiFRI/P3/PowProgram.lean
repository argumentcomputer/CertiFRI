import CryptixProofs.CertiFRI.P3.PowSearch
import CryptixProofs.CertiFRI.P3.HonestRunIdeal

/-!
# Transcript routines with proof-of-work searches

A prover's transcript after a point is a routine that absorbs values, samples extension elements
and searches proof-of-work witnesses, each step depending on the values sampled before it.
`Pw α` describes such a routine:

* `Pw.runH chal g p s`: the routine run with the challenger `chal` and the witness search `g`
  from the state `s`: its result, its final state, and whether every witness passed its check.
* `Pw.execP cands p s`: the routine as an oracle computation over the transcript oracle, every
  search replaced by the queries of the candidates `cands` in turn (`findM`). It returns `none` as
  soon as a sample exhausts its fuel or a search finds no passing candidate.
  `runH_of_execP`: if it returns `some (a, s')` against `G`, the routine run with the challenger
  `challengerOf .v6Batch G` and the search `grindList` over `cands` returns `a`, `s'`, and every
  witness passes.
* `Pw.rd φ p`: a reader whose expectation under uniform words is the cost of `p`: a failed sample
  costs one, a search with `b ≠ 0` costs `φ b`.
  **`prob_execP_bind_le`**: from a fresh state, `execP` returns `none` or its continuation fails,
  without collision of the transcript, with probability at most the expectation of `rd` (fed with
  the words pending in the state) plus the bound of the continuation, where `φ = powRate |cands|`:
  `(1 - 2 ^ -b) ^ |cands|` for `b ≤ 64`.
-/

namespace Cryptix.CertiFRI.P3.PowProgram

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Encoding ByteOracle DigestWords
  HonestRunOracle HonestRunBound HonestRunIdeal HonestRunC PowSearch GoldilocksExt3

/-- A transcript routine: return, absorb observations, sample an extension element, or search a
proof-of-work witness of difficulty `bits` and check it. -/
inductive Pw (α : Type) where
  /-- Return `a`. -/
  | done (a : α)
  /-- Absorb the observations `obs` and continue. -/
  | absorb (obs : List Obs) (k : Pw α)
  /-- Sample an extension element and continue with it. -/
  | sample (k : GoldilocksExt3 → Pw α)
  /-- Search a witness of difficulty `bits`, check it, and continue. -/
  | grind (bits : ℕ) (k : Pw α)

namespace Pw

variable {α : Type}

/-- The routine run with the challenger `chal` and the witness search `g`: the result, the final
state, and whether every witness passed its check. -/
def runH (chal : Challenger ChallengerState Goldilocks GoldilocksExt3 Digest)
    (g : ChallengerState → ℕ → Goldilocks) : Pw α → ChallengerState → α × ChallengerState × Bool
  | done a, s => (a, s, true)
  | absorb o k, s => runH chal g k (chal.observeAll s o)
  | sample k, s => runH chal g (k (chal.sampleExt s).1) (chal.sampleExt s).2
  | grind b k, s =>
    ((runH chal g k (chal.checkWitness s b (g s b)).2).1,
      (runH chal g k (chal.checkWitness s b (g s b)).2).2.1,
      (chal.checkWitness s b (g s b)).1 && (runH chal g k (chal.checkWitness s b (g s b)).2).2.2)

end Pw

/-! ## The search against the oracle -/

/-- **The search as an oracle computation**: query the transcript of each candidate in turn and
return the answer of the first that passes. -/
def findM (s : ChallengerState) (bits : ℕ) : List Goldilocks → OracleComp ByteAns (Option Digest)
  | [] => .pure none
  | w :: ws => .queryBind (powQuery s w) fun d =>
      if powPass bits d then .pure (some d) else findM s bits ws

theorem run_findM (G : DomainSep.KeyedInput → Digest) (s : ChallengerState) (bits : ℕ) :
    ∀ ws : List Goldilocks, (findM s bits ws).run G =
      (ws.find? fun w => decide (powPass bits (G (powQuery s w)))).map fun w => G (powQuery s w)
  | [] => rfl
  | w :: ws => by
    simp only [findM, run_queryBind, List.find?_cons]
    by_cases h : powPass bits (G (powQuery s w))
    · simp [h]
    · simp [h, run_findM G s bits ws]

theorem queryBound_findM (s : ChallengerState) (bits : ℕ) :
    ∀ ws : List Goldilocks, (findM s bits ws).QueryBound ws.length
  | [] => queryBound_pure _ _
  | w :: ws => by
    rw [findM, List.length_cons, queryBound_queryBind_succ]
    intro d
    split
    · exact queryBound_pure _ _
    · exact queryBound_findM s bits ws

/-- The state after a passing check at a state that is not exhausted, with `bits ≠ 0`: the
words of the answer to the witness's transcript query, the first one read. -/
theorem checkWitness_state (G : DomainSep.KeyedInput → Digest) {s : ChallengerState}
    (hs : s.exhausted = false) {bits : ℕ} (hb : bits ≠ 0) (w : Goldilocks) :
    ((challengerOf .v6Batch G).checkWitness s bits w).2 = wordsState (G (powQuery s w)) 1 := by
  have hout : (ChallengerState.observe3 s (.base w)).output = [] := rfl
  have hword := sampleWord_of_hash (transcriptOf .v6Batch G) (ChallengerState.observe3 s (.base w))
    (G (powQuery s w)) hout rfl
  simp only [Challenger.checkWitness, challengerOf, challenger3With, hs, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb, ChallengerState.sampleBits, hword]

/-- At difficulty zero, on a state that is not exhausted, the check passes and absorbs nothing. -/
theorem checkWitness_zero_eq (chal : Challenger ChallengerState Goldilocks GoldilocksExt3 Digest)
    {s : ChallengerState} (hs : chal.ok s = true) (w : Goldilocks) :
    chal.checkWitness s 0 w = (true, s) := by
  simp [Challenger.checkWitness, hs]

/-- The witness the search `grindList` returns, when the oracle search finds the answer `d`. -/
theorem grindList_of_find (G : DomainSep.KeyedInput → Digest) {s : ChallengerState}
    (hs : s.exhausted = false) {bits : ℕ} (hb : bits ≠ 0) (cands : List Goldilocks)
    (dflt : Goldilocks) {w : Goldilocks}
    (hw : (cands.find? fun w => decide (powPass bits (G (powQuery s w)))) = some w) :
    grindList (challengerOf .v6Batch G) cands dflt s bits = w := by
  unfold grindList
  have hp : (fun w => ((challengerOf .v6Batch G).checkWitness s bits w).1) =
      fun w => decide (powPass bits (G (powQuery s w))) :=
    funext fun w => checkWitness_challengerOf G hs hb w
  rw [hp, hw]
  rfl

/-! ## The routine against the oracle -/

namespace Pw

variable {α : Type}

/-- **The routine over the transcript oracle**, every search replaced by the queries of the
candidates `cands`: `none` as soon as a state is exhausted or a search finds no passing
candidate. -/
def execP (cands : List Goldilocks) :
    Pw α → ChallengerState → OracleComp ByteAns (Option (α × ChallengerState))
  | done a, s => .pure (some (a, s))
  | absorb o k, s => execP cands k (observeAll3 s o)
  | sample k, s =>
    if s.exhausted then .pure none
    else (sampleExt3C s).bind fun r =>
      if r.2.exhausted then .pure none else execP cands (k r.1) r.2
  | grind b k, s =>
    if s.exhausted then .pure none
    else if b = 0 then execP cands k s
    else (findM s b cands).bind fun
      | none => .pure none
      | some d => execP cands k (wordsState d 1)

/-- **A run of the routine over the oracle that succeeds is the run with `grindList`**, in which
every witness passes. -/
theorem runH_of_execP (G : DomainSep.KeyedInput → Digest) (cands : List Goldilocks) :
    ∀ (p : Pw α) (s : ChallengerState) (a : α) (s' : ChallengerState),
      (execP cands p s).run G = some (a, s') →
      runH (challengerOf .v6Batch G) (fun s b => grindList (challengerOf .v6Batch G) cands 0 s b)
        p s = (a, s', true) := by
  intro p
  induction p with
  | done a₀ =>
    intro s a s' h
    simp only [execP, run_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | absorb o k ih =>
    intro s a s' h
    exact ih _ a s' h
  | sample k ih =>
    intro s a s' h
    cases hs : s.exhausted
    · simp only [execP, hs, Bool.false_eq_true, ↓reduceIte, run_bind, run_sampleExt3C] at h
      split at h
      · simp at h
      · exact ih _ _ a s' h
    · simp [execP, hs] at h
  | grind b k ih =>
    intro s a s' h
    cases hs : s.exhausted
    · by_cases hb : b = 0
      · subst hb
        simp only [execP, hs, Bool.false_eq_true, ↓reduceIte] at h
        have hok : (challengerOf .v6Batch G).ok s = true := by
          simp [challengerOf, challenger3With, hs]
        simp only [runH, checkWitness_zero_eq _ hok, ih s a s' h, Bool.true_and]
      · simp only [execP, hs, Bool.false_eq_true, ↓reduceIte, hb, run_bind, run_findM] at h
        cases hf : (cands.find? fun w => decide (powPass b (G (powQuery s w)))) with
        | none => simp [hf] at h
        | some w =>
          simp only [hf, Option.map_some] at h
          have hg := grindList_of_find G hs hb cands 0 hf
          have hpass : ((challengerOf .v6Batch G).checkWitness s b w).1 = true := by
            rw [checkWitness_challengerOf G hs hb]
            exact List.find?_some (p := fun w => decide (powPass b (G (powQuery s w)))) hf
          simp only [runH, hg, checkWitness_state G hs hb, ih _ a s' h, hpass, Bool.true_and]
    · simp [execP, hs] at h

/-! ## Query bound -/

/-- The routine makes at most `n` transcript queries when every search has `W` candidates. -/
def QB (W : ℕ) : Pw α → ℕ → Prop
  | done _, _ => True
  | absorb _ k, n => QB W k n
  | sample k, n => extQueries ≤ n ∧ ∀ c, QB W (k c) (n - extQueries)
  | grind _ k, n => W ≤ n ∧ QB W k (n - W)

theorem QB_mono {W : ℕ} : ∀ {p : Pw α} {n m : ℕ}, QB W p n → n ≤ m → QB W p m := by
  intro p
  induction p with
  | done a => intro n m _ _; trivial
  | absorb o k ih => intro n m h hnm; exact ih h hnm
  | sample k ih =>
    intro n m h hnm
    obtain ⟨h1, h2⟩ := h
    exact And.intro (h1.trans hnm) fun c => ih c (h2 c) (Nat.sub_le_sub_right hnm _)
  | grind b k ih =>
    intro n m h hnm
    obtain ⟨h1, h2⟩ := h
    exact And.intro (h1.trans hnm) (ih h2 (Nat.sub_le_sub_right hnm _))

theorem queryBound_execP (cands : List Goldilocks) :
    ∀ (p : Pw α) (s : ChallengerState) (n : ℕ), QB cands.length p n →
      (execP cands p s).QueryBound n := by
  intro p
  induction p with
  | done a => intro s n _; exact queryBound_pure _ _
  | absorb o k ih => intro s n h; exact ih _ n h
  | sample k ih =>
    intro s n h
    obtain ⟨hn, hk⟩ := h
    simp only [execP]
    split
    · exact queryBound_pure _ _
    · refine (QueryBound.bind (queryBound_sampleExt3C s) fun r => ?_).mono
        (show extQueries + (n - extQueries) ≤ n by omega)
      split
      · exact queryBound_pure _ _
      · exact ih _ _ _ (hk _)
  | grind b k ih =>
    intro s n h
    obtain ⟨hn, hk⟩ := h
    simp only [execP]
    split
    · exact queryBound_pure _ _
    · split
      · exact ih s n (QB_mono hk (Nat.sub_le n _))
      · refine (QueryBound.bind (queryBound_findM s b cands) fun o => ?_).mono
          (show cands.length + (n - cands.length) ≤ n by omega)
        rcases o with _ | d
        · exact queryBound_pure _ _
        · exact ih _ _ hk

end Pw

/-! ## Readers with nonnegative values -/

/-- Every value the reader can return is nonnegative. -/
def RdPos : Rd ℝ → Prop
  | .done a => 0 ≤ a
  | .read k => ∀ x, RdPos (k x)
  | .absorb _ w => RdPos w

theorem rdPos_bind {β : Type} (g : β → Rd ℝ) (hg : ∀ b, RdPos (g b)) :
    ∀ w : Rd β, RdPos (w.bind g) := by
  intro w
  induction w with
  | done a => exact hg a
  | read k ih => exact fun x => ih x
  | absorb o w ih => exact ih

theorem rdPos_bind_add {R : ℝ} (hR : 0 ≤ R) :
    ∀ w : Rd ℝ, RdPos w → RdPos (w.bind fun x => .done (x + R)) := by
  intro w
  induction w with
  | done a => intro h; exact add_nonneg h hR
  | read k ih => intro h; exact fun x => ih x (h x)
  | absorb o w ih => exact ih

theorem feed_done {β : Type} (q : List UInt64) (a : β) : feed q (Rd.done a) = Rd.done a := by
  cases q <;> rfl

theorem rdPos_feed : ∀ (w : Rd ℝ) (q : List UInt64), RdPos w → RdPos (feed q w) := by
  intro w
  induction w with
  | done a => intro q h; rw [feed_done]; exact h
  | read k ih =>
    intro q h
    cases q with
    | nil => exact h
    | cons x p => exact ih x p (h x)
  | absorb o w ih =>
    intro q h
    cases q with
    | nil => exact h
    | cons x p =>
      cases o with
      | nil => exact ih (x :: p) h
      | cons o os => exact h

theorem eW_id_nonneg : ∀ {w : Rd ℝ}, RdPos w → 0 ≤ eW id w := by
  intro w
  induction w with
  | done a => exact id
  | read k ih =>
    intro h
    exact div_nonneg (Finset.sum_nonneg fun x _ => ih x (h x)) (by positivity)
  | absorb o w ih => exact ih

theorem eW_max_eq : ∀ {w : Rd ℝ}, RdPos w → eW (fun x => max x 0) w = eW id w := by
  intro w
  induction w with
  | done a => intro h; exact max_eq_left h
  | read k ih =>
    intro h
    show (∑ x : UInt64, eW _ (k x)) / 2 ^ 64 = (∑ x : UInt64, eW id (k x)) / 2 ^ 64
    simp only [fun x => ih x (h x)]
  | absorb o w ih => exact ih

/-- Adding a constant to every value of a reader adds it to its expectation, whatever words it is
fed. -/
theorem eW_feed_bind_add (R : ℝ) :
    ∀ (w : Rd ℝ) (q : List UInt64),
      eW id (feed q (w.bind fun x => .done (x + R))) = eW id (feed q w) + R := by
  intro w
  induction w with
  | done a =>
    intro q
    rw [show (Rd.done a).bind (fun x => Rd.done (x + R)) = .done (a + R) from rfl,
      feed_done, feed_done]; rfl
  | read k ih =>
    intro q
    cases q with
    | nil =>
      rw [feed_nil, feed_nil]
      show (∑ x : UInt64, eW id ((k x).bind _)) / 2 ^ 64 = (∑ x : UInt64, eW id (k x)) / 2 ^ 64 + R
      have h : ∀ x, eW id ((k x).bind fun y => Rd.done (y + R)) = eW id (k x) + R := fun x => by
        have := ih x []
        rwa [feed_nil, feed_nil] at this
      simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Cryptix.CertiFRI.P3.card_uint64]
      push_cast
      field_simp
      ring
    | cons x p => exact ih x p
  | absorb o w ih =>
    intro q
    cases q with
    | nil =>
      rw [feed_nil, feed_nil]
      have := ih []
      rwa [feed_nil, feed_nil] at this
    | cons x p =>
      cases o with
      | nil => exact ih (x :: p)
      | cons o os =>
        show eW id (w.bind _) = eW id w + R
        have := ih []
        rwa [feed_nil, feed_nil] at this

theorem rd_bind_assoc {α' β γ : Type} (g : α' → Rd β) (h : β → Rd γ) :
    ∀ w : Rd α', (w.bind g).bind h = w.bind fun a => (g a).bind h := by
  intro w
  induction w with
  | done a => rfl
  | read k ih => exact congrArg Rd.read (funext ih)
  | absorb o w ih => exact congrArg (Rd.absorb o) ih

open Classical in
/-- `expect_exec_le` for a continuation with nonnegative values and the identity. -/
theorem expect_exec_le_id {β : Type} (v : β → Rd ℝ) (hv : ∀ b, RdPos (v b)) (w : Rd β)
    (s : ChallengerState) (p : List UInt64) (l : Log ByteAns) (hp : Pend s p) (hfr : Fr l s) :
    expect (fun r l' => if HasBad badQ l' then 0 else eW id (feed (pend r.2) (v r.1)))
        (exec w s) l ≤ eW id (feed p (w.bind v)) := by
  have h := expect_exec_le v (fun x => max x 0) (fun x => le_max_right x 0) w s p l hp hfr
  rw [eW_max_eq (rdPos_feed _ _ (rdPos_bind v hv w))] at h
  refine le_trans (le_of_eq (expect_congr_of_outcome fun r l' _ => ?_)) h
  rw [eW_max_eq (rdPos_feed _ _ (hv r.1))]

theorem prob_zero_of_hasBad {β : Type} (E : β → Log ByteAns → Prop) (c : OracleComp ByteAns β)
    {l : Log ByteAns} (hb : HasBad badQ l) :
    prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') c l = 0 := by
  refine prob_eq_zero_of_outcome fun x l'' hx hE' => hE'.2 ?_
  obtain ⟨t, rfl⟩ := hx.prefix
  obtain ⟨l₁, e, l₂, rfl, he⟩ := hasBad_iff.mp hb
  exact hasBad_iff.mpr ⟨l₁, e, l₂ ++ t, by simp, he⟩

/-- A query whose input extends the input buffer of `s` keeps the byte strings separated from
`s`. -/
theorem kp_concat_of_prefix {l : Log ByteAns} {s : ChallengerState} {P B : ByteArray}
    (h : KP l s P) (hB : bl s.input <+: bl B) (y : Digest) :
    KP (l ++ [(⟨tq B, y⟩ : Sigma ByteAns)]) s P := by
  obtain ⟨hf, d₀, hd₀, hc⟩ := h
  have hnot : ∀ u, ¬ bl P <+: bl s.input ++ u := by
    rcases hc with ⟨_, d', hd', hdp⟩ | ⟨_, hdiv⟩
    · intro u hp
      exact hd' (digest_eq_of_prefix (hd₀.trans hp) (hdp.trans (List.prefix_append _ _)))
    · exact hdiv
  refine ⟨fun b hlb hp => ?_, d₀, hd₀, ?_⟩
  · rcases dlookup_concat_ne hlb with hx | hx
    · rw [tq_injective hx] at hp
      obtain ⟨u, hu⟩ := hB
      rw [← hu] at hp
      exact hnot u hp
    · exact hf b hx hp
  · rcases hc with ⟨⟨b, hlb, hp⟩, hr⟩ | hr
    · exact .inl ⟨⟨b, dlookup_concat_of_ne hlb _ _, hp⟩, hr⟩
    · exact .inr hr

theorem powQuery_injective (s : ChallengerState) : Function.Injective (powQuery s) := by
  intro w w' h
  have hi := tq_injective h
  have hl : bl (s.input ++ w.pushBytes ByteArray.empty) =
      bl (s.input ++ w'.pushBytes ByteArray.empty) := congrArg bl hi
  rw [bl_append, bl_append, List.append_cancel_left_eq] at hl
  exact pushBytes_injective _ (bytes_eq_of_toList hl)

theorem powQuery_fresh {l : Log ByteAns} {s : ChallengerState} (hfr : Fr l s) (w : Goldilocks) :
    l.dlookup (powQuery s w) = none := by
  by_contra hne
  exact hfr _ hne (bl_prefix_append s.input _)

/-! ## The search, in probability -/

/-- Whether the low `bits` bits of a word are zero. -/
def wordPass (bits : ℕ) (x : UInt64) : Prop := x.toNat % 2 ^ bits = 0

instance (bits : ℕ) (x : UInt64) : Decidable (wordPass bits x) :=
  inferInstanceAs (Decidable (_ = _))

/-- Summed over the answers of a fresh hash, the words left after the first, fed to a reader,
give its expectation, weighted by the answers whose first word passes. -/
theorem sum_pass_feed (bits : ℕ) (X : Rd ℝ) :
    ∑ d : Digest, (if powPass bits d then (1 : ℝ) else 0) *
        eW id (feed (((List.finRange 4).drop 1).map (readWords d)) X) =
      (∑ d : Digest, if powPass bits d then (1 : ℝ) else 0) * eW id X := by
  have h1 : ∑ d : Digest, (if powPass bits d then (1 : ℝ) else 0) *
        eW id (feed (((List.finRange 4).drop 1).map (readWords d)) X) =
      ∑ x : UInt64, ∑ q : Fin 3 → UInt64,
        (if wordPass bits x then (1 : ℝ) else 0) * eW id (feed (List.ofFn q) X) :=
    sum_digest_words (fun x q => (if wordPass bits x then (1 : ℝ) else 0) * eW id (feed q X))
  have h2 : ∑ d : Digest, (if powPass bits d then (1 : ℝ) else 0) =
      ∑ x : UInt64, ∑ _q : Fin 3 → UInt64, (if wordPass bits x then (1 : ℝ) else 0) :=
    sum_digest_words (fun x (_ : List UInt64) => if wordPass bits x then (1 : ℝ) else 0)
  have e2 : ∀ x : UInt64, ∑ q : Fin 3 → UInt64,
      (if wordPass bits x then (1 : ℝ) else 0) * eW id (feed (List.ofFn q) X) =
        (if wordPass bits x then (1 : ℝ) else 0) * ((2 ^ 64) ^ 3 * eW id X) := fun x => by
    rw [← Finset.mul_sum, sum_eW_feed]
  have e3 : ∀ x : UInt64, ∑ _q : Fin 3 → UInt64, (if wordPass bits x then (1 : ℝ) else 0) =
      (if wordPass bits x then (1 : ℝ) else 0) * (2 ^ 64) ^ 3 := fun x => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_uint64, mul_comm]
  rw [h1, h2, Finset.sum_congr rfl fun x _ => e2 x, Finset.sum_congr rfl fun x _ => e3 x,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

open Classical in
/-- **The search, then a continuation.** From a log in which the queries of the candidates `ws`
are fresh and pairwise distinct, the search finds no passing candidate or the continuation fails,
without collision, with probability at most `(1 - 2 ^ -b) ^ |ws|` plus the bound of the
continuation after a passing answer `d`: the expectation of a reader `X` fed with the words of `d`
after the first, plus `R`. -/
theorem prob_findM_bind_le (Q : ByteArray → Prop) {β : Type} (s : ChallengerState) {b : ℕ}
    (hb : b ≤ 64) (G' : Option Digest → OracleComp ByteAns β) (E : β → Log ByteAns → Prop)
    (X : Rd ℝ) (hX : RdPos X) {R : ℝ} (hR : 0 ≤ R)
    (hpass : ∀ (d : Digest) (l' : Log ByteAns), powPass b d → Fr l' (wordsState d 1) →
      (∀ P, Q P → KP l' (wordsState d 1) P) →
      prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') (G' (some d)) l' ≤
        eW id (feed (((List.finRange 4).drop 1).map (readWords d)) X) + R) :
    ∀ (ws : List Goldilocks) (l : Log ByteAns), (ws.map (powQuery s)).Nodup →
      (∀ w ∈ ws, l.dlookup (powQuery s w) = none) → (∀ P, Q P → KP l s P) →
      prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') ((findM s b ws).bind G') l ≤
        (1 - 1 / 2 ^ b) ^ ws.length + eW id X + R
  | [], l, _, _, _ => by
    have := prob_le_one (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') ((findM s b []).bind G') l
    have := eW_id_nonneg hX
    simp only [List.length_nil, pow_zero]
    linarith
  | w :: ws, l, hnd, hfr, hk => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hx := hfr w List.mem_cons_self
    have hK := eW_id_nonneg hX
    have hρ : (0 : ℝ) ≤ (1 - 1 / 2 ^ b) ^ ws.length := pow_nonneg (failRate_nonneg b) _
    show prob _ ((OracleComp.queryBind (powQuery s w) fun d =>
      if powPass b d then OracleComp.pure (some d) else findM s b ws).bind G') l ≤ _
    rw [queryBind_bind, prob_queryBind_of_fresh hx]
    have hcard : (Fintype.card (ByteAns (powQuery s w)) : ℝ) = (Fintype.card Digest : ℝ) := rfl
    rw [hcard]
    have hD : (0 : ℝ) < Fintype.card Digest := by exact_mod_cast Fintype.card_pos
    have hterm : ∀ d : Digest,
        prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'')
            ((if powPass b d then OracleComp.pure (some d) else findM s b ws).bind G')
            (l ++ [⟨powQuery s w, d⟩]) ≤
          (if powPass b d then (1 : ℝ) else 0) *
              (eW id (feed (((List.finRange 4).drop 1).map (readWords d)) X) + R) +
            (1 - if powPass b d then (1 : ℝ) else 0) *
              ((1 - 1 / 2 ^ b) ^ ws.length + eW id X + R) := by
      intro d
      have hF := eW_id_nonneg (rdPos_feed X (((List.finRange 4).drop 1).map (readWords d)) hX)
      by_cases hbad : badQ l (powQuery s w) d
      · rw [prob_zero_of_hasBad _ _ (hasBad_of_badQ hbad (List.prefix_refl _))]
        split_ifs <;> positivity
      · by_cases hp : powPass b d
        · simp only [hp, ↓reduceIte, OracleComp.pure_bind, one_mul, sub_self, zero_mul, add_zero]
          exact hpass d _ hp (fr_after_hash hbad 1)
            fun P hP => kp_after_hash hbad (kp_observeAll3 (hk P hP) [.base w]) 1
        · simp only [hp, ↓reduceIte, zero_mul, sub_zero, one_mul, zero_add]
          refine prob_findM_bind_le Q s hb G' E X hX hR hpass ws _ hnd.2 (fun w' hw' => ?_)
            fun P hP => kp_concat_of_prefix (hk P hP) (bl_prefix_append s.input _) d
          rw [dlookup_append_single_ne]
          · exact hfr w' (List.mem_cons_of_mem _ hw')
          · intro heq
            exact hnd.1 (List.mem_map.mpr ⟨w', hw', heq⟩)
    have hsum := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hterm d
    have hpf := sum_pass_feed b X
    have hfail := (fractionLE_fail hb).sum_ite_le
    set D : ℝ := (Fintype.card Digest : ℝ) with hDdef
    set A : ℝ := ∑ d : Digest, if powPass b d then (1 : ℝ) else 0 with hAdef
    set K : ℝ := eW id X with hKdef
    set ρ : ℝ := (1 - 1 / 2 ^ b) ^ ws.length with hρdef
    have hcompl : ∑ d : Digest, (1 - if powPass b d then (1 : ℝ) else 0) =
        ∑ d : Digest, if ¬ powPass b d then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun d _ => by by_cases h : powPass b d <;> simp [h]
    have hA : ∑ d : Digest, (1 - if powPass b d then (1 : ℝ) else 0) = D - A := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have s1 : ∑ d : Digest, (if powPass b d then (1 : ℝ) else 0) *
        (eW id (feed (((List.finRange 4).drop 1).map (readWords d)) X) + R) = A * K + A * R := by
      rw [Finset.sum_congr rfl fun d _ => mul_add _ _ _, Finset.sum_add_distrib, hpf,
        ← Finset.sum_mul]
    have s2 : ∑ d : Digest, (1 - if powPass b d then (1 : ℝ) else 0) * (ρ + K + R) =
        (D - A) * (ρ + K + R) := by
      rw [← Finset.sum_mul, hA]
    rw [Finset.sum_add_distrib, s1, s2] at hsum
    have hbnd : (D - A) * ρ ≤ (1 - 1 / 2 ^ b) * D * ρ := by
      rw [← hA, hcompl]
      exact mul_le_mul_of_nonneg_right hfail hρ
    rw [div_le_iff₀ hD, List.length_cons, pow_succ]
    have e : (ρ * (1 - 1 / 2 ^ b) + K + R) * D = D * (K + R) + (1 - 1 / 2 ^ b) * D * ρ := by ring
    rw [e]
    have e2 : A * K + A * R + (D - A) * (ρ + K + R) = D * (K + R) + (D - A) * ρ := by ring
    linarith

/-! ## The cost reader and the bound -/

/-- The failure rate of a search with `W` candidates at difficulty `b`: `(1 - 2 ^ -b) ^ W` for
`b ≤ 64`. -/
noncomputable def powRate (W b : ℕ) : ℝ := if b ≤ 64 then (1 - 1 / 2 ^ b) ^ W else 1

theorem powRate_nonneg (W b : ℕ) : 0 ≤ powRate W b := by
  unfold powRate
  split
  · exact pow_nonneg (failRate_nonneg b) W
  · exact zero_le_one

namespace Pw

variable {α : Type}

/-- **The cost reader of a routine**: a failed sample is worth one, a search with `b ≠ 0` reads
one word (the answer of the passing candidate) and adds `φ b`. -/
noncomputable def rd (φ : ℕ → ℝ) : Pw α → Rd ℝ
  | done _ => .done 0
  | absorb o k => .absorb o (rd φ k)
  | sample k => (ext3Rd ChallengerState.rejectionFuel).bind fun
      | none => .done 1
      | some c => rd φ (k c)
  | grind b k => if b = 0 then rd φ k
      else .absorb [.base 0] (.read fun _ => (rd φ k).bind fun x => .done (x + φ b))

theorem rdPos_rd {φ : ℕ → ℝ} (hφ : ∀ b, 0 ≤ φ b) : ∀ p : Pw α, RdPos (rd φ p) := by
  intro p
  induction p with
  | done a => exact le_rfl
  | absorb o k ih => exact ih
  | sample k ih =>
    simp only [rd]
    refine rdPos_bind _ (fun o => ?_) _
    rcases o with _ | c
    · exact zero_le_one
    · exact ih c
  | grind b k ih =>
    simp only [rd]
    split
    · exact ih
    · exact fun _ => rdPos_bind_add (hφ b) _ ih

theorem eW_feed_rd_grind (φ : ℕ → ℝ) {b : ℕ} (hb : b ≠ 0) (k : Pw α) (q : List UInt64) :
    eW id (feed q (rd φ (grind b k))) = eW id (rd φ k) + φ b := by
  simp only [rd, hb, ↓reduceIte]
  rw [eW_feed_absorb_cons]
  show (∑ _x : UInt64, eW id ((rd φ k).bind fun y => Rd.done (y + φ b))) / 2 ^ 64 = _
  have h := eW_feed_bind_add (φ b) (rd φ k) []
  rw [feed_nil, feed_nil] at h
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Cryptix.CertiFRI.P3.card_uint64]
  push_cast
  field_simp
  ring

theorem eW_rd_grind (φ : ℕ → ℝ) (b : ℕ) (k : Pw α) :
    eW id (rd φ (grind b k)) = eW id (rd φ k) + if b = 0 then 0 else φ b := by
  by_cases hb : b = 0
  · subst hb
    simp [rd]
  · rw [ite_eq_right hb, ← eW_feed_rd_grind φ hb k [], feed_nil]

theorem eW_rd_sample_le {φ : ℕ → ℝ} (hφ : ∀ b, 0 ≤ φ b) {k : GoldilocksExt3 → Pw α} {c0 : ℝ}
    (hc0 : 0 ≤ c0) (h : ∀ c, eW id (rd φ (k c)) ≤ c0) :
    eW id (rd φ (sample k)) ≤ c0 + 3 * rejE := by
  simp only [rd]
  rw [eW_bind]
  refine (eW_ext3Rd_le (fun o => eW id (match o with
    | none => Rd.done 1
    | some c => rd φ (k c))) (fun c => eW_id_nonneg (rdPos_rd hφ _)) zero_le_one le_rfl _).trans ?_
  have hs : ∑ c : GoldilocksExt3, eW id (rd φ (k c)) ≤ ∑ _c : GoldilocksExt3, c0 :=
    Finset.sum_le_sum fun c _ => h c
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hA := accE_mul_card
  have hA0 := accE_nonneg
  show accE * _ + 3 * rejE ≤ _
  have : accE * ∑ c : GoldilocksExt3, eW id (rd φ (k c)) ≤ c0 := by
    calc accE * ∑ c : GoldilocksExt3, eW id (rd φ (k c))
        ≤ accE * ((Fintype.card GoldilocksExt3 : ℝ) * c0) := mul_le_mul_of_nonneg_left hs hA0
      _ = (accE * Fintype.card GoldilocksExt3) * c0 := by ring
      _ ≤ 1 * c0 := mul_le_mul_of_nonneg_right hA hc0
      _ = c0 := one_mul c0
  linarith

theorem pend_wordsState_one (d : Digest) :
    pend (wordsState d 1) = ((List.finRange 4).drop 1).map (readWords d) :=
  pend_eq (.inr ⟨d, 1, le_rfl, by omega, rfl, rfl⟩)

/-- **The routine over the oracle, then a continuation.** From a fresh state aligned on words,
`execP` fails or the continuation `C` (bounded by `R` from every successful outcome without
collision) fails, without collision of the transcript, with probability at most the expectation
of the cost reader fed with the words pending in the state, plus `R`. The byte strings separated
from the state stay separated. -/
theorem prob_execP_bind_le (Q : ByteArray → Prop) (cands : List Goldilocks) (hnd : cands.Nodup)
    {β : Type} (C : Option (α × ChallengerState) → OracleComp ByteAns β)
    (E : β → Log ByteAns → Prop) {R : ℝ} (hR : 0 ≤ R)
    (hC : ∀ a s' l', ¬ HasBad badQ l' → s'.exhausted = false → PendOk s' → Fr l' s' →
      (∀ P, Q P → KP l' s' P) →
      prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') (C (some (a, s'))) l' ≤ R) :
    ∀ (p : Pw α) (s : ChallengerState) (l : Log ByteAns), s.exhausted = false → PendOk s →
      Fr l s → (∀ P, Q P → KP l s P) →
      prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') ((execP cands p s).bind C) l ≤
        eW id (feed (pend s) (rd (powRate cands.length) p)) + R := by
  have hφ : ∀ b, 0 ≤ powRate cands.length b := powRate_nonneg _
  intro p
  induction p with
  | done a =>
    intro s l hs hp hfr hk
    rw [show rd (powRate cands.length) (done a : Pw α) = Rd.done 0 from rfl, feed_done]
    show prob _ (C (some (a, s))) l ≤ (0 : ℝ) + R
    by_cases hb : HasBad badQ l
    · rw [prob_zero_of_hasBad _ _ hb]; linarith
    · rw [zero_add]; exact hC a s l hb hs hp hfr hk
  | absorb o k ih =>
    intro s l hs hp hfr hk
    have h := ih (observeAll3 s o) l (by rw [observeAll3_exhausted]; exact hs)
      (pendOk_observeAll3 hp o) (fr_observeAll3 hfr o) fun P hP => kp_observeAll3 (hk P hP) o
    rw [eW_feed_pend_observeAll3 _ hp] at h
    exact h
  | sample k ih =>
    intro s l hs hp hfr hk
    have hex : (execP cands (sample k) s).bind C =
        (exec (ext3Rd ChallengerState.rejectionFuel) s).bind fun r =>
          (if (cv3 s r).2.exhausted then OracleComp.pure none
            else execP cands (k (cv3 s r).1) (cv3 s r).2).bind C := by
      simp only [execP, hs, Bool.false_eq_true, ↓reduceIte, sampleExt3C_eq_exec s hs, bind_assoc,
        OracleComp.pure_bind]
    rw [hex, prob_bind]
    let v : Option GoldilocksExt3 → Rd ℝ := fun o => match o with
      | none => Rd.done (1 + R)
      | some c => (rd (powRate cands.length) (k c)).bind fun x => Rd.done (x + R)
    have hv : ∀ o, RdPos (v o) := fun o => by
      rcases o with _ | c
      · show (0 : ℝ) ≤ 1 + R; linarith
      · exact rdPos_bind_add hR _ (rdPos_rd hφ _)
    have key := expect_exec_le_id v hv (ext3Rd ChallengerState.rejectionFuel) s (pend s) l
      (pend_spec hp) hfr
    have hrhs : eW id (feed (pend s) ((ext3Rd ChallengerState.rejectionFuel).bind v)) =
        eW id (feed (pend s) (rd (powRate cands.length) (sample k))) + R := by
      rw [← eW_feed_bind_add]
      congr 2
      simp only [rd]
      rw [rd_bind_assoc]
      congr 1
      funext o
      rcases o with _ | c <;> rfl
    refine le_trans (expect_mono_of_outcome fun r l' hr => ?_) (key.trans hrhs.le)
    by_cases hb : HasBad badQ l'
    · rw [ite_eq_left hb, prob_zero_of_hasBad _ _ hb]
    · rw [ite_eq_right hb]
      obtain ⟨h1, h2, h3, -, h5⟩ := exec_keeps Q _ s l r.1 r.2 l' hr hb hp hfr hk
      rcases r with ⟨_ | c, s1⟩
      · show prob _ ((OracleComp.pure none).bind C) l' ≤ eW id (feed (pend s1) (Rd.done (1 + R)))
        rw [feed_done]
        show _ ≤ 1 + R
        linarith [prob_le_one (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'')
          ((OracleComp.pure none).bind C) l']
      · have hs1 : s1.exhausted = false := h5 hs
        show prob _ ((if s1.exhausted then OracleComp.pure none
          else execP cands (k c) s1).bind C) l' ≤
          eW id (feed (pend s1) ((rd (powRate cands.length) (k c)).bind fun x => Rd.done (x + R)))
        rw [hs1, eW_feed_bind_add]
        exact ih c s1 l' hs1 h1 h2 h3
  | grind b k ih =>
    intro s l hs hp hfr hk
    by_cases hb0 : b = 0
    · subst hb0
      have h := ih s l hs hp hfr hk
      simp only [execP, hs, Bool.false_eq_true, ↓reduceIte]
      simp only [rd, ↓reduceIte]
      exact h
    · rw [eW_feed_rd_grind _ hb0]
      have hexec : (execP cands (grind b k) s).bind C = (findM s b cands).bind fun o =>
          (match o with
            | none => OracleComp.pure none
            | some d => execP cands k (wordsState d 1)).bind C := by
        simp only [execP, hs, hb0, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      rw [hexec]
      have hK := eW_id_nonneg (rdPos_rd hφ k)
      by_cases hb64 : b ≤ 64
      · rw [show powRate cands.length b = (1 - 1 / 2 ^ b) ^ cands.length from
          ite_eq_left hb64]
        refine prob_findM_bind_le Q s hb64 _ E (rd (powRate cands.length) k) (rdPos_rd hφ k) hR
          (fun d l' _ hfr' hk' => ?_) cands l
          (hnd.map (powQuery_injective s)) (fun w _ => powQuery_fresh hfr w) hk |>.trans
          (by linarith)
        have h := ih (wordsState d 1) l' rfl ⟨_, .inr ⟨d, 1, le_rfl, by omega, rfl, rfl⟩⟩ hfr' hk'
        rw [pend_wordsState_one] at h
        exact h
      · rw [show powRate cands.length b = 1 from ite_eq_right hb64]
        linarith [prob_le_one (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'')
          ((findM s b cands).bind fun o =>
            (match o with
              | none => OracleComp.pure none
              | some d => execP cands k (wordsState d 1)).bind C) l]

end Pw

end Cryptix.CertiFRI.P3.PowProgram
