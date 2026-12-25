import CryptixProofs.CertiFRI.P3.HonestRunOracleSampler
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced
import CryptixProofs.CertiFRI.Theory.Oracle.Prob
import CryptixProofs.CertiFRI.Theory.Oracle.Split

/-!
# The proof-of-work search and its failure probability

The prover finds a proof-of-work witness by search. This file states that search and what it
achieves, so that the only assumption left about it is the one that holds with high probability.

* `grindList chal cands dflt s bits`: the first candidate of the list `cands` whose check
  passes at the challenger state `s`, `dflt` if none does. `grindList_passes`: if some candidate
  passes, the search returns a passing witness. With no proof of work (`bits = 0`) every witness
  passes on a valid state, and the search returns the first candidate (`0` for the canonical
  list `cands = 0 :: …`).
* `checkWitness_challengerOf`: with the challenger of the `v6` batch domain answered by an oracle
  `G`, from a state that is not exhausted and with `bits ≠ 0`, the check of the witness `w` passes
  exactly when the first word of the digest `G` returns for the transcript after `w` has its low
  `bits` bits zero.
* `fractionLE_fail`: at most a fraction `1 - 2 ^ -bits` of the digests fail that test, for
  `bits ≤ 64`.
* `searchM s bits cands`: the search as an oracle computation, `true` when some candidate passes;
  `run_searchM` relates it to the checks. `prob_searchM_false_le`: from a log in which the
  transcript queries of the candidates are fresh and pairwise distinct, **no candidate passes with
  probability at most `(1 - 2 ^ -bits) ^ |cands|`**.
-/

namespace Cryptix.CertiFRI.P3.PowSearch

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Encoding ByteOracle DigestWords HonestRunOracle

/-! ## The search -/

section Search

variable {σ F EF D : Type}

/-- **The witness search**: the first candidate whose check passes, `dflt` if none does. -/
def grindList (chal : Challenger σ F EF D) (cands : List F) (dflt : F) (s : σ) (bits : ℕ) : F :=
  (cands.find? fun w => (chal.checkWitness s bits w).1).getD dflt

/-- **The search returns a passing witness whenever one of the candidates passes.** -/
theorem grindList_passes (chal : Challenger σ F EF D) (cands : List F) (dflt : F) (s : σ)
    (bits : ℕ) (h : ∃ w ∈ cands, (chal.checkWitness s bits w).1 = true) :
    (chal.checkWitness s bits (grindList chal cands dflt s bits)).1 = true := by
  unfold grindList
  cases hf : cands.find? (fun w => (chal.checkWitness s bits w).1) with
  | some w =>
    simp only [Option.getD_some]
    exact List.find?_some (p := fun w => (chal.checkWitness s bits w).1) hf
  | none =>
    obtain ⟨w, hw, hp⟩ := h
    exact absurd hp (List.find?_eq_none.mp hf w hw)

end Search

/-! ## The check against the oracle -/

/-- The keyed input of the transcript hash that checks the witness `w` at the state `s`. -/
def powQuery (s : ChallengerState) (w : Goldilocks) : DomainSep.KeyedInput :=
  tq (ChallengerState.observe3 s (.base w)).input

/-- The test the check applies to the answer `d`: the low `bits` bits of its first word are
zero. -/
def powPass (bits : ℕ) (d : Digest) : Prop :=
  (readWords d 0).toNat % 2 ^ bits = 0

instance (bits : ℕ) (d : Digest) : Decidable (powPass bits d) :=
  inferInstanceAs (Decidable (_ = _))

/-- **The check of a witness against the oracle.** From a state that is not exhausted and with
`bits ≠ 0`, the check passes exactly when the answer to its transcript query passes `powPass`. -/
theorem checkWitness_challengerOf (G : DomainSep.KeyedInput → Digest) {s : ChallengerState}
    (hs : s.exhausted = false) {bits : ℕ} (hb : bits ≠ 0) (w : Goldilocks) :
    ((challengerOf .v6Batch G).checkWitness s bits w).1 = decide (powPass bits (G (powQuery s w))) := by
  have hout : (ChallengerState.observe3 s (.base w)).output = [] := rfl
  have hword := sampleWord_of_hash (transcriptOf .v6Batch G) (ChallengerState.observe3 s (.base w))
    (G (powQuery s w)) hout rfl
  simp only [Challenger.checkWitness, challengerOf, challenger3With, hs, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb, ChallengerState.sampleBits, hword]
  simp [wordsState]
  exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm)

/-! ## The fraction of failing answers -/

/-- **At most a fraction `1 - 2 ^ -bits` of the digests fail the test**, for `bits ≤ 64`. -/
theorem fractionLE_fail {bits : ℕ} (hb : bits ≤ 64) :
    FractionLE (fun d : Digest => ¬ powPass bits d) (1 - 1 / 2 ^ bits) := by
  -- The low bits of the first word, as a balanced map of the digest.
  let low : Digest → Fin (2 ^ bits) := fun d =>
    ⟨(readWords d 0).toNat % 2 ^ bits, Nat.mod_lt _ (Nat.two_pow_pos bits)⟩
  have hbal : Balanced low := by
    refine ((Balanced.finMod hb).comp ((Balanced.of_equiv uint64EquivFin).comp
      ((Balanced.eval (0 : Fin 4)).comp (Balanced.of_equiv digestWords)))).congr fun d => ?_
    rfl
  -- Among the values of the low bits, all but zero fail.
  have hfin : FractionLE (fun r : Fin (2 ^ bits) => r ≠ ⟨0, Nat.two_pow_pos bits⟩)
      (1 - 1 / 2 ^ bits) := by
    refine ⟨Finset.univ.erase ⟨0, Nat.two_pow_pos bits⟩, ?_, fun r hr =>
      Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (0 : ℝ) < 2 ^ bits := by positivity
    rw [sub_mul, one_div, inv_mul_cancel₀ h2.ne', one_mul]
  refine (hfin.comap hbal).mono_left fun d hd heq => hd ?_
  have := congrArg Fin.val heq
  exact this

/-! ## The search against the oracle -/

/-- **The search as an oracle computation**: query the transcript of each candidate in turn and
return `true` at the first answer that passes. -/
def searchM (s : ChallengerState) (bits : ℕ) : List Goldilocks → OracleComp ByteAns Bool
  | [] => .pure false
  | w :: ws => .queryBind (powQuery s w) fun d =>
      if powPass bits d then .pure true else searchM s bits ws

/-- Run against a total oracle, the search returns whether some candidate's answer passes. -/
theorem run_searchM (G : DomainSep.KeyedInput → Digest) (s : ChallengerState) (bits : ℕ) :
    ∀ ws : List Goldilocks,
      (searchM s bits ws).run G = ws.any fun w => decide (powPass bits (G (powQuery s w)))
  | [] => rfl
  | w :: ws => by
    simp only [searchM, run_queryBind, List.any_cons]
    by_cases h : powPass bits (G (powQuery s w))
    · simp [h]
    · simp [h, run_searchM G s bits ws]

/-- The rate of failure of one candidate. -/
theorem failRate_nonneg (bits : ℕ) : (0 : ℝ) ≤ 1 - 1 / 2 ^ bits := by
  have h1 : (1 : ℝ) ≤ 2 ^ bits := one_le_pow₀ (by norm_num)
  have h2 : 1 / (2 : ℝ) ^ bits ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact h1
  linarith

/-- **No candidate passes with probability at most `(1 - 2 ^ -bits) ^ |cands|`**, from a log in
which the transcript queries of the candidates are fresh and pairwise distinct. -/
theorem prob_searchM_false_le (s : ChallengerState) {bits : ℕ} (hb : bits ≤ 64) :
    ∀ (ws : List Goldilocks) (l : Log ByteAns), (ws.map (powQuery s)).Nodup →
      (∀ w ∈ ws, l.dlookup (powQuery s w) = none) →
      prob (fun b _ => b = false) (searchM s bits ws) l ≤ (1 - 1 / 2 ^ bits) ^ ws.length
  | [], l, _, _ => by
    simp [searchM]
  | w :: ws, l, hnd, hfr => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hx := hfr w List.mem_cons_self
    rw [searchM, prob_queryBind_of_fresh hx, List.length_cons]
    have hcard : (0 : ℝ) < Fintype.card Digest := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hcard]
    have hterm : ∀ d : Digest,
        prob (fun b _ => b = false)
            (if powPass bits d then (.pure true : OracleComp ByteAns Bool) else searchM s bits ws)
            (l ++ [⟨powQuery s w, d⟩]) ≤
          (if ¬ powPass bits d then (1 : ℝ) else 0) * (1 - 1 / 2 ^ bits) ^ ws.length := by
      intro d
      by_cases h : powPass bits d
      · simp [h]
      · simp only [h, ↓reduceIte, not_false_eq_true, one_mul]
        refine prob_searchM_false_le s hb ws _ hnd.2 fun w' hw' => ?_
        rw [dlookup_append_single_ne]
        · exact hfr w' (List.mem_cons_of_mem _ hw')
        · intro heq
          exact hnd.1 (List.mem_map.mpr ⟨w', hw', heq⟩)
    calc (∑ d : Digest, prob (fun b _ => b = false)
            (if powPass bits d then (.pure true : OracleComp ByteAns Bool) else searchM s bits ws)
            (l ++ [⟨powQuery s w, d⟩]))
        ≤ ∑ d : Digest, (if ¬ powPass bits d then (1 : ℝ) else 0) *
            (1 - 1 / 2 ^ bits) ^ ws.length := Finset.sum_le_sum fun d _ => hterm d
      _ = (∑ d : Digest, if ¬ powPass bits d then (1 : ℝ) else 0) *
            (1 - 1 / 2 ^ bits) ^ ws.length := by rw [Finset.sum_mul]
      _ ≤ ((1 - 1 / 2 ^ bits) * Fintype.card Digest) * (1 - 1 / 2 ^ bits) ^ ws.length :=
          mul_le_mul_of_nonneg_right (fractionLE_fail hb).sum_ite_le
            (pow_nonneg (failRate_nonneg bits) _)
      _ = (1 - 1 / 2 ^ bits) ^ (ws.length + 1) * Fintype.card Digest := by ring

/-- **The search finds a passing witness whenever the oracle search succeeds**: if `searchM`
returns `true` against `G`, the witness search with the challenger answered by `G` returns a
witness that passes, from a state that is not exhausted and with `bits ≠ 0`. -/
theorem grindList_passes_of_searchM (G : DomainSep.KeyedInput → Digest) {s : ChallengerState}
    (hs : s.exhausted = false) {bits : ℕ} (hb : bits ≠ 0) (cands : List Goldilocks)
    (dflt : Goldilocks) (h : (searchM s bits cands).run G = true) :
    ((challengerOf .v6Batch G).checkWitness s bits
      (grindList (challengerOf .v6Batch G) cands dflt s bits)).1 = true := by
  refine grindList_passes _ cands dflt s bits ?_
  rw [run_searchM, List.any_eq_true] at h
  obtain ⟨w, hw, hp⟩ := h
  exact ⟨w, hw, by rw [checkWitness_challengerOf G hs hb]; exact hp⟩

end Cryptix.CertiFRI.P3.PowSearch
