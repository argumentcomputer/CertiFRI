import CryptixProofs.CertiFRI.P3.HonestRunBound

/-!
# Readers against the transcript oracle: uniformity and freshness

The words a reader `w : Rd α` reads from the byte challenger come from transcript hashes. From a
state whose next hash is fresh (`Fr`), each new hash is a fresh query of the lazily sampled oracle,
so its answer is a uniform digest, that is four independent uniform words (`digestWords`). Unless
the transcript collides (`badQ`), the next hash is fresh again: its input starts with the last
answer, and an earlier input starting with that answer would be a collision.

* `sampleWordC_of_output_nil`, `sampleWordC_wordsState`: a word read from an empty output buffer is
  one hash followed by the first word of the answer; from `wordsState d k` it is word `k` of `d`,
  with no query.
* `pend s`: the words held by the output buffer of `s` (`Pend s (pend s)`).
* `sum_eW_feed`: feeding `m` independent uniform words to a reader does not change its expectation
  under uniform words.
* `expect_exec_le`: **uniformity of the words of a fresh transcript**, in expectation: the
  expectation, over the run of `exec w s` without collision, of the expectation under uniform words
  of a continuation `v` fed with the words left in the output buffer, is at most the expectation of
  `w.bind v` fed with the words of `s`. `execFreshBound` is the residual `ExecFreshBound`.
* `exec_keeps`: along any run without collision, the state stays fresh (`Fr`) and aligned on
  words (`Pend`), and every byte string `P` that is fresh and *separated* from the state (`KP`)
  stays fresh: no hashed input starts with `P`. `execKeepsFresh` is the residual
  `ExecKeepsFresh`.

`KP l s P` says: `P` is a prefix of no logged input, `P` starts with the bytes of a digest `d₀`,
and either `d₀` already starts a logged input while the input buffer of `s` starts with another
digest, or the input buffer of `s` starts with `d₀` and diverges from `P`. In both cases no input
hashed from `s` on starts with `P` unless the transcript collides.
-/

namespace Cryptix.CertiFRI.P3.HonestRunIdeal

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Encoding ByteOracle DigestWords
  HonestRunOracle HonestRunBound

/-! ## Bytes -/

theorem bl_append (a b : ByteArray) : bl (a ++ b) = bl a ++ bl b := by
  simp only [bl, ByteArray.data_append, Array.toList_append]

theorem bl_prefix_append (a b : ByteArray) : bl a <+: bl (a ++ b) := by
  rw [bl_append]
  exact List.prefix_append _ _

/-! ## Words read from the output buffer -/

theorem sampleBytesC_of_le_length (h : ByteArray → ByteArray) :
    ∀ (n : ℕ) (shift acc : UInt64) (s : ChallengerState), n ≤ s.output.length →
      sampleBytesC n shift acc s = .pure (ChallengerState.sampleBytes h n shift acc s)
  | 0, _, _, _, _ => rfl
  | n + 1, shift, acc, s, hn => by
    rcases s with ⟨input, _ | ⟨b, rest⟩, ex⟩
    · simp at hn
    · show sampleBytesC n (shift + 8) (acc ||| b.toUInt64 <<< shift) ⟨input, rest, ex⟩ = _
      rw [sampleBytesC_of_le_length h n _ _ _ (by simp at hn ⊢; omega)]
      rfl

theorem wordsState_output_length (d : Digest) (k : ℕ) :
    (wordsState d k).output.length = 32 - 8 * k := by
  have := sampleOrder_length d
  rw [sampleOrder] at this
  simp only [wordsState, List.length_drop, this]

/-- Word `k` of `wordsState d k` is read without a query. -/
theorem sampleWordC_wordsState (d : Digest) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < 4) :
    sampleWordC (wordsState d k) = .pure (readWords d ⟨k, hk⟩, wordsState d (k + 1)) := by
  have hlen : 8 ≤ (wordsState d k).output.length := by
    rw [wordsState_output_length]
    omega
  rw [sampleWordC, sampleBytesC_of_le_length (fun _ => ByteArray.empty) 8 0 0 _ hlen]
  exact congrArg _ (sampleWord_wordsState _ d ⟨k, hk⟩ hk1)

theorem sampleByteC_of_output_nil (s : ChallengerState) (hs : s.output = []) :
    sampleByteC s = .queryBind (tq s.input) fun d =>
      .pure (ChallengerState.sampleByte (fun _ => d.toBytes) s) := by
  rcases s with ⟨input, output, ex⟩
  simp only at hs
  subst hs
  rfl

theorem sampleByte_hash_output_length (s : ChallengerState) (hs : s.output = []) (d : Digest) :
    (ChallengerState.sampleByte (fun _ => d.toBytes) s).2.output.length = 31 := by
  have hlen := sampleOrder_length d
  rw [sampleOrder] at hlen
  unfold ChallengerState.sampleByte
  rw [hs]
  dsimp only
  match h : d.toBytes.toList.reverse with
  | b :: rest =>
    rw [h, List.length_cons] at hlen
    show rest.length = 31
    omega
  | [] =>
    rw [h] at hlen
    simp at hlen

/-- **A word read from an empty output buffer** is a hash of the input buffer followed by the first
word of the answer. -/
theorem sampleWordC_of_output_nil (s : ChallengerState) (hs : s.output = []) :
    sampleWordC s = .queryBind (tq s.input) fun d => .pure (readWords d 0, wordsState d 1) := by
  show (sampleByteC s).bind _ = _
  rw [sampleByteC_of_output_nil s hs, queryBind_bind]
  congr 1
  funext d
  rw [pure_bind, sampleBytesC_of_le_length (fun _ => d.toBytes) 7 _ _ _
    (by rw [sampleByte_hash_output_length s hs d]; omega)]
  exact congrArg _ (sampleWord_of_hash (fun _ => d.toBytes) s d hs rfl)

/-! ## Pending words -/

theorem pend_unique {s : ChallengerState} {p p' : List UInt64} (h : Pend s p) (h' : Pend s p') :
    p = p' := by
  have hne : ∀ (d : Digest) (k : ℕ), k < 4 → (wordsState d k).output ≠ [] := by
    intro d k hk he
    have := wordsState_output_length d k
    rw [he] at this
    simp at this
    omega
  rcases h with ⟨ho, rfl⟩ | ⟨d, k, hk1, hk, rfl, rfl⟩ <;>
    rcases h' with ⟨ho', rfl⟩ | ⟨d', k', hk1', hk', he, rfl⟩
  · rfl
  · exact absurd (he ▸ ho) (hne d' k' hk')
  · exact absurd ho' (hne d k hk)
  · have hi := congrArg ChallengerState.input he
    rw [wordsState_input, wordsState_input] at hi
    have hd : d = d' := DomainSep.digest_toBytes_injective hi
    subst hd
    have hl := congrArg (fun s : ChallengerState => s.output.length) he
    simp only [wordsState_output_length] at hl
    have hkk : k = k' := by omega
    subst hkk
    rfl

open Classical in
/-- The words held by the output buffer of `s`. -/
noncomputable def pend (s : ChallengerState) : List UInt64 :=
  if h : ∃ p, Pend s p then Classical.choose h else []

theorem pend_eq {s : ChallengerState} {p : List UInt64} (h : Pend s p) : pend s = p := by
  have hex : ∃ p, Pend s p := ⟨p, h⟩
  unfold pend
  rw [dite_eq_left hex]
  exact pend_unique (Classical.choose_spec hex) h

/-- The state is aligned on words: its output buffer holds whole words of the last digest. -/
def PendOk (s : ChallengerState) : Prop := ∃ p, Pend s p

theorem pend_spec {s : ChallengerState} (h : PendOk s) : Pend s (pend s) := by
  obtain ⟨p, hp⟩ := h
  rw [pend_eq hp]
  exact hp

theorem finRange_four_drop (k : ℕ) (hk : k < 4) :
    (List.finRange 4).drop k = ⟨k, hk⟩ :: (List.finRange 4).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact hk), List.getElem_finRange]
  try rfl

theorem pend_wordsState_succ (d : Digest) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < 4) :
    Pend (wordsState d (k + 1)) (((List.finRange 4).drop (k + 1)).map (readWords d)) := by
  by_cases h4 : k + 1 < 4
  · exact .inr ⟨d, k + 1, by omega, h4, rfl, rfl⟩
  · have hk3 : k + 1 = 4 := by omega
    refine .inl ⟨?_, ?_⟩
    · rw [hk3]; exact wordsState_four_output d
    · simp [hk3]

/-! ## Absorbing -/

theorem observe3_output (s : ChallengerState) (o : Observation Goldilocks GoldilocksExt3 Digest) :
    (ChallengerState.observe3 s o).output = [] := by
  cases o <;> rfl

theorem observe3_exhausted (s : ChallengerState) (o : Observation Goldilocks GoldilocksExt3 Digest) :
    (ChallengerState.observe3 s o).exhausted = s.exhausted := by
  cases o <;> rfl

theorem observe3_input (s : ChallengerState) (o : Observation Goldilocks GoldilocksExt3 Digest) :
    ∃ B : ByteArray, (ChallengerState.observe3 s o).input = s.input ++ B := by
  cases o with
  | base a => exact ⟨_, rfl⟩
  | ext e => exact ⟨_, rfl⟩
  | digest d => exact ⟨_, rfl⟩

theorem observeAll3_output_nil :
    ∀ (o : List (Observation Goldilocks GoldilocksExt3 Digest)) (s : ChallengerState),
      s.output = [] → (observeAll3 s o).output = []
  | [], _, hs => hs
  | ob :: os, s, _ => observeAll3_output_nil os (ChallengerState.observe3 s ob) (observe3_output s ob)

theorem observeAll3_output_cons (s : ChallengerState)
    (ob : Observation Goldilocks GoldilocksExt3 Digest)
    (os : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    (observeAll3 s (ob :: os)).output = [] :=
  observeAll3_output_nil os (ChallengerState.observe3 s ob) (observe3_output s ob)

theorem observeAll3_exhausted :
    ∀ (o : List (Observation Goldilocks GoldilocksExt3 Digest)) (s : ChallengerState),
      (observeAll3 s o).exhausted = s.exhausted
  | [], _ => rfl
  | ob :: os, s => (observeAll3_exhausted os (ChallengerState.observe3 s ob)).trans
      (observe3_exhausted s ob)

theorem observeAll3_input :
    ∀ (o : List (Observation Goldilocks GoldilocksExt3 Digest)) (s : ChallengerState),
      ∃ B : ByteArray, (observeAll3 s o).input = s.input ++ B
  | [], s => ⟨ByteArray.empty, (ByteArray.append_empty).symm⟩
  | ob :: os, s => by
    obtain ⟨B₁, h₁⟩ := observe3_input s ob
    obtain ⟨B₂, h₂⟩ := observeAll3_input os (ChallengerState.observe3 s ob)
    refine ⟨B₁ ++ B₂, ?_⟩
    show (observeAll3 (ChallengerState.observe3 s ob) os).input = _
    rw [h₂, h₁, ByteArray.append_assoc]

theorem pendOk_observeAll3 {s : ChallengerState} (hs : PendOk s)
    (o : List (Observation Goldilocks GoldilocksExt3 Digest)) : PendOk (observeAll3 s o) := by
  rcases o with _ | ⟨ob, os⟩
  · exact hs
  · exact ⟨[], .inl ⟨observeAll3_output_cons s ob os, rfl⟩⟩

theorem pendOk_of_output_nil {s : ChallengerState} (hs : s.output = []) : PendOk s :=
  ⟨[], .inl ⟨hs, rfl⟩⟩

theorem pend_of_output_nil {s : ChallengerState} (hs : s.output = []) : pend s = [] :=
  pend_eq (.inl ⟨hs, rfl⟩)

/-! ## Fresh byte strings -/

/-- No logged transcript input starts with the bytes `P`. -/
def FreshP (l : Log ByteAns) (P : ByteArray) : Prop :=
  ∀ b, l.dlookup (tq b) ≠ none → ¬ bl P <+: bl b

/-- Some logged transcript input starts with the bytes of `d₀`. -/
def Burned (l : Log ByteAns) (d₀ : Digest) : Prop :=
  ∃ b, l.dlookup (tq b) ≠ none ∧ bl d₀.toBytes <+: bl b

/-- **`P` is fresh and separated from the state `s`**: no logged input starts with `P`; `P` starts
with a digest `d₀`; and either `d₀` is burned and the input buffer of `s` starts with another
digest, or the input buffer starts with `d₀` and diverges from `P`. -/
def KP (l : Log ByteAns) (s : ChallengerState) (P : ByteArray) : Prop :=
  FreshP l P ∧ ∃ d₀ : Digest, bl d₀.toBytes <+: bl P ∧
    ((Burned l d₀ ∧ ∃ d : Digest, d ≠ d₀ ∧ bl d.toBytes <+: bl s.input) ∨
      (bl d₀.toBytes <+: bl s.input ∧ ∀ u, ¬ bl P <+: bl s.input ++ u))

/-- The input buffer of `s` starts with a digest. -/
def DP (s : ChallengerState) : Prop := ∃ d : Digest, bl d.toBytes <+: bl s.input

theorem fr_iff (l : Log ByteAns) (s : ChallengerState) : Fr l s ↔ FreshP l s.input := Iff.rfl

theorem freshP_of_prefix {l : Log ByteAns} {P P' : ByteArray} (h : FreshP l P) (hp : bl P <+: bl P') :
    FreshP l P' :=
  fun b hb hb' => h b hb (hp.trans hb')

theorem fr_observeAll3 {l : Log ByteAns} {s : ChallengerState} (h : Fr l s)
    (o : List (Observation Goldilocks GoldilocksExt3 Digest)) : Fr l (observeAll3 s o) := by
  obtain ⟨B, hB⟩ := observeAll3_input o s
  rw [fr_iff, hB]
  exact freshP_of_prefix h (bl_prefix_append _ _)

theorem kp_observeAll3 {l : Log ByteAns} {s : ChallengerState} {P : ByteArray} (h : KP l s P)
    (o : List (Observation Goldilocks GoldilocksExt3 Digest)) : KP l (observeAll3 s o) P := by
  obtain ⟨B, hB⟩ := observeAll3_input o s
  obtain ⟨hf, d₀, hd₀, hc⟩ := h
  refine ⟨hf, d₀, hd₀, ?_⟩
  rw [hB, bl_append]
  rcases hc with ⟨hb, d, hd, hdp⟩ | ⟨hdp, hdiv⟩
  · exact .inl ⟨hb, d, hd, hdp.trans (List.prefix_append _ _)⟩
  · refine .inr ⟨hdp.trans (List.prefix_append _ _), fun u hu => hdiv (bl B ++ u) ?_⟩
    rwa [List.append_assoc] at hu

theorem dP_observeAll3 {s : ChallengerState} (h : DP s)
    (o : List (Observation Goldilocks GoldilocksExt3 Digest)) : DP (observeAll3 s o) := by
  obtain ⟨B, hB⟩ := observeAll3_input o s
  obtain ⟨d, hd⟩ := h
  exact ⟨d, by rw [hB]; exact hd.trans (bl_prefix_append _ _)⟩

theorem dlookup_concat_ne {l : Log ByteAns} {x z : DomainSep.KeyedInput} {y : Digest}
    (h : (l ++ [(⟨x, y⟩ : Sigma ByteAns)]).dlookup z ≠ none) : z = x ∨ l.dlookup z ≠ none := by
  rw [List.dlookup_append] at h
  cases hz : l.dlookup z with
  | some _ => exact .inr (by simp)
  | none =>
    rw [hz, Option.none_or] at h
    by_cases hzx : z = x
    · exact .inl hzx
    · rw [List.dlookup_cons_ne _ _ hzx, List.dlookup_nil] at h
      exact absurd rfl h

theorem dlookup_concat_self (l : Log ByteAns) (x : DomainSep.KeyedInput) (y : Digest) :
    (l ++ [(⟨x, y⟩ : Sigma ByteAns)]).dlookup x ≠ none := by
  rw [List.dlookup_append]
  cases l.dlookup x with
  | some _ => simp
  | none => simp [List.dlookup_cons_eq]

theorem dlookup_concat_of_ne {l : Log ByteAns} {z : DomainSep.KeyedInput}
    (h : l.dlookup z ≠ none) (x : DomainSep.KeyedInput) (y : Digest) :
    (l ++ [(⟨x, y⟩ : Sigma ByteAns)]).dlookup z ≠ none := by
  rw [List.dlookup_append]
  cases hz : l.dlookup z with
  | some _ => simp
  | none => exact absurd hz h

/-- A fresh state's next hash is a fresh query. -/
theorem dlookup_of_fr {l : Log ByteAns} {s : ChallengerState} (h : Fr l s) :
    l.dlookup (tq s.input) = none := by
  by_contra hne
  exact h s.input hne (List.prefix_refl _)

/-- A collision entry stays in every extension of the log. -/
theorem hasBad_of_badQ {l l' : Log ByteAns} {x : DomainSep.KeyedInput} {y : Digest}
    (hb : badQ l x y) (hl : l ++ [(⟨x, y⟩ : Sigma ByteAns)] <+: l') : HasBad badQ l' := by
  obtain ⟨t, rfl⟩ := hl
  exact hasBad_iff.mpr ⟨l, ⟨x, y⟩, t, by simp, hb⟩

/-- After a fresh hash of `s` without collision, the answer's state is fresh. -/
theorem fr_after_hash {l : Log ByteAns} {s : ChallengerState} {d : Digest}
    (hb : ¬ badQ l (tq s.input) d) (k : ℕ) :
    Fr (l ++ [(⟨tq s.input, d⟩ : Sigma ByteAns)]) (wordsState d k) := by
  intro b hlb hp
  rcases dlookup_concat_ne hlb with hx | hx
  · exact hb ⟨b, .inl hx.symm, hp⟩
  · exact hb ⟨b, .inr hx, hp⟩

/-- After a fresh hash of `s` without collision, separation is kept. -/
theorem kp_after_hash {l : Log ByteAns} {s : ChallengerState} {d : Digest} {P : ByteArray}
    (hb : ¬ badQ l (tq s.input) d) (h : KP l s P) (k : ℕ) :
    KP (l ++ [(⟨tq s.input, d⟩ : Sigma ByteAns)]) (wordsState d k) P := by
  obtain ⟨hf, d₀, hd₀, hc⟩ := h
  have hnot : ¬ bl P <+: bl s.input := by
    rcases hc with ⟨_, d', hd', hdp⟩ | ⟨_, hdiv⟩
    · intro hp
      exact hd' (digest_eq_of_prefix (hd₀.trans hp) hdp)
    · intro hp
      exact hdiv [] (by rwa [List.append_nil])
  refine ⟨fun b hlb hp => ?_, d₀, hd₀, .inl ⟨?_, d, ?_, List.prefix_refl _⟩⟩
  · rcases dlookup_concat_ne hlb with hx | hx
    · rw [tq_injective hx] at hp
      exact hnot hp
    · exact hf b hx hp
  · rcases hc with ⟨⟨b, hlb, hp⟩, _⟩ | ⟨hdp, _⟩
    · exact ⟨b, dlookup_concat_of_ne hlb _ _, hp⟩
    · exact ⟨s.input, dlookup_concat_self _ _ _, hdp⟩
  · rintro rfl
    rcases hc with ⟨⟨b, hlb, hp⟩, _⟩ | ⟨hdp, _⟩
    · exact hb ⟨b, .inr hlb, hp⟩
    · exact hb ⟨s.input, .inl rfl, hdp⟩

/-! ## Expectations under uniform words -/

theorem eW_feed_absorb_nil {α : Type} (f : α → ℝ) (q : List UInt64) (w : Rd α) :
    eW f (feed q (.absorb [] w)) = eW f (feed q w) := by
  cases q with
  | nil => cases w <;> rfl
  | cons => rfl

theorem eW_feed_absorb_cons {α : Type} (f : α → ℝ) (q : List UInt64)
    (o : Observation Goldilocks GoldilocksExt3 Digest)
    (os : List (Observation Goldilocks GoldilocksExt3 Digest)) (w : Rd α) :
    eW f (feed q (.absorb (o :: os) w)) = eW f w := by
  cases q <;> rfl

theorem feed_nil {α : Type} (w : Rd α) : feed [] w = w := by
  cases w <;> rfl

/-- Absorbing before a reader: the words left after the absorption, fed to the reader, give the
expectation of the words before it fed to the reader that absorbs. -/
theorem eW_feed_pend_observeAll3 {α : Type} (f : α → ℝ) {s : ChallengerState} (_hs : PendOk s)
    (o : List (Observation Goldilocks GoldilocksExt3 Digest)) (w : Rd α) :
    eW f (feed (pend (observeAll3 s o)) w) = eW f (feed (pend s) (.absorb o w)) := by
  rcases o with _ | ⟨ob, os⟩
  · rw [eW_feed_absorb_nil]
    rfl
  · rw [eW_feed_absorb_cons, pend_of_output_nil (observeAll3_output_cons s ob os), feed_nil]

theorem card_fun_uint64 (m : ℕ) : (Fintype.card (Fin m → UInt64) : ℝ) = (2 ^ 64) ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin, Cryptix.CertiFRI.P3.card_uint64]
  norm_num

theorem sum_fin_succ_uint64 (m : ℕ) (F : (Fin (m + 1) → UInt64) → ℝ) :
    ∑ q, F q = ∑ x : UInt64, ∑ q : Fin m → UInt64, F (Fin.cons x q) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => UInt64).sum_comp, Fintype.sum_prod_type]
  try rfl

/-- **Feeding uniform words does not change the expectation**: summed over all `m` words fed to
`w`, the expectation is `(2 ^ 64) ^ m` times that of `w`. -/
theorem sum_eW_feed {α : Type} (f : α → ℝ) :
    ∀ (m : ℕ) (w : Rd α),
      ∑ q : Fin m → UInt64, eW f (feed (List.ofFn q) w) = (2 ^ 64) ^ m * eW f w
  | 0, w => by
    simp only [List.ofFn_zero, feed_nil, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      pow_zero]
    rw [card_fun_uint64, pow_zero]
  | m + 1, w => by
    rw [sum_fin_succ_uint64]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    have ih := sum_eW_feed f m
    have key : ∀ w : Rd α, ∑ x : UInt64, ∑ q : Fin m → UInt64,
        eW f (feed (x :: List.ofFn q) w) = (2 ^ 64) ^ (m + 1) * eW f w := by
      intro w
      induction w with
      | done a =>
        simp only [feed, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, eW]
        rw [card_fun_uint64, Cryptix.CertiFRI.P3.card_uint64]
        push_cast
        ring
      | read k _ =>
        simp only [feed, ih]
        show _ = (2 ^ 64) ^ (m + 1) * ((∑ x : UInt64, eW f (k x)) / 2 ^ 64)
        rw [← Finset.mul_sum, pow_succ]
        ring
      | absorb o w ihw =>
        rcases o with _ | ⟨ob, os⟩
        · simp only [feed]
          exact ihw
        · have hE : eW f (Rd.absorb (ob :: os) w) = eW f w := rfl
          simp only [feed, hE, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [card_fun_uint64, Cryptix.CertiFRI.P3.card_uint64]
          push_cast
          ring
    exact key w

theorem finRange_four_drop_one_map {β : Type} (w : Fin 4 → β) :
    ((List.finRange 4).drop 1).map w = List.ofFn fun i : Fin 3 => w i.succ := by
  rfl

/-- The sum over the answers of a fresh hash of a function of its four words is the sum over four
independent words. -/
theorem sum_digest_words (G : UInt64 → List UInt64 → ℝ) :
    ∑ d : Digest, G (readWords d 0) (((List.finRange 4).drop 1).map (readWords d)) =
      ∑ x : UInt64, ∑ q : Fin 3 → UInt64, G x (List.ofFn q) := by
  have h1 : ∀ d : Digest, G (readWords d 0) (((List.finRange 4).drop 1).map (readWords d)) =
      (fun w : Fin 4 → UInt64 => G (w 0) (List.ofFn fun i : Fin 3 => w i.succ)) (digestWords d) :=
    fun d => by rw [digestWords_apply]; rfl
  rw [Finset.sum_congr rfl fun d _ => h1 d, digestWords.sum_comp
    (fun w : Fin 4 → UInt64 => G (w 0) (List.ofFn fun i : Fin 3 => w i.succ)),
    ← (Fin.consEquiv fun _ : Fin 4 => UInt64).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]

open Classical in
/-- **Uniformity of the words of a fresh transcript, in expectation.** From a fresh state `s`
holding the words `p`, the expectation over the run of the reader `w` of `eW f` of the
continuation `v` fed with the words left in the output buffer, counted only when the log has no
collision, is at most `eW f` of `w.bind v` fed with `p`. -/
theorem expect_exec_le {α β : Type} (v : α → Rd β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∀ (w : Rd α) (s : ChallengerState) (p : List UInt64) (l : Log ByteAns), Pend s p → Fr l s →
      expect (fun r l' => if HasBad badQ l' then 0 else eW f (feed (pend r.2) (v r.1)))
          (exec w s) l ≤ eW f (feed p (w.bind v)) := by
  intro w
  induction w with
  | done a =>
    intro s p l hp _
    show (if HasBad badQ l then 0 else eW f (feed (pend s) (v a))) ≤ eW f (feed p (v a))
    rw [pend_eq hp]
    split
    · exact eW_nonneg hf _
    · exact le_rfl
  | absorb o w ih =>
    intro s p l hp hfr
    have hok : PendOk (observeAll3 s o) := pendOk_observeAll3 ⟨p, hp⟩ o
    refine (ih (observeAll3 s o) (pend (observeAll3 s o)) l (pend_spec hok)
      (fr_observeAll3 hfr o)).trans (le_of_eq ?_)
    rw [eW_feed_pend_observeAll3 f ⟨p, hp⟩, pend_eq hp]
    try rfl
  | read k ih =>
    intro s p l hp hfr
    rcases hp with ⟨hs, rfl⟩ | ⟨d, j, hj1, hj, rfl, rfl⟩
    · -- the next word needs a hash
      have hx := dlookup_of_fr hfr
      have hexec : exec (.read k) s = .queryBind (tq s.input) fun d =>
          exec (k (readWords d 0)) (wordsState d 1) := by
        show (sampleWordC s).bind _ = _
        rw [sampleWordC_of_output_nil s hs, queryBind_bind]
        try rfl
      rw [hexec, expect_queryBind_of_fresh hx]
      have hterm : ∀ d : Digest,
          expect (fun r l' => if HasBad badQ l' then 0 else eW f (feed (pend r.2) (v r.1)))
              (exec (k (readWords d 0)) (wordsState d 1)) (l ++ [(⟨tq s.input, d⟩ : Sigma ByteAns)]) ≤
            eW f (feed (((List.finRange 4).drop 1).map (readWords d))
              ((k (readWords d 0)).bind v)) := by
        intro d
        by_cases hb : badQ l (tq s.input) d
        · refine (expect_le_of_outcome fun r l' hr => ?_).trans (eW_nonneg hf _)
          rw [ite_eq_left (hasBad_of_badQ hb hr.prefix)]
        · exact ih _ _ _ _ (.inr ⟨d, 1, le_rfl, by omega, rfl, rfl⟩) (fr_after_hash hb 1)
      have hcard : (Fintype.card (ByteAns (tq s.input)) : ℝ) = 2 ^ 256 := by
        show (Fintype.card Digest : ℝ) = 2 ^ 256
        rw [card_digest]
        norm_num
      rw [hcard, feed_nil]
      have hsum : (∑ d : Digest, eW f (feed (((List.finRange 4).drop 1).map (readWords d))
          ((k (readWords d 0)).bind v))) = (2 ^ 64) ^ 3 * ∑ x : UInt64, eW f ((k x).bind v) := by
        have e : (∑ d : Digest, eW f (feed (((List.finRange 4).drop 1).map (readWords d))
            ((k (readWords d 0)).bind v))) =
            ∑ x : UInt64, ∑ q : Fin 3 → UInt64, eW f (feed (List.ofFn q) ((k x).bind v)) :=
          sum_digest_words (fun x q => eW f (feed q ((k x).bind v)))
        rw [e]
        simp only [sum_eW_feed f 3, ← Finset.mul_sum]
      refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ => hterm d)
        (by positivity)).trans (le_of_eq ?_)
      rw [hsum]
      show _ = (∑ x : UInt64, eW f ((k x).bind v)) / 2 ^ 64
      ring
    · -- the next word is in the output buffer
      have hexec : exec (.read k) (wordsState d j) =
          exec (k (readWords d ⟨j, hj⟩)) (wordsState d (j + 1)) := by
        show (sampleWordC (wordsState d j)).bind _ = _
        rw [sampleWordC_wordsState d j hj1 hj, pure_bind]
      rw [hexec]
      refine (ih _ _ _ l (pend_wordsState_succ d j hj1 hj) hfr).trans (le_of_eq ?_)
      rw [finRange_four_drop j hj]
      try rfl

/-- **`ExecFreshBound` holds.** -/
theorem execFreshBound : ExecFreshBound := by
  classical
  intro α E w s p l hp hfr
  have h := expect_exec_le Rd.done (fun a => if E a then (1 : ℝ) else 0)
    (fun a => by split <;> norm_num) w s p l hp hfr
  have hbind : ∀ w' : Rd α, w'.bind Rd.done = w' := by
    intro w'
    induction w' with
    | done a => rfl
    | read k ih => exact congrArg Rd.read (funext ih)
    | absorb o w ih => exact congrArg (Rd.absorb o) ih
  rw [hbind] at h
  refine le_trans (le_of_eq ?_) h
  unfold prob
  refine expect_congr_of_outcome fun r l' _ => ?_
  have hfd : ∀ q : List UInt64, feed q (Rd.done r.1) = Rd.done r.1 := fun q => by cases q <;> rfl
  rw [hfd]
  by_cases hb : HasBad badQ l' <;> by_cases he : E r.1 <;> simp [hb, he, eW]

/-! ## Freshness along a run -/

/-- **Freshness along a run without collision.** From a fresh state aligned on words, every
outcome of `exec w s` without collision ends in a fresh state aligned on words; the byte strings
separated from the state stay separated; the input buffer starts with a digest if it did, or if
`w` reads a word; and a state that was not exhausted stays so. -/
theorem exec_keeps {α : Type} (Q : ByteArray → Prop) :
    ∀ (w : Rd α) (s : ChallengerState) (l : Log ByteAns) (a : α) (s' : ChallengerState)
      (l' : Log ByteAns),
      Outcome (exec w s) l (a, s') l' → ¬ HasBad badQ l' → PendOk s → Fr l s →
        (∀ P, Q P → KP l s P) →
        PendOk s' ∧ Fr l' s' ∧ (∀ P, Q P → KP l' s' P) ∧
          ((DP s ∨ ∃ k, w = .read k) → DP s') ∧ (s.exhausted = false → s'.exhausted = false) := by
  intro w
  induction w with
  | done b =>
    intro s l a s' l' hout _ hp hfr hk
    obtain ⟨he, rfl⟩ := outcome_pure.mp hout
    cases he
    refine ⟨hp, hfr, hk, ?_, id⟩
    rintro (h | ⟨k, hk'⟩)
    · exact h
    · cases hk'
  | absorb o w ih =>
    intro s l a s' l' hout hbad hp hfr hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (observeAll3 s o) l a s' l' hout hbad
      (pendOk_observeAll3 hp o) (fr_observeAll3 hfr o) fun P hP => kp_observeAll3 (hk P hP) o
    refine ⟨h1, h2, h3, ?_, fun he => h5 (by rw [observeAll3_exhausted]; exact he)⟩
    rintro (h | ⟨k, hk'⟩)
    · exact h4 (.inl (dP_observeAll3 h o))
    · cases hk'
  | read k ih =>
    intro s l a s' l' hout hbad hp hfr hk
    obtain ⟨p, hp'⟩ := hp
    rcases hp' with ⟨hs, rfl⟩ | ⟨d, j, hj1, hj, rfl, rfl⟩
    · have hx := dlookup_of_fr hfr
      have hexec : exec (.read k) s = .queryBind (tq s.input) fun d =>
          exec (k (readWords d 0)) (wordsState d 1) := by
        show (sampleWordC s).bind _ = _
        rw [sampleWordC_of_output_nil s hs, queryBind_bind]
        try rfl
      rw [hexec, outcome_queryBind_of_fresh hx] at hout
      obtain ⟨d, hd⟩ := hout
      have hb : ¬ badQ l (tq s.input) d := fun hb => hbad (hasBad_of_badQ hb hd.prefix)
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih _ _ _ a s' l' hd hbad
        ⟨_, .inr ⟨d, 1, le_rfl, by omega, rfl, rfl⟩⟩ (fr_after_hash hb 1)
        fun P hP => kp_after_hash hb (hk P hP) 1
      exact ⟨h1, h2, h3, fun _ => h4 (.inl ⟨d, List.prefix_refl _⟩), fun _ => h5 rfl⟩
    · have hexec : exec (.read k) (wordsState d j) =
          exec (k (readWords d ⟨j, hj⟩)) (wordsState d (j + 1)) := by
        show (sampleWordC (wordsState d j)).bind _ = _
        rw [sampleWordC_wordsState d j hj1 hj, pure_bind]
      rw [hexec] at hout
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih _ _ l a s' l' hout hbad
        ⟨_, pend_wordsState_succ d j hj1 hj⟩ hfr hk
      exact ⟨h1, h2, h3, fun _ => h4 (.inl ⟨d, List.prefix_refl _⟩), fun _ => h5 rfl⟩

/-- **`ExecKeepsFresh` holds.** -/
theorem execKeepsFresh : ExecKeepsFresh := by
  intro α w s p l a s' l' hp hfr hout hbad
  obtain ⟨h1, h2, -⟩ := exec_keeps (fun _ => False) w s l a s' l' hout hbad ⟨p, hp⟩ hfr
    fun _ h => h.elim
  exact ⟨h2, h1⟩

end Cryptix.CertiFRI.P3.HonestRunIdeal
