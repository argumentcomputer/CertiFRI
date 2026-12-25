import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkLayoutFresh

/-!
# Freshness of the layout run, with non-canonical answers charged in consecutive pairs

`layoutFresh_wholeRel` excludes every stream answer whose four sampled words are all
non-canonical, at a cost `B · (2 ^ 32 - 1) ^ 4 / |Digest|` for a stream of `B` answers. Such an
answer only matters when the challenger draws a base element from it by rejection sampling, and
rejection sampling has `rejectionFuel ≥ 12` attempts: from any state it reads at most three
remaining words of an earlier digest, then the four words of a fresh answer, then the four words
of the next fresh answer, and these two fresh answers are consecutive in the stream. So the draw
fails only if two consecutive stream answers both have four non-canonical words.

The good-answer predicate `GoodC W` keeps `GoodW W` (distinct answers outside `W`) and adds: an
answer that follows a non-canonical last answer of the log is not non-canonical. The excluded set
shrinks to `W1 pk`, the one digest that starts the initial transcript input. The code is
`FQP (GoodC (W1 pk))` from the empty log (`fqp_codeKC`); a programmed run whose stream has
pairwise distinct entries outside `W1 pk` and no two consecutive non-canonical entries is fresh
(`progFresh_ofFn_of_FQPC`). The bad event `BadSOC` adds the consecutive pair to `BadSO`; its
probability is at most
`((nF + 3) · H · L)² / |Salt| + B² / |Digest| + B / |Digest| + B · ((2 ^ 32 - 1) ^ 4 / |Digest|)²`
(`avg_ind_badSOC_le`), which is the loss of `layoutFresh_wholeRelD`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.DigestWords
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Good answers -/

section Good

/-- The last answer of the log has four non-canonical words. -/
def LastNC (l : Log ByteAns) : Prop :=
  ∃ (l₀ : Log ByteAns) (k : DomainSep.KeyedInput) (d : Digest), l = l₀ ++ [⟨k, d⟩] ∧ NC d

/-- An answer is good: it differs from every answer of the log, lies outside `W`, and is not
non-canonical when the last answer of the log is. -/
def GoodC (W : Finset Digest) (l : Log ByteAns) (y : Digest) : Prop :=
  GoodW W l y ∧ (LastNC l → ¬ NC y)

/-- Fewer good answers keep `FQP`. -/
theorem FQP.anti {G G' : Log ByteAns → Digest → Prop} (hG : ∀ l y, G' l y → G l y) {α : Type}
    {c : OracleComp ByteAns α} {l : Log ByteAns} {P : α → Log ByteAns → Prop}
    (h : FQP G c l P) : FQP G' c l P := by
  induction c generalizing l with
  | pure a => exact h
  | queryBind x k ih => exact ⟨h.1, fun y hy => ih y (h.2 y (hG l y hy))⟩

theorem FQP.ofW {W : Finset Digest} {α : Type} {c : OracleComp ByteAns α} {l : Log ByteAns}
    {P : α → Log ByteAns → Prop} (h : FQP (GoodW W) c l P) : FQP (GoodC W) c l P :=
  h.anti fun _ _ hy => hy.1

/-- **A programmed run is fresh** when every answer it reads from the stream is good at the log
before it. -/
theorem progFresh_of_FQPG {G : Log ByteAns → Digest → Prop} {α : Type} :
    ∀ (c : OracleComp ByteAns α) (N : ℕ) (l : Log ByteAns) (ω : List Digest)
      {P : α → Log ByteAns → Prop}, c.QueryBound N → N ≤ ω.length → FQP G c l P →
      (∀ (l' : Log ByteAns) (y : Digest) (r : List Digest),
        answers l' ++ y :: r = answers l ++ ω → G l' y) → ProgFresh c l ω
  | .pure _, _, _, _, _, _, _, _, _ => trivial
  | .queryBind x k, N, l, ω, P, hq, hN, hf, hG => by
    cases N with
    | zero => exact absurd hq (queryBound_queryBind_zero (Y := ByteAns) x k)
    | succ N =>
      cases ω with
      | nil => simp at hN
      | cons y ω =>
        refine ⟨hf.1, ?_⟩
        exact progFresh_of_FQPG (k y) N _ ω (hq y) (by simp at hN; omega)
          (hf.2 y (hG l y ω rfl)) fun l' y' r h => hG l' y' r (by rw [h]; simp [answers])

/-- Two consecutive entries of a list of the values of `ω` are two consecutive values. -/
theorem consec_of_append {B : ℕ} {ω : Fin B → Digest} {a r : List Digest} {d y : Digest}
    (h : a ++ d :: y :: r = List.ofFn ω) :
    ∃ i j : Fin B, j.val = i.val + 1 ∧ ω i = d ∧ ω j = y := by
  have hlen : a.length + 2 ≤ B := by
    have := congrArg List.length h
    simp at this
    omega
  refine ⟨⟨a.length, by omega⟩, ⟨a.length + 1, by omega⟩, rfl, ?_, ?_⟩
  · have e := congrArg (fun l => l[a.length]?) h
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, List.getElem?_ofFn] at e
    simpa [show a.length < B by omega] using e.symm
  · have e := congrArg (fun l => l[a.length + 1]?) h
    simp only [List.getElem?_append_right (Nat.le_succ _), List.getElem?_ofFn] at e
    simpa [show a.length + 1 < B by omega] using e.symm

/-- Two consecutive entries of the stream, both with four non-canonical words. -/
def NCPair {B : ℕ} (ω : Fin B → Digest) : Prop :=
  ∃ i j : Fin B, j.val = i.val + 1 ∧ NC (ω i) ∧ NC (ω j)

/-- **From the empty log**: a stream of `B ≥ N` pairwise distinct digests outside `W`, no two
consecutive ones non-canonical. -/
theorem progFresh_ofFn_of_FQPC (W : Finset Digest) {α : Type} {c : OracleComp ByteAns α}
    {N B : ℕ} {P : α → Log ByteAns → Prop} (hq : c.QueryBound N) (hNB : N ≤ B)
    (hf : FQP (GoodC W) c [] P) {ω : Fin B → Digest} (hinj : Function.Injective ω)
    (hW : ∀ i, ω i ∉ W) (hnc : ¬ NCPair ω) : ProgFresh c [] (List.ofFn ω) := by
  refine progFresh_of_FQPG c N [] _ hq (by simpa using hNB) hf fun l' y r h => ?_
  have h' : answers l' ++ y :: r = List.ofFn ω := h
  have hnd : (answers l' ++ y :: r).Nodup := h' ▸ List.nodup_ofFn.mpr hinj
  refine ⟨⟨fun e he hey => ?_, ?_⟩, fun hl hy => ?_⟩
  · exact List.disjoint_of_nodup_append hnd (List.mem_map.mpr ⟨e, he, hey⟩)
      List.mem_cons_self
  · have hm : y ∈ List.ofFn ω := h' ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    exact hi ▸ hW i
  · obtain ⟨l₀, k, d, rfl, hd⟩ := hl
    have e2 : answers l₀ ++ d :: y :: r = List.ofFn ω := by
      rw [← h']
      simp [answers]
    obtain ⟨i, j, hij, hi, hj⟩ := consec_of_append e2
    exact hnc ⟨i, j, hij, hi ▸ hd, hj ▸ hy⟩

end Good

/-! ## The challenger -/

section Challenger

/-- The conditions on the excluded set `W`: it holds every digest that starts `pre`, which is at
least as long as a digest. -/
structure WOkC (W : Finset Digest) (pre : List UInt8) : Prop where
  start : ∀ d : Digest, bl d.toBytes <+: pre → d ∈ W
  len : 32 ≤ pre.length

variable (sep : DomainSep) (pre : List UInt8)

/-- **The state invariant**: not exhausted, the input chained and anchored, and the output buffer
empty or holding the remaining words of a digest. -/
structure SInvC (l : Log ByteAns) (s : ChallengerState) : Prop where
  ex : s.exhausted = false
  chain : Chained pre l s.input
  anch : Anch sep s l
  al : s.output = [] ∨ ∃ (d : Digest) (k : Fin 4), 1 ≤ k.val ∧ s = wordsState d k.val

/-- Enough words remain for rejection sampling with `n` attempts to reach a canonical word:
eight attempts from an empty buffer, or four after a non-canonical last answer (the next answer
is not non-canonical); from the remaining words of `d`, twelve in all, or, when the words read so
far were rejected, eight in all if `d` is the last answer, or four in all if `d` is not
non-canonical. -/
def OkC (n : ℕ) (s : ChallengerState) (l : Log ByteAns) : Prop :=
  (s.output = [] ∧ (8 ≤ n ∨ (4 ≤ n ∧ LastNC l))) ∨
    ∃ (d : Digest) (k : Fin 4), 1 ≤ k.val ∧ s = wordsState d k.val ∧ (12 ≤ n + k.val ∨
      ((∀ j : Fin 4, j.val < k.val → Goldilocks.ofCanonical? (readWords d j) = none) ∧
        ((LastAns l d ∧ 8 ≤ n + k.val) ∨ (¬ NC d ∧ 4 ≤ n + k.val))))

variable {sep pre} {W : Finset Digest}

theorem SInvC.next {l l' : Log ByteAns} {s : ChallengerState} (h : SInvC sep pre l s)
    (hn : NExt sep l l') : SInvC sep pre l' s :=
  ⟨h.ex, h.chain.mono hn.prefix, h.anch.next hn, h.al⟩

theorem SInvC.observe3 {l : Log ByteAns} {s : ChallengerState} (h : SInvC sep pre l s)
    (o : Observation Goldilocks GoldilocksExt3 Digest) : SInvC sep pre l (s.observe3 o) :=
  ⟨(observe3_exhausted s o).trans h.ex, h.chain.extend (bl_observe3 s o), h.anch.observe3 o,
    Or.inl (observe3_output s o)⟩

theorem SInvC.obs3 {l : Log ByteAns} :
    ∀ (os : List (Observation Goldilocks Ext Digest)) {s : ChallengerState},
      SInvC sep pre l s → SInvC sep pre l (obs3 s os)
  | [], _, h => h
  | o :: os, _, h => SInvC.obs3 os (h.observe3 o)

theorem len_of_chainedC {l : Log ByteAns} {b : ByteArray} (hw : WOkC W pre)
    (h : Chained pre l b) : 32 ≤ (bl b).length := by
  rcases h with h | ⟨e, -, h⟩
  · exact hw.len.trans h.length_le
  · rw [← ByteZk.bl_digest_length e.2]
    exact h.length_le

/-- **The state after a fresh transcript query** with a good answer `y`. -/
theorem sInvC_fresh_word (hw : WOkC W pre) {l : Log ByteAns} (hl : LInv sep pre l)
    {P : ByteArray} (hP : Chained pre l P) {y : Digest} (hy : GoodW W l y) :
    SInvC sep pre (l ++ [⟨sep.transcriptInput P, y⟩]) (wordsState y 1) :=
  ⟨rfl, .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), List.prefix_refl _⟩,
    ⟨bl y.toBytes, List.prefix_refl _, unc_new hw.start hw.len hl.chain (chained_tsnoc hP) hy⟩,
    Or.inr ⟨y, 1, le_rfl, rfl⟩⟩

theorem sInvC_wordsState_succ {l : Log ByteAns} {d : Digest} {k : Fin 4} (hk : 1 ≤ k.val)
    (hs : SInvC sep pre l (wordsState d k.val)) : SInvC sep pre l (wordsState d (k.val + 1)) := by
  refine ⟨rfl, hs.chain, hs.anch, ?_⟩
  by_cases h3 : k.val = 3
  · left
    rw [h3]
    exact wordsState_four_output d
  · right
    exact ⟨d, ⟨k.val + 1, by omega⟩, by simp, rfl⟩

/-- A word from a state that hashes next: a fresh query, whose good answer `d` is the last answer
and gives the word. -/
theorem fqp_sampleBytes8_nilC (hw : WOkC W pre) {s : ChallengerState} {l : Log ByteAns}
    (hl : LInv sep pre l) (hs : SInvC sep pre l s) (hout : s.output = []) :
    FQP (GoodC W) (sampleBytesO sep 8 0 0 s) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInvC sep pre l' p.2 ∧ ∃ d, LastAns l' d ∧ (LastNC l → ¬ NC d) ∧
        p = (readWords d 0, wordsState d 1) := by
  rw [sampleBytesO_eight_of_nil sep hout]
  exact ⟨hs.anch.fresh, fun y hy => FQP.pure ⟨lInv_tsnoc hl hs.chain hy.1, TExt.snoc _ _,
    sInvC_fresh_word hw hl hs.chain hy.1, y, ⟨_, _, rfl⟩, hy.2, rfl⟩⟩

theorem fqp_sampleBytes8C (hw : WOkC W pre) {s : ChallengerState} {l : Log ByteAns}
    (hl : LInv sep pre l) (hs : SInvC sep pre l s) :
    FQP (GoodC W) (sampleBytesO sep 8 0 0 s) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInvC sep pre l' p.2 := by
  rcases hs.al with hout | ⟨d, k, hk, rfl⟩
  · exact (fqp_sampleBytes8_nilC hw hl hs hout).mono fun p l' h => ⟨h.1, h.2.1, h.2.2.1⟩
  · rw [sampleBytesO_eight_wordsState sep d k hk]
    exact FQP.pure ⟨hl, TExt.refl l, sInvC_wordsState_succ hk hs⟩

theorem all_rejected {d : Digest} {k : Fin 4} (h3 : k.val = 3)
    (hb : ∀ j : Fin 4, j.val < k.val → Goldilocks.ofCanonical? (readWords d j) = none)
    (hc : Goldilocks.ofCanonical? (readWords d k) = none) : NC d := fun j => by
  by_cases hj : j.val < k.val
  · exact hb j hj
  · have : j = k := Fin.ext (by have := j.isLt; omega)
    subst this
    exact hc

/-- **Rejection sampling of a base element succeeds** within its budget: no two consecutive good
answers are both non-canonical. -/
theorem fqp_sampleBaseWithOC (hw : WOkC W pre) :
    ∀ (n : ℕ) (s : ChallengerState) (l : Log ByteAns),
    LInv sep pre l → SInvC sep pre l s → OkC n s l →
    FQP (GoodC W) (sampleBaseWithO sep n s) l fun r l' => LInv sep pre l' ∧ TExt sep l l' ∧
      ∃ a s', r = some (a, s') ∧ SInvC sep pre l' s'
  | 0, s, l, _, _, hok => by
    exfalso
    rcases hok with ⟨-, h | ⟨h, -⟩⟩ | ⟨d, k, hk, -, h | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩⟩
    · omega
    · omega
    · have := k.isLt
      omega
    · have := k.isLt
      omega
    · have := k.isLt
      omega
  | n + 1, s, l, hl, hs, hok => by
    have e : sampleBaseWithO sep (n + 1) s = (sampleBytesO sep 8 0 0 s).bind fun p =>
        match Goldilocks.ofCanonical? p.1 with
        | some a => .pure (some (a, p.2))
        | none => sampleBaseWithO sep n p.2 := by
      simp only [sampleBaseWithO, hs.ex, Bool.false_eq_true, ↓reduceIte]
      try rfl
    rw [e]
    rcases hok with ⟨hout, hn⟩ | ⟨d, k, hk, rfl, hb⟩
    · refine (fqp_sampleBytes8_nilC hw hl hs hout).bind fun p l₁ hp => ?_
      obtain ⟨hl₁, ht₁, hs₁, d, hlast, hnc, rfl⟩ := hp
      cases hc : Goldilocks.ofCanonical? (readWords d 0) with
      | some a =>
        exact FQP.pure ⟨hl₁, ht₁, a, _, rfl, hs₁⟩
      | none =>
        have h1 : (1 : Fin 4).val = 1 := rfl
        refine (fqp_sampleBaseWithOC hw n _ l₁ hl₁ hs₁ (Or.inr ⟨d, 1, le_rfl, rfl,
          Or.inr ⟨fun j hj => ?_, ?_⟩⟩)).mono fun r l' h => ⟨h.1, ht₁.trans h.2.1, h.2.2⟩
        · have hj0 : j = 0 := Fin.ext (by rw [h1] at hj; simp only [Fin.val_zero]; omega)
          subst hj0
          exact hc
        · rcases hn with hn | ⟨hn, hlnc⟩
          · exact Or.inl ⟨hlast, by rw [h1]; omega⟩
          · exact Or.inr ⟨hnc hlnc, by rw [h1]; omega⟩
    · rw [sampleBytesO_eight_wordsState sep d k hk, OracleComp.pure_bind]
      have hs' := sInvC_wordsState_succ hk hs
      cases hc : Goldilocks.ofCanonical? (readWords d k) with
      | some a =>
        exact FQP.pure ⟨hl, TExt.refl l, a, _, rfl, hs'⟩
      | none =>
        refine fqp_sampleBaseWithOC hw n _ l hl hs' ?_
        by_cases h3 : k.val = 3
        · left
          refine ⟨by rw [h3]; exact wordsState_four_output d, ?_⟩
          rcases hb with hb | ⟨hb, ⟨hlast, hb'⟩ | ⟨hd, -⟩⟩
          · left
            omega
          · right
            refine ⟨by omega, ?_⟩
            obtain ⟨l₀, k₀, rfl⟩ := hlast
            exact ⟨l₀, k₀, d, rfl, all_rejected h3 hb hc⟩
          · exact absurd (all_rejected h3 hb hc) hd
        · right
          refine ⟨d, ⟨k.val + 1, by omega⟩, by simp, rfl, ?_⟩
          rcases hb with hb | ⟨hb, hb'⟩
          · exact Or.inl (by simp only; omega)
          · refine Or.inr ⟨fun j hj => ?_, ?_⟩
            · by_cases hj' : j.val < k.val
              · exact hb j hj'
              · have : j = k := Fin.ext (by simp only at hj; omega)
                subst this
                exact hc
            · rcases hb' with ⟨hlast, h⟩ | ⟨hd, h⟩
              · exact Or.inl ⟨hlast, by simp only; omega⟩
              · exact Or.inr ⟨hd, by simp only; omega⟩

theorem okC_of_sInvC {l : Log ByteAns} {s : ChallengerState} (hs : SInvC sep pre l s) {n : ℕ}
    (hn : 12 ≤ n) : OkC n s l := by
  rcases hs.al with h | ⟨d, k, hk, rfl⟩
  · exact Or.inl ⟨h, Or.inl (by omega)⟩
  · exact Or.inr ⟨d, k, hk, rfl, Or.inl (by omega)⟩

theorem fqp_sampleExt3OC (hw : WOkC W pre) {s : ChallengerState} {l : Log ByteAns}
    (hl : LInv sep pre l) (hs : SInvC sep pre l s) :
    FQP (GoodC W) (sampleExt3O sep s) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInvC sep pre l' p.2 := by
  have h12 : 12 ≤ ChallengerState.rejectionFuel := by decide
  unfold sampleExt3O
  refine (fqp_sampleBaseWithOC hw _ s l hl hs (okC_of_sInvC hs h12)).bind fun r₀ l₀ h₀ => ?_
  obtain ⟨hl₀, ht₀, c0, s₁, rfl, hs₁⟩ := h₀
  refine (fqp_sampleBaseWithOC hw _ s₁ l₀ hl₀ hs₁ (okC_of_sInvC hs₁ h12)).bind
    fun r₁ l₁ h₁ => ?_
  obtain ⟨hl₁, ht₁, c1, s₂, rfl, hs₂⟩ := h₁
  refine (fqp_sampleBaseWithOC hw _ s₂ l₁ hl₁ hs₂ (okC_of_sInvC hs₂ h12)).bind
    fun r₂ l₂ h₂ => ?_
  obtain ⟨hl₂, ht₂, c2, s₃, rfl, hs₃⟩ := h₂
  exact FQP.pure ⟨hl₂, ht₀.trans (ht₁.trans ht₂), hs₃⟩

theorem fqp_sampleExtManyOC (hw : WOkC W pre) :
    ∀ (k : ℕ) (s : ChallengerState) (l : Log ByteAns),
    LInv sep pre l → SInvC sep pre l s →
    FQP (GoodC W) (sampleExtManyO sep k s) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInvC sep pre l' p.2
  | 0, _, l, hl, hs => FQP.pure ⟨hl, TExt.refl l, hs⟩
  | k + 1, _, _, hl, hs => (fqp_sampleExt3OC hw hl hs).bind fun p l₁ hp =>
      (fqp_sampleExtManyOC hw k p.2 l₁ hp.1 hp.2.2).bind fun _ _ hq =>
        FQP.pure ⟨hq.1, hp.2.1.trans hq.2.1, hq.2.2⟩

theorem fqp_scheduleOC (hw : WOkC W pre) {s : ChallengerState} {l : Log ByteAns} (mw mo : ℕ)
    (hl : LInv sep pre l) (hs : SInvC sep pre l s) :
    FQP (GoodC W) (scheduleO sep s mw mo) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInvC sep pre l' p.2 :=
  (fqp_sampleExtManyOC hw _ s l hl hs).bind fun p l₁ hp =>
    (fqp_sampleExtManyOC hw _ p.2 l₁ hp.1 hp.2.2).bind fun _ _ hq =>
      FQP.pure ⟨hq.1, hp.2.1.trans hq.2.1, hq.2.2⟩

theorem fqp_lookupChallengesOC (hw : WOkC W pre) {s : ChallengerState} {l : Log ByteAns}
    (hl : LInv sep pre l) (hs : SInvC sep pre l s) :
    FQP (GoodC W) (lookupChallengesO sep s) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInvC sep pre l' p.2.2 :=
  (fqp_sampleExt3OC hw hl hs).bind fun _ _ hp =>
    (fqp_sampleExt3OC hw hp.1 (hp.2.2.observe3 _)).bind fun _ _ hq =>
      FQP.pure ⟨hq.1, hp.2.1.trans hq.2.1, hq.2.2.observe3 (.ext _)⟩

theorem fqp_sampleBitsOC (hw : WOkC W pre) (bits : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (hl : LInv sep pre l) (hs : SInvC sep pre l s) :
    FQP (GoodC W) (sampleBitsO sep s bits) l fun p l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInvC sep pre l' p.2 :=
  (fqp_sampleBytes8C hw hl hs).bind fun _ _ hp => FQP.pure hp

theorem fqp_sampleIndicesOC (hw : WOkC W pre) (bits : ℕ) :
    ∀ (count : ℕ) (s : ChallengerState) (l : Log ByteAns), LInv sep pre l →
      SInvC sep pre l s →
      FQP (GoodC W) (sampleIndicesO sep bits count s) l fun _ l' =>
        LInv sep pre l' ∧ TExt sep l l'
  | 0, _, l, hl, _ => FQP.pure ⟨hl, TExt.refl l⟩
  | count + 1, _, _, hl, hs => (fqp_sampleBitsOC hw bits hl hs).bind fun p l₁ hp =>
      (fqp_sampleIndicesOC hw bits count p.2 l₁ hp.1 hp.2.2).bind fun _ _ hq =>
        FQP.pure ⟨hq.1, hp.2.1.trans hq.2⟩

variable (sep pre) in
/-- The kept state of a failed search: anchored as in `FirstInv`, and the rest of the state
invariant. -/
def FirstOkC (s : ChallengerState) (first : Option (ℕ × ChallengerState)) (l : Log ByteAns) :
    Prop :=
  FirstInv sep s first l ∧ ∀ q, first = some q → q.2.exhausted = false ∧
    Chained pre l q.2.input ∧ (q.2.output = [] ∨
      ∃ (d : Digest) (k : Fin 4), 1 ≤ k.val ∧ q.2 = wordsState d k.val)

/-- **The memoized search has fresh queries** and ends in the state invariant, for distinct
candidate encodings. -/
theorem fqp_grindCheckMOC (hw : WOkC W pre) {bits : ℕ} {s : ChallengerState} {A : List UInt8}
    (hA : A <+: bl s.input) {F : ℕ}
    (hdist : ∀ v v', v ≤ F → v' ≤ F → (Goldilocks.ofNat v).pushBytes ByteArray.empty =
      (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v') :
    ∀ (fuel w : ℕ) (first : Option (ℕ × ChallengerState)) (l : Log ByteAns), w + fuel ≤ F →
      (first = none → w = 0) → LInv sep pre l → Chained pre l s.input →
      GrindInv sep s A w l → FirstOkC sep pre s first l →
      FQP (GoodC W) (grindCheckMO sep bits fuel w first s) l fun r l' =>
        LInv sep pre l' ∧ TExt sep l l' ∧ SInvC sep pre l' r.2.2
  | 0, w, none, l, hwF, h0, hl, hch, hg, _ => by
    obtain rfl := h0 rfl
    show FQP _ ((sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat 0))) bits).bind fun p =>
      .pure (Goldilocks.ofNat 0, !p.2.exhausted && (p.1 == 0), p.2)) l _
    rw [sampleBitsO_nil (observe3_output _ _), OracleComp.queryBind_bind]
    have hP : Chained pre l (s.observe3 (.base (Goldilocks.ofNat 0))).input :=
      hch.extend (bl_observe3 _ _)
    refine ⟨cand_fresh hg hA (by omega) hdist, fun d hd => ?_⟩
    simp only [OracleComp.pure_bind]
    exact FQP.pure ⟨lInv_tsnoc hl hP hd.1, TExt.snoc _ _, sInvC_fresh_word hw hl hP hd.1⟩
  | 0, _, some q, l, _, _, hl, _, _, hf => by
    obtain ⟨A', h1, h2, -, -⟩ := hf.1 q rfl
    obtain ⟨hex, hch, hal⟩ := hf.2 q rfl
    exact FQP.pure ⟨hl, TExt.refl l, hex, hch, ⟨A', h1, h2⟩, hal⟩
  | fuel + 1, w, first, l, hwF, h0, hl, hch, hg, hf => by
    show FQP _ ((sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits).bind fun p =>
      if p.1 = 0 then .pure (Goldilocks.ofNat w, !p.2.exhausted && (p.1 == 0), p.2)
      else grindCheckMO sep bits fuel (w + 1) (first.or (some p)) s) l _
    rw [sampleBitsO_nil (observe3_output _ _), OracleComp.queryBind_bind]
    have hP : Chained pre l (s.observe3 (.base (Goldilocks.ofNat w))).input :=
      hch.extend (bl_observe3 _ _)
    have h32 := len_of_chainedC hw hch
    refine ⟨cand_fresh hg hA (by omega) hdist, fun d hd => ?_⟩
    have hu := unc_new hw.start hw.len hl.chain (chained_tsnoc hP) hd.1
    have hl' := lInv_tsnoc hl hP hd.1
    simp only [OracleComp.pure_bind]
    split_ifs with hp
    · exact FQP.pure ⟨hl', TExt.snoc _ _, sInvC_fresh_word hw hl hP hd.1⟩
    · have hKw : ∀ e ∈ l ++ [(⟨sep.transcriptInput
            (s.observe3 (.base (Goldilocks.ofNat w))).input, d⟩ : Sigma ByteAns)], e ∉ l →
            ∀ P, e.1 = sep.transcriptInput P →
              P = (s.observe3 (.base (Goldilocks.ofNat w))).input := by
        intro e he hnl P hP'
        rcases List.mem_append.mp he with he | he
        · exact absurd he hnl
        · rw [List.mem_singleton] at he
          subst he
          exact (congrArg DomainSep.KeyedInput.payload hP').symm
      refine (fqp_grindCheckMOC hw hA hdist fuel (w + 1) _ _ (by omega)
        (fun h => by cases first <;> cases h) hl' (hch.mono (List.prefix_append _ _)) ?_
        ⟨?_, ?_⟩).mono fun r l' h => ⟨h.1, (TExt.snoc _ _).trans h.2.1, h.2.2⟩
      · intro e he P hP' hAP
        by_cases hnl : e ∈ l
        · obtain ⟨v, hv, hPv⟩ := hg e hnl P hP' hAP
          exact ⟨v, by omega, hPv⟩
        · exact ⟨w, by omega, hKw e he hnl P hP'⟩
      · intro q hq
        cases first with
        | none =>
          obtain rfl := Option.some.inj hq
          refine ⟨bl d.toBytes, List.prefix_rfl, hu, fun hpre => ?_, ?_⟩
          · exact hu _ (List.mem_append_right _ (List.mem_singleton_self _)) _ rfl
              (hpre.trans (by rw [bl_observe3_base]; exact List.prefix_append _ _))
          · rw [ByteZk.bl_digest_length]
            exact h32
        | some q0 =>
          obtain rfl := Option.some.inj hq
          obtain ⟨A', h1, h2, h3, h4⟩ := hf.1 q0 rfl
          refine ⟨A', h1, fun e he P hP' hAP => ?_, h3, h4⟩
          by_cases hnl : e ∈ l
          · exact h2 e hnl P hP' hAP
          · rw [hKw e he hnl P hP', bl_observe3_base] at hAP
            exact h3 (List.prefix_of_prefix_length_le hAP (List.prefix_append _ _) h4)
      · intro q hq
        cases first with
        | none =>
          obtain rfl := Option.some.inj hq
          exact ⟨rfl, .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
            List.prefix_refl _⟩, Or.inr ⟨d, 1, le_rfl, rfl⟩⟩
        | some q0 =>
          obtain rfl := Option.some.inj hq
          obtain ⟨hex, hch0, hal⟩ := hf.2 q0 rfl
          exact ⟨hex, hch0.mono (List.prefix_append _ _), hal⟩

theorem fqp_powCheckMOC (hw : WOkC W pre) (bits fuel : ℕ) (hfuel : fuel < Goldilocks.order)
    {s : ChallengerState} {l : Log ByteAns} (hl : LInv sep pre l) (hs : SInvC sep pre l s) :
    FQP (GoodC W) (powCheckMO sep bits fuel s) l fun r l' => LInv sep pre l' ∧ TExt sep l l' ∧
      SInvC sep pre l' r.2.2 := by
  unfold powCheckMO
  simp only [hs.ex, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hb
  · exact FQP.pure ⟨hl, TExt.refl l, hs⟩
  · obtain ⟨A, hA, hu⟩ := hs.anch
    have hf : FirstOkC sep pre s none l :=
      ⟨fun q hq => (by cases hq), fun q hq => (by cases hq)⟩
    exact fqp_grindCheckMOC hw hA (pow_hdist fuel hfuel) fuel 0 none l (by omega) (fun _ => rfl)
      hl hs.chain (fun e he P hP hAP => absurd hAP (hu e he P hP)) hf

end Challenger

/-! ## The phases of the memoized code -/

section Phases

variable {nF H L : ℕ} {pre : List UInt8} {W : Finset Digest}

/-- **The STARK part from the empty log**: fresh keys, ending in the state invariant with only
the coordinates of tapes `0, 1, 2` used. -/
theorem fqp_starkRunMOC (hw : WOkC W pre) (pk : ProvingKey)
    (hpre : pre = bl (v6ZkSingleInit pk.pub.key).input) (alg : HidingAlg) (claims : Claims)
    (σ : SaltRnd nF H L) (hinj : Function.Injective (flatSalt σ)) {h LS NN : ℕ}
    (hs : StarkTreesOk alg H L h LS NN) :
    FQP (GoodC W) (starkRunMO pk alg (saltsOf σ) claims) [] fun p l' =>
      LInv .v6ZkSingle pre l' ∧ SInvC .v6ZkSingle pre l' p.1.state ∧
        ∀ c, LeafUsed .v6ZkSingle σ l' c → c.1.val < 3 := by
  subst hpre
  unfold starkRunMO
  refine (fqp_saltedCommitTO (W := W) saltedEntriesBytes saltedEntriesBytes_snoc hs.stage1.ne
    hs.stage1.fit hinj ⟨0, by omega⟩ (lInv_nil (pre := bl (v6ZkSingleInit pk.pub.key).input))
    fun c hc => absurd hc (by rintro ⟨e, he, -⟩; exact absurd he List.not_mem_nil)).ofW.bind
    fun c1 l₁ h₁ => ?_
  obtain ⟨hl₁, hn₁, hb₁⟩ := h₁
  have hs₀ : SInvC .v6ZkSingle (bl (v6ZkSingleInit pk.pub.key).input) l₁
      (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub c1.1 claims)) := by
    have hc := bl_obs3_prefix (firstMsg pk.pub c1.1 claims) (v6ZkSingleInit pk.pub.key)
    refine ⟨(obs3_exhausted _ _).trans (v6ZkSingleInit_exhausted _), .inl hc,
      ⟨_, hc, unc_of_nExt_nil hn₁ _⟩, Or.inl (obs3_output_ne_nil ?_ _)⟩
    simp [firstMsg]
  refine (fqp_lookupChallengesOC hw hl₁ hs₀).bind fun lc l₂ h₂ => ?_
  obtain ⟨hl₂, ht₂, hs₂⟩ := h₂
  refine (fqp_saltedCommitTO (W := W) saltedEntriesBytes saltedEntriesBytes_snoc
    (hs.stage2 _ _).ne (hs.stage2 _ _).fit hinj ⟨1, by omega⟩ hl₂
    fun c hc => hb₁ c (leafUsed_of_text ht₂ hc)).ofW.bind fun c2 l₃ h₃ => ?_
  obtain ⟨hl₃, hn₃, hb₃⟩ := h₃
  refine (fqp_sampleExt3OC hw hl₃ ((hs₂.next hn₃).obs3 _)).bind fun alpha l₄ h₄ => ?_
  obtain ⟨hl₄, ht₄, hs₄⟩ := h₄
  refine (fqp_saltedCommitTO (W := W) saltedEntriesBytes saltedEntriesBytes_snoc
    (hs.quotient _ _ _).ne (hs.quotient _ _ _).fit hinj ⟨2, by omega⟩ hl₄
    fun c hc => hb₃ c (leafUsed_of_text ht₄ hc)).ofW.bind fun c3 l₅ h₅ => ?_
  obtain ⟨hl₅, hn₅, hb₅⟩ := h₅
  exact (fqp_sampleExt3OC hw hl₅ ((hs₄.next hn₅).observe3 _)).bind fun _ _ h₆ =>
    FQP.pure ⟨h₆.1, h₆.2.2, fun c hc => hb₅ c (leafUsed_of_text h₆.2.1 hc)⟩

/-- Round `i < nF` of the folding phase, its tree on tape `i + 3`. -/
theorem fqp_friStepMOC (hw : WOkC W pre) {hF LSF NNF : ℕ} (alg : HidingAlg)
    (σ : SaltRnd nF H L) (hinj : Function.Injective (flatSalt σ)) (ch : StarkChal)
    (sched : TensorSchedule Ext) (bits fuel i : ℕ) (hfuel : fuel < Goldilocks.order)
    (r : Exec.HonestProver.Run ChallengerState Goldilocks Ext Digest) (hi : i < nF)
    (hT : TreeOkG [alg.friRound ch sched r.betas i] H L hF LSF NNF) {l : Log ByteAns}
    (hl : LInv .v6ZkSingle pre l) (hs : SInvC .v6ZkSingle pre l r.state)
    (hb : ∀ c, LeafUsed .v6ZkSingle σ l c → c.1.val < i + 3) :
    FQP (GoodC W) (friStepMO alg (saltsOf σ) ch sched bits fuel i r) l fun p l' =>
      LInv .v6ZkSingle pre l' ∧ SInvC .v6ZkSingle pre l' p.1.state ∧
        ∀ c, LeafUsed .v6ZkSingle σ l' c → c.1.val < i + 4 := by
  unfold friStepMO
  rw [saltsOf_fri_of_lt σ hi]
  refine (fqp_saltedCommitTO (W := W) saltedExt3EntriesBytes saltedExt3EntriesBytes_snoc hT.ne
    hT.fit hinj ⟨i + 3, by omega⟩ hl hb).ofW.bind fun ct l₁ h₁ => ?_
  obtain ⟨hl₁, hn₁, hb₁⟩ := h₁
  refine (fqp_powCheckMOC hw bits fuel hfuel hl₁ ((hs.next hn₁).observe3 _)).bind
    fun pw l₂ h₂ => ?_
  obtain ⟨hl₂, ht₂, hs₂⟩ := h₂
  exact (fqp_sampleExt3OC hw hl₂ hs₂).bind fun _ _ h₃ =>
    FQP.pure ⟨h₃.1, h₃.2.2, fun c hc => hb₁ c (leafUsed_of_text ht₂ (leafUsed_of_text h₃.2.1 hc))⟩

theorem fqp_friRunMOC (hw : WOkC W pre) {hF LSF NNF : ℕ} (alg : HidingAlg)
    (σ : SaltRnd nF H L) (hinj : Function.Injective (flatSalt σ)) (ch : StarkChal)
    (sched : TensorSchedule Ext) (bits fuel : ℕ) (hfuel : fuel < Goldilocks.order)
    (s : ChallengerState) (hFr : FriTreesOk alg H L hF LSF NNF) :
    ∀ (i : ℕ) (l : Log ByteAns), i ≤ nF → LInv .v6ZkSingle pre l →
      SInvC .v6ZkSingle pre l s → (∀ c, LeafUsed .v6ZkSingle σ l c → c.1.val < 3) →
      FQP (GoodC W) (friRunMO alg (saltsOf σ) ch sched bits fuel s i) l fun p l' =>
        LInv .v6ZkSingle pre l' ∧ SInvC .v6ZkSingle pre l' p.1.state ∧
          ∀ c, LeafUsed .v6ZkSingle σ l' c → c.1.val < i + 3
  | 0, l, _, hl, hs, hb => FQP.pure ⟨hl, hs, fun c hc => by have := hb c hc; omega⟩
  | i + 1, l, hi, hl, hs, hb =>
    (fqp_friRunMOC hw alg σ hinj ch sched bits fuel hfuel s hFr i l (by omega) hl hs hb).bind
      fun rl _ hrl => (fqp_friStepMOC hw alg σ hinj ch sched bits fuel i hfuel rl.1 (by omega)
        (hFr ch sched rl.1.betas i) hrl.1 hrl.2.1 hrl.2.2).bind fun _ _ hrt =>
          FQP.pure ⟨hrt.1, hrt.2.1, fun c hc => by have := hrt.2.2 c hc; omega⟩

/-- **The FRI part**, with at most `nF` rounds. -/
theorem fqp_friOutMOC (hw : WOkC W pre) {hF LSF NNF : ℕ} (params : FriParams)
    (alg : HidingAlg) (σ : SaltRnd nF H L) (hinj : Function.Injective (flatSalt σ))
    (ch : StarkChal) (fuel : ℕ) (hfuel : fuel < Goldilocks.order)
    (claims : Array (CommitmentOpening Ext Digest)) (s : ChallengerState)
    (hFr : FriTreesOk alg H L hF LSF NNF)
    (hn : (scheduleOfShape params (claimShape claims)).length ≤ nF) {l : Log ByteAns}
    (hl : LInv .v6ZkSingle pre l) (hs : SInvC .v6ZkSingle pre l s)
    (hb : ∀ c, LeafUsed .v6ZkSingle σ l c → c.1.val < 3) :
    FQP (GoodC W) (friOutMO params alg (saltsOf σ) ch fuel claims s) l fun _ l' =>
      LInv .v6ZkSingle pre l' := by
  unfold friOutMO
  refine (fqp_scheduleOC hw _ _ hl (hs.obs3 _)).bind fun sched l₁ h₁ => ?_
  obtain ⟨hl₁, ht₁, hs₁⟩ := h₁
  refine (fqp_friRunMOC hw alg σ hinj ch sched.1 _ fuel hfuel sched.2 hFr _ l₁ hn hl₁ hs₁
    fun c hc => hb c (leafUsed_of_text ht₁ hc)).bind fun rr l₂ h₂ => ?_
  obtain ⟨hl₂, hs₂, -⟩ := h₂
  refine (fqp_powCheckMOC hw _ fuel hfuel hl₂ (hs₂.obs3 _)).bind fun pq l₃ h₃ => ?_
  exact (fqp_sampleIndicesOC hw _ _ _ l₃ h₃.1 h₃.2.2).bind fun _ _ h₄ => FQP.pure h₄.1

end Phases

/-! ## The excluded digest and the memoized code -/

section Code

variable {nF H L : ℕ}

/-- **The excluded digest**: the one that starts the initial transcript input. -/
@[irreducible] noncomputable def W1 (pk : ProvingKey) : Finset Digest :=
  {digestAt (bl (v6ZkSingleInit pk.pub.key).input)}

/-- **At most one excluded digest.** -/
theorem card_W1_le (pk : ProvingKey) : (W1 pk).card ≤ 1 := by
  unfold W1
  exact (Finset.card_singleton _).le

theorem wOkC_W1 (pk : ProvingKey) : WOkC (W1 pk) (bl (v6ZkSingleInit pk.pub.key).input) := by
  refine ⟨fun d hd => ?_, len_init _⟩
  unfold W1
  rw [Finset.mem_singleton]
  exact (digestAt_eq hd).symm

/-- **The memoized code has fresh queries from good answers**, for an algebraic part with
`MemoShape`, at most `nF` rounds, a table that covers the fixed tree and pairwise distinct salts
at distinct coordinates. -/
theorem fqp_codeKC (pk : ProvingKey) (fuel : ℕ) (hfuel : fuel < Goldilocks.order) (st : KStmt)
    (alg : HidingAlg) (σ : SaltRnd nF H L) (hinj : Function.Injective (flatSalt σ))
    {h LS NN hF LSF NNF nR TS : ℕ} (hs : MemoShape pk alg H L h LS NN hF LSF NNF nR TS)
    (hnR : nR ≤ nF) (hfx : Cover (saltedMats pk.fixed pk.fixedSalt) st.2) :
    FQP (GoodC (W1 pk)) (codeK pk fuel st alg (saltsOf σ)) [] fun _ _ => True := by
  have hw := wOkC_W1 pk
  have key : FQP (GoodC (W1 pk))
      (hidingSingleProofMOWith pk alg (saltsOf σ) st.1 fuel st.2) [] fun _ _ => True := by
    unfold hidingSingleProofMOWith
    refine (fqp_starkRunMOC hw pk rfl alg st.1 σ hinj hs.stark).withRun.bind fun p l₁ hp => ?_
    refine (fqp_friOutMOC hw pk.pub.sys.fri alg σ hinj p.1.ch fuel hfuel _ p.1.state hs.fri
      ((hs.shape p.1).1.trans hnR) hp.1.1 hp.1.2.1 hp.1.2.2).withRun.bind fun q l₂ hq => ?_
    have hi := qb_zero_phaseInputs' pk alg (saltsOf σ) st.1 fuel st.2 _ _ hs.inputs hfx hp.2
      hq.2
    have hr := qb_zero_phaseRounds' pk alg (saltsOf σ) fuel p _ hs.rounds hq.2
    exact (fqp_of_queryBound_zero hi l₂).bind fun _ l₃ _ =>
      (fqp_of_queryBound_zero hr l₃).bind fun _ _ _ => FQP.pure trivial
  unfold codeK HidingProverKeyed.hidingSingleProveMOWith
  exact key.bind fun _ _ _ => FQP.pure trivial

end Code

/-! ## The bad event -/

section Bad

variable {nF H L B : ℕ}

/-- The average of a function of two distinct coordinates of a uniform family is its average
over two independent uniform values. -/
theorem avg_pi_eval₂ {A : Type} [Fintype A] [Nonempty A] {i j : Fin B} (hij : i ≠ j)
    (f : A → A → ℝ) :
    avg (fun ρ : Fin B → A => f (ρ i) (ρ j)) = avg (fun a => avg (fun b => f a b)) := by
  rw [← avg_equiv (Equiv.piSplitAt i fun _ => A).symm, avg_prod]
  refine congrArg avg (funext fun a => ?_)
  have e : ∀ b : (∀ k : {k // k ≠ i}, A),
      f ((Equiv.piSplitAt i fun _ => A).symm (a, b) i)
        ((Equiv.piSplitAt i fun _ => A).symm (a, b) j) = f a (b ⟨j, hij.symm⟩) := by
    intro b
    simp [Equiv.piSplitAt_symm_apply, hij.symm]
  simp only [e]
  exact avg_pi_eval (F := fun _ : {k // k ≠ i} => A) ⟨j, hij.symm⟩ (fun b => f a b)

theorem avg_mem_ncSet :
    avg (fun a : Digest => if a ∈ ncSet then (1 : ℝ) else 0) =
      (ncSet.card : ℝ) / Fintype.card Digest := by
  classical
  rw [avg_indicator, Finset.filter_mem_eq_inter, Finset.univ_inter]

open Classical in
/-- The entries `i` and `i + 1` of a uniform stream are both non-canonical with probability at
most `(|ncSet| / |Digest|)²`. -/
theorem avg_ncPair_at_le (i : Fin B) :
    avg (fun ω : Fin B → Digest =>
      if ∃ j : Fin B, j.val = i.val + 1 ∧ NC (ω i) ∧ NC (ω j) then (1 : ℝ) else 0) ≤
      ((ncSet.card : ℝ) / Fintype.card Digest) ^ 2 := by
  classical
  by_cases hi : i.val + 1 < B
  · set j : Fin B := ⟨i.val + 1, hi⟩ with hjdef
    have hij : i ≠ j := fun h => by
      have := congrArg Fin.val h
      simp [hjdef] at this
    have e : ∀ ω : Fin B → Digest,
        (if ∃ j' : Fin B, j'.val = i.val + 1 ∧ NC (ω i) ∧ NC (ω j') then (1 : ℝ) else 0) =
          (if ω i ∈ ncSet then (1 : ℝ) else 0) * (if ω j ∈ ncSet then (1 : ℝ) else 0) := by
      intro ω
      have hiff : (∃ j' : Fin B, j'.val = i.val + 1 ∧ NC (ω i) ∧ NC (ω j')) ↔
          (ω i ∈ ncSet ∧ ω j ∈ ncSet) := by
        rw [mem_ncSet, mem_ncSet]
        constructor
        · rintro ⟨j', hj', h1, h2⟩
          have : j' = j := Fin.ext hj'
          subst this
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨j, rfl, h1, h2⟩
      rw [if_congr hiff rfl rfl]
      by_cases h1 : ω i ∈ ncSet <;> by_cases h2 : ω j ∈ ncSet <;> simp [h1, h2]
    refine le_of_eq ((congrArg avg (funext e)).trans ?_)
    rw [avg_pi_eval₂ hij (fun a b => (if a ∈ ncSet then (1 : ℝ) else 0) *
      (if b ∈ ncSet then (1 : ℝ) else 0))]
    simp only [avg_const_mul']
    rw [show (fun a : Digest => (if a ∈ ncSet then (1 : ℝ) else 0) *
        avg (fun b : Digest => if b ∈ ncSet then (1 : ℝ) else 0)) =
        fun a => avg (fun b : Digest => if b ∈ ncSet then (1 : ℝ) else 0) *
          (if a ∈ ncSet then (1 : ℝ) else 0) from funext fun _ => mul_comm _ _,
      avg_const_mul', avg_mem_ncSet]
    ring
  · have e : ∀ ω : Fin B → Digest,
        (if ∃ j : Fin B, j.val = i.val + 1 ∧ NC (ω i) ∧ NC (ω j) then (1 : ℝ) else 0) = 0 := by
      intro ω
      rw [ite_eq_right_iff]
      rintro ⟨j, hj, -⟩
      exact absurd hj (by have := j.isLt; omega)
    rw [show (fun ω : Fin B → Digest =>
        if ∃ j : Fin B, j.val = i.val + 1 ∧ NC (ω i) ∧ NC (ω j) then (1 : ℝ) else 0) =
        fun _ => 0 from funext e, avg_zero]
    positivity

/-- **Two consecutive non-canonical entries** of a uniform stream of `B` digests have
probability at most `B · (|ncSet| / |Digest|)²`. -/
theorem avg_ind_ncPair_le :
    avg (fun ω : Fin B → Digest => DecodeZk.ind (NCPair ω)) ≤
      B * (((ncSet.card : ℝ) / Fintype.card Digest) ^ 2) := by
  classical
  have key := avg_ind_exists_le (List.finRange B)
    (fun (i : Fin B) (ω : Fin B → Digest) => ∃ j : Fin B, j.val = i.val + 1 ∧ NC (ω i) ∧ NC (ω j))
    (δ := ((ncSet.card : ℝ) / Fintype.card Digest) ^ 2) fun i _ => by
      rw [← avg_indicator]
      exact avg_ncPair_at_le i
  rw [List.length_finRange] at key
  refine le_of_eq_of_le (congrArg avg (funext fun ω => ?_)) key
  unfold DecodeZk.ind NCPair
  simp

/-- **The bad event**: `BadSO W`, or two consecutive non-canonical stream entries. -/
def BadSOC (W : Finset Digest) (σ : SaltRnd nF H L) (ω : Fin B → Digest) : Prop :=
  BadSO W σ ω ∨ NCPair ω

/-- **The bad event has probability at most**
`((nF + 3) · H · L)² / |Salt| + B² / |Digest| + B · |W| / |Digest| + B · (|ncSet| / |Digest|)²`.
-/
theorem avg_ind_badSOC_le (W : Finset Digest) :
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => DecodeZk.ind (BadSOC W σω.1 σω.2)) ≤
      (((nF + 3) * H * L) * ((nF + 3) * H * L) : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) +
        ((B * B : ℕ) : ℝ) * (1 / Fintype.card Digest) +
        B * ((W.card : ℝ) / Fintype.card Digest) +
        B * (((ncSet.card : ℝ) / Fintype.card Digest) ^ 2) := by
  have hpt : ∀ σω : SaltRnd nF H L × (Fin B → Digest), DecodeZk.ind (BadSOC W σω.1 σω.2) ≤
      DecodeZk.ind (BadSO W σω.1 σω.2) + DecodeZk.ind (NCPair σω.2) :=
    fun σω => DecodeZk.ind_or_le _ _
  refine (avg_mono hpt).trans ?_
  rw [avg_add]
  have h1 := avg_ind_badSO_le (nF := nF) (H := H) (L := L) (B := B) W
  have h2 : avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => DecodeZk.ind (NCPair σω.2)) ≤
      B * (((ncSet.card : ℝ) / Fintype.card Digest) ^ 2) := by
    rw [avg_prod]
    simp only [avg_const]
    exact avg_ind_ncPair_le
  linarith

end Bad

/-! ## Freshness of the layout run -/

section Layout

open Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Polynomial

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- **`LayoutFresh` of the memoized code** at the loss
`((nF + 3) · H · L)² / |Salt| + B² / |Digest| + B · |W1 pk| / |Digest| +
B · (|ncSet| / |Digest|)²`, for every layout whose algebraic parts have `MemoShape` with at most
`nF` rounds and at most `N ≤ B` queries, under a relation whose statements carry a covering
table. Outside the bad event `BadSOC (W1 pk)` the run is fresh for every layout. -/
theorem layoutFresh_memoC (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (fuel : ℕ) (hfuel : fuel < Goldilocks.order) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {h LS NN hF LSF NNF nR TS N : ℕ}
    (hs : ∀ cl c v, MemoShape pk (lay cl c v) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2)
    (hq : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound N) (hNB : N ≤ B) :
    LayoutFresh C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B
      ((((nF + 3) * H * L) * ((nF + 3) * H * L) : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) +
        ((B * B : ℕ) : ℝ) * (1 / Fintype.card Digest) +
        B * (((W1 pk).card : ℝ) / Fintype.card Digest) +
        B * (((ncSet.card : ℝ) / Fintype.card Digest) ^ 2)) := by
  intro s wt hP
  refine le_trans (avg_mono fun σω => ?_) (avg_ind_badSOC_le (W1 pk))
  by_cases hb : BadSOC (W1 pk) σω.1 σω.2
  · refine avg_le_of_le fun r => (ByteZk.ind_le_one _).trans (le_of_eq ?_)
    unfold DecodeZk.ind
    simp [hb]
  · obtain ⟨hb1, h4⟩ := not_or.mp hb
    simp only [BadSO, not_or, not_not, not_exists] at hb1
    obtain ⟨h1, h2, h3⟩ := hb1
    refine avg_le_of_le fun r => le_of_eq_of_le (DecodeZk.ind_of_not (not_not.mpr ?_))
      (DecodeZk.ind_nonneg _)
    exact progFresh_ofFn_of_FQPC (W1 pk) (hq s _ _ σω.1) hNB
      (fqp_codeKC pk fuel hfuel s _ σω.1 h1 (hs _ _ _) hnR (hcov s wt hP.1)) h2 h3 h4

/-- The freshness loss of the layout run with non-canonical answers charged in consecutive
pairs: salt-table collisions, stream collisions, the digest that starts the initial transcript
input, and two consecutive non-canonical answers. -/
noncomputable def epsLayD (nF H L B : ℕ) : ℝ :=
  (((nF + 3) * H * L) * ((nF + 3) * H * L) : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) +
    ((B * B : ℕ) : ℝ) * (1 / Fintype.card Digest) +
    B * ((1 : ℝ) / Fintype.card Digest) +
    B * (((((2 ^ 32 - 1) ^ 4 : ℕ) : ℝ) / Fintype.card Digest) ^ 2)

theorem epsLayD_nonneg (nF H L B : ℕ) : 0 ≤ epsLayD nF H L B := by
  unfold epsLayD
  positivity

/-- **`LayoutFresh` at `epsLayD`** for a relation whose statements carry a covering table. -/
theorem layoutFresh_memoD (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (fuel : ℕ) (hfuel : fuel < Goldilocks.order) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {h LS NN hF LSF NNF nR TS N : ℕ}
    (hs : ∀ cl c v, MemoShape pk (lay cl c v) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2)
    (hq : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound N) (hNB : N ≤ B) :
    LayoutFresh C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B
      (epsLayD nF H L B) := by
  intro s wt hP
  refine (layoutFresh_memoC C₀ NumOf Rel pk fuel hfuel algOf dummy toC dec V lay pub hs hnR
    hcov hq hNB s wt hP).trans ?_
  have hc : ((W1 pk).card : ℝ) ≤ 1 := by exact_mod_cast card_W1_le pk
  have hn : (ncSet.card : ℝ) = (((2 ^ 32 - 1) ^ 4 : ℕ) : ℝ) := by rw [card_ncSet]
  unfold epsLayD
  rw [hn]
  gcongr

/-- **`LayoutFresh` for the relation of the whole proof** at `epsLayD`. -/
theorem layoutFresh_wholeRelD (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (claimsOf : WitBG n w P → ByteZk.Claims) (εL : ℝ)
    (pk : ProvingKey) (fuel : ℕ) (hfuel : fuel < Goldilocks.order)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {h LS NN hF LSF NNF nR TS N : ℕ}
    (hs : ∀ cl c v, MemoShape pk (lay cl c v) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hq : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound N) (hNB : N ≤ B) :
    LayoutFresh C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC dec V
      lay pub nF H L B (epsLayD nF H L B) :=
  layoutFresh_memoD C₀ NumOf _ pk fuel hfuel algOf dummy toC dec V lay pub hs hnR
    (fun _ _ h => h.2.1) hq hNB

end Layout

end Cryptix.CertiFRI.Zk.WholeProof
