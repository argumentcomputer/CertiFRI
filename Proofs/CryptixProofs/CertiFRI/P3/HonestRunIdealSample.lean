import CryptixProofs.CertiFRI.P3.HonestRunIdealReader

/-!
# One extension sample of the byte challenger against the transcript oracle

* `eW_rejRd`, `eW_ext3Rd_le`: under uniform words, rejection sampling with fuel `n` returns each
  element with probability `acceptProb n` and fails with probability `rejectProb n`; a
  cubic-extension sample therefore gives each element weight `acceptProb n ^ 3` and fails with
  probability at most `3 · rejectProb n`.
* `sampleExt3C_eq_exec`: from a state that is not exhausted, `sampleExt3C` is the reader
  `ext3Rd` run against the oracle, followed by the fallback of a failed sample.
* `prob_sampleExt3C_bind_le`: **one sample, then any continuation**. From a fresh state aligned on
  words and not exhausted, the probability of an event of the continuation without collision is
  at most the expectation under uniform words of a reader bound `V` of the continuation, provided
  a failed sample counts one and each sampled element `c` reached without collision has its
  continuation bounded by `V (some c)` fed with the words left in the output buffer.
  `prob_sampleExt3C_bind_le_sum` is the form for an empty output buffer:
  `acceptProb ^ 3 · ∑_c F c + 3 · rejectProb`.
* `sampleExt3C_keeps`: after a sample without collision, the separated byte strings are still
  fresh, and a successful sample ends in a fresh state aligned on words whose input buffer starts
  with a digest.
-/

namespace Cryptix.CertiFRI.P3.HonestRunIdeal

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Encoding ByteOracle DigestWords
  HonestRunOracle HonestRunBound HonestRunC ChallengerUniform

/-! ## Finite types of field elements -/

/-- The elements of the field, by their canonical words. -/
noncomputable scoped instance instFintypeGoldilocks : Fintype Goldilocks :=
  Fintype.ofInjective (fun a : Goldilocks => a.val) fun _ _ h => Goldilocks.ext h

/-- The extension as triples of coordinates. -/
def ext3Equiv : Goldilocks × Goldilocks × Goldilocks ≃ GoldilocksExt3 where
  toFun t := ⟨t.1, t.2.1, t.2.2⟩
  invFun e := (e.c0, e.c1, e.c2)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable scoped instance instFintypeGoldilocksExt3 : Fintype GoldilocksExt3 :=
  Fintype.ofEquiv _ ext3Equiv

theorem sum_ext3 (F : GoldilocksExt3 → ℝ) :
    ∑ c, F c = ∑ c0 : Goldilocks, ∑ c1 : Goldilocks, ∑ c2 : Goldilocks, F ⟨c0, c1, c2⟩ := by
  rw [← ext3Equiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c0 _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- The words split into the canonical words, one per element, and `2 ^ 32 - 1` rejected ones. -/
theorem sum_ofCanonical (H : Option Goldilocks → ℝ) :
    ∑ x : UInt64, H (Goldilocks.ofCanonical? x) =
      ∑ a : Goldilocks, H (some a) + (2 ^ 32 - 1) * H none := by
  classical
  have h1 : ∀ x : UInt64, H (Goldilocks.ofCanonical? x) =
      ∑ o : Option Goldilocks, if Goldilocks.ofCanonical? x = o then H o else 0 := fun x => by
    rw [Finset.sum_ite_eq]
    simp
  simp only [h1]
  rw [Finset.sum_comm, Fintype.sum_option]
  have hcount : ∀ o : Option Goldilocks, (∑ x : UInt64,
      if Goldilocks.ofCanonical? x = o then H o else 0) =
      ((Finset.univ.filter fun x : UInt64 => Goldilocks.ofCanonical? x = o).card : ℝ) * H o :=
    fun o => by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
  simp only [hcount]
  have hnone : (Finset.univ.filter fun x : UInt64 => Goldilocks.ofCanonical? x = none) =
      noncanonical := by
    unfold noncanonical
    exact Finset.filter_congr fun x _ => Goldilocks.ofCanonical?_eq_none_iff
  have hnone' : ((Finset.univ.filter fun x : UInt64 =>
      Goldilocks.ofCanonical? x = none).card : ℝ) = 2 ^ 32 - 1 := by
    rw [hnone]
    exact card_noncanonical_real
  rw [hnone']
  have hsome : ∀ a : Goldilocks,
      ((Finset.univ.filter fun x : UInt64 => Goldilocks.ofCanonical? x = some a).card : ℝ) = 1 :=
    fun a => by rw [card_preimage]; norm_num
  simp only [hsome, one_mul]
  ring

theorem card_goldilocks_real : (Fintype.card Goldilocks : ℝ) = Goldilocks.order := by
  have h := sum_ofCanonical fun _ => (1 : ℝ)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Cryptix.CertiFRI.P3.card_uint64] at h
  rw [order_real]
  push_cast at h
  linarith

theorem acceptProb_mul_card_le (n : ℕ) : acceptProb n * Fintype.card Goldilocks ≤ 1 := by
  rw [card_goldilocks_real]
  have := order_mul_acceptProb_add n
  nlinarith [rejectProb_nonneg n]

/-- The weight of one element of the extension under a sample from uniform words. -/
noncomputable def accE : ℝ := acceptProb ChallengerState.rejectionFuel ^ 3

/-- The failure probability of one base sample. -/
noncomputable def rejE : ℝ := rejectProb ChallengerState.rejectionFuel

theorem accE_nonneg : 0 ≤ accE := pow_nonneg (acceptProb_nonneg _) 3

theorem rejE_nonneg : 0 ≤ rejE := rejectProb_nonneg _

/-! ## Rejection sampling under uniform words -/

theorem eW_rejRd (G : Option Goldilocks → ℝ) :
    ∀ n, eW G (rejRd n) = acceptProb n * ∑ a, G (some a) + rejectProb n * G none
  | 0 => by simp [rejRd, eW, acceptProb, rejectProb]
  | n + 1 => by
    have key := sum_ofCanonical (fun o => eW G (match o with
      | some a => Rd.done (some a)
      | none => rejRd n))
    refine (congrArg (fun t => t / (2 : ℝ) ^ 64) key).trans ?_
    show (∑ a, G (some a) + (2 ^ 32 - 1) * eW G (rejRd n)) / 2 ^ 64 = _
    rw [eW_rejRd G n]
    simp only [acceptProb, rejectProb]
    ring

theorem eW_rejRd_bind {β : Type} (f : β → ℝ) (g : Option Goldilocks → Rd β) (n : ℕ) :
    eW f ((rejRd n).bind g) =
      acceptProb n * ∑ a, eW f (g (some a)) + rejectProb n * eW f (g none) := by
  rw [eW_bind, eW_rejRd]

/-- **A cubic-extension sample under uniform words**: each element has weight
`acceptProb n ^ 3`, and failure, whose value is at most one, costs at most `3 · rejectProb n`. -/
theorem eW_ext3Rd_le (G : Option GoldilocksExt3 → ℝ) (hG : ∀ c, 0 ≤ G (some c))
    (hn0 : 0 ≤ G none) (hn1 : G none ≤ 1) (n : ℕ) :
    eW G (ext3Rd n) ≤ acceptProb n ^ 3 * ∑ c, G (some c) + 3 * rejectProb n := by
  have hA : 0 ≤ acceptProb n := acceptProb_nonneg n
  have hR : 0 ≤ rejectProb n := rejectProb_nonneg n
  have hAN : acceptProb n * Fintype.card Goldilocks ≤ 1 := acceptProb_mul_card_le n
  have hN : (0 : ℝ) ≤ Fintype.card Goldilocks := Nat.cast_nonneg _
  have e : eW G (ext3Rd n) = acceptProb n * ∑ c0 : Goldilocks, (acceptProb n *
      ∑ c1 : Goldilocks, (acceptProb n * ∑ c2 : Goldilocks, G (some ⟨c0, c1, c2⟩) +
        rejectProb n * G none) + rejectProb n * G none) + rejectProb n * G none := by
    unfold ext3Rd
    simp only [eW_rejRd_bind, eW]
  have hs : ∑ c, G (some c) =
      ∑ c0 : Goldilocks, ∑ c1 : Goldilocks, ∑ c2 : Goldilocks, G (some ⟨c0, c1, c2⟩) :=
    sum_ext3 _
  rw [e, hs]
  set A := acceptProb n
  set R := rejectProb n
  set N := (Fintype.card Goldilocks : ℝ)
  have hRG : R * G none ≤ R := by nlinarith
  have hRG0 : 0 ≤ R * G none := mul_nonneg hR hn0
  have hconst : ∀ r : ℝ, ∑ _a : Goldilocks, r = N * r := fun r => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hT : ∀ c0 c1 : Goldilocks, 0 ≤ ∑ c2 : Goldilocks, G (some ⟨c0, c1, c2⟩) :=
    fun _ _ => Finset.sum_nonneg fun _ _ => hG _
  -- the innermost level
  have hI : ∀ c0 : Goldilocks,
      A * ∑ c1 : Goldilocks, (A * ∑ c2 : Goldilocks, G (some ⟨c0, c1, c2⟩) + R * G none) +
        R * G none ≤ A ^ 2 * ∑ c1 : Goldilocks, ∑ c2 : Goldilocks, G (some ⟨c0, c1, c2⟩) +
          2 * R := by
    intro c0
    rw [Finset.sum_add_distrib, hconst, ← Finset.mul_sum]
    have : A * (N * (R * G none)) ≤ R := by
      have := mul_le_mul_of_nonneg_right hAN hRG0
      nlinarith
    nlinarith
  have hsum := Finset.sum_le_sum fun c0 (_ : c0 ∈ Finset.univ) => hI c0
  have hrhs : ∑ c0 : Goldilocks, (A ^ 2 * ∑ c1 : Goldilocks, ∑ c2 : Goldilocks,
      G (some ⟨c0, c1, c2⟩) + 2 * R) = A ^ 2 * ∑ c0 : Goldilocks, ∑ c1 : Goldilocks,
      ∑ c2 : Goldilocks, G (some ⟨c0, c1, c2⟩) + N * (2 * R) := by
    rw [Finset.sum_add_distrib, hconst, ← Finset.mul_sum]
  have h3 : A * (N * (2 * R)) ≤ 2 * R := by
    have := mul_le_mul_of_nonneg_right hAN (show 0 ≤ 2 * R by positivity)
    nlinarith
  have h4 : A * ∑ c0 : Goldilocks, (A * ∑ c1 : Goldilocks,
      (A * ∑ c2 : Goldilocks, G (some ⟨c0, c1, c2⟩) + R * G none) + R * G none) ≤
      A * (A ^ 2 * ∑ c0 : Goldilocks, ∑ c1 : Goldilocks, ∑ c2 : Goldilocks, G (some ⟨c0, c1, c2⟩)
        + N * (2 * R)) := mul_le_mul_of_nonneg_left (hsum.trans hrhs.le) hA
  nlinarith

/-! ## Leaves of a computation -/

/-- Every result `c` can return satisfies `P`. -/
def Leaves {α : Type} (P : α → Prop) : OracleComp ByteAns α → Prop
  | .pure a => P a
  | .queryBind _ k => ∀ y, Leaves P (k y)

theorem bind_congr_leaves {α β : Type} {P : α → Prop} {c : OracleComp ByteAns α}
    {g g' : α → OracleComp ByteAns β} (hc : Leaves P c) (hg : ∀ a, P a → g a = g' a) :
    c.bind g = c.bind g' := by
  induction c with
  | pure a => exact hg a hc
  | queryBind x k ih =>
    simp only [queryBind_bind]
    exact congrArg _ (funext fun y => ih y (hc y))

theorem leaves_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {c : OracleComp ByteAns α}
    {g : α → OracleComp ByteAns β} (hc : Leaves P c) (hg : ∀ a, P a → Leaves Q (g a)) :
    Leaves Q (c.bind g) := by
  induction c with
  | pure a => exact hg a hc
  | queryBind x k ih => exact fun y => ih y (hc y)

theorem leaves_sampleByteC {s : ChallengerState} (hs : s.exhausted = false) :
    Leaves (fun r : UInt8 × ChallengerState => r.2.exhausted = false) (sampleByteC s) := by
  unfold sampleByteC
  split
  · exact hs
  · intro d
    show (match d.toBytes.toList.reverse with
      | byte :: output => ((byte, { input := d.toBytes, output := output }) : UInt8 × ChallengerState)
      | [] => (0, { input := d.toBytes, output := [] })).2.exhausted = false
    split <;> rfl

theorem leaves_sampleBytesC :
    ∀ (n : ℕ) (shift acc : UInt64) {s : ChallengerState}, s.exhausted = false →
      Leaves (fun r : UInt64 × ChallengerState => r.2.exhausted = false) (sampleBytesC n shift acc s)
  | 0, _, _, _, hs => hs
  | n + 1, _, _, _, hs =>
    leaves_bind (leaves_sampleByteC hs) fun _ hb => leaves_sampleBytesC n _ _ hb

theorem leaves_exec {α : Type} :
    ∀ (w : Rd α) {s : ChallengerState}, s.exhausted = false →
      Leaves (fun r : α × ChallengerState => r.2.exhausted = false) (exec w s) := by
  intro w
  induction w with
  | done a => intro s hs; exact hs
  | read k ih =>
    intro s hs
    exact leaves_bind (leaves_sampleBytesC 8 0 0 hs) fun r hr => ih r.1 hr
  | absorb o w ih =>
    intro s hs
    exact ih (by rw [observeAll3_exhausted]; exact hs)

theorem exec_bind {α β : Type} (g : α → Rd β) :
    ∀ (w : Rd α) (s : ChallengerState),
      exec (w.bind g) s = (exec w s).bind fun r => exec (g r.1) r.2 := by
  intro w
  induction w with
  | done a => intro s; rfl
  | read k ih =>
    intro s
    show (sampleWordC s).bind (fun r => exec ((k r.1).bind g) r.2) = _
    simp only [ih]
    show _ = ((sampleWordC s).bind fun r => exec (k r.1) r.2).bind _
    rw [bind_assoc]
  | absorb o w ih => intro s; exact ih _

/-! ## The sampling routines as readers -/

/-- A result of `rejRd` as a result of `sampleBaseWithC`. -/
def cv1 : Option Goldilocks × ChallengerState → Option (Goldilocks × ChallengerState)
  | (some a, s') => some (a, s')
  | (none, _) => none

theorem sampleBaseWithC_eq_exec :
    ∀ (n : ℕ) (s : ChallengerState), s.exhausted = false →
      sampleBaseWithC n s = (exec (rejRd n) s).bind fun r => .pure (cv1 r)
  | 0, _, _ => rfl
  | n + 1, s, hs => by
    have hl : sampleBaseWithC (n + 1) s = (sampleWordC s).bind fun r =>
        match Goldilocks.ofCanonical? r.1 with
        | some a => .pure (some (a, r.2))
        | none => sampleBaseWithC n r.2 := by
      rw [sampleBaseWithC, hs]; rfl
    rw [hl]
    show _ = ((sampleWordC s).bind fun r => exec (match Goldilocks.ofCanonical? r.1 with
      | some a => Rd.done (some a)
      | none => rejRd n) r.2).bind _
    rw [bind_assoc]
    refine bind_congr_leaves (leaves_sampleBytesC 8 0 0 hs) fun r hr => ?_
    cases Goldilocks.ofCanonical? r.1 with
    | some a => rfl
    | none => exact sampleBaseWithC_eq_exec n r.2 hr

/-- A result of `ext3Rd` as a result of `sampleExt3OptC`. -/
def cv3o : Option GoldilocksExt3 × ChallengerState → Option (GoldilocksExt3 × ChallengerState)
  | (some e, s') => some (e, s')
  | (none, _) => none

theorem sampleExt3OptC_eq_exec (s : ChallengerState) (hs : s.exhausted = false) :
    sampleExt3OptC s =
      (exec (ext3Rd ChallengerState.rejectionFuel) s).bind fun r => .pure (cv3o r) := by
  unfold sampleExt3OptC ext3Rd
  rw [exec_bind, sampleBaseWithC_eq_exec _ s hs, bind_assoc, bind_assoc]
  refine bind_congr_leaves (leaves_exec _ hs) fun r hr => ?_
  rcases r with ⟨_ | c0, s1⟩
  · rfl
  simp only [pure_bind]
  show (sampleBaseWithC _ s1).bind _ = (exec ((rejRd _).bind _) s1).bind _
  rw [exec_bind, sampleBaseWithC_eq_exec _ s1 hr, bind_assoc, bind_assoc]
  refine bind_congr_leaves (leaves_exec _ hr) fun r hr => ?_
  rcases r with ⟨_ | c1, s2⟩
  · rfl
  simp only [pure_bind]
  show (sampleBaseWithC _ s2).bind _ = (exec ((rejRd _).bind _) s2).bind _
  rw [exec_bind, sampleBaseWithC_eq_exec _ s2 hr, bind_assoc, bind_assoc]
  refine bind_congr_leaves (leaves_exec _ hr) fun r _ => ?_
  rcases r with ⟨_ | c2, s3⟩ <;> rfl

/-- The result of `sampleExt3C` from `s` for a result of `ext3Rd`: a failed sample gives zero and
marks the state exhausted. -/
def cv3 (s : ChallengerState) : Option GoldilocksExt3 × ChallengerState →
    GoldilocksExt3 × ChallengerState
  | (some e, s') => (e, s')
  | (none, _) => (0, { s with output := [], exhausted := true })

/-- **`sampleExt3C` is the reader `ext3Rd` run against the oracle**, from a state that is not
exhausted. -/
theorem sampleExt3C_eq_exec (s : ChallengerState) (hs : s.exhausted = false) :
    sampleExt3C s =
      (exec (ext3Rd ChallengerState.rejectionFuel) s).bind fun r => .pure (cv3 s r) := by
  unfold sampleExt3C
  rw [sampleExt3OptC_eq_exec s hs, bind_assoc]
  congr 1
  funext r
  rcases r with ⟨_ | e, s'⟩ <;> rfl

theorem ext3Rd_isRead (n : ℕ) : ∃ k, ext3Rd (n + 1) = .read k := ⟨_, rfl⟩

/-- From an exhausted state, `sampleExt3C` makes no query. -/
theorem sampleExt3C_of_exhausted (s : ChallengerState) (hs : s.exhausted = true) :
    sampleExt3C s = .pure (0, { s with output := [], exhausted := true }) := by
  have h : sampleBaseWithC ChallengerState.rejectionFuel s = .pure none := by
    show sampleBaseWithC (255 + 1) s = .pure none
    rw [sampleBaseWithC, hs]; rfl
  unfold sampleExt3C sampleExt3OptC
  rw [h]
  rfl

/-! ## One sample -/

theorem outcome_sampleExt3C_of_exec {s : ChallengerState} (hs : s.exhausted = false)
    {l l' : Log ByteAns} {c : GoldilocksExt3} {s' : ChallengerState}
    (h : Outcome (exec (ext3Rd ChallengerState.rejectionFuel) s) l (some c, s') l') :
    Outcome (sampleExt3C s) l (c, s') l' := by
  rw [sampleExt3C_eq_exec s hs]
  exact outcome_bind.mpr ⟨(some c, s'), l', h, rfl, rfl⟩

open Classical in
/-- **One sample, then a continuation.** -/
theorem prob_sampleExt3C_bind_le {γ β : Type} (s : ChallengerState) (l : Log ByteAns)
    (hs : s.exhausted = false) (hp : PendOk s) (hfr : Fr l s)
    (g : GoldilocksExt3 × ChallengerState → OracleComp ByteAns γ) (E : γ → Log ByteAns → Prop)
    (V : Option GoldilocksExt3 → Rd β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b)
    (hV : ∀ q, 1 ≤ eW f (feed q (V none)))
    (hE : ∀ c s' l', Outcome (sampleExt3C s) l (c, s') l' → ¬ HasBad badQ l' →
      s'.exhausted = false → PendOk s' → Fr l' s' → DP s' →
      prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') (g (c, s')) l' ≤
        eW f (feed (pend s') (V (some c)))) :
    prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') ((sampleExt3C s).bind g) l ≤
      eW f (feed (pend s) ((ext3Rd ChallengerState.rejectionFuel).bind V)) := by
  rw [sampleExt3C_eq_exec s hs, bind_assoc]
  simp only [pure_bind]
  rw [prob_bind]
  refine le_trans (expect_mono_of_outcome fun r l' hr => ?_)
    (expect_exec_le V f hf _ s (pend s) l (pend_spec hp) hfr)
  by_cases hb : HasBad badQ l'
  · rw [ite_eq_left hb]
    refine (prob_eq_zero_of_outcome fun x l'' hx hE' => hE'.2 ?_).le
    obtain ⟨t, rfl⟩ := hx.prefix
    obtain ⟨l₁, e, l₂, rfl, he⟩ := hasBad_iff.mp hb
    exact hasBad_iff.mpr ⟨l₁, e, l₂ ++ t, by simp, he⟩
  · rw [ite_eq_right hb]
    rcases r with ⟨_ | c, s'⟩
    · exact (prob_le_one _ _ _).trans (hV _)
    · obtain ⟨h1, h2, -, h4, h5⟩ := exec_keeps (fun _ => False) _ s l (some c) s' l' hr hb hp hfr
        fun _ h => h.elim
      exact hE c s' l' (outcome_sampleExt3C_of_exec hs hr) hb (h5 hs)
        h1 h2 (h4 (.inr (ext3Rd_isRead 255)))

theorem rd_bind_done {α : Type} (w : Rd α) : w.bind Rd.done = w := by
  induction w with
  | done a => rfl
  | read k ih => exact congrArg Rd.read (funext ih)
  | absorb o w ih => exact congrArg (Rd.absorb o) ih

open Classical in
/-- **One sample from an empty output buffer, then a continuation bounded by `F`.** -/
theorem prob_sampleExt3C_bind_le_sum {γ : Type} (s : ChallengerState) (l : Log ByteAns)
    (hs : s.exhausted = false) (ho : s.output = []) (hfr : Fr l s)
    (g : GoldilocksExt3 × ChallengerState → OracleComp ByteAns γ) (E : γ → Log ByteAns → Prop)
    (F : GoldilocksExt3 → ℝ) (hF : ∀ c, 0 ≤ F c)
    (hE : ∀ c s' l', Outcome (sampleExt3C s) l (c, s') l' → ¬ HasBad badQ l' →
      s'.exhausted = false → PendOk s' → Fr l' s' → DP s' →
      prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') (g (c, s')) l' ≤ F c) :
    prob (fun r l'' => E r l'' ∧ ¬ HasBad badQ l'') ((sampleExt3C s).bind g) l ≤
      accE * ∑ c, F c + 3 * rejE := by
  let f : Option GoldilocksExt3 → ℝ := fun o => match o with
    | none => 1
    | some c => F c
  have hf : ∀ o, 0 ≤ f o := fun o => by
    rcases o with _ | c
    · show (0 : ℝ) ≤ 1; norm_num
    · exact hF c
  have hfeed : ∀ (q : List UInt64) (o : Option GoldilocksExt3), feed q (Rd.done o) = Rd.done o :=
    fun q o => by cases q <;> rfl
  have h := prob_sampleExt3C_bind_le s l hs (pendOk_of_output_nil ho) hfr g E Rd.done f hf
    (fun q => by rw [hfeed]; exact le_rfl)
    (fun c s' l' h1 h2 h3 h4 h5 h6 => by rw [hfeed]; exact hE c s' l' h1 h2 h3 h4 h5 h6)
  rw [pend_of_output_nil ho, feed_nil, rd_bind_done] at h
  exact h.trans (eW_ext3Rd_le f (fun c => hF c) (by show (0 : ℝ) ≤ 1; norm_num) le_rfl _)

/-- **After a sample without collision**: the separated byte strings are still fresh, and a
successful sample ends in a fresh state aligned on words, whose input buffer starts with a digest,
with the separated byte strings still separated. -/
theorem sampleExt3C_keeps (Q : ByteArray → Prop) {s : ChallengerState} {l l' : Log ByteAns}
    {c : GoldilocksExt3} {s' : ChallengerState} (hout : Outcome (sampleExt3C s) l (c, s') l')
    (hbad : ¬ HasBad badQ l') (hs : s.exhausted = false) (hp : PendOk s) (hfr : Fr l s)
    (hk : ∀ P, Q P → KP l s P) :
    (∀ P, Q P → FreshP l' P) ∧
      (s'.exhausted = false → PendOk s' ∧ Fr l' s' ∧ (∀ P, Q P → KP l' s' P) ∧ DP s') := by
  rw [sampleExt3C_eq_exec s hs] at hout
  obtain ⟨r, l₁, hr, hpure⟩ := outcome_bind.mp hout
  obtain ⟨hcs, rfl⟩ := outcome_pure.mp hpure
  rcases r with ⟨o, s₁⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := exec_keeps Q _ s l o s₁ l' hr hbad hp hfr hk
  refine ⟨fun P hP => (h3 P hP).1, fun he => ?_⟩
  rcases o with _ | e
  · cases hcs
    exact absurd he (by simp)
  · cases hcs
    refine ⟨h1, h2, h3, h4 (.inr ?_)⟩
    rw [rejectionFuel_eq]
    exact ext3Rd_isRead 255

end Cryptix.CertiFRI.P3.HonestRunIdeal
