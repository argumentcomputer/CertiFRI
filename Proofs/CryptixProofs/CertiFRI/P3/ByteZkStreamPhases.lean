import CryptixProofs.CertiFRI.P3.ByteZkStreamLaw
import CryptixProofs.CertiFRI.P3.PinnedWalkStep
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofBase
import CryptixProofs.CertiFRI.P3.ByteZkStreamCompose

/-!
# The phases of the challenge prefix

Laws of the phases of the honest prover's challenge prefix that draw the challenges of the
algebraic sample, and the sequential composition of such laws.

## Composition

`expect_bind_le_of_good`: for a computation `c` followed by `k`, if on the good outcomes of `c`
the continuation has expectation at most `h` of the outcome plus `ε₂`, the average of `h` over
`c` is at most `I + ε₁` and the bad outcomes have probability at most `ε₃`, then the whole run
has expectation at most `I + ε₁ + ε₂ + ε₃`.

## Many extension draws

* `manyW n k`: `k` extension draws as a word program; a failed draw ends it with `none`.
* `sampleExtManyO_of_exhausted`: from an exhausted state the byte challenger's draws make no query
  and leave the state exhausted.
* `expect_sampleExt3O_test`, `expect_sampleExtManyO_test`: the byte challenger's draws, with any
  test of the drawn values, the state and the log that is the constant `c` on exhausted states,
  have the expectation of the word program.
* `ideal_manyW_le`: for uniform words the `k` draws, read in `Fp3Model`, are uniform up to
  `3 k · rejectProb n`.
* `sampleExtManyO_le`: `k` byte extension draws from a state that hashes next with a fresh query
  are uniform up to `3 k · rejectProb 256 + N (m + N) / 2^256`, `N = 3 · 256 · k`.

## The draw after the proof-of-work check

The search tries candidates `0, 1, …` (`powKey`: the query after observing a candidate), each a
fresh query answered by a uniform digest `d`; it stops at the first `d` whose first word passes,
and the check re-reads the selected candidate's digest (or the first one's, if none passes). The
draw then reads the last three words of that digest. The search reads only first words, which are
independent of the last three (`avg_word0_mul_idealW`), so with `q` the failure probability of
one candidate the selected digest's last three words are uniform: `powComp_le` (the search from a
later candidate, with the first digest `d₀` in the log, is within the convex combination
`(1 - q^f) · ideal + q^f · ideal(d₀)`), `powExt3_le`, and `powExt3Close`: `PowExt3Close` with
`δ m = N₃ (m + fuel + 1 + N₃) / 2^256 + (fuel + 1)(m + fuel + 1) / 2^256`, `N₃ = 3 · 256`, when
the candidate witnesses have pairwise distinct bytes.
-/

namespace Cryptix.CertiFRI.P3.ByteZk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open ByteOracle DecodeZk ChallengerUniform DigestWords WordProg

attribute [local irreducible] Digest.toBytes

/-! ## Composition -/

section Compose

variable {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]

/-- **One step of the sequential hybrid.** -/
theorem expect_bind_le_of_good {α γ : Type} (c : OracleComp Y α) (k : α → OracleComp Y γ)
    (F : γ → Log Y → ℝ) (hF1 : ∀ a l, F a l ≤ 1) (h : α → ℝ) (hh0 : ∀ a, 0 ≤ h a)
    (Good : α → Log Y → Prop) {I ε₁ ε₂ ε₃ : ℝ} (hε₂ : 0 ≤ ε₂) (l : Log Y)
    (hk : ∀ a l', Outcome c l a l' → Good a l' → expect F (k a) l' ≤ h a + ε₂)
    (hc : expect (fun a _ => h a) c l ≤ I + ε₁)
    (hbad : prob (fun a l' => ¬ Good a l') c l ≤ ε₃) :
    expect F (c.bind k) l ≤ I + ε₁ + ε₂ + ε₃ := by
  rw [expect_bind]
  have hpt : ∀ a l', Outcome c l a l' →
      expect F (k a) l' ≤ h a + ε₂ + ind (¬ Good a l') := by
    intro a l' hout
    by_cases hg : Good a l'
    · rw [ind_of_not (not_not_intro hg), add_zero]
      exact hk a l' hout hg
    · rw [ind_eq_one hg]
      have h1 : expect F (k a) l' ≤ 1 := expect_le_one_of hF1 _ _
      linarith [hh0 a]
  refine (expect_mono_of_outcome hpt).trans ?_
  rw [expect_add, expect_add, expect_const]
  have hind : expect (fun a l' => ind (¬ Good a l')) c l = prob (fun a l' => ¬ Good a l') c l :=
    rfl
  rw [hind]
  linarith

end Compose

/-! ## Draws from an exhausted state -/

section Exhausted

open Cryptix.CertiFRI.Zk.HidingProver

variable (sep : DomainSep)

theorem sampleExt3O_of_exhausted {s : ChallengerState} (hs : s.exhausted = true) :
    sampleExt3O sep s = .pure (0, { s with output := [], exhausted := true }) := by
  have hb : sampleBaseWithO sep ChallengerState.rejectionFuel s = .pure none := by
    show sampleBaseWithO sep (255 + 1) s = _
    simp only [sampleBaseWithO, hs, ↓reduceIte]
  unfold sampleExt3O
  rw [hb]
  rfl

theorem sampleExtManyO_of_exhausted :
    ∀ (k : ℕ) (s : ChallengerState), s.exhausted = true →
      ∃ xs s', sampleExtManyO sep k s = .pure (xs, s') ∧ s'.exhausted = true
  | 0, s, hs => ⟨[], s, rfl, hs⟩
  | k + 1, s, hs => by
    obtain ⟨xs, s', h, hs'⟩ := sampleExtManyO_of_exhausted k
      { s with output := [], exhausted := true } rfl
    refine ⟨0 :: xs, s', ?_, hs'⟩
    show (sampleExt3O sep s).bind _ = _
    rw [sampleExt3O_of_exhausted sep hs, pure_bind]
    show (sampleExtManyO sep k _).bind _ = _
    rw [h, pure_bind]

end Exhausted

/-! ## Many extension draws -/

section Many

open Cryptix.CertiFRI.Zk.HidingProver

/-- `k` extension draws with fuel `n`; a failed draw ends the program with `none`. -/
def manyW (n : ℕ) : ℕ → WordProg (Option (List GoldilocksExt3))
  | 0 => .done (some [])
  | k + 1 => (ext3W n).bind fun r => match r with
    | none => .done none
    | some e => (manyW n k).bind fun rs => .done (rs.map (e :: ·))

theorem manyW_reads (n : ℕ) : ∀ k, (manyW n k).Reads (k * (n + (n + (n + 0))))
  | 0 => trivial
  | k + 1 => by
    have hm : (k + 1) * (n + (n + (n + 0))) = (n + (n + (n + 0))) + k * (n + (n + (n + 0))) := by
      ring
    rw [hm]
    refine Reads.bind (m := k * (n + (n + (n + 0)))) (ext3W_reads n) fun r => ?_
    rcases r with _ | e
    · trivial
    · show ((manyW n k).bind fun rs => WordProg.done (rs.map (e :: ·))).Reads
        (k * (n + (n + (n + 0))))
      have h := (manyW_reads n k).bind (m := 0)
        (f := fun rs => WordProg.done (rs.map (e :: ·))) fun _ => trivial
      rwa [Nat.add_zero] at h

variable (sep : DomainSep)

/-- **One byte extension draw with a test of the value, the state and the log**: a test that is
`c` on exhausted states has the expectation of the word program `ext3W`. -/
theorem expect_sampleExt3O_test (c : ℝ) (Ψ : GoldilocksExt3 → ChallengerState → Log ByteAns → ℝ)
    (s : ChallengerState) (l : Log ByteAns) (hs : s.exhausted = false) :
    expect (fun r l' => if r.2.exhausted then c else Ψ r.1 r.2 l') (sampleExt3O sep s) l =
      expect (fun q l' => match q.1 with | none => c | some e => Ψ e q.2 l')
        ((ext3W ChallengerState.rejectionFuel).run sep s) l := by
  unfold sampleExt3O ext3W
  rw [WordProg.run_bind, expect_sampleBaseWithO_bind sep _ _ _ s l hs, expect_bind, expect_bind]
  refine expect_congr_of_outcome fun q₀ l₀ hq₀ => ?_
  have h₀ := exhausted_of_outcome_run sep _ s l l₀ q₀ hs hq₀
  rcases q₀ with ⟨_ | c0, s₁⟩
  · rfl
  show expect _ ((sampleBaseWithO sep _ s₁).bind _) l₀ =
    expect _ (((rejW _).bind _).run sep s₁) l₀
  rw [WordProg.run_bind, expect_sampleBaseWithO_bind sep _ _ _ s₁ l₀ h₀, expect_bind, expect_bind]
  refine expect_congr_of_outcome fun q₁ l₁ hq₁ => ?_
  have h₁ := exhausted_of_outcome_run sep _ s₁ l₀ l₁ q₁ h₀ hq₁
  rcases q₁ with ⟨_ | c1, s₂⟩
  · rfl
  show expect _ ((sampleBaseWithO sep _ s₂).bind _) l₁ =
    expect _ (((rejW _).bind _).run sep s₂) l₁
  rw [WordProg.run_bind, expect_sampleBaseWithO_bind sep _ _ _ s₂ l₁ h₁, expect_bind, expect_bind]
  refine expect_congr_of_outcome fun q₂ l₂ hq₂ => ?_
  have h₂ := exhausted_of_outcome_run sep _ s₂ l₁ l₂ q₂ h₁ hq₂
  rcases q₂ with ⟨_ | c2, s₃⟩
  · rfl
  show (if s₃.exhausted then c else Ψ ⟨c0, c1, c2⟩ s₃ l₂) = Ψ ⟨c0, c1, c2⟩ s₃ l₂
  have h₃ : s₃.exhausted = false := h₂
  simp [h₃]

/-- **Many byte extension draws with a test** that is `c` on exhausted states have the
expectation of the word program `manyW`. -/
theorem expect_sampleExtManyO_test (c : ℝ) :
    ∀ (k : ℕ) (Θ : List GoldilocksExt3 → ChallengerState → Log ByteAns → ℝ)
      (s : ChallengerState) (l : Log ByteAns), s.exhausted = false →
      expect (fun r l' => if r.2.exhausted then c else Θ r.1 r.2 l') (sampleExtManyO sep k s) l =
        expect (fun q l' => match q.1 with | none => c | some xs => Θ xs q.2 l')
          ((manyW ChallengerState.rejectionFuel k).run sep s) l
  | 0, Θ, s, l, hs => by
    show (if s.exhausted then c else Θ [] s l) = Θ [] s l
    simp [hs]
  | k + 1, Θ, s, l, hs => by
    let Ψ : GoldilocksExt3 → ChallengerState → Log ByteAns → ℝ := fun e s' l' =>
      expect (fun q l'' => match q.1 with | none => c | some xs => Θ (e :: xs) q.2 l'')
        ((manyW ChallengerState.rejectionFuel k).run sep s') l'
    have hL : expect (fun r l' => if r.2.exhausted then c else Θ r.1 r.2 l')
        (sampleExtManyO sep (k + 1) s) l =
        expect (fun p l' => if p.2.exhausted then c else Ψ p.1 p.2 l') (sampleExt3O sep s) l := by
      show expect _ ((sampleExt3O sep s).bind _) l = _
      rw [expect_bind]
      refine congrArg (fun F => expect F _ l) (funext fun p => funext fun l' => ?_)
      by_cases hp : p.2.exhausted = true
      · obtain ⟨xs, s', h, hs'⟩ := sampleExtManyO_of_exhausted sep k p.2 hp
        rw [h, pure_bind, expect_pure]
        simp [hs', hp]
      · have hp' : p.2.exhausted = false := by simpa using hp
        rw [expect_bind]
        simp only [expect_pure, hp', Bool.false_eq_true, ↓reduceIte]
        exact expect_sampleExtManyO_test c k (fun xs s l => Θ (p.1 :: xs) s l) p.2 l' hp'
    rw [hL, expect_sampleExt3O_test sep c Ψ s l hs]
    show _ = expect _ (((ext3W _).bind _).run sep s) l
    rw [WordProg.run_bind, expect_bind]
    refine congrArg (fun F => expect F _ l) (funext fun q => funext fun l' => ?_)
    rcases q with ⟨_ | e, s'⟩
    · rfl
    · show Ψ e s' l' = expect _ (((manyW _ k).bind _).run sep s') l'
      rw [WordProg.run_bind, expect_bind]
      refine congrArg (fun F => expect F _ l') (funext fun q' => funext fun l'' => ?_)
      rcases q' with ⟨_ | xs, s''⟩ <;> rfl

end Many

/-! ## The ideal law of many draws -/

section IdealMany

/-- The average of a function of `k` elements of `Fp3Model`, given as a list. -/
noncomputable def avgList (k : ℕ) (h : List Fp3Model → ℝ) : ℝ :=
  avg fun v : Fin k → Fp3Model => h (List.ofFn v)

theorem avgList_succ (k : ℕ) (h : List Fp3Model → ℝ) :
    avgList (k + 1) h = avg fun x : Fp3Model => avgList k fun xs => h (x :: xs) := by
  unfold avgList
  rw [avg_fin_succ]
  refine congrArg avg (funext fun x => congrArg avg (funext fun v => ?_))
  rw [List.ofFn_succ]
  rfl

/-- **For uniform words, `k` extension draws read in `Fp3Model` are uniform** up to their failure
probability: for a test `h'` with values in `[0, 1]` (and `1` on failure), the ideal expectation
is at most the uniform average plus `3 k · rejectProb n`. -/
theorem ideal_manyW_le (n : ℕ) :
    ∀ (k : ℕ) (h' : List Fp3Model → ℝ), (∀ xs, 0 ≤ h' xs) → (∀ xs, h' xs ≤ 1) →
      ideal (fun r => match r with
          | none => 1 | some xs => h' (xs.map GoldilocksExt3.toModel)) (manyW n k) ≤
        avgList k h' + 3 * k * rejectProb n
  | 0, h', _, _ => by
    show h' [] ≤ avg (fun v : Fin 0 → Fp3Model => h' (List.ofFn v)) + 3 * (0 : ℕ) * rejectProb n
    simp only [List.ofFn_zero, avg_const, Nat.cast_zero, mul_zero, zero_mul, add_zero, le_refl]
  | k + 1, h', h0, h1 => by
    let H : Option (List GoldilocksExt3) → ℝ := fun r => match r with
      | none => 1 | some xs => h' (xs.map GoldilocksExt3.toModel)
    let Hx : Fp3Model → Option (List GoldilocksExt3) → ℝ := fun x r => match r with
      | none => 1 | some xs => h' (x :: xs.map GoldilocksExt3.toModel)
    let fx : Fp3Model → ℝ := fun x => ideal (Hx x) (manyW n k)
    have hHx0 : ∀ x r, 0 ≤ Hx x r := fun x r => by rcases r <;> simp [Hx, h0]
    have hHx1 : ∀ x r, Hx x r ≤ 1 := fun x r => by rcases r <;> simp [Hx, h1]
    have hf0 : ∀ x, 0 ≤ fx x := fun x => ideal_nonneg (hHx0 x) _
    have hstep : ideal H (manyW n (k + 1)) =
        ideal (fun r => match r with | none => 1 | some e => fx (GoldilocksExt3.toModel e))
          (ext3W n) := by
      show ideal H ((ext3W n).bind _) = _
      rw [ideal_bind]
      refine congrArg (fun F => ideal F (ext3W n)) (funext fun r => ?_)
      rcases r with _ | e
      · rfl
      · show ideal H ((manyW n k).bind _) = ideal (Hx _) (manyW n k)
        rw [ideal_bind]
        refine congrArg (fun F => ideal F (manyW n k)) (funext fun r => ?_)
        rcases r with _ | xs <;> rfl
    rw [hstep, ← expect_ext3M_eq_ideal _ n 0 [] (fun _ _ => rfl)]
    have hdraw := expect_ext3M_le GoldilocksExt3.toModel
      PinnedWalk.goldilocksExt3_toModel_injective card_fp3Model_real fx hf0
      (fun r => match r.map Prod.fst with
        | none => 1 | some e => fx (GoldilocksExt3.toModel e))
      (fun _ _ => rfl) le_rfl n 0 [] (fun _ _ => rfl)
    refine hdraw.trans ?_
    have hih : avg fx ≤ avg (fun x => avgList k fun xs => h' (x :: xs)) + 3 * k * rejectProb n :=
      (avg_mono fun x => ideal_manyW_le n k (fun xs => h' (x :: xs)) (fun _ => h0 _)
        (fun _ => h1 _)).trans (by rw [avg_add, avg_const])
    rw [avgList_succ]
    push_cast
    linarith

end IdealMany

/-! ## Averages over the words of a digest -/

section DigestAvg

theorem avg_const_mul' {R : Type*} [Fintype R] (c : ℝ) (f : R → ℝ) :
    avg (fun r => c * f r) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

/-- **The first word of a uniform digest is independent of its other three**: the average of a
function of the first word times the ideal expectation given the other three is the product of
the averages. -/
theorem avg_word0_mul_idealW {α : Type} (φ : UInt64 → ℝ) (F : α → ℝ) (p : WordProg α) :
    avg (fun d : Digest => φ (readWords d 0) * idealW F p (wordsFrom d 1)) =
      avg φ * ideal F p := by
  have h := avg_equiv digestWords
    (fun v : Fin 4 → UInt64 => φ (v 0) * idealW F p ((List.ofFn v).drop 1))
  simp only [digestWords_apply] at h
  rw [show (fun d : Digest => φ (readWords d 0) * idealW F p (wordsFrom d 1)) =
    fun d => φ (readWords d 0) * idealW F p ((List.ofFn (readWords d)).drop 1) from rfl, h,
    avg_fin_succ]
  have h2 : ∀ (y : UInt64) (ω : Fin 3 → UInt64),
      φ ((Fin.cons y ω : Fin 4 → UInt64) 0) *
        idealW F p ((List.ofFn (Fin.cons y ω : Fin 4 → UInt64)).drop 1) =
      φ y * idealW F p (List.ofFn ω) := fun y ω => by
    rw [List.ofFn_succ]
    rfl
  simp only [h2, avg_const_mul', avg_idealW_ofFn]
  rw [show (fun y => φ y * ideal F p) = fun y => ideal F p * φ y from
    funext fun _ => mul_comm _ _, avg_const_mul', mul_comm]

theorem avg_word0 (φ : UInt64 → ℝ) : avg (fun d : Digest => φ (readWords d 0)) = avg φ := by
  have h := avg_word0_mul_idealW φ (fun _ : Unit => (1 : ℝ)) (.done ())
  simp only [idealW, ideal, mul_one] at h
  exact h

theorem ind_mem_le_sum {β : Type} (y : β) :
    ∀ L : List β, ind (y ∈ L) ≤ (L.map fun z => ind (y = z)).sum
  | [] => by
    rw [ind_of_not (p := y ∈ ([] : List β)) (by simp)]
    simp
  | z :: L => by
    simp only [List.mem_cons, List.map_cons, List.sum_cons]
    exact (ind_or_le _ _).trans (add_le_add le_rfl (ind_mem_le_sum y L))

theorem avg_ind_key_mem_le (sep : DomainSep) (L : List DomainSep.KeyedInput) :
    avg (fun d : Digest => ind (sep.transcriptInput d.toBytes ∈ L)) ≤ L.length / 2 ^ 256 := by
  refine (avg_mono fun d => ind_mem_le_sum _ L).trans ?_
  rw [avg_listSum]
  refine (listSum_le L _ fun z _ => avg_ind_eq_le sep z).trans (le_of_eq ?_)
  ring

end DigestAvg

/-! ## The extension draw after the proof-of-work check -/

section Pow

open Cryptix.CertiFRI.Zk.HidingProver

variable (sep : DomainSep) (bits : ℕ) (s : ChallengerState)

/-- The state after observing the candidate witness `w`. -/
def powState (w : ℕ) : ChallengerState := s.observe3 (.base (Goldilocks.ofNat w))

/-- The transcript query after observing candidate `w`. -/
def powKey (w : ℕ) : DomainSep.KeyedInput := sep.transcriptInput (powState s w).input

/-- The check of a witness `W`, then the extension draw from the state it leaves. -/
def powK (W : Goldilocks) : OracleComp ByteAns (GoldilocksExt3 × ChallengerState) :=
  (checkWitnessO sep s bits W).bind fun c => sampleExt3O sep c.2

/-- The search from candidate `w` with `f` candidates left, then `powK` of its witness. -/
def powComp (f w : ℕ) : OracleComp ByteAns (GoldilocksExt3 × ChallengerState) :=
  (grindO sep bits f w s).bind fun g => powK sep bits s g.1

theorem sampleBitsO_powState (w : ℕ) :
    sampleBitsO sep (powState s w) bits =
      .queryBind (powKey sep s w)
        fun d => .pure ((readWords d 0).toNat % 2 ^ bits, wordsState d 1) := by
  unfold sampleBitsO
  rw [sampleBytesO_eight_of_nil sep (show (powState s w).output = [] from rfl)]
  rfl

theorem powK_eq (hs : s.exhausted = false) (hb : bits ≠ 0) (w : ℕ) :
    powK sep bits s (Goldilocks.ofNat w) =
      .queryBind (powKey sep s w)
        fun d => sampleExt3O sep (wordsState d 1) := by
  unfold powK checkWitnessO
  rw [ite_eq_right (by simp [hs]), ite_eq_right hb]
  show ((sampleBitsO sep (powState s w) bits).bind _).bind _ = _
  rw [sampleBitsO_powState]
  rfl

theorem powComp_succ (f w : ℕ) :
    powComp sep bits s (f + 1) w = .queryBind (powKey sep s w)
      fun d => if (readWords d 0).toNat % 2 ^ bits = 0 then powK sep bits s (Goldilocks.ofNat w)
        else powComp sep bits s f (w + 1) := by
  unfold powComp
  show ((sampleBitsO sep (powState s w) bits).bind _).bind _ = _
  rw [sampleBitsO_powState]
  simp only [OracleComp.queryBind_bind, OracleComp.pure_bind]
  refine congrArg _ (funext fun d => ?_)
  split <;> rfl

end Pow

section PowLaw

open Cryptix.CertiFRI.Zk.HidingProver

variable (sep : DomainSep) (bits fuel : ℕ) (s : ChallengerState) (g : Option GoldilocksExt3 → ℝ)

/-- The test of an extension draw: `g` of the value, `g none` on an exhausted state. -/
def drawTest (r : GoldilocksExt3 × ChallengerState) (_ : Log ByteAns) : ℝ :=
  if r.2.exhausted then g none else g (some r.1)

/-- The number of words three base draws at the shipped fuel read. -/
abbrev N3 : ℕ := 3 * ChallengerState.rejectionFuel

theorem draw_le (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) (d : Digest) (l : Log ByteAns)
    (hd : l.dlookup (sep.transcriptInput d.toBytes) = none) :
    expect (drawTest g) (sampleExt3O sep (wordsState d 1)) l ≤
      idealW g (ext3W ChallengerState.rejectionFuel) (wordsFrom d 1) +
        N3 * (l.length + N3) / 2 ^ 256 := by
  rw [show drawTest g = fun r _ => if r.2.exhausted then g none else g (some r.1) from rfl,
    expect_sampleExt3O_eq_run sep g (wordsState d 1) l rfl]
  have hR : (ext3W ChallengerState.rejectionFuel).Reads N3 :=
    (ext3W_reads _).mono (le_of_eq (by unfold N3; ring))
  exact (run_close sep g hg0 hg1 _ N3 hR).2 d 1 l le_rfl (by norm_num) hd

end PowLaw

section PowMain

open Cryptix.CertiFRI.Zk.HidingProver

variable (sep : DomainSep) (bits fuel : ℕ) (s : ChallengerState) (g : Option GoldilocksExt3 → ℝ)

/-- The queries of the log `l₀` and of the candidates `0, …, fuel`. -/
def powKeys (l₀ : Log ByteAns) : List DomainSep.KeyedInput :=
  l₀.keys ++ (List.range (fuel + 1)).map (powKey sep s)

/-- The probability that a uniform first word passes the check. -/
noncomputable def passProb : ℝ := avg fun w : UInt64 => ind (w.toNat % 2 ^ bits = 0)

/-- The ideal expectation of a draw. -/
noncomputable def powIb : ℝ := ideal g (ext3W ChallengerState.rejectionFuel)

/-- The ideal expectation of a draw from the last three words of `d`. -/
noncomputable def powJ (d : Digest) : ℝ :=
  idealW g (ext3W ChallengerState.rejectionFuel) (wordsFrom d 1)

/-- The coupling error of a draw with a log of at most `L` entries. -/
noncomputable def powEB (L : ℕ) : ℝ := N3 * (L + N3) / 2 ^ 256

/-- The probability that a uniform digest's next query is one of `K`. -/
noncomputable def powEbad (K : List DomainSep.KeyedInput) : ℝ := K.length / 2 ^ 256

/-- The bound of the search with `f` candidates left and first digest `d₀`. -/
noncomputable def powBound (K : List DomainSep.KeyedInput) (L f : ℕ) (d₀ : Digest) : ℝ :=
  (1 - (1 - passProb bits) ^ f) * powIb g +
    (1 - passProb bits) ^ f * (powJ g d₀ + ind (sep.transcriptInput d₀.toBytes ∈ K)) +
    powEB L + f * powEbad K

theorem avg_word0_mul_powJ (φ : UInt64 → ℝ) :
    avg (fun d : Digest => φ (readWords d 0) * powJ g d) = avg φ * powIb g :=
  avg_word0_mul_idealW φ g _

theorem passProb_nonneg : 0 ≤ passProb bits := le_avg_of_le fun _ => ind_nonneg _

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num

theorem passProb_le_one : passProb bits ≤ 1 := avg_le_of_le fun _ => ind_le_one _

theorem avg_one_sub {R : Type*} [Fintype R] [Nonempty R] (φ : R → ℝ) :
    avg (fun r => 1 - φ r) = 1 - avg φ := by
  unfold avg
  rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem drawTest_le_one (hg1 : ∀ y, g y ≤ 1) (r : GoldilocksExt3 × ChallengerState)
    (l : Log ByteAns) : drawTest g r l ≤ 1 := by
  unfold drawTest
  split <;> exact hg1 _

set_option maxRecDepth 8000 in
/-- The draw from the last three words of a digest, against a log whose queries are among `K`. -/
theorem powDraw_le (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) (K : List DomainSep.KeyedInput)
    (L : ℕ) (d : Digest) (l' : Log ByteAns) (hK : ∀ x ∈ l'.keys, x ∈ K) (hlen : l'.length ≤ L) :
    expect (drawTest g) (sampleExt3O sep (wordsState d 1)) l' ≤
      powJ g d + powEB L + ind (sep.transcriptInput d.toBytes ∈ K) := by
  have hJ0 : 0 ≤ powJ g d := idealW_nonneg hg0 _ _
  have heB : 0 ≤ powEB L := by unfold powEB; positivity
  by_cases hbad : sep.transcriptInput d.toBytes ∈ K
  · rw [ind_eq_one hbad]
    have := expect_le_one_of (drawTest_le_one g hg1) (sampleExt3O sep (wordsState d 1)) l'
    linarith
  · rw [ind_of_not hbad, add_zero]
    have hfresh : l'.dlookup (sep.transcriptInput d.toBytes) = none :=
      List.dlookup_eq_none.mpr fun h => hbad (hK _ h)
    refine (draw_le sep g hg0 hg1 d l' hfresh).trans (add_le_add le_rfl ?_)
    unfold powEB
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (l'.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlen
    have : (0 : ℝ) ≤ (N3 : ℕ) := Nat.cast_nonneg _
    nlinarith

theorem avg_pass_mul (c : ℝ) :
    avg (fun d : Digest => ind ((readWords d 0).toNat % 2 ^ bits = 0) * c) =
      passProb bits * c := by
  rw [avg_word0 (fun w => ind (w.toNat % 2 ^ bits = 0) * c)]
  rw [show (fun w : UInt64 => ind (w.toNat % 2 ^ bits = 0) * c) =
    fun w => c * ind (w.toNat % 2 ^ bits = 0) from funext fun _ => mul_comm _ _,
    avg_const_mul', mul_comm]
  rfl

theorem avg_fail_mul (c : ℝ) :
    avg (fun d : Digest => (1 - ind ((readWords d 0).toNat % 2 ^ bits = 0)) * c) =
      (1 - passProb bits) * c := by
  rw [avg_word0 (fun w => (1 - ind (w.toNat % 2 ^ bits = 0)) * c)]
  rw [show (fun w : UInt64 => (1 - ind (w.toNat % 2 ^ bits = 0)) * c) =
    fun w => c * (1 - ind (w.toNat % 2 ^ bits = 0)) from funext fun _ => mul_comm _ _,
    avg_const_mul', avg_one_sub, mul_comm]
  rfl

set_option maxRecDepth 8000 in
/-- **The search from candidate `w ≥ 1` with `f` candidates left, then the draw**, with the first
candidate's digest `d₀` in the log: the fallback reads `d₀`. -/
theorem powComp_le (hs : s.exhausted = false) (hb : bits ≠ 0) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∀ y, g y ≤ 1)
    (hdist : ∀ v v', v ≤ fuel → v' ≤ fuel → powKey sep s v = powKey sep s v' → v = v')
    (l₀ : Log ByteAns) (d₀ : Digest) :
    ∀ (f w : ℕ) (l : Log ByteAns), 1 ≤ w → w + f ≤ fuel →
      l.dlookup (powKey sep s 0) = some d₀ →
      (∀ v, w ≤ v → v < w + f → l.dlookup (powKey sep s v) = none) →
      (∀ x ∈ l.keys, x ∈ powKeys sep fuel s l₀) → l.length + f ≤ l₀.length + fuel + 1 →
      expect (drawTest g) (powComp sep bits s f w) l ≤
        powBound sep bits g (powKeys sep fuel s l₀) (l₀.length + fuel + 1) f d₀ := by
  intro f
  induction f with
  | zero =>
    intro w l _ _ hl0 _ hK hlen
    show expect _ (powK sep bits s (Goldilocks.ofNat 0)) l ≤ _
    rw [powK_eq sep bits s hs hb 0, expect_queryBind_of_lookup hl0]
    have := powDraw_le sep g hg0 hg1 (powKeys sep fuel s l₀) (l₀.length + fuel + 1) d₀ l hK
      (by omega)
    unfold powBound
    rw [pow_zero]
    push_cast
    linarith
  | succ f ih =>
    intro w l hw hwf hl0 hfr hK hlen
    have hfw : l.dlookup (powKey sep s w) = none := hfr w le_rfl (by omega)
    rw [powComp_succ, expect_queryBind_of_fresh hfw]
    change avg (fun d : Digest => expect (drawTest g) (if (readWords d 0).toNat % 2 ^ bits = 0
      then powK sep bits s (Goldilocks.ofNat w) else powComp sep bits s f (w + 1))
        (l ++ [(⟨powKey sep s w, d⟩ : Sigma ByteAns)])) ≤ _
    have hpt : ∀ d : Digest, expect (drawTest g) (if (readWords d 0).toNat % 2 ^ bits = 0
        then powK sep bits s (Goldilocks.ofNat w) else powComp sep bits s f (w + 1))
          (l ++ [(⟨powKey sep s w, d⟩ : Sigma ByteAns)]) ≤
        ind ((readWords d 0).toNat % 2 ^ bits = 0) * powJ g d +
          ind ((readWords d 0).toNat % 2 ^ bits = 0) * powEB (l₀.length + fuel + 1) +
          ind (sep.transcriptInput d.toBytes ∈ powKeys sep fuel s l₀) +
          (1 - ind ((readWords d 0).toNat % 2 ^ bits = 0)) *
            powBound sep bits g (powKeys sep fuel s l₀) (l₀.length + fuel + 1) f d₀ := by
      intro d
      have hK' : ∀ x ∈ (l ++ [(⟨powKey sep s w, d⟩ : Sigma ByteAns)]).keys,
          x ∈ powKeys sep fuel s l₀ := by
        intro x hx
        simp only [List.keys_append, List.mem_append, List.keys_cons, List.keys_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | rfl
        · exact hK x hx
        · exact List.mem_append_right _
            (List.mem_map.mpr ⟨w, List.mem_range.mpr (by omega), rfl⟩)
      have hb0 := ind_nonneg (sep.transcriptInput d.toBytes ∈ powKeys sep fuel s l₀)
      by_cases hc : (readWords d 0).toNat % 2 ^ bits = 0
      · have hlk : (l ++ [(⟨powKey sep s w, d⟩ : Sigma ByteAns)]).dlookup (powKey sep s w) =
            some d := by
          rw [List.dlookup_append, hfw, Option.none_or]
          exact List.dlookup_cons_eq _ _ _
        rw [ite_eq_left hc, ind_eq_one hc, powK_eq sep bits s hs hb w,
          expect_queryBind_of_lookup hlk]
        have := powDraw_le sep g hg0 hg1 (powKeys sep fuel s l₀) (l₀.length + fuel + 1) d _ hK'
          (by simp only [List.length_append, List.length_singleton]; omega)
        linarith
      · rw [ite_eq_right hc, ind_of_not hc]
        have hl0' : (l ++ [(⟨powKey sep s w, d⟩ : Sigma ByteAns)]).dlookup (powKey sep s 0) =
            some d₀ := dlookup_of_prefix hl0 (List.prefix_append _ _)
        have hfr' : ∀ v, w + 1 ≤ v → v < w + 1 + f →
            (l ++ [(⟨powKey sep s w, d⟩ : Sigma ByteAns)]).dlookup (powKey sep s v) = none := by
          intro v hv1 hv2
          rw [List.dlookup_append, hfr v (by omega) (by omega), Option.none_or]
          exact List.dlookup_cons_ne [] _ fun h =>
            absurd (hdist v w (by omega) (by omega) h) (by omega)
        have := ih (w + 1) _ (by omega) (by omega) hl0' hfr' hK'
          (by simp only [List.length_append, List.length_singleton]; omega)
        linarith
    refine (avg_mono hpt).trans ?_
    rw [avg_add, avg_add, avg_add,
      avg_word0_mul_powJ g (fun w => ind (w.toNat % 2 ^ bits = 0)), avg_pass_mul,
      avg_fail_mul]
    have e3 := avg_ind_key_mem_le sep (powKeys sep fuel s l₀)
    have ha0 := passProb_nonneg bits
    have ha1 := passProb_le_one bits
    have hq0 : 0 ≤ 1 - passProb bits := by linarith
    have hqf : (1 - passProb bits) ^ f ≤ 1 := pow_le_one₀ hq0 (by linarith)
    have hqf0 : 0 ≤ (1 - passProb bits) ^ f := pow_nonneg hq0 f
    have hebad : 0 ≤ powEbad (powKeys sep fuel s l₀) :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hpass : (avg fun w : UInt64 => ind (w.toNat % 2 ^ bits = 0)) = passProb bits := rfl
    rw [hpass]
    change _ ≤ powEbad (powKeys sep fuel s l₀) at e3
    unfold powBound
    rw [pow_succ]
    push_cast
    have hf0 : (0 : ℝ) ≤ (f : ℝ) * powEbad (powKeys sep fuel s l₀) :=
      mul_nonneg (Nat.cast_nonneg _) hebad
    have hmul : (1 - passProb bits) * ((f : ℝ) * powEbad (powKeys sep fuel s l₀)) ≤
        (f : ℝ) * powEbad (powKeys sep fuel s l₀) :=
      mul_le_of_le_one_left hf0 (by linarith only [ha0])
    have hring : (passProb bits + (1 - passProb bits) * (1 - (1 - passProb bits) ^ f)) *
        powIb g + (1 - passProb bits) * (1 - passProb bits) ^ f * powIb g = powIb g := by ring
    linarith only [e3, hmul, hebad, hring]

set_option maxRecDepth 8000 in
/-- **The extension draw after the proof-of-work check**, at the shipped fuel, with candidate
queries that are pairwise distinct and fresh in the log. -/
theorem powExt3_le (hs : s.exhausted = false) (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1)
    (hdist : ∀ v v', v ≤ fuel → v' ≤ fuel → powKey sep s v = powKey sep s v' → v = v')
    (l₀ : Log ByteAns) (hfresh : ∀ w, w ≤ fuel → l₀.dlookup (powKey sep s w) = none)
    (hb : bits ≠ 0) :
    expect (drawTest g) (powComp sep bits s fuel 0) l₀ ≤
      powIb g + powEB (l₀.length + fuel + 1) +
        (fuel + 1) * powEbad (powKeys sep fuel s l₀) := by
  have ha0 := passProb_nonneg bits
  have ha1 := passProb_le_one bits
  have hq0 : 0 ≤ 1 - passProb bits := by linarith
  have hebad : 0 ≤ powEbad (powKeys sep fuel s l₀) :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have heB : 0 ≤ powEB (l₀.length + fuel + 1) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num)
  have hK0 : ∀ x ∈ l₀.keys, x ∈ powKeys sep fuel s l₀ := fun x hx => List.mem_append_left _ hx
  have hmem : ∀ w, w ≤ fuel → powKey sep s w ∈ powKeys sep fuel s l₀ := fun w hw =>
    List.mem_append_right _ (List.mem_map.mpr ⟨w, List.mem_range.mpr (by omega), rfl⟩)
  have hK' : ∀ d : Digest, ∀ x ∈ (l₀ ++ [(⟨powKey sep s 0, d⟩ : Sigma ByteAns)]).keys,
      x ∈ powKeys sep fuel s l₀ := by
    intro d x hx
    simp only [List.keys_append, List.mem_append, List.keys_cons, List.keys_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl
    · exact hK0 x hx
    · exact hmem 0 (Nat.zero_le _)
  have hlk : ∀ d : Digest,
      (l₀ ++ [(⟨powKey sep s 0, d⟩ : Sigma ByteAns)]).dlookup (powKey sep s 0) = some d := by
    intro d
    rw [List.dlookup_append, hfresh 0 (Nat.zero_le _), Option.none_or]
    exact List.dlookup_cons_eq _ _ _
  have e3 := avg_ind_key_mem_le sep (powKeys sep fuel s l₀)
  change _ ≤ powEbad (powKeys sep fuel s l₀) at e3
  rcases Nat.eq_zero_or_pos fuel with h0 | hpos
  · subst h0
    show expect _ (powK sep bits s (Goldilocks.ofNat 0)) l₀ ≤ _
    rw [powK_eq sep bits s hs hb 0, expect_queryBind_of_fresh (hfresh 0 le_rfl)]
    change avg (fun d : Digest => expect (drawTest g) (sampleExt3O sep (wordsState d 1))
      (l₀ ++ [(⟨powKey sep s 0, d⟩ : Sigma ByteAns)])) ≤ _
    have hpt : ∀ d : Digest, expect (drawTest g) (sampleExt3O sep (wordsState d 1))
        (l₀ ++ [(⟨powKey sep s 0, d⟩ : Sigma ByteAns)]) ≤
        1 * powJ g d + powEB (l₀.length + 0 + 1) +
          ind (sep.transcriptInput d.toBytes ∈ powKeys sep 0 s l₀) := fun d => by
      rw [one_mul]
      exact powDraw_le sep g hg0 hg1 _ _ d _ (hK' d)
        (by simp only [List.length_append, List.length_singleton]; omega)
    refine (avg_mono hpt).trans ?_
    rw [avg_add, avg_add, avg_const]
    have e1 := avg_word0_mul_idealW (fun _ => (1 : ℝ)) g (ext3W ChallengerState.rejectionFuel)
    rw [avg_const] at e1
    change avg (fun d : Digest => 1 * powJ g d) = 1 * powIb g at e1
    rw [e1]
    push_cast
    linarith
  · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [powComp_succ, expect_queryBind_of_fresh (hfresh 0 (Nat.zero_le _))]
    change avg (fun d : Digest => expect (drawTest g) (if (readWords d 0).toNat % 2 ^ bits = 0
      then powK sep bits s (Goldilocks.ofNat 0) else powComp sep bits s f (0 + 1))
        (l₀ ++ [(⟨powKey sep s 0, d⟩ : Sigma ByteAns)])) ≤ _
    have hpt : ∀ d : Digest, expect (drawTest g) (if (readWords d 0).toNat % 2 ^ bits = 0
        then powK sep bits s (Goldilocks.ofNat 0) else powComp sep bits s f (0 + 1))
          (l₀ ++ [(⟨powKey sep s 0, d⟩ : Sigma ByteAns)]) ≤
        (ind ((readWords d 0).toNat % 2 ^ bits = 0) +
            (1 - passProb bits) ^ f * (1 - ind ((readWords d 0).toNat % 2 ^ bits = 0))) *
          powJ g d + powEB (l₀.length + (f + 1) + 1) +
          (1 - ind ((readWords d 0).toNat % 2 ^ bits = 0)) *
            ((1 - (1 - passProb bits) ^ f) * powIb g + f * powEbad (powKeys sep (f + 1) s l₀)) +
          ind (sep.transcriptInput d.toBytes ∈ powKeys sep (f + 1) s l₀) := by
      intro d
      have hb0 := ind_nonneg (sep.transcriptInput d.toBytes ∈ powKeys sep (f + 1) s l₀)
      have hb1 := ind_le_one (sep.transcriptInput d.toBytes ∈ powKeys sep (f + 1) s l₀)
      have hJ0 : 0 ≤ powJ g d := idealW_nonneg hg0 _ _
      have hqf : (1 - passProb bits) ^ f ≤ 1 := pow_le_one₀ hq0 (by linarith)
      have hqf0 : 0 ≤ (1 - passProb bits) ^ f := pow_nonneg hq0 f
      by_cases hc : (readWords d 0).toNat % 2 ^ bits = 0
      · rw [ite_eq_left hc, ind_eq_one hc, powK_eq sep bits s hs hb 0,
          expect_queryBind_of_lookup (hlk d)]
        have := powDraw_le sep g hg0 hg1 _ (l₀.length + (f + 1) + 1) d _ (hK' d)
          (by simp only [List.length_append, List.length_singleton]; omega)
        simp only [sub_self, mul_zero, add_zero, zero_mul, one_mul]
        exact this
      · rw [ite_eq_right hc, ind_of_not hc]
        have hfr' : ∀ v, 1 ≤ v → v < 1 + f →
            (l₀ ++ [(⟨powKey sep s 0, d⟩ : Sigma ByteAns)]).dlookup (powKey sep s v) = none := by
          intro v hv1 hv2
          rw [List.dlookup_append, hfresh v (by omega), Option.none_or]
          exact List.dlookup_cons_ne [] _ fun h =>
            absurd (hdist v 0 (by omega) (by omega) h) (by omega)
        have := powComp_le sep bits (f + 1) s g hs hb hg0 hg1 hdist l₀ d f 1 _ le_rfl
          (by omega) (hlk d) hfr' (hK' d)
          (by simp only [List.length_append, List.length_singleton]; omega)
        unfold powBound at this
        have hmul : (1 - passProb bits) ^ f * ind (sep.transcriptInput d.toBytes ∈ powKeys sep (f + 1) s l₀) ≤
            ind (sep.transcriptInput d.toBytes ∈ powKeys sep (f + 1) s l₀) :=
          mul_le_of_le_one_left hb0 hqf
        have hrew : (0 + (1 - passProb bits) ^ f * (1 - 0)) * powJ g d +
            powEB (List.length l₀ + (f + 1) + 1) +
            (1 - 0) * ((1 - (1 - passProb bits) ^ f) * powIb g + ↑f * powEbad (powKeys sep (f + 1) s l₀)) +
            ind (sep.transcriptInput d.toBytes ∈ powKeys sep (f + 1) s l₀) =
          (1 - (1 - passProb bits) ^ f) * powIb g + (1 - passProb bits) ^ f * powJ g d +
            powEB (List.length l₀ + (f + 1) + 1) + ↑f * powEbad (powKeys sep (f + 1) s l₀) +
            ind (sep.transcriptInput d.toBytes ∈ powKeys sep (f + 1) s l₀) := by ring
        have hrew2 : (1 - (1 - passProb bits) ^ f) * powIb g +
            (1 - passProb bits) ^ f * (powJ g d + ind (sep.transcriptInput d.toBytes ∈ powKeys sep (f + 1) s l₀)) +
            powEB (List.length l₀ + (f + 1) + 1) + ↑f * powEbad (powKeys sep (f + 1) s l₀) =
          (1 - (1 - passProb bits) ^ f) * powIb g + (1 - passProb bits) ^ f * powJ g d +
            powEB (List.length l₀ + (f + 1) + 1) + ↑f * powEbad (powKeys sep (f + 1) s l₀) +
            (1 - passProb bits) ^ f * ind (sep.transcriptInput d.toBytes ∈ powKeys sep (f + 1) s l₀) := by ring
        exact this.trans (by linarith only [hmul, hrew, hrew2])
    refine (avg_mono hpt).trans ?_
    rw [avg_add, avg_add, avg_add,
      avg_word0_mul_powJ g (fun w => ind (w.toNat % 2 ^ bits = 0) +
        (1 - passProb bits) ^ f * (1 - ind (w.toNat % 2 ^ bits = 0))), avg_const,
      avg_fail_mul]
    have hpass : (avg fun w : UInt64 => ind (w.toNat % 2 ^ bits = 0) +
        (1 - passProb bits) ^ f * (1 - ind (w.toNat % 2 ^ bits = 0))) =
        passProb bits + (1 - passProb bits) ^ f * (1 - passProb bits) := by
      rw [avg_add, avg_const_mul', avg_one_sub]
      rfl
    rw [hpass]
    unfold powIb
    push_cast
    have hf0 : (0 : ℝ) ≤ (f : ℝ) * powEbad (powKeys sep (f + 1) s l₀) :=
      mul_nonneg (Nat.cast_nonneg _) hebad
    have hmul : (1 - passProb bits) * ((f : ℝ) * powEbad (powKeys sep (f + 1) s l₀)) ≤
        (f : ℝ) * powEbad (powKeys sep (f + 1) s l₀) :=
      mul_le_of_le_one_left hf0 (by linarith only [ha0])
    have hring : (passProb bits + (1 - passProb bits) ^ f * (1 - passProb bits)) *
        ideal g (ext3W ChallengerState.rejectionFuel) +
        (1 - passProb bits) * ((1 - (1 - passProb bits) ^ f) * ideal g (ext3W ChallengerState.rejectionFuel)) =
        ideal g (ext3W ChallengerState.rejectionFuel) := by ring
    linarith only [e3, hmul, hebad, hring]

end PowMain
/-! ## The law of many byte extension draws -/

section ManyLaw

open Cryptix.CertiFRI.Zk.HidingProver

/-- **`k` byte extension draws from a state that hashes next with a fresh query**, read in
`Fp3Model`, are uniform up to the failure term `3 k · rejectProb 256` and the coupling term
`N (m + N) / 2^256`, `N = k · 3 · 256`, for a log of `m` entries. -/
theorem sampleExtManyO_le (sep : DomainSep) (k : ℕ) (h' : List Fp3Model → ℝ)
    (h0 : ∀ xs, 0 ≤ h' xs) (h1 : ∀ xs, h' xs ≤ 1) (s : ChallengerState) (l : Log ByteAns)
    (hout : s.output = []) (hex : s.exhausted = false)
    (hx : l.dlookup (sep.transcriptInput s.input) = none) :
    expect (fun r _ => if r.2.exhausted then 1 else h' (r.1.map GoldilocksExt3.toModel))
        (sampleExtManyO sep k s) l ≤
      avgList k h' + 3 * k * rejectProb ChallengerState.rejectionFuel +
        (k * N3 : ℕ) * (l.length + (k * N3 : ℕ)) / 2 ^ 256 := by
  rw [expect_sampleExtManyO_test sep 1 k (fun xs _ _ => h' (xs.map GoldilocksExt3.toModel))
    s l hex]
  have hH0 : ∀ r : Option (List GoldilocksExt3),
      0 ≤ (match r with | none => 1 | some xs => h' (xs.map GoldilocksExt3.toModel)) :=
    fun r => by rcases r with _ | xs <;> simp [h0]
  have hH1 : ∀ r : Option (List GoldilocksExt3),
      (match r with | none => 1 | some xs => h' (xs.map GoldilocksExt3.toModel)) ≤ (1 : ℝ) :=
    fun r => by rcases r with _ | xs <;> simp [h1]
  have hR : (manyW ChallengerState.rejectionFuel k).Reads (k * N3) :=
    (manyW_reads _ k).mono (le_of_eq (by unfold N3; ring))
  have hc := (run_close sep _ hH0 hH1 _ _ hR).1 s l hout hx
  have hi := ideal_manyW_le ChallengerState.rejectionFuel k h' h0 h1
  push_cast at hc ⊢
  linarith

end ManyLaw
/-! ## `PowExt3Close` -/

section PowClose

open Cryptix.CertiFRI.Zk.HidingProver

/-- **`PowExt3Close` holds** at the coupling error `powEB (m + fuel + 1)` plus `fuel + 1` times
the probability `(m + fuel + 1) / 2^256` that a digest's next query is already a key, when the
candidate witnesses `0, …, fuel` have pairwise distinct bytes. -/
theorem powExt3Close (sep : DomainSep) (bits fuel : ℕ)
    (hdist : ∀ v v', v ≤ fuel → v' ≤ fuel →
      (Goldilocks.ofNat v).pushBytes ByteArray.empty =
        (Goldilocks.ofNat v').pushBytes ByteArray.empty → v = v') :
    Zk.WholeProof.PowExt3Close sep bits fuel
      (fun m => powEB (m + fuel + 1) + (fuel + 1) * (((m + (fuel + 1) : ℕ) : ℝ) / 2 ^ 256)) := by
  intro s l hout hex h0 hW g hg0 hg1
  rw [expect_ext3M_eq_ideal g _ 0 [] (fun _ _ => rfl)]
  have hextra : (0 : ℝ) ≤ (fuel + 1) * (((l.length + (fuel + 1) : ℕ) : ℝ) / 2 ^ 256) := by
    positivity
  by_cases hb : bits = 0
  · subst hb
    have hp : powO sep 0 fuel s = .pure (Goldilocks.ofNat 0, s) := by
      unfold powO
      exact ite_eq_left (Or.inl rfl)
    have hcw : checkWitnessO sep s 0 (Goldilocks.ofNat 0) = .pure (true, s) := by
      unfold checkWitnessO
      rw [ite_eq_right (by simp [hex]), ite_eq_left rfl]
    have hc : (powCheckO sep 0 fuel s).bind (fun pw => sampleExt3O sep pw.2.2) =
        sampleExt3O sep s := by
      unfold powCheckO
      rw [hp, pure_bind, hcw]
      rfl
    rw [hc, expect_sampleExt3O_eq_run sep g s l hex]
    have hR : (ext3W ChallengerState.rejectionFuel).Reads N3 :=
      (ext3W_reads _).mono (le_of_eq (by unfold N3; ring))
    have h1 := (run_close sep g hg0 hg1 _ N3 hR).1 s l hout (h0 rfl)
    have h2 : (N3 : ℝ) * (l.length + N3) / 2 ^ 256 ≤ powEB (l.length + fuel + 1) := by
      unfold powEB
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (0 : ℝ) ≤ (N3 : ℕ) := Nat.cast_nonneg _
      push_cast
      nlinarith
    linarith
  · have hc : (powCheckO sep bits fuel s).bind (fun pw => sampleExt3O sep pw.2.2) =
        powComp sep bits s fuel 0 := by
      unfold powCheckO powO powComp powK
      rw [ite_eq_right (by simp [hb, hex])]
      simp only [OracleComp.bind_assoc, OracleComp.pure_bind]
    rw [hc]
    have hd : ∀ v v', v ≤ fuel → v' ≤ fuel → powKey sep s v = powKey sep s v' → v = v' := by
      intro v v' hv hv' h
      apply hdist v v' hv hv'
      have hp := congrArg DomainSep.KeyedInput.payload h
      change s.input ++ (Goldilocks.ofNat v).pushBytes ByteArray.empty =
        s.input ++ (Goldilocks.ofNat v').pushBytes ByteArray.empty at hp
      have := congrArg bl hp
      rw [bl_append, bl_append] at this
      exact bl_injective (List.append_cancel_left this)
    have h1 := powExt3_le sep bits fuel s g hex hg0 hg1 hd l
      (fun w hw => hW (Nat.pos_of_ne_zero hb) w hw) hb
    have hlen : ((powKeys sep fuel s l).length : ℝ) = ((l.length + (fuel + 1) : ℕ) : ℝ) := by
      simp [powKeys, List.keys]
    unfold powEbad at h1
    rw [hlen] at h1
    unfold drawTest powIb at h1
    refine h1.trans (le_of_eq ?_)
    show _ = _ + (powEB (l.length + fuel + 1) +
      (fuel + 1) * (((l.length + (fuel + 1) : ℕ) : ℝ) / 2 ^ 256))
    ring

end PowClose

end Cryptix.CertiFRI.P3.ByteZk
