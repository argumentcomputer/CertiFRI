import CryptixProofs.CertiFRI.P3.ByteZkBad
import CryptixProofs.CertiFRI.P3.DigestWords

/-!
# The byte challenger draws like rejection sampling over uniform words

`P3/ByteZkBad.lean` states the per-draw laws `BaseDrawClose` and `Ext3DrawClose`: one draw of the
byte challenger from a state that hashes next, with a fresh transcript query, is close to
rejection sampling over fresh uniform words. This file proves both.

## Word programs

A `WordProg α` reads machine words one at a time and returns an `α`. `WordProg.run sep p s` runs
it on the byte challenger (each word is `sampleBytesO sep 8 0 0`), `WordProg.ideal F p` is the
expectation of `F` when the words are independent and uniform, and `WordProg.idealW F p ws` the
same when the first words are `ws`. Rejection sampling of a base element is `rejW n`, of an
extension element `ext3W n`.

* `sampleBaseWithO_eq_run`, `sampleExt3O_eq_run`: the byte challenger's draws are these programs
  (in expectation, from a state that is not exhausted).
* `expect_rejectM_eq_ideal`, `expect_ext3M_eq_ideal`: rejection sampling over a fresh word stream
  (`ChallengerUniform.rejectM`, `ext3M`) has the expectation `ideal`.

## The coupling

A hash with a fresh query and a uniform digest `d` gives the four words `readWords d`
(`DigestWords`), a bijection onto `Fin 4 → UInt64`, so averaging over `d` averages the next four
words (`avg_idealW_readWords`). The next hash queries `d`'s bytes; it is not fresh only if that
query is a key of the log, which for a uniform `d` has probability at most `(m + 1) / 2^256` for
a log of `m` entries (`avg_not_fresh_le`). `run_close`: a program of at most `N` reads, run from
a state that hashes next with a fresh query and a log of `m` entries, has expectation at most
`ideal + N · (m + N) / 2^256`.

## Results

* `baseDrawClose`: `BaseDrawClose sep n (fun m => n * (m + n) / 2 ^ 256)`.
* `ext3DrawClose`: `Ext3DrawClose sep rejectionFuel (fun m => N * (m + N) / 2 ^ 256)` with
  `N = 3 · rejectionFuel`.
-/

namespace Cryptix.CertiFRI.P3.ByteZk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open ByteOracle DecodeZk ChallengerUniform DigestWords

attribute [local irreducible] Digest.toBytes

/-! ## Word programs -/

/-- A program that reads machine words one at a time and returns an `α`. -/
inductive WordProg (α : Type) where
  | done (a : α)
  | read (k : UInt64 → WordProg α)

namespace WordProg

variable {α β : Type}

/-- Run `p`, then `f` on its result. -/
def bind : WordProg α → (α → WordProg β) → WordProg β
  | done a, f => f a
  | read k, f => read fun w => bind (k w) f

/-- The program on the byte challenger: each word is eight sampled bytes. -/
def run (sep : DomainSep) : WordProg α → ChallengerState →
    OracleComp ByteAns (α × ChallengerState)
  | done a, s => .pure (a, s)
  | read k, s => (sampleBytesO sep 8 0 0 s).bind fun q => run sep (k q.1) q.2

/-- The expectation of `F` at the result for independent uniform words. -/
noncomputable def ideal (F : α → ℝ) : WordProg α → ℝ
  | done a => F a
  | read k => avg fun w : UInt64 => ideal F (k w)

/-- The expectation of `F` at the result when the first words are `ws`, the others uniform. -/
noncomputable def idealW (F : α → ℝ) : WordProg α → List UInt64 → ℝ
  | done a, _ => F a
  | read k, [] => ideal F (read k)
  | read k, w :: ws => idealW F (k w) ws

/-- The program reads at most `n` words. -/
def Reads : WordProg α → ℕ → Prop
  | done _, _ => True
  | read _, 0 => False
  | read k, n + 1 => ∀ w, Reads (k w) n

theorem idealW_nil (F : α → ℝ) (p : WordProg α) : idealW F p [] = ideal F p := by
  cases p <;> rfl

theorem ideal_nonneg {F : α → ℝ} (hF : ∀ a, 0 ≤ F a) : ∀ p : WordProg α, 0 ≤ ideal F p
  | done a => hF a
  | read k => le_avg_of_le fun w => ideal_nonneg hF (k w)

theorem idealW_nonneg {F : α → ℝ} (hF : ∀ a, 0 ≤ F a) :
    ∀ (p : WordProg α) (ws : List UInt64), 0 ≤ idealW F p ws
  | done a, _ => hF a
  | read k, [] => ideal_nonneg hF (read k)
  | read k, w :: ws => idealW_nonneg hF (k w) ws

theorem Reads.mono : ∀ {p : WordProg α} {n m : ℕ}, p.Reads n → n ≤ m → p.Reads m
  | done _, _, _, _, _ => trivial
  | read _, 0, _, h, _ => (h : False).elim
  | read k, n + 1, m + 1, h, hnm => fun w => Reads.mono (h w) (by omega)
  | read _, _ + 1, 0, _, hnm => absurd hnm (by omega)

theorem Reads.bind {p : WordProg α} {f : α → WordProg β} {n m : ℕ} (hp : p.Reads n)
    (hf : ∀ a, (f a).Reads m) : (p.bind f).Reads (n + m) := by
  induction p generalizing n with
  | done a => exact (hf a).mono (by omega)
  | read k ih =>
    cases n with
    | zero => exact (hp : False).elim
    | succ n =>
      rw [Nat.add_right_comm]
      exact fun w => ih w (hp w)

theorem ideal_bind (F : β → ℝ) (f : α → WordProg β) :
    ∀ p : WordProg α, ideal F (p.bind f) = ideal (fun a => ideal F (f a)) p
  | done _ => rfl
  | read k => by
    show avg (fun w => ideal F ((k w).bind f)) = avg (fun w => ideal _ (k w))
    exact congrArg avg (funext fun w => ideal_bind F f (k w))

theorem run_bind (sep : DomainSep) (f : α → WordProg β) :
    ∀ (p : WordProg α) (s : ChallengerState),
      (p.bind f).run sep s = (p.run sep s).bind fun q => (f q.1).run sep q.2
  | done _, _ => rfl
  | read k, s => by
    show ((sampleBytesO sep 8 0 0 s).bind fun q => ((k q.1).bind f).run sep q.2) =
      ((sampleBytesO sep 8 0 0 s).bind fun q => (k q.1).run sep q.2).bind _
    rw [OracleComp.bind_assoc]
    exact congrArg _ (funext fun q => run_bind sep f (k q.1) q.2)

/-- **Averaging the given words.** For `m` uniform words, the expectation with those words first
is the expectation with uniform words. -/
theorem avg_idealW_ofFn (F : α → ℝ) :
    ∀ (m : ℕ) (p : WordProg α), avg (fun v : Fin m → UInt64 => idealW F p (List.ofFn v)) =
      ideal F p
  | 0, p => by
    simp only [List.ofFn_zero, idealW_nil]
    exact avg_const _
  | m + 1, p => by
    rw [avg_fin_succ]
    cases p with
    | done a =>
      simp only [idealW]
      rw [avg_const, avg_const]
      rfl
    | read k =>
      have h : ∀ (y : UInt64) (ω : Fin m → UInt64),
          idealW F (read k) (List.ofFn (Fin.cons y ω : Fin (m + 1) → UInt64)) =
            idealW F (k y) (List.ofFn ω) := fun y ω => by
        rw [List.ofFn_succ]
        rfl
      simp only [h, avg_idealW_ofFn F m]
      rfl

end WordProg

open WordProg

/-! ## The byte challenger reads words -/

section Bytes

variable (sep : DomainSep)

/-- Sampling bytes that are all in the output buffer makes no query. -/
theorem sampleBytesO_of_le (h : ByteArray → ByteArray) :
    ∀ (count : ℕ) (shift acc : UInt64) (s : ChallengerState), count ≤ s.output.length →
      sampleBytesO sep count shift acc s = .pure (ChallengerState.sampleBytes h count shift acc s)
  | 0, _, _, _, _ => rfl
  | count + 1, shift, acc, ⟨input, output, ex⟩, hlen => by
    cases output with
    | nil => exact absurd hlen (by simp)
    | cons b o =>
      show (sampleBytesO sep count (shift + 8) (acc ||| (b.toUInt64 <<< shift))
        ⟨input, o, ex⟩) = _
      rw [sampleBytesO_of_le h count _ _ _ (by simp at hlen ⊢; omega)]
      rfl

theorem sampleByte_output_length (d : Digest) {s : ChallengerState} (hs : s.output = []) :
    (ChallengerState.sampleByte (fun _ => d.toBytes) s).2.output.length = 31 := by
  have hL := sampleOrder_length d
  obtain ⟨input, output, ex⟩ := s
  subst hs
  unfold sampleOrder at hL
  simp only [ChallengerState.sampleByte]
  split
  · rename_i b rest heq
    rw [heq, List.length_cons] at hL
    simp only
    omega
  · rename_i heq
    rw [heq] at hL
    simp at hL

/-- **A word from a state that hashes next**: one query, whose answer `d` gives the first word of
`d` and the state with its three other words. -/
theorem sampleBytesO_eight_of_nil {s : ChallengerState} (hs : s.output = []) :
    sampleBytesO sep 8 0 0 s = .queryBind (sep.transcriptInput s.input)
      fun d => .pure (readWords d 0, wordsState d 1) := by
  obtain ⟨input, output, ex⟩ := s
  subst hs
  show ((sampleByteO sep ⟨input, [], ex⟩).bind fun p =>
    sampleBytesO sep 7 ((0 : UInt64) + 8) ((0 : UInt64) |||
      (p.1.toUInt64 <<< (0 : UInt64))) p.2) = _
  simp only [sampleByteO, queryBind_bind, pure_bind]
  refine congrArg _ (funext fun d => ?_)
  rw [sampleBytesO_of_le sep (fun _ => d.toBytes) 7 _ _ _
    (by rw [sampleByte_output_length d rfl]; norm_num)]
  rw [← sampleWord_of_hash (fun _ => d.toBytes) ⟨input, [], ex⟩ d rfl rfl]
  rfl

/-- **A word from the buffer of a digest**: no query. -/
theorem sampleBytesO_eight_wordsState (d : Digest) (k : Fin 4) (hk : 1 ≤ k.val) :
    sampleBytesO sep 8 0 0 (wordsState d k.val) =
      .pure (readWords d k, wordsState d (k.val + 1)) := by
  have hlen : 8 ≤ (wordsState d k.val).output.length := by
    have := sampleOrder_length d
    rw [sampleOrder] at this
    simp only [wordsState, List.length_drop, this]
    omega
  rw [sampleBytesO_of_le sep (fun _ => ByteArray.empty) 8 0 0 _ hlen,
    ← sampleWord_wordsState (fun _ => ByteArray.empty) d k hk]
  rfl

/-- Sampling bytes does not exhaust a state. -/
theorem exhausted_of_outcome_sampleBytesO :
    ∀ (count : ℕ) (shift acc : UInt64) (s : ChallengerState) (l l' : Log ByteAns)
      (q : UInt64 × ChallengerState), s.exhausted = false →
      Outcome (sampleBytesO sep count shift acc s) l q l' → q.2.exhausted = false
  | 0, _, _, _, _, _, _, hs, h => by
    obtain ⟨rfl, -⟩ := h
    exact hs
  | count + 1, shift, acc, ⟨input, output, ex⟩, l, l', q, hs, h => by
    obtain ⟨p, l₁, h₁, h₂⟩ := outcome_bind.mp h
    refine exhausted_of_outcome_sampleBytesO count _ _ p.2 l₁ l' q ?_ h₂
    cases output with
    | cons b o =>
      obtain ⟨rfl, -⟩ := h₁
      exact hs
    | nil =>
      simp only [sampleByteO] at h₁
      have key : ∀ d : Digest,
          (ChallengerState.sampleByte (fun _ => d.toBytes) ⟨input, [], ex⟩).2.exhausted =
            false := fun d => by
        simp only [ChallengerState.sampleByte]
        split <;> rfl
      cases hx : l.dlookup (sep.transcriptInput input) with
      | some y =>
        rw [outcome_queryBind_of_lookup hx] at h₁
        obtain ⟨rfl, -⟩ := h₁
        exact key y
      | none =>
        rw [outcome_queryBind_of_fresh hx] at h₁
        obtain ⟨y, rfl, -⟩ := h₁
        exact key y

theorem exhausted_of_outcome_run {α : Type} :
    ∀ (p : WordProg α) (s : ChallengerState) (l l' : Log ByteAns) (q : α × ChallengerState),
      s.exhausted = false → Outcome (p.run sep s) l q l' → q.2.exhausted = false
  | .done _, _, _, _, _, hs, h => by
    obtain ⟨rfl, -⟩ := h
    exact hs
  | .read k, s, l, l', q, hs, h => by
    obtain ⟨p, l₁, h₁, h₂⟩ := outcome_bind.mp h
    exact exhausted_of_outcome_run (k p.1) p.2 l₁ l' q
      (exhausted_of_outcome_sampleBytesO sep 8 0 0 s l l₁ p hs h₁) h₂

end Bytes

/-! ## Rejection sampling as word programs -/

section Programs

/-- Rejection sampling of a base element with fuel `n`. -/
def rejW : ℕ → WordProg (Option Goldilocks)
  | 0 => .done none
  | n + 1 => .read fun w =>
    match Goldilocks.ofCanonical? w with
    | some a => .done (some a)
    | none => rejW n

/-- Three rejection samples, the coordinates of an extension element. -/
def ext3W (n : ℕ) : WordProg (Option GoldilocksExt3) :=
  (rejW n).bind fun r₀ => match r₀ with
    | none => .done none
    | some c0 => (rejW n).bind fun r₁ => match r₁ with
      | none => .done none
      | some c1 => (rejW n).bind fun r₂ => match r₂ with
        | none => .done none
        | some c2 => .done (some ⟨c0, c1, c2⟩)

theorem rejW_reads : ∀ n, (rejW n).Reads n
  | 0 => trivial
  | n + 1 => fun w => by
    show (match Goldilocks.ofCanonical? w with
      | some a => WordProg.done (some a) | none => rejW n).Reads n
    split
    · trivial
    · exact rejW_reads n

theorem ext3W_reads (n : ℕ) : (ext3W n).Reads (n + (n + (n + 0))) := by
  refine (rejW_reads n).bind fun r₀ => ?_
  rcases r₀ with _ | c0
  · trivial
  refine (rejW_reads n).bind fun r₁ => ?_
  rcases r₁ with _ | c1
  · trivial
  refine (rejW_reads n).bind fun r₂ => ?_
  rcases r₂ with _ | c2 <;> trivial

/-- **Rejection sampling over a fresh word stream, followed by a continuation whose expectation
from every fresh log depends only on the sampled element, has the expectation of the program.** -/
theorem expect_rejectM_bind {β : Type} (F : β → Log WordAns → ℝ)
    (K : Option (Goldilocks × ℕ) → OracleComp WordAns β) (V : Option Goldilocks → ℝ)
    (hK : ∀ (r : Option Goldilocks) (j : ℕ) (l' : Log WordAns), FreshFrom j l' →
      expect F (K (r.map (·, j))) l' = V r) :
    ∀ (n i : ℕ) (l : Log WordAns), FreshFrom i l →
      expect F ((rejectM n i).bind K) l = ideal V (rejW n)
  | 0, i, l, hl => hK none i l hl
  | n + 1, i, l, hl => by
    show expect F (.queryBind i fun w => (match Goldilocks.ofCanonical? w with
      | some a => OracleComp.pure (some (a, i + 1)) | none => rejectM n (i + 1)).bind K) l = _
    rw [expect_queryBind_of_fresh (hl i le_rfl)]
    show _ = avg fun w => ideal V (match Goldilocks.ofCanonical? w with
      | some a => WordProg.done (some a) | none => rejW n)
    unfold avg
    refine congrArg (fun t => t / (Fintype.card UInt64 : ℝ)) (Finset.sum_congr rfl fun w _ => ?_)
    cases hc : Goldilocks.ofCanonical? w with
    | some a =>
      simp only [hc]
      exact hK (some a) (i + 1) _ (hl.append w)
    | none =>
      simp only [hc]
      exact expect_rejectM_bind F K V hK n (i + 1) _ (hl.append w)

theorem expect_rejectM_eq_ideal (g : Option Goldilocks → ℝ) (n i : ℕ) (l : Log WordAns)
    (hl : FreshFrom i l) :
    expect (fun r _ => g (r.map Prod.fst)) (rejectM n i) l = ideal g (rejW n) := by
  have h := expect_rejectM_bind (fun r _ => g (r.map Prod.fst)) OracleComp.pure g
    (fun r j l' _ => by rcases r <;> rfl) n i l hl
  rwa [bind_pure] at h

theorem expect_ext3M_eq_ideal (g : Option GoldilocksExt3 → ℝ) (n i : ℕ) (l : Log WordAns)
    (hl : FreshFrom i l) :
    expect (fun r _ => g (r.map Prod.fst)) (ext3M n i) l = ideal g (ext3W n) := by
  unfold ext3M ext3W
  rw [ideal_bind]
  refine expect_rejectM_bind _ _ _ (fun r₀ j₀ l₀ hl₀ => ?_) n i l hl
  rcases r₀ with _ | c0
  · rfl
  show expect _ ((rejectM n j₀).bind _) l₀ = ideal g ((rejW n).bind _)
  rw [ideal_bind]
  refine expect_rejectM_bind _ _ _ (fun r₁ j₁ l₁ hl₁ => ?_) n j₀ l₀ hl₀
  rcases r₁ with _ | c1
  · rfl
  show expect _ ((rejectM n j₁).bind _) l₁ = ideal g ((rejW n).bind _)
  rw [ideal_bind]
  refine expect_rejectM_bind _ _ _ (fun r₂ j₂ l₂ _ => ?_) n j₁ l₁ hl₁
  rcases r₂ with _ | c2 <;> rfl

/-- **The byte challenger's base draw is the program `rejW n`**, followed by any continuation, in
expectation from a state that is not exhausted. -/
theorem expect_sampleBaseWithO_bind (sep : DomainSep) {β : Type} (F : β → Log ByteAns → ℝ)
    (K : Option (Goldilocks × ChallengerState) → OracleComp ByteAns β) :
    ∀ (n : ℕ) (s : ChallengerState) (l : Log ByteAns), s.exhausted = false →
      expect F ((sampleBaseWithO sep n s).bind K) l =
        expect F (((rejW n).run sep s).bind fun q => K (q.1.map (·, q.2))) l
  | 0, _, _, _ => rfl
  | n + 1, s, l, hs => by
    have hL : sampleBaseWithO sep (n + 1) s = (sampleBytesO sep 8 0 0 s).bind fun p =>
        match Goldilocks.ofCanonical? p.1 with
        | some a => .pure (some (a, p.2))
        | none => sampleBaseWithO sep n p.2 := by
      simp only [sampleBaseWithO, hs, Bool.false_eq_true, ↓reduceIte]
      try rfl
    have hR : (rejW (n + 1)).run sep s = (sampleBytesO sep 8 0 0 s).bind fun p =>
        (match Goldilocks.ofCanonical? p.1 with
          | some a => WordProg.done (some a) | none => rejW n).run sep p.2 := rfl
    rw [hL, hR, OracleComp.bind_assoc, OracleComp.bind_assoc, expect_bind, expect_bind]
    refine expect_congr_of_outcome fun p l₁ hp => ?_
    have hp2 := exhausted_of_outcome_sampleBytesO sep 8 0 0 s l l₁ p hs hp
    cases hc : Goldilocks.ofCanonical? p.1 with
    | some a => rfl
    | none => exact expect_sampleBaseWithO_bind sep F K n p.2 l₁ hp2

theorem expect_sampleBaseWithO_eq_run (sep : DomainSep) (g : Option Goldilocks → ℝ) (n : ℕ)
    (s : ChallengerState) (l : Log ByteAns) (hs : s.exhausted = false) :
    expect (fun r _ => g (r.map Prod.fst)) (sampleBaseWithO sep n s) l =
      expect (fun q _ => g q.1) ((rejW n).run sep s) l := by
  have h := expect_sampleBaseWithO_bind sep (fun r _ => g (r.map Prod.fst)) OracleComp.pure n s l
    hs
  rw [bind_pure] at h
  rw [h, expect_bind]
  refine expect_congr_of_outcome fun q l' _ => ?_
  rcases q with ⟨_ | a, s'⟩ <;> rfl

/-- **The byte challenger's extension draw is the program `ext3W`**: a failed draw (read as
`none`) marks the state exhausted. -/
theorem expect_sampleExt3O_eq_run (sep : DomainSep) (g : Option GoldilocksExt3 → ℝ)
    (s : ChallengerState) (l : Log ByteAns) (hs : s.exhausted = false) :
    expect (fun r _ => if r.2.exhausted then g none else g (some r.1)) (sampleExt3O sep s) l =
      expect (fun q _ => g q.1) ((ext3W ChallengerState.rejectionFuel).run sep s) l := by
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
  show (if s₃.exhausted then g none else g (some ⟨c0, c1, c2⟩)) = g (some ⟨c0, c1, c2⟩)
  have h₃ : s₃.exhausted = false := h₂
  simp [h₃]

end Programs

/-! ## The coupling -/

section Coupling

variable (sep : DomainSep)

/-- The words of a digest after the first `k`. -/
def wordsFrom (d : Digest) (k : ℕ) : List UInt64 := (List.ofFn (readWords d)).drop k

theorem wordsFrom_succ (d : Digest) (k : Fin 4) :
    wordsFrom d k.val = readWords d k :: wordsFrom d (k.val + 1) := by
  unfold wordsFrom
  rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn]

theorem wordsFrom_four (d : Digest) : wordsFrom d 4 = [] := by
  unfold wordsFrom
  simp

theorem avg_idealW_readWords {α : Type} (F : α → ℝ) (p : WordProg α) :
    avg (fun d : Digest => idealW F p (wordsFrom d 0)) = ideal F p := by
  have h := avg_equiv digestWords (fun v : Fin 4 → UInt64 => idealW F p (List.ofFn v))
  simp only [digestWords_apply] at h
  rw [← avg_idealW_ofFn F 4 p, ← h]
  rfl

theorem ind_mem_keys_le (y : DomainSep.KeyedInput) :
    ∀ L : Log ByteAns, ind (y ∈ L.keys) ≤ (L.map fun e => ind (y = e.1)).sum
  | [] => by
    rw [ind_of_not (p := y ∈ ([] : Log ByteAns).keys) (by simp)]
    simp
  | e :: L => by
    simp only [List.keys_cons, List.mem_cons, List.map_cons, List.sum_cons]
    exact (ind_or_le _ _).trans (add_le_add le_rfl (ind_mem_keys_le y L))

theorem avg_ind_eq_le (y : DomainSep.KeyedInput) :
    avg (fun d : Digest => ind (sep.transcriptInput d.toBytes = y)) ≤ 1 / 2 ^ 256 := by
  classical
  by_cases h : ∃ d₀ : Digest, sep.transcriptInput d₀.toBytes = y
  · obtain ⟨d₀, hd₀⟩ := h
    have hpt : ∀ d : Digest, ind (sep.transcriptInput d.toBytes = y) ≤ if d = d₀ then 1 else 0 :=
      fun d => by
        unfold ind
        by_cases hd : sep.transcriptInput d.toBytes = y
        · have : d = d₀ := DomainSep.digest_toBytes_injective
            (congrArg DomainSep.KeyedInput.payload (hd.trans hd₀.symm))
          rw [ite_eq_left hd, ite_eq_left this]
        · rw [ite_eq_right hd]
          split_ifs <;> norm_num
    refine (avg_mono hpt).trans (le_of_eq ?_)
    rw [avg_indicator, Finset.filter_eq', ite_eq_left (Finset.mem_univ _), Finset.card_singleton,
      card_digest, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  · have h0 : ∀ d : Digest, ind (sep.transcriptInput d.toBytes = y) = 0 :=
      fun d => ind_of_not fun hd => h ⟨d, hd⟩
    rw [show (fun d : Digest => ind (sep.transcriptInput d.toBytes = y)) = fun _ => 0 from
      funext h0, avg_zero]
    positivity

/-- **The next hash is fresh except with probability `(m + 1) / 2^256`**: after a fresh query `x`
answered by a uniform digest `d`, the query on `d`'s bytes is a key of the log. -/
theorem avg_not_fresh_le (x : DomainSep.KeyedInput) (l : Log ByteAns) :
    avg (fun d : Digest => ind (¬ (l ++ [(⟨x, d⟩ : Sigma ByteAns)]).dlookup
      (sep.transcriptInput d.toBytes) = none))
      ≤ (l.length + 1) / 2 ^ 256 := by
  have hpt : ∀ d : Digest,
      ind (¬ (l ++ [(⟨x, d⟩ : Sigma ByteAns)]).dlookup (sep.transcriptInput d.toBytes) = none) ≤
        (l.map fun e => ind (sep.transcriptInput d.toBytes = e.1)).sum +
          ind (sep.transcriptInput d.toBytes = x) := fun d => by
    refine (ind_mono fun h => ?_).trans
      ((ind_mem_keys_le (sep.transcriptInput d.toBytes) (l ++ [(⟨x, d⟩ : Sigma ByteAns)])).trans
        (le_of_eq ?_))
    · exact List.dlookup_isSome.mp (Option.isSome_iff_ne_none.mpr h)
    · simp
  refine (avg_mono hpt).trans ?_
  rw [avg_add, avg_listSum]
  have h1 := listSum_le l (fun e => avg fun d : Digest => ind (sep.transcriptInput d.toBytes = e.1))
    (fun e _ => avg_ind_eq_le sep e.1)
  have h2 := avg_ind_eq_le sep x
  have : (l.length : ℝ) * (1 / 2 ^ 256) + 1 / 2 ^ 256 = (l.length + 1) / 2 ^ 256 := by ring
  linarith

/-- **The coupling of a word program with the byte challenger.** For a test `F` with values in
`[0, 1]` and a program of at most `N` reads: from a state that hashes next with a fresh query,
and from a state holding words of a digest whose bytes are a fresh query, the expectation of the
run exceeds the ideal expectation by at most `N · (m + N) / 2^256` for a log of `m` entries. -/
theorem run_close {α : Type} (F : α → ℝ) (hF0 : ∀ a, 0 ≤ F a) (hF1 : ∀ a, F a ≤ 1) :
    ∀ (p : WordProg α) (N : ℕ), p.Reads N →
      (∀ (s : ChallengerState) (l : Log ByteAns), s.output = [] →
        l.dlookup (sep.transcriptInput s.input) = none →
        expect (fun q _ => F q.1) (p.run sep s) l ≤
          ideal F p + N * (l.length + N) / 2 ^ 256) ∧
      (∀ (d : Digest) (k : ℕ) (l : Log ByteAns), 1 ≤ k → k ≤ 4 →
        l.dlookup (sep.transcriptInput d.toBytes) = none →
        expect (fun q _ => F q.1) (p.run sep (wordsState d k)) l ≤
          idealW F p (wordsFrom d k) + N * (l.length + N) / 2 ^ 256)
  | .done a, N, _ => by
    have hb : ∀ m : ℕ, (0 : ℝ) ≤ N * (m + N) / 2 ^ 256 := fun m => by positivity
    exact ⟨fun s l _ _ => le_add_of_nonneg_right (hb _),
      fun d k l _ _ _ => le_add_of_nonneg_right (hb _)⟩
  | .read k, 0, hR => (hR : False).elim
  | .read k, N + 1, hR => by
    have ih := fun w => run_close F hF0 hF1 (k w) N (hR w)
    have hA : ∀ (s : ChallengerState) (l : Log ByteAns), s.output = [] →
        l.dlookup (sep.transcriptInput s.input) = none →
        expect (fun q _ => F q.1) ((WordProg.read k).run sep s) l ≤
          ideal F (.read k) + (N + 1 : ℕ) * (l.length + (N + 1 : ℕ)) / 2 ^ 256 := by
      intro s l hs hx
      have hrun : (WordProg.read k).run sep s = .queryBind (sep.transcriptInput s.input)
          fun d => (k (readWords d 0)).run sep (wordsState d 1) := by
        show (sampleBytesO sep 8 0 0 s).bind _ = _
        rw [sampleBytesO_eight_of_nil sep hs]
        rfl
      rw [hrun, expect_queryBind_of_fresh hx]
      change avg (fun d : Digest => expect (fun q _ => F q.1)
        ((k (readWords d 0)).run sep (wordsState d 1))
          (l ++ [(⟨sep.transcriptInput s.input, d⟩ : Sigma ByteAns)])) ≤ _
      have hpt : ∀ d : Digest, expect (fun q _ => F q.1)
          ((k (readWords d 0)).run sep (wordsState d 1))
            (l ++ [(⟨sep.transcriptInput s.input, d⟩ : Sigma ByteAns)])
          ≤ idealW F (.read k) (wordsFrom d 0) + N * (l.length + 1 + N) / 2 ^ 256 +
            ind (¬ (l ++ [(⟨sep.transcriptInput s.input, d⟩ : Sigma ByteAns)]).dlookup
              (sep.transcriptInput d.toBytes) = none) := fun d => by
        have hw : idealW F (.read k) (wordsFrom d 0) =
            idealW F (k (readWords d 0)) (wordsFrom d 1) := by
          rw [show wordsFrom d 0 = readWords d 0 :: wordsFrom d 1 from wordsFrom_succ d 0]
          rfl
        rw [hw]
        by_cases hf : (l ++ [(⟨sep.transcriptInput s.input, d⟩ : Sigma ByteAns)]).dlookup
            (sep.transcriptInput d.toBytes) = none
        · rw [ind_of_not (not_not_intro hf), add_zero]
          have := (ih (readWords d 0)).2 d 1 _ le_rfl (by norm_num) hf
          simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
            at this
          exact this
        · rw [ind_eq_one hf]
          have h1 : expect (fun q _ => F q.1) ((k (readWords d 0)).run sep (wordsState d 1))
              (l ++ [(⟨sep.transcriptInput s.input, d⟩ : Sigma ByteAns)]) ≤ 1 :=
            expect_le_one_of (fun (q : α × ChallengerState) _ => hF1 q.1) _ _
          have h2 := idealW_nonneg hF0 (k (readWords d 0)) (wordsFrom d 1)
          have h3 : (0 : ℝ) ≤ N * (l.length + 1 + N) / 2 ^ 256 := by positivity
          linarith
      refine (avg_mono hpt).trans ?_
      rw [avg_add, avg_add, avg_idealW_readWords, avg_const]
      have h4 := avg_not_fresh_le sep (sep.transcriptInput s.input) l
      have h5 : (N : ℝ) * (l.length + 1 + N) / 2 ^ 256 + (l.length + 1) / 2 ^ 256 ≤
          ((N + 1 : ℕ) : ℝ) * (l.length + (N + 1 : ℕ)) / 2 ^ 256 := by
        push_cast
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) l.length, Nat.cast_nonneg (α := ℝ) N]
      linarith
    refine ⟨hA, fun d k' l hk1 hk4 hx => ?_⟩
    rcases Nat.lt_or_ge k' 4 with hk | hk
    · have hrun : (WordProg.read k).run sep (wordsState d k') =
          (k (readWords d ⟨k', hk⟩)).run sep (wordsState d (k' + 1)) := by
        show (sampleBytesO sep 8 0 0 (wordsState d (⟨k', hk⟩ : Fin 4).val)).bind _ = _
        rw [sampleBytesO_eight_wordsState sep d ⟨k', hk⟩ hk1]
        rfl
      have hw : idealW F (.read k) (wordsFrom d k') =
          idealW F (k (readWords d ⟨k', hk⟩)) (wordsFrom d (k' + 1)) := by
        rw [show wordsFrom d k' = readWords d ⟨k', hk⟩ :: wordsFrom d (k' + 1) from
          wordsFrom_succ d ⟨k', hk⟩]
        rfl
      rw [hrun, hw]
      refine ((ih _).2 d (k' + 1) l (by omega) (by omega) hx).trans ?_
      have : (N : ℝ) * (l.length + N) / 2 ^ 256 ≤
          ((N + 1 : ℕ) : ℝ) * (l.length + (N + 1 : ℕ)) / 2 ^ 256 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) l.length, Nat.cast_nonneg (α := ℝ) N]
      linarith
    · have hk' : k' = 4 := by omega
      subst hk'
      rw [wordsFrom_four, idealW_nil]
      exact hA (wordsState d 4) l (wordsState_four_output d) hx

end Coupling

/-! ## The per-draw laws -/

/-- **`BaseDrawClose` holds** with `δ m = n · (m + n) / 2^256`. -/
theorem baseDrawClose (sep : DomainSep) (n : ℕ) :
    BaseDrawClose sep n (fun m => n * (m + n) / 2 ^ 256) := by
  intro s l hs hex hx g hg0 hg1
  rw [expect_sampleBaseWithO_eq_run sep g n s l hex,
    expect_rejectM_eq_ideal g n 0 [] (fun _ _ => rfl)]
  exact (run_close sep g hg0 hg1 (rejW n) n (rejW_reads n)).1 s l hs hx

/-- **`Ext3DrawClose` holds** at the shipped fuel, with `δ m = N · (m + N) / 2^256`,
`N = 3 · rejectionFuel`. -/
theorem ext3DrawClose (sep : DomainSep) :
    Ext3DrawClose sep ChallengerState.rejectionFuel
      (fun m => (3 * ChallengerState.rejectionFuel : ℕ) *
        (m + (3 * ChallengerState.rejectionFuel : ℕ)) / 2 ^ 256) := by
  intro s l hs hex hx g hg0 hg1
  rw [expect_sampleExt3O_eq_run sep g s l hex,
    expect_ext3M_eq_ideal g _ 0 [] (fun _ _ => rfl)]
  have hR := (ext3W_reads ChallengerState.rejectionFuel).mono
    (m := 3 * ChallengerState.rejectionFuel) (by omega)
  exact (run_close sep g hg0 hg1 _ _ hR).1 s l hs hx

end Cryptix.CertiFRI.P3.ByteZk
