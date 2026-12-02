import CertiFriProofs.P3.DigestWords
import CertiFriProofs.P3.ChallengerUniform
import CertiFriProofs.P3.ByteOracle
import CertiFriProofs.Theory.Oracle.BadEvent

/-!
# The byte challenger as an oracle computation, and word readers

The byte challenger of `CertiFriP3/Challenger.lean` hashes its input buffer with the transcript
hash whenever it samples a byte with an empty output buffer. With the transcript hash answered by
the byte-level oracle (`ByteOracle.transcriptOf .v6Batch G`), every sampling operation is an
oracle computation:

* `sampleByteC`, `sampleBytesC`, `sampleWordC`: the operations `sampleByte`, `sampleBytes`,
  `sampleWord` with the hash a query at the keyed input `tq s.input`; against a total oracle they
  give the operations of the challenger (`run_sampleByteC`, `run_sampleBytesC`,
  `run_sampleWordC`).

## Word readers

A sampling routine of the challenger reads a sequence of 64-bit words and absorbs values between
them. `Rd α` describes such a routine independently of where the words come from: it returns, reads
one more word, or absorbs a list of observations. `exec w s` runs it against the byte-level oracle
from the challenger state `s`; `Rd.runH h w s` runs it against the hash `h`, and
`run_exec` says the two agree. `rejRd n` is rejection sampling of a base element with fuel `n`,
and `ext3Rd n` samples the three coordinates of a cubic-extension element.

`eW f w` is the expectation of `f` over the result of `w` when the words are independent and
uniform. `feed p w` is the reader `w` after it has been handed the words `p` (an absorption of a
nonempty list discards the words not yet read, as the challenger clears its output buffer).

## Fresh transcripts

`badQ l x y` is the collision event of the transcript: the answer `y` is a prefix (as bytes) of the
input of a transcript query in the log `l` or of the query `x` itself. At most `l.length + 1`
digests are bad for a given log and query (`BadQFraction`). `Fr l s`: no transcript query of the
log has the input buffer of `s` as a prefix; then the next hash of `s` is a fresh query.

`ExecFreshBound` is the uniformity statement for readers: from a state with `Fr` whose output
buffer holds the words `p`, the probability that the reader's result satisfies `E` and the log
has no collision is at most the expectation under uniform words of the reader fed with `p`.
-/

namespace CertiFri.P3.HonestRunOracle

open CertiFri.Oracle CertiFri.Oracle.OracleComp Encoding ByteOracle DigestWords

/-! ## The byte challenger against the oracle -/

/-- The keyed input of the transcript hash of the bytes `b` in the `v6` batch domain. -/
def tq (b : ByteArray) : DomainSep.KeyedInput :=
  (HashCall.transcript b).input .v6Batch

theorem tq_injective : Function.Injective tq := fun a b h => by
  have h' := HashCall.input_injective _ h
  simpa using h'

/-- `ChallengerState.sampleByte` with the hash answered by the byte-level oracle. -/
def sampleByteC (s : ChallengerState) : OracleComp ByteAns (UInt8 × ChallengerState) :=
  match s.output with
  | byte :: output => .pure (byte, { s with output := output })
  | [] => .queryBind (tq s.input) fun d =>
    .pure (match d.toBytes.toList.reverse with
      | byte :: output => (byte, { input := d.toBytes, output := output })
      | [] => (0, { input := d.toBytes, output := [] }))

/-- `ChallengerState.sampleBytes` with the hash answered by the byte-level oracle. -/
def sampleBytesC :
    ℕ → UInt64 → UInt64 → ChallengerState → OracleComp ByteAns (UInt64 × ChallengerState)
  | 0, _, acc, s => .pure (acc, s)
  | n + 1, shift, acc, s => (sampleByteC s).bind fun b =>
      sampleBytesC n (shift + 8) (acc ||| (b.1.toUInt64 <<< shift)) b.2

/-- `ChallengerState.sampleWord` with the hash answered by the byte-level oracle. -/
def sampleWordC (s : ChallengerState) : OracleComp ByteAns (UInt64 × ChallengerState) :=
  sampleBytesC 8 0 0 s

theorem run_sampleByteC (G : DomainSep.KeyedInput → Digest) (s : ChallengerState) :
    (sampleByteC s).run G = ChallengerState.sampleByte (transcriptOf .v6Batch G) s := by
  rcases s with ⟨input, _ | ⟨b, o⟩, ex⟩ <;> rfl

theorem run_sampleBytesC (G : DomainSep.KeyedInput → Digest) :
    ∀ (n : ℕ) (shift acc : UInt64) (s : ChallengerState),
      (sampleBytesC n shift acc s).run G =
        ChallengerState.sampleBytes (transcriptOf .v6Batch G) n shift acc s
  | 0, _, _, _ => rfl
  | n + 1, shift, acc, s => by
    simp only [sampleBytesC, run_bind, run_sampleByteC, ChallengerState.sampleBytes]
    exact run_sampleBytesC G n _ _ _

theorem run_sampleWordC (G : DomainSep.KeyedInput → Digest) (s : ChallengerState) :
    (sampleWordC s).run G = ChallengerState.sampleWord (transcriptOf .v6Batch G) s :=
  run_sampleBytesC G 8 0 0 s

/-! ## Word readers -/

/-- Absorbing a list of observations with the byte challenger of the cubic extension. -/
def observeAll3 (s : ChallengerState) (obs : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    ChallengerState :=
  obs.foldl ChallengerState.observe3 s

/-- A routine that reads 64-bit words from the challenger and absorbs values between them. -/
inductive Rd (α : Type) where
  /-- Return `a`. -/
  | done (a : α)
  /-- Read one word and continue with it. -/
  | read (k : UInt64 → Rd α)
  /-- Absorb the observations `obs` and continue. -/
  | absorb (obs : List (Observation Goldilocks GoldilocksExt3 Digest)) (w : Rd α)

namespace Rd

variable {α β : Type}

/-- Run `w`, then the reader `g` of its result. -/
def bind : Rd α → (α → Rd β) → Rd β
  | done a, g => g a
  | read k, g => read fun x => (k x).bind g
  | absorb o w, g => absorb o (w.bind g)

/-- The reader run against the hash `h` from the state `s`: the result and the final state. -/
def runH (h : ByteArray → ByteArray) : Rd α → ChallengerState → α × ChallengerState
  | done a, s => (a, s)
  | read k, s => runH h (k (ChallengerState.sampleWord h s).1) (ChallengerState.sampleWord h s).2
  | absorb o w, s => runH h w (observeAll3 s o)

theorem runH_bind (h : ByteArray → ByteArray) (g : α → Rd β) :
    ∀ (w : Rd α) (s : ChallengerState),
      (w.bind g).runH h s = (g (w.runH h s).1).runH h (w.runH h s).2 := by
  intro w
  induction w with
  | done a => intro s; rfl
  | read k ih => intro s; exact ih _ _
  | absorb o w ih => intro s; exact ih _

end Rd

/-- **The reader `w` run against the byte-level oracle** from the state `s`. -/
def exec {α : Type} : Rd α → ChallengerState → OracleComp ByteAns (α × ChallengerState)
  | .done a, s => .pure (a, s)
  | .read k, s => (sampleWordC s).bind fun r => exec (k r.1) r.2
  | .absorb o w, s => exec w (observeAll3 s o)

theorem run_exec {α : Type} (G : DomainSep.KeyedInput → Digest) (w : Rd α) :
    ∀ s, (exec w s).run G = w.runH (transcriptOf .v6Batch G) s := by
  induction w with
  | done a => intro s; rfl
  | read k ih =>
    intro s
    simp only [exec, Rd.runH, run_bind, run_sampleWordC]
    exact ih _ _
  | absorb o w ih => intro s; exact ih _

/-! ## Rejection sampling as readers -/

/-- Rejection sampling of a base element with fuel `n`: the first canonical word. -/
def rejRd : ℕ → Rd (Option Goldilocks)
  | 0 => .done none
  | n + 1 => .read fun w =>
    match Goldilocks.ofCanonical? w with
    | some a => .done (some a)
    | none => rejRd n

/-- Sampling a cubic-extension element: three rejection samples with fuel `n`, `none` if one
of them fails. -/
def ext3Rd (n : ℕ) : Rd (Option GoldilocksExt3) :=
  (rejRd n).bind fun
    | none => .done none
    | some c0 => (rejRd n).bind fun
      | none => .done none
      | some c1 => (rejRd n).bind fun
        | none => .done none
        | some c2 => .done (some ⟨c0, c1, c2⟩)

/-- **Rejection sampling against a hash is the reader `rejRd`**, from a state that is not
exhausted. -/
theorem sampleBaseWith_eq_runH (h : ByteArray → ByteArray) :
    ∀ (n : ℕ) (s : ChallengerState), s.exhausted = false →
      ChallengerState.sampleBaseWith h n s =
        match (rejRd n).runH h s with
        | (some a, s') => some (a, s')
        | (none, _) => none
  | 0, _, _ => rfl
  | n + 1, s, hs => by
    have hr : (rejRd (n + 1)).runH h s =
        (match Goldilocks.ofCanonical? (ChallengerState.sampleWord h s).1 with
          | some a => Rd.done (some a)
          | none => rejRd n).runH h (ChallengerState.sampleWord h s).2 := rfl
    rw [hr]
    unfold ChallengerState.sampleBaseWith
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    cases hc : Goldilocks.ofCanonical? (ChallengerState.sampleWord h s).1 with
    | some a => simp only [hc]; rfl
    | none =>
      simp only [hc]
      exact sampleBaseWith_eq_runH h n _ (ChallengerUniform.sampleWord_exhausted h hs)

/-! ## Expectations under uniform words -/

/-- The expectation of `f` over the result of the reader `w` when the words it reads are
independent and uniform (word `i` for `i < 2 ^ 64`, each with probability `2 ^ -64`);
absorptions do not change it. -/
noncomputable def eW {α : Type} (f : α → ℝ) : Rd α → ℝ
  | .done a => f a
  | .read k => (∑ i ∈ Finset.range (2 ^ 64), eW f (k (UInt64.ofNat i))) / 2 ^ 64
  | .absorb _ w => eW f w

theorem eW_nonneg {α : Type} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (w : Rd α) : 0 ≤ eW f w := by
  induction w with
  | done a => exact hf a
  | read k ih =>
    show 0 ≤ (∑ i ∈ Finset.range (2 ^ 64), eW f (k (UInt64.ofNat i))) / 2 ^ 64
    exact div_nonneg (Finset.sum_nonneg fun i _ => ih _) (by positivity)
  | absorb o w ih => exact ih

theorem eW_mono {α : Type} {f g : α → ℝ} (hfg : ∀ a, f a ≤ g a) (w : Rd α) :
    eW f w ≤ eW g w := by
  induction w with
  | done a => exact hfg a
  | read k ih =>
    show (∑ i ∈ Finset.range (2 ^ 64), eW f (k (UInt64.ofNat i))) / 2 ^ 64 ≤
      (∑ i ∈ Finset.range (2 ^ 64), eW g (k (UInt64.ofNat i))) / 2 ^ 64
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ih _) (by positivity)
  | absorb o w ih => exact ih

theorem eW_bind {α β : Type} (f : β → ℝ) (g : α → Rd β) (w : Rd α) :
    eW f (w.bind g) = eW (fun a => eW f (g a)) w := by
  induction w with
  | done a => rfl
  | read k ih =>
    show (∑ i ∈ Finset.range (2 ^ 64), eW f ((k (UInt64.ofNat i)).bind g)) / 2 ^ 64 =
      (∑ i ∈ Finset.range (2 ^ 64), eW _ (k (UInt64.ofNat i))) / 2 ^ 64
    simp only [ih]
  | absorb o w ih => exact ih

/-- The reader `w` handed the words `p`, first to last. An absorption of a nonempty list
discards the words not yet read. -/
def feed {α : Type} : List UInt64 → Rd α → Rd α
  | [], w => w
  | _ :: _, .done a => .done a
  | x :: p, .read k => feed p (k x)
  | x :: p, .absorb [] w => feed (x :: p) w
  | _ :: _, .absorb (o :: os) w => .absorb (o :: os) w

/-! ## Collisions of the transcript and fresh states -/

/-- The bytes of a byte array, as a list. -/
def bl (b : ByteArray) : List UInt8 := b.data.toList

/-- **The collision event of the transcript**: the answer `y` is a prefix of the input of a
transcript query of the log `l` or of the query `x`. -/
def badQ (l : Log ByteAns) (x : DomainSep.KeyedInput) (y : Digest) : Prop :=
  ∃ b, (x = tq b ∨ l.dlookup (tq b) ≠ none) ∧ bl y.toBytes <+: bl b

/-- At most a fraction `(|l| + 1) / 2 ^ 256` of the answers to a query is a collision of the
transcript. -/
def BadQFraction : Prop :=
  ∀ (l : Log ByteAns) (x : DomainSep.KeyedInput),
    FractionLE (badQ l x) (((l.length : ℝ) + 1) / 2 ^ 256)

/-- No transcript query of the log has the input buffer of `s` as a prefix. In particular the
next hash of `s` is a fresh query. -/
def Fr (l : Log ByteAns) (s : ChallengerState) : Prop :=
  ∀ b, l.dlookup (tq b) ≠ none → ¬ bl s.input <+: bl b

/-- The state `s` is aligned on words and its output buffer holds the words `p`: an empty output
buffer, or `wordsState d k` with `1 ≤ k < 4`, holding words `k` to `3` of `d`. -/
def Pend (s : ChallengerState) (p : List UInt64) : Prop :=
  (s.output = [] ∧ p = []) ∨
    ∃ (d : Digest) (k : ℕ), 1 ≤ k ∧ k < 4 ∧ s = wordsState d k ∧
      p = ((List.finRange 4).drop k).map (readWords d)

open Classical in
/-- **Uniformity of the words read from fresh transcript hashes.** From a state with `Fr` whose
output buffer holds the words `p`, the probability that the result of the reader `w` satisfies
`E` and the final log has no collision of the transcript is at most the probability of `E` under
independent uniform words, for the reader fed with `p`. -/
def ExecFreshBound : Prop :=
  ∀ {α : Type} (E : α → Prop) (w : Rd α) (s : ChallengerState) (p : List UInt64)
    (l : Log ByteAns), Pend s p → Fr l s →
      prob (fun r l' => E r.1 ∧ ¬ HasBad badQ l') (exec w s) l ≤
        eW (fun a => if E a then 1 else 0) (feed p w)

/-- **The state of the challenger is fresh where it matters, along any run without
collision**: `Fr` and `Pend` are kept by every reader. -/
def ExecKeepsFresh : Prop :=
  ∀ {α : Type} (w : Rd α) (s : ChallengerState) (p : List UInt64) (l : Log ByteAns)
    (a : α) (s' : ChallengerState) (l' : Log ByteAns),
    Pend s p → Fr l s → Outcome (exec w s) l (a, s') l' → ¬ HasBad badQ l' →
      Fr l' s' ∧ ∃ p', Pend s' p'

end CertiFri.P3.HonestRunOracle
