import Cryptix.CertiFRI.P3.VerifyBytesZk
import CryptixProofs.CertiFRI.P3.ByteOracle
import CryptixProofs.CertiFRI.P3.DigestCard
import CryptixProofs.CertiFRI.P3.ChallengerUniform
import CryptixProofs.CertiFRI.Exec.Zk.HidingNizk
import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkGoldilocks

/-!
# Zero knowledge of the hiding STARK against the byte-level oracle

The byte-level oracle answers every keyed BLAKE3 input (`DomainSep.KeyedInput`) with a digest
(`ByteOracle.ByteAns`). This file states non-interactive zero knowledge of the hiding (`v6-zk`)
STARK against it, and proves the generic steps.

## Programming uniform digests (proved)

For an oracle with one answer type `Ans` (digests):

* `progRun c l ω` runs `c` from the log `l`, answering a query found in the log from the log and
  the `j`-th fresh query with `ω[j]`, and returns the result and the final log.
* `expect_eq_avg_progRun`: for `c` with at most `B` queries, the lazily sampled run of `c` from
  `l` and `progRun c l ω` for a uniform `ω : Fin B → Ans` have the same joint distribution of
  result and final log. So a simulator that draws `ω` and programs the digests it decodes gives
  exactly the honest distribution of (decoded challenges, programmed log): `expect_eq_avg_decode`,
  for a result that is a decoding of the answers.
* `progSim simProve B` is the simulator that draws the randomness of a witness-free computation
  `simProve` and `ω`, and outputs `progRun (simProve s ρ) [] ω`: a proof and a programmed log.
  `hvzkRom_progSim`: `HvzkRom` for `progSim` reduces to `LazyHvzk`, a comparison of two lazily
  sampled runs. `nizk_progSim` composes this with `nizk_of_hvzkRom`.
* `abs_avg_bind_sub_le_prob`: two computations that share a prefix `pre` and differ by a message
  drawn after it, whose distributions agree on the outcomes `b` of `pre` with `good b`, are within
  the probability of `¬ good` against every test with values in `[0, 1]`.

## The verifier's challenger as oracle computations

`sampleByteO`, `sampleBytesO`, `sampleBitsO`, `sampleBaseWithO`, `sampleExt3O` are the
challenger's sampling (`ChallengerState.sampleByte` …, the rehash chain and the rejection sampling
of base words below `p`), every transcript hash a query of the byte oracle. Against a fixed oracle
`G` they compute the challenger of `zkTranscriptOf sep G` (`run_sampleByteO`, `run_sampleBytesO`,
`run_sampleBitsO`, `run_sampleBaseWithO`). `powO` is the prover's search for a proof-of-work
witness, `schedO` a list of samples.

## The byte-level hiding prover and the statement

* `byteFsProve enc samp next r init`: the byte-level Fiat–Shamir prover. Round `i` absorbs the
  bytes `enc m` of the message `m = next i t` into the challenger state and samples the challenge
  of the round with the oracle computation `samp i`.
* `hidingByteProve`: the hiding protocol of `Exec/Zk/HidingNizk.lean` with digests as commitments
  (ideal hiding commitments: uniform digests in rounds `i < k`), the algebraic view
  `realView C (dec cs) t ρ` in round `k`, the challenges sampled by the verifier's challenger
  (`shippedSamp`, domain `v6ZkBatch`, from `v6ZkBatchInit key`), and the proof bytes
  `encodeZkBatch (toBatch τ)` of the transcript `τ`. `hidingByteSimCode` replaces the view by
  `assemble (dec cs) core`; `hidingByteSim = progSim hidingByteSimCode B`.
* `ByteLevelZk`: for every adversary with `Q1` queries before and `Q2` after the proof, the real
  and simulated games of `Theory/Oracle/Program.lean` differ by at most
  `byteZkLoss kOpen nBase nT Q1`
  `= algBad kOpen + rejBad nBase + chainBad nT + Q1 · 2 · (nT + 1) / 2^256`.
* `byteLevelZk_of` (proved): `ByteLevelZk` follows from three named obligations,
  `HidingByteHvzkFromBad`, `ShippedBadBound` and `HidingByteUnpredictable`.

Not covered: the realisation of the commitments by salted Merkle trees computed with the same
oracle (hidden entries: unopened salted leaves); the definition of `dec`, `sched`, `read`,
`encView`, `toBatch` from the executable prover.
-/

namespace Cryptix.CertiFRI.P3.ByteZk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open ByteOracle
open scoped Polynomial

universe u v w

/-! ## Two runs that differ by one message -/

section LastMessage

variable {X : Type u} {Y : X → Type v} [DecidableEq X] [∀ x, Fintype (Y x)]
  [∀ x, Nonempty (Y x)]

/-- Two lazily sampled runs, of the honest prover (randomness `R`) and of a witness-free
computation (randomness `R''`), each followed by a distinguisher with at most `Q2` queries that
starts from the final log, accept with probabilities within `ε`. -/
def LazyHvzk {S Wt R R'' Pf : Type*} [Fintype R] [Fintype R''] (Rel : S → Wt → Prop)
    (prove : S → Wt → R → OracleComp Y Pf) (simProve : S → R'' → OracleComp Y Pf) (Q2 : ℕ)
    (ε : ℝ) : Prop :=
  ∀ s w, Rel s w → ∀ Dst : Pf → OracleComp Y Bool, (∀ π, (Dst π).QueryBound Q2) →
    |avg (fun r => expect (fun π P => expect accept (Dst π) P) (prove s w r) []) -
      avg (fun r => expect (fun π P => expect accept (Dst π) P) (simProve s r) [])| ≤ ε

/-- **Replacing the message after a common prefix.** The runs `pre.bind (post · (mR · r))`
(`r` uniform in `R`) and `pre.bind (post · (mS · r))` (`r` uniform in `R₂`) differ, against a
test with values in `[0, 1]`, by at most the probability that `pre` ends in an outcome `b` that is
not `good`, if the messages `mR b ·` and `mS b ·` have the same distribution for every good `b`. -/
theorem abs_avg_bind_sub_le_prob {β M Pf R R₂ : Type*} [Fintype R] [Fintype R₂] [Nonempty R]
    [Nonempty R₂] (pre : OracleComp Y β) (post : β → M → OracleComp Y Pf) (mR : β → R → M)
    (mS : β → R₂ → M) (good : β → Prop)
    (hgood : ∀ b, good b → ∀ φ : M → ℝ, avg (fun r => φ (mR b r)) = avg (fun r => φ (mS b r)))
    {F : Pf → Log Y → ℝ} (hF0 : ∀ a l, 0 ≤ F a l) (hF1 : ∀ a l, F a l ≤ 1) (l : Log Y) :
    |avg (fun r => expect F (pre.bind fun b => post b (mR b r)) l) -
        avg (fun r => expect F (pre.bind fun b => post b (mS b r)) l)| ≤
      prob (fun b _ => ¬ good b) pre l := by
  have hR : avg (fun r => expect F (pre.bind fun b => post b (mR b r)) l) =
      expect (fun b l' => avg (fun r => expect F (post b (mR b r)) l')) pre l := by
    simp only [expect_bind]
    exact (expect_avg (fun r b l' => expect F (post b (mR b r)) l') pre l).symm
  have hS : avg (fun r => expect F (pre.bind fun b => post b (mS b r)) l) =
      expect (fun b l' => avg (fun r => expect F (post b (mS b r)) l')) pre l := by
    simp only [expect_bind]
    exact (expect_avg (fun r b l' => expect F (post b (mS b r)) l') pre l).symm
  rw [hR, hS, abs_sub_le_iff]
  unfold prob
  constructor
  · rw [sub_le_iff_le_add', ← expect_add]
    refine expect_mono (fun b l' => ?_) pre l
    try dsimp only
    by_cases hb : good b
    · have h := hgood b hb (fun x => expect F (post b x) l')
      beta_reduce at h
      split_ifs
      linarith
    · have h1 : avg (fun r => expect F (post b (mR b r)) l') ≤ 1 :=
        avg_le_of_le fun r => expect_le_one_of hF1 _ _
      have h2 : 0 ≤ avg (fun r => expect F (post b (mS b r)) l') :=
        le_avg_of_le fun r => expect_nonneg_of hF0 _ _
      split_ifs
      linarith
  · rw [sub_le_iff_le_add', ← expect_add]
    refine expect_mono (fun b l' => ?_) pre l
    try dsimp only
    by_cases hb : good b
    · have h := hgood b hb (fun x => expect F (post b x) l')
      beta_reduce at h
      split_ifs
      linarith
    · have h1 : avg (fun r => expect F (post b (mS b r)) l') ≤ 1 :=
        avg_le_of_le fun r => expect_le_one_of hF1 _ _
      have h2 : 0 ≤ avg (fun r => expect F (post b (mR b r)) l') :=
        le_avg_of_le fun r => expect_nonneg_of hF0 _ _
      split_ifs
      linarith

end LastMessage

/-! ## Programming uniform answers -/

section Prog

variable {X : Type u} {Ans : Type v} {α : Type w} [DecidableEq X]

/-- The run of `c` from the log `l` in which a query found in the log is answered from the log and
the fresh queries are answered by `ω`, in order (by `default` once `ω` is used up). Returns the
result and the final log. -/
def progRun [Inhabited Ans] : OracleComp (fun _ : X => Ans) α → Log (fun _ : X => Ans) →
    List Ans → α × Log (fun _ : X => Ans)
  | .pure a, l, _ => (a, l)
  | .queryBind x k, l, ω =>
    match l.dlookup x with
    | some y => progRun (k y) l ω
    | none =>
      match ω with
      | [] => progRun (k default) (l ++ [⟨x, default⟩]) []
      | y :: ω' => progRun (k y) (l ++ [⟨x, y⟩]) ω'

theorem progRun_pure [Inhabited Ans] (a : α) (l : Log (fun _ : X => Ans)) (ω : List Ans) :
    progRun (.pure a : OracleComp (fun _ : X => Ans) α) l ω = (a, l) := rfl

theorem progRun_queryBind_of_lookup [Inhabited Ans] {x : X} {y : Ans}
    {l : Log (fun _ : X => Ans)} (h : l.dlookup x = some y)
    (k : Ans → OracleComp (fun _ : X => Ans) α) (ω : List Ans) :
    progRun (.queryBind x k) l ω = progRun (k y) l ω := by
  cases ω <;> simp only [progRun, h]

theorem progRun_queryBind_of_fresh [Inhabited Ans] {x : X} {l : Log (fun _ : X => Ans)}
    (h : l.dlookup x = none) (k : Ans → OracleComp (fun _ : X => Ans) α) (y : Ans)
    (ω : List Ans) :
    progRun (.queryBind x k) l (y :: ω) = progRun (k y) (l ++ [⟨x, y⟩]) ω := by
  simp only [progRun, h]

variable [Fintype Ans] [Inhabited Ans]

omit [DecidableEq X] [Inhabited Ans] in
/-- An average over `B + 1` answers is the average over the first answer and the rest. -/
theorem avg_fin_succ {B : ℕ} (G : (Fin (B + 1) → Ans) → ℝ) :
    avg G = avg (fun y : Ans => avg (fun ω : Fin B → Ans => G (Fin.cons y ω))) := by
  rw [← avg_equiv (Fin.consEquiv fun _ : Fin (B + 1) => Ans) G]
  exact avg_prod _

/-- **Programming uniform answers.** For a computation with at most `n ≤ B` queries, the lazily
sampled run from `l` and the run that answers the fresh queries by a uniform `ω : Fin B → Ans`
give the same expectation of every function of the result and the final log. -/
theorem expect_eq_avg_progRun (F : α → Log (fun _ : X => Ans) → ℝ) :
    ∀ (c : OracleComp (fun _ : X => Ans) α) (n B : ℕ), c.QueryBound n → n ≤ B →
      ∀ l : Log (fun _ : X => Ans), expect F c l =
        avg (fun ω : Fin B → Ans =>
          F (progRun c l (List.ofFn ω)).1 (progRun c l (List.ofFn ω)).2) := by
  intro c
  induction c with
  | pure a =>
    intro n B _ _ l
    simp only [expect_pure, progRun_pure]
    exact (avg_const (F a l)).symm
  | queryBind x k ih =>
    intro n B hc hnB l
    cases n with
    | zero => exact absurd hc (queryBound_queryBind_zero (Y := fun _ : X => Ans) x k)
    | succ n =>
      cases hx : l.dlookup x with
      | some y =>
        rw [expect_queryBind_of_lookup hx]
        simp only [progRun_queryBind_of_lookup hx]
        exact ih y n B (hc y) (by omega) l
      | none =>
        obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
        rw [expect_queryBind_of_fresh hx, avg_fin_succ]
        change avg (fun y : Ans => expect F (k y) (l ++ [⟨x, y⟩])) = _
        refine congrArg avg (funext fun y => ?_)
        simp only [List.ofFn_cons, progRun_queryBind_of_fresh hx]
        exact ih y n B' (hc y) (by omega) (l ++ [⟨x, y⟩])

/-- **Decoding programmed digests.** If the result of the programmed run is a function `decode`
of the answers `ω`, the lazily sampled run gives (result, final log) the distribution of
(`decode ω`, programmed log) for a uniform `ω`. -/
theorem expect_eq_avg_decode {Γ : Type*} (c : OracleComp (fun _ : X => Ans) Γ) {n B : ℕ}
    (hc : c.QueryBound n) (hnB : n ≤ B) (l : Log (fun _ : X => Ans))
    (decode : (Fin B → Ans) → Γ) (hdec : ∀ ω, (progRun c l (List.ofFn ω)).1 = decode ω)
    (F : Γ → Log (fun _ : X => Ans) → ℝ) :
    expect F c l = avg (fun ω => F (decode ω) (progRun c l (List.ofFn ω)).2) := by
  rw [expect_eq_avg_progRun F c n B hc hnB l]
  simp only [hdec]

/-- The simulator that draws the randomness `ρ` of the witness-free computation `simProve s ρ` and
`B` answers `ω`, and outputs the result and the log of `progRun (simProve s ρ) [] ω`. -/
def progSim {S R'' Pf : Type*} (simProve : S → R'' → OracleComp (fun _ : X => Ans) Pf) (B : ℕ)
    (s : S) (p : R'' × (Fin B → Ans)) : Pf × Log (fun _ : X => Ans) :=
  progRun (simProve s p.1) [] (List.ofFn p.2)

/-- **`HvzkRom` of a programming simulator** from the comparison of two lazily sampled runs. -/
theorem hvzkRom_progSim {S Wt R R'' Pf : Type*} [Fintype R] [Fintype R''] (Rel : S → Wt → Prop)
    (prove : S → Wt → R → OracleComp (fun _ : X => Ans) Pf)
    (simProve : S → R'' → OracleComp (fun _ : X => Ans) Pf) {B Q2 : ℕ} {ε : ℝ}
    (hB : ∀ s ρ, (simProve s ρ).QueryBound B) (hzk : LazyHvzk Rel prove simProve Q2 ε) :
    HvzkRom Rel prove (progSim simProve B) Q2 ε := by
  intro s w hR Dst hDst
  have hsim : avg (fun r' : R'' × (Fin B → Ans) =>
      expect accept (Dst (progSim simProve B s r').1) (progSim simProve B s r').2) =
      avg (fun ρ => expect (fun π P => expect accept (Dst π) P) (simProve s ρ) []) := by
    rw [avg_prod]
    refine congrArg avg (funext fun ρ => ?_)
    exact (expect_eq_avg_progRun (fun π P => expect accept (Dst π) P) (simProve s ρ) B B
      (hB s ρ) le_rfl []).symm
  have h' := hzk s w hR Dst hDst
  rw [← hsim] at h'
  exact h'

/-- **Zero knowledge with a programming simulator**: `nizk_of_hvzkRom` for `progSim`. -/
theorem nizk_progSim {S Wt St Pf R R'' : Type*} [Fintype R] [Nonempty R] [Fintype R'']
    [Nonempty R''] (Rel : S → Wt → Prop) [DecidableRel Rel]
    (A1 : OracleComp (fun _ : X => Ans) (S × Wt × St))
    (A2 : St → Pf → OracleComp (fun _ : X => Ans) Bool)
    (prove : S → Wt → R → OracleComp (fun _ : X => Ans) Pf)
    (simProve : S → R'' → OracleComp (fun _ : X => Ans) Pf) {B Q1 Q2 : ℕ} {εhvzk δP δS : ℝ}
    (hA1 : A1.QueryBound Q1) (hA2 : ∀ st π, (A2 st π).QueryBound Q2)
    (hB : ∀ s ρ, (simProve s ρ).QueryBound B) (hzk : LazyHvzk Rel prove simProve Q2 εhvzk)
    (hP : ProverUnpredictable Rel prove δP) (hS : SimUnpredictable Rel (progSim simProve B) δS)
    (hε : 0 ≤ εhvzk) (hδP : 0 ≤ δP) (hδS : 0 ≤ δS) :
    |realGame Rel A1 A2 prove - simGame Rel A1 A2 (progSim simProve B)| ≤
      εhvzk + Q1 * (δP + δS) :=
  nizk_of_hvzkRom Rel A1 A2 prove (progSim simProve B) hA1 hA2
    (hvzkRom_progSim Rel prove simProve hB hzk) hP hS hε hδP hδS

end Prog

/-! ## The challenger against the byte oracle -/

section Challenger

/-- `ChallengerState.sampleByte` with the transcript hash of the domain `sep` a query of the byte
oracle: a hash is taken (the input buffer queried) only when the output buffer is empty. -/
def sampleByteO (sep : DomainSep) (s : ChallengerState) :
    OracleComp ByteAns (UInt8 × ChallengerState) :=
  match s.output with
  | _ :: _ => .pure (ChallengerState.sampleByte (fun _ => ByteArray.empty) s)
  | [] => .queryBind (sep.transcriptInput s.input) fun (d : Digest) =>
      .pure (ChallengerState.sampleByte (fun _ => d.toBytes) s)

theorem run_sampleByteO (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)
    (s : ChallengerState) :
    (sampleByteO sep s).run G = ChallengerState.sampleByte (zkTranscriptOf sep G) s := by
  obtain ⟨input, output, ex⟩ := s
  cases output <;> rfl

/-- `ChallengerState.sampleBytes` against the byte oracle. -/
def sampleBytesO (sep : DomainSep) : ℕ → UInt64 → UInt64 → ChallengerState →
    OracleComp ByteAns (UInt64 × ChallengerState)
  | 0, _, acc, s => .pure (acc, s)
  | count + 1, shift, acc, s => (sampleByteO sep s).bind fun p =>
      sampleBytesO sep count (shift + 8) (acc ||| (p.1.toUInt64 <<< shift)) p.2

theorem run_sampleBytesO (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    ∀ (count : ℕ) (shift acc : UInt64) (s : ChallengerState),
      (sampleBytesO sep count shift acc s).run G =
        ChallengerState.sampleBytes (zkTranscriptOf sep G) count shift acc s
  | 0, _, _, _ => rfl
  | count + 1, shift, acc, s => by
    simp only [sampleBytesO, ChallengerState.sampleBytes, run_bind, run_sampleByteO,
      run_sampleBytesO sep G count]

/-- `ChallengerState.sampleBits` against the byte oracle: the low `bits` bits of one word. -/
def sampleBitsO (sep : DomainSep) (s : ChallengerState) (bits : ℕ) :
    OracleComp ByteAns (ℕ × ChallengerState) :=
  (sampleBytesO sep 8 0 0 s).bind fun p => .pure (p.1.toNat % 2 ^ bits, p.2)

theorem run_sampleBitsO (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)
    (s : ChallengerState) (bits : ℕ) :
    (sampleBitsO sep s bits).run G = ChallengerState.sampleBits (zkTranscriptOf sep G) s bits := by
  simp only [sampleBitsO, ChallengerState.sampleBits, ChallengerState.sampleWord, run_bind,
    run_sampleBytesO, run_pure]

/-- `ChallengerState.sampleBaseWith` against the byte oracle: rejection sampling of a base
element, the first of at most `fuel` words below `p`. -/
def sampleBaseWithO (sep : DomainSep) : ℕ → ChallengerState →
    OracleComp ByteAns (Option (Goldilocks × ChallengerState))
  | 0, _ => .pure none
  | fuel + 1, s =>
    if s.exhausted then .pure none
    else (sampleBytesO sep 8 0 0 s).bind fun p =>
      match Goldilocks.ofCanonical? p.1 with
      | some a => .pure (some (a, p.2))
      | none => sampleBaseWithO sep fuel p.2

theorem run_sampleBaseWithO (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    ∀ (fuel : ℕ) (s : ChallengerState),
      (sampleBaseWithO sep fuel s).run G =
        ChallengerState.sampleBaseWith (zkTranscriptOf sep G) fuel s
  | 0, _ => rfl
  | _ + 1, ⟨_, _, true⟩ => rfl
  | fuel + 1, ⟨input, output, false⟩ => by
    simp only [sampleBaseWithO, ChallengerState.sampleBaseWith, ChallengerState.sampleWord,
      Bool.false_eq_true, ↓reduceIte, run_bind, run_sampleBytesO]
    cases hc : Goldilocks.ofCanonical? (ChallengerState.sampleBytes (zkTranscriptOf sep G) 8 0 0
      ⟨input, output, false⟩).1 with
    | none =>
      simp only []
      exact run_sampleBaseWithO sep G fuel _
    | some a => simp only [run_pure]

/-- `ChallengerState.sampleExt3` against the byte oracle: three base elements by rejection; an
exhausted rejection marks the state exhausted and returns `0`. -/
def sampleExt3O (sep : DomainSep) (s : ChallengerState) :
    OracleComp ByteAns (GoldilocksExt3 × ChallengerState) :=
  (sampleBaseWithO sep ChallengerState.rejectionFuel s).bind fun r₀ =>
    match r₀ with
    | none => .pure (0, { s with output := [], exhausted := true })
    | some (c0, s₁) => (sampleBaseWithO sep ChallengerState.rejectionFuel s₁).bind fun r₁ =>
      match r₁ with
      | none => .pure (0, { s with output := [], exhausted := true })
      | some (c1, s₂) => (sampleBaseWithO sep ChallengerState.rejectionFuel s₂).bind fun r₂ =>
        match r₂ with
        | none => .pure (0, { s with output := [], exhausted := true })
        | some (c2, s₃) => .pure (⟨c0, c1, c2⟩, s₃)

/-- The prover's search for a proof-of-work witness of `bits` bits among `w, w + 1, …`, at most
`fuel` candidates: the first `w` for which the word sampled after observing `w` has its low `bits`
bits zero. The search only reads the oracle and the state. -/
def grindO (sep : DomainSep) (bits : ℕ) : ℕ → ℕ → ChallengerState →
    OracleComp ByteAns (Goldilocks × ChallengerState)
  | 0, _, s => .pure (Goldilocks.ofNat 0, s)
  | fuel + 1, w, s =>
    (sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits).bind fun p =>
      if p.1 = 0 then .pure (Goldilocks.ofNat w, p.2) else grindO sep bits fuel (w + 1) s

/-- A proof-of-work witness: none is needed at zero difficulty or from an exhausted state
(`Challenger.checkWitness`). -/
def powO (sep : DomainSep) (bits fuel : ℕ) (s : ChallengerState) :
    OracleComp ByteAns (Goldilocks × ChallengerState) :=
  if bits = 0 ∨ s.exhausted = true then .pure (Goldilocks.ofNat 0, s)
  else grindO sep bits fuel 0 s

/-- What a round samples: an extension element, the low bits of a word, or a proof-of-work
witness. -/
inductive SampleKind
  | ext3
  | bits (b : ℕ)
  | grind (b : ℕ)

/-- A sampled value. -/
inductive Sample
  | ext3 (e : GoldilocksExt3)
  | bits (n : ℕ)
  | witness (w : Goldilocks)

/-- One sample against the byte oracle. -/
def sampleKindO (sep : DomainSep) (grindFuel : ℕ) :
    SampleKind → ChallengerState → OracleComp ByteAns (Sample × ChallengerState)
  | .ext3, s => (sampleExt3O sep s).bind fun p => .pure (.ext3 p.1, p.2)
  | .bits b, s => (sampleBitsO sep s b).bind fun p => .pure (.bits p.1, p.2)
  | .grind b, s => (powO sep b grindFuel s).bind fun p => .pure (.witness p.1, p.2)

/-- A list of samples against the byte oracle, in order. -/
def schedO (sep : DomainSep) (grindFuel : ℕ) :
    List SampleKind → ChallengerState → OracleComp ByteAns (List Sample × ChallengerState)
  | [], s => .pure ([], s)
  | κ :: κs, s => (sampleKindO sep grindFuel κ s).bind fun p =>
      (schedO sep grindFuel κs p.2).bind fun q => .pure (p.1 :: q.1, q.2)

/-- The challenge procedure of round `i` of the hiding verifier: the samples `sched i` in the
transcript domain `v6ZkBatch`, read as a challenge of the round. -/
def shippedSamp {Ch : ℕ → Type} (sched : ℕ → List SampleKind)
    (read : (i : ℕ) → List Sample → Ch i) (grindFuel : ℕ) (i : ℕ) (s : ChallengerState) :
    OracleComp ByteAns (Ch i × ChallengerState) :=
  (schedO .v6ZkBatch grindFuel (sched i) s).bind fun p => .pure (read i p.1, p.2)

end Challenger

/-! ## The byte-level Fiat–Shamir prover -/

section Prover

/-- **The byte-level Fiat–Shamir prover**, `i` rounds from the challenger state `s`: in round `j`
it absorbs the bytes of its message `next j t` and samples the challenge of the round with the
oracle computation `samp j`. Returns the transcript and the final state. -/
def byteFsProve {Msg : Type} {Ch : ℕ → Type} (enc : Msg → ByteArray)
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (next : (i : ℕ) → Transcript Msg Ch i → Msg) :
    (i : ℕ) → ChallengerState → OracleComp ByteAns (Transcript Msg Ch i × ChallengerState)
  | 0, s => .pure (.nil, s)
  | i + 1, s => (byteFsProve enc samp next i s).bind fun p =>
      (samp i (p.2.observeBytes (enc (next i p.1)))).bind fun q =>
        .pure (p.1.snoc (next i p.1) q.1, q.2)

/-- The first `i ≤ k` rounds of a prover of the form `hNext` do not depend on the message of
round `k`. -/
theorem byteFsProve_hNext_prefix {Ch : ℕ → Type} {V0 : Type} (enc : Digest ⊕ V0 → ByteArray)
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState)) {k : ℕ}
    (hs : Fin k → Digest) (V V' : (∀ j : Fin k, Ch j) → V0) :
    ∀ i, i ≤ k → ∀ s, byteFsProve enc samp (Zk.Hiding.hNext k hs V) i s =
      byteFsProve enc samp (Zk.Hiding.hNext k hs V') i s
  | 0, _, _ => rfl
  | i + 1, h, s => by
    have hi : i < k := by omega
    have hm : ∀ t : Transcript (Digest ⊕ V0) Ch i,
        Zk.Hiding.hNext k hs V i t = Zk.Hiding.hNext k hs V' i t := fun t => by
      simp only [Zk.Hiding.hNext, dite_eq_left hi]
    simp only [byteFsProve, hm, byteFsProve_hNext_prefix enc samp hs V V' i (by omega) s]

/-- The bytes of a message: a commitment is observed as its 32 bytes. -/
def encMsg {V0 : Type} (encView : V0 → ByteArray) : Digest ⊕ V0 → ByteArray :=
  Sum.elim Digest.toBytes encView

variable {d WR m k : ℕ}

/-- **The honest byte-level hiding prover.** Its randomness is `k` uniform digests (the ideal
hiding commitments of rounds `i < k`) and the randomness of `realView`; round `k` sends the
algebraic view at the decoded challenges `dec cs` of the first `k` rounds; the output is the
`WireZk` encoding of the batch `toBatch τ` of the transcript `τ`. -/
noncomputable def hidingByteProve (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (init : ChallengerState) (_ : Unit) (t : Fin C.w → GoldilocksField[X])
    (ρ : (Fin k → Digest) × Zk.Hiding.Rand C WR) : OracleComp ByteAns ByteArray :=
  (byteFsProve (encMsg encView) samp
      (Zk.Hiding.hNext k ρ.1 fun c => Zk.Hiding.realView C (dec c) t ρ.2) (k + 1) init).bind
    fun p => .pure (Wire.encodeZkBatch (toBatch p.1))

/-- The witness-free code the simulator runs: `hidingByteProve` with the view replaced by
`assemble (dec cs) (core cs)` for a core sample `core cs` of every challenge vector `cs`. -/
noncomputable def hidingByteSimCode (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (init : ChallengerState) (_ : Unit)
    (ρ : (Fin k → Digest) × ∀ c : (∀ j : Fin k, Ch j), Zk.Hiding.Core C (dec c)) :
    OracleComp ByteAns ByteArray :=
  (byteFsProve (encMsg encView) samp
      (Zk.Hiding.hNext k ρ.1 fun c => Zk.Hiding.assemble (dec c) (ρ.2 c)) (k + 1) init).bind
    fun p => .pure (Wire.encodeZkBatch (toBatch p.1))

/-- **The byte-level simulator**: it draws the digests of the commitments, a core sample for
every challenge vector and `B` digests, runs `hidingByteSimCode` answering its fresh queries by
the drawn digests, and outputs the proof bytes and the programmed log. -/
noncomputable def hidingByteSim (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (init : ChallengerState) (B : ℕ) :
    Unit → ((Fin k → Digest) × ∀ c : (∀ j : Fin k, Ch j), Zk.Hiding.Core C (dec c)) ×
      (Fin B → Digest) → ByteArray × Log ByteAns :=
  progSim (hidingByteSimCode C samp dec encView toBatch init) B

end Prover

/-! ## The loss -/

/-- The algebraic bad-challenge term (`docs/hiding-zero-knowledge.md`): `ζ` in the base field
(`1 / p²`), the tensor randomizer weights not spanning `K` (`2 / p²`), a zero opening weight
(`kOpen / p³`). -/
noncomputable def algBad (kOpen : ℕ) : ℝ :=
  3 / (Goldilocks.order : ℝ) ^ 2 + kOpen / (Goldilocks.order : ℝ) ^ 3

/-- Exhausted rejection sampling: `nBase` base samples, each failing after `256` rejected words
with probability `((2³² − 1) / 2⁶⁴)²⁵⁶ < 2^-8192`. -/
noncomputable def rejBad (nBase : ℕ) : ℝ :=
  nBase * ChallengerUniform.rejectProb ChallengerState.rejectionFuel

/-- A transcript query of the honest run that is not fresh, among at most `nT` queries whose keys
start with a fresh uniform digest. -/
noncomputable def chainBad (nT : ℕ) : ℝ := (nT : ℝ) ^ 2 / 2 ^ 256

/-- The probability that a fixed query is one of the at most `nT` transcript queries of a run:
the first holds the uniform first commitment, every other starts with a fresh uniform digest. -/
noncomputable def keyUnpred (nT : ℕ) : ℝ := ((nT : ℝ) + 1) / 2 ^ 256

/-- **The loss of byte-level zero knowledge** against an adversary with `Q1` queries before the
proof (none after the proof enters). -/
noncomputable def byteZkLoss (kOpen nBase nT Q1 : ℕ) : ℝ :=
  algBad kOpen + rejBad nBase + chainBad nT + Q1 * (2 * keyUnpred nT)

/-! ## The statement and its obligations -/

section Statement

variable {d WR m k : ℕ}

/-- **Byte-level bad challenges.** For every choice of the commitments and of the message of round
`k`, the honest byte-level run of the first `k` rounds ends with challenges `cs` such that
`dec cs` is not `Good` with probability at most `ε`. -/
def HidingByteBad (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d) {Ch : ℕ → Type}
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray) (init : ChallengerState) (ε : ℝ) : Prop :=
  ∀ (hs : Fin k → Digest) (V : (∀ j : Fin k, Ch j) → Zk.Hiding.View C WR m),
    prob (fun p _ => ¬ Zk.Hiding.Good C (dec (Zk.Hiding.chals p.1)))
      (byteFsProve (encMsg encView) samp (Zk.Hiding.hNext k hs V) k init) [] ≤ ε

/-- **Byte-level honest-verifier zero knowledge from the bad-challenge bound.** For a circuit with
`ShapeOk`, if `HidingByteBad` holds with `ε`, the honest byte-level run and the lazily sampled run
of the simulator's code are within `ε` against every distinguisher.

Proof plan (no mathematical obstruction; bookkeeping not carried out here): split the randomness
into the commitments `hs` and the rest (`avg_prod`) and fix `hs`; by `byteFsProve_hNext_prefix`
and unfolding `byteFsProve` at `k + 1` (`hNext k hs V k t = .inr (V (chals t))`, `bind_assoc`),
both runs are `pre.bind (post · (msg ·))` with the same prefix `pre` and message `realView` resp.
`assemble`; on `Good` challenges the messages agree in distribution by `hiding_hvzk`
(`avg_comp_eq_of_unifMass`, `avg_eval`); conclude with `abs_avg_bind_sub_le_prob`. -/
def HidingByteHvzkFromBad (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d) {Ch : ℕ → Type}
    [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (init : ChallengerState) : Prop :=
  Zk.Hiding.ShapeOk C → ∀ ε : ℝ, HidingByteBad C samp dec encView init ε → ∀ Q2 : ℕ,
    LazyHvzk (fun (_ : Unit) t => Zk.Hiding.Honest C t)
      (hidingByteProve C samp dec encView toBatch init)
      (hidingByteSimCode C samp dec encView toBatch init) Q2 ε

/-- **The closed-form bad-challenge bound at the shipped challenger.**

Proof plan: (1) by `expect_eq_avg_decode`, the challenges of the first `k` rounds are the
decoding (rejection sampling, rehash chain) of uniform digests as long as every transcript query
is fresh; a query is not fresh only if two of at most `nT` uniform digests collide or one equals
the initial input, `chainBad nT`. (2) Along fresh digests each base sample is exactly uniform on
`[0, p)` given success (`ChallengerUniform.prob_rejectM_some`, `prob_ext3M_some`), and fails with
probability `rejectProb 256` per base sample, `rejBad nBase`. (3) For uniform challenges,
`¬ Good (dec cs)` has probability at most `algBad kOpen` (`fp3_baseField_prob_eq`,
`fp3_tensor4_span_failure_prob_le`, a union over the `kOpen` opening weights). The obstruction is
(3): it is a property of the shipped decoding `dec` (`ζ` the first extension sample of its round,
the randomizer weights tensor products of column and opening challenges), which is not formalised;
the query conditions of `Good` cost nothing (LDE points `7 · ωⁱ`). -/
def ShippedBadBound (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d) {Ch : ℕ → Type}
    (sched : ℕ → List SampleKind) (read : (i : ℕ) → List Sample → Ch i) (grindFuel : ℕ)
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray) (key : Wire.ZkKey)
    (kOpen nBase nT : ℕ) : Prop :=
  HidingByteBad C (shippedSamp sched read grindFuel) dec encView (v6ZkBatchInit key)
    (algBad kOpen + rejBad nBase + chainBad nT)

/-- **Unpredictability of the programmed queries**, of the honest prover and of the simulator:
every fixed query is a key of the final (resp. programmed) log with probability at most
`keyUnpred nT`.

Proof plan: every query of a run is a transcript query; the first is
`transcriptInput (input of v6ZkBatchInit key ++ h₀.toBytes)` with `h₀` the first commitment,
uniform when `0 < k` (`v6ZkBatchInit key` has an empty output buffer, so the first hash comes after
the first message); the input of every later one starts with the 32 bytes of the answer to an
earlier fresh query (`ChallengerState.sampleByte` sets the input buffer to the digest). A fixed
query is thus a key only if `h₀` or one of at most `nT` fresh uniform answers takes a fixed value.
Needs `nT` to bound the queries of a run of the prover and of the simulator's code. -/
def HidingByteUnpredictable (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d) {Ch : ℕ → Type}
    [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (init : ChallengerState) (B nT : ℕ) : Prop :=
  ProverUnpredictable (fun (_ : Unit) t => Zk.Hiding.Honest C t)
      (hidingByteProve C samp dec encView toBatch init) (keyUnpred nT) ∧
    SimUnpredictable (fun (_ : Unit) t => Zk.Hiding.Honest C t)
      (hidingByteSim C samp dec encView toBatch init B) (keyUnpred nT)

open Classical in
/-- **Byte-level zero knowledge of the hiding STARK at `ultraCompact400KBZk`.** Keyed BLAKE3 is
the byte oracle `ByteAns` (a uniformly random digest for every keyed input). The statement is the
circuit `C` (`Unit`), the witness a trace `t` with `Honest C t`. The honest prover outputs the
`WireZk` bytes of a batch whose algebraic part is `realView C (dec cs) t ρ` at the challenges
`cs` the verifier's challenger (`shippedSamp`, rejection sampling and rehash chain in the domain
`v6ZkBatch`, from `v6ZkBatchInit key`) derives; the simulator `hidingByteSim` does not see `t`,
outputs bytes and the log it programs. For every adversary whose first phase makes `Q1` queries
and whose second `Q2`, the real and simulated games differ by at most `byteZkLoss`:

`3/p² + kOpen/p³ + nBase · rejectProb 256 + nT² / 2²⁵⁶ + Q1 · 2 · (nT + 1) / 2²⁵⁶`.

Parameters: `B` bounds the queries of the simulator's code, `nT` those of a run of the first
`k + 1` rounds, `nBase` the base samples, `kOpen` the opening-weight factors of the randomizer. -/
def ByteLevelZk (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d) {Ch : ℕ → Type}
    [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (sched : ℕ → List SampleKind) (read : (i : ℕ) → List Sample → Ch i) (grindFuel : ℕ)
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (key : Wire.ZkKey) (B kOpen nBase nT : ℕ) : Prop :=
  ∀ (St : Type) (A1 : OracleComp ByteAns (Unit × (Fin C.w → GoldilocksField[X]) × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (Q1 Q2 : ℕ),
    A1.QueryBound Q1 → (∀ st π, (A2 st π).QueryBound Q2) →
      |realGame (fun (_ : Unit) t => Zk.Hiding.Honest C t) A1 A2
          (hidingByteProve C (shippedSamp sched read grindFuel) dec encView toBatch
            (v6ZkBatchInit key)) -
        simGame (fun (_ : Unit) t => Zk.Hiding.Honest C t) A1 A2
          (hidingByteSim C (shippedSamp sched read grindFuel) dec encView toBatch
            (v6ZkBatchInit key) B)| ≤
        byteZkLoss kOpen nBase nT Q1

open Classical in
/-- **`ByteLevelZk` from its three obligations**: byte-level HVZK from the bad-challenge bound,
the closed-form bad-challenge bound, and the unpredictability of the programmed queries. -/
theorem byteLevelZk_of (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d) {Ch : ℕ → Type}
    [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (sched : ℕ → List SampleKind) (read : (i : ℕ) → List Sample → Ch i) (grindFuel : ℕ)
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (key : Wire.ZkKey) {B kOpen nBase nT : ℕ} (hC : Zk.Hiding.ShapeOk C)
    (hB : ∀ s ρ, (hidingByteSimCode C (shippedSamp sched read grindFuel) dec encView toBatch
      (v6ZkBatchInit key) s ρ).QueryBound B)
    (hzk : HidingByteHvzkFromBad C (shippedSamp sched read grindFuel) dec encView toBatch
      (v6ZkBatchInit key))
    (hbad : ShippedBadBound C sched read grindFuel dec encView key kOpen nBase nT)
    (hU : HidingByteUnpredictable C (shippedSamp sched read grindFuel) dec encView toBatch
      (v6ZkBatchInit key) B nT) :
    ByteLevelZk C sched read grindFuel dec encView toBatch key B kOpen nBase nT := by
  intro St A1 A2 Q1 Q2 hA1 hA2
  have h1 : 0 ≤ algBad kOpen := by unfold algBad; positivity
  have h2 : 0 ≤ rejBad nBase := by
    unfold rejBad
    exact mul_nonneg (Nat.cast_nonneg _) (ChallengerUniform.rejectProb_nonneg _)
  have h3 : 0 ≤ chainBad nT := by unfold chainBad; positivity
  have hδ : 0 ≤ keyUnpred nT := by unfold keyUnpred; positivity
  refine (nizk_progSim (fun (_ : Unit) t => Zk.Hiding.Honest C t) A1 A2
    (hidingByteProve C (shippedSamp sched read grindFuel) dec encView toBatch (v6ZkBatchInit key))
    (hidingByteSimCode C (shippedSamp sched read grindFuel) dec encView toBatch
      (v6ZkBatchInit key)) hA1 hA2 hB (hzk hC _ hbad Q2) hU.1 hU.2 (by linarith) hδ hδ).trans
    (le_of_eq ?_)
  unfold byteZkLoss
  ring

end Statement

end Cryptix.CertiFRI.P3.ByteZk
