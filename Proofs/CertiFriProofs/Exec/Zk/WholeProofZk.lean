import CertiFriProofs.Exec.Zk.HidingProverComplete
import CertiFriProofs.Exec.Zk.HidingHeightsAveraged
import CertiFriProofs.P3.ByteZkObligations
import CertiFriProofs.P3.DecodeZk

/-!
# Zero knowledge of the whole hiding single proof

The view is the whole byte string `Wire.encodeZkSingle p` of the honest single proof `p`
(`HidingProver.hidingSingleProve`): commitments, Merkle paths, salts, FRI layers, final
polynomial, query answers and proof-of-work witnesses. Every keyed BLAKE3 evaluation is a query of
the byte oracle `ByteAns`.

## The prover

`wholeProve pk fuel algOf`: the statement is the claims, the witness `wt = (t, A₀)` the traces and
initial accumulators of the batch model `C : HCircuit` (relation `wholeRel`: `HHonest C t A₀` and
`claimsOf wt` the claims). The randomness is the algebraic randomness `r : Rand C WR` and the salt
tapes, finitely many uniform salts (`SaltRnd`, read as tapes by `saltsOf`). The algebraic part of
the prover, `algOf wt r : HidingAlg`, is a parameter.

## The simulator

`wholeProofSim` sees the statement only. Its randomness is a core sample of `assemble` for every
challenge record `x : Cf` (a finite reading `toC` of the run's challenges), salt tapes and `B`
digests `ω`. It runs the honest code twice, answering fresh queries by `ω` in order (`progRun`):

1. on the public algebraic part `dummy`: the challenges `c` of that run (`streamChal`) are a
   function of `ω` as long as the run's queries are fresh, since the challenger reads only the
   answers of its queries and the number of Merkle queries depends only on the dimensions;
2. on `lay c (assemble (dec x) (V x) (core x))`, `x = toC c`: the simulated view laid out as the
   algebraic part of a prover (the view's rows at the query positions of `c`, public dummy rows
   at the other leaves, the accumulators, opened values, round matrices and final polynomial of
   the view). With the same dimensions and fresh queries, this run draws the same challenges `c`,
   so the opened rows are the simulated ones; the unopened leaves hold dummy rows under fresh
   salts. Its log is the programmed log.

This is the composition of the algebraic simulator (`assemble` with a uniform `HCore`), simulated
commitments and openings in the manner of `openSim` (dummy rows at unopened positions, simulated
rows at opened ones, fresh salts), and the programming simulator `progSim`: the challenges are
fixed by the programmed answers before the view is laid out, which handles the interleaving of
view and challenges in the real transcript (accumulators before `α`, opened values before the
FRI rounds, the final polynomial before the query indices).

## The theorem

`nizk_hidingSingle`: against an adversary with `Q1` queries before the proof and `Q2` after,
`|realGame − simGame| ≤ (εfs + εbad) + Q1 * (δP + δS)` from:

* `SaltedFsComposition … εfs` (named, not proved): the hybrid step;
* `AlgRealizesRun`, `LayOpens`, `SameDims` (named): the layout links;
* `WholeBadBound … εbad` (named; reduced to the byte-challenger law by `wholeBadBound_of_law`);
* `ProverUnpredictable`, `SimUnpredictable` at the whole prover and simulator.

Proved here: `algGapLe_friGood` (the algebraic gap at a decoded challenge record is `0` when the
record satisfies `HGood` and `FriGood`, from `hiding_hvzk_heights_fri`, and `1` otherwise),
`hvzkRom_hidingSingle` (the HVZK bound from the hybrid step and the bad-challenge bound),
`nizk_hidingSingle`, `wholeBadBound_of_law` (the bad-challenge bound from the law of the
algebraic sample and `avg_algBad_betaBad_le`), and the closed-form loss `wholeZkLoss` with its
numeric value under explicit count budgets at the three hiding presets.
-/

namespace CertiFri.Zk.WholeProof

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 400000

open CertiFri CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Oracle.Program CertiFri.P3
open CertiFri.P3.ByteOracle
open CertiFri.P3.ByteZk (progRun algBad rejBad chainBad)
open CertiFri.Zk.HidingProver
open CertiFri.Zk.HidingHeights
open CertiFri.Merkle (dimsOf)
open Polynomial

/-! ## Hybrids of lazily sampled runs -/

section Hybrid

universe u v

variable {X : Type u} {Y : X → Type v} [DecidableEq X] [∀ x, Fintype (Y x)]
variable {St Wt Pf R₁ R₂ R₃ R' : Type*} [Fintype R₁] [Fintype R₂] [Fintype R₃] [Fintype R']

/-- Two witness-dependent lazily sampled runs, each followed by a distinguisher with at most `Q2`
queries from the final log, accept with probabilities within `ε`. -/
def LazyClose (Rel : St → Wt → Prop) (p₁ : St → Wt → R₁ → OracleComp Y Pf)
    (p₂ : St → Wt → R₂ → OracleComp Y Pf) (Q2 : ℕ) (ε : ℝ) : Prop :=
  ∀ s w, Rel s w → ∀ D : Pf → OracleComp Y Bool, (∀ π, (D π).QueryBound Q2) →
    |avg (fun r => expect (fun π P => expect accept (D π) P) (p₁ s w r) []) -
      avg (fun r => expect (fun π P => expect accept (D π) P) (p₂ s w r) [])| ≤ ε

theorem LazyClose.trans {Rel : St → Wt → Prop} {p₁ : St → Wt → R₁ → OracleComp Y Pf}
    {p₂ : St → Wt → R₂ → OracleComp Y Pf} {p₃ : St → Wt → R₃ → OracleComp Y Pf} {Q2 : ℕ}
    {ε₁ ε₂ : ℝ} (h₁ : LazyClose Rel p₁ p₂ Q2 ε₁) (h₂ : LazyClose Rel p₂ p₃ Q2 ε₂) :
    LazyClose Rel p₁ p₃ Q2 (ε₁ + ε₂) := fun s w hR D hD =>
  (abs_sub_le _ _ _).trans (add_le_add (h₁ s w hR D hD) (h₂ s w hR D hD))

/-- A hybrid followed by a simulator: `HvzkRom` of the hybrid transfers to every prover that is
`LazyClose` to it. -/
theorem HvzkRom.of_lazyClose {Rel : St → Wt → Prop} {p₁ : St → Wt → R₁ → OracleComp Y Pf}
    {p₂ : St → Wt → R₂ → OracleComp Y Pf} {sim : St → R' → Pf × Log Y} {Q2 : ℕ} {ε₁ ε₂ : ℝ}
    (h₁ : LazyClose Rel p₁ p₂ Q2 ε₁) (h₂ : HvzkRom Rel p₂ sim Q2 ε₂) :
    HvzkRom Rel p₁ sim Q2 (ε₁ + ε₂) := fun s w hR D hD =>
  (abs_sub_le _ _ _).trans (add_le_add (h₁ s w hR D hD) (h₂ s w hR D hD))

end Hybrid

/-! ## Finite salt randomness -/

section Salts

/-- Uniform salts: `nF + 3` tapes (stage 1, stage 2, quotient, `nF` folding rounds), each
holding a salt for every log height `< H` and every row `< L`. -/
abbrev SaltRnd (nF H L : ℕ) : Type := Fin (nF + 3) → Fin H → Fin L → Wire.Salt

/-- A finite salt table read as a tape; the default salt outside the table. -/
def tapeOf {H L : ℕ} (σ : Fin H → Fin L → Wire.Salt) : SaltTape := fun h j =>
  if hh : h < H then if hj : j < L then σ ⟨h, hh⟩ ⟨j, hj⟩ else default else default

/-- The salt tapes of the prover. -/
def saltsOf {nF H L : ℕ} (σ : SaltRnd nF H L) : HidingSalts where
  stage1 := tapeOf (σ ⟨0, by omega⟩)
  stage2 := tapeOf (σ ⟨1, by omega⟩)
  quotient := tapeOf (σ ⟨2, by omega⟩)
  fri i := if hi : i < nF then tapeOf (σ ⟨i + 3, by omega⟩) else fun _ _ => default

end Salts

/-! ## The prover -/

section Prover

variable {n w S P R WR : ℕ}

/-- The witness: the traces and the initial accumulators. -/
abbrev Wit (n w P : ℕ) : Type := (Fin n → Fin w → GoldilocksField[X]) × (Fin P → Fp3Model)

/-- The relation: an honest witness that publishes the claims. -/
def wholeRel (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : Wit n w P → ByteZk.Claims) : ByteZk.Claims → Wit n w P → Prop :=
  fun cl wt => HHonest C wt.1 wt.2 ∧ claimsOf wt = cl

/-- **The whole-proof prover**: the bytes of the honest single proof for the algebraic part
`algOf wt r` and the salt tapes `saltsOf σ`. -/
def wholeProve (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (nF H L : ℕ) :
    ByteZk.Claims → Wit n w P → Rand C WR × SaltRnd nF H L → OracleComp ByteAns ByteArray :=
  fun cl wt ρ => hidingSingleProve pk (algOf wt ρ.1) (saltsOf ρ.2) cl fuel

end Prover

/-! ## The simulator -/

section Simulator

variable {n w S P R WR nF H L : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf] {β : Type}

/-- The oracle a log answers: the entry of the first query of `x`, a default digest if none. -/
def logOracle (l : Log ByteAns) : DomainSep.KeyedInput → Digest :=
  l.toFun fun _ => default

/-- The challenges of the honest run on the algebraic part `alg`, answered by the stream `ω`:
the run's challenges against the oracle its programmed log defines. -/
def streamChal (pk : ProvingKey) (fuel : ℕ) (alg : HidingAlg) (cl : ByteZk.Claims)
    (σ : SaltRnd nF H L) {B : ℕ} (ω : Fin B → Digest) : RunChal :=
  runChalOf (logOracle (progRun (hidingSingleProofO pk alg (saltsOf σ) cl fuel) []
    (List.ofFn ω)).2) pk alg (saltsOf σ) cl fuel

/-- **The whole-proof simulator.** From the claims, a core sample for every challenge record, salt
tapes and `B` digests: read the challenges `c` of the stream run on `dummy`; lay the simulated view
at `toC c` out as an algebraic part (`lay`); output the bytes and the programmed log of the stream
run on it. -/
noncomputable def wholeProofSim (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (nF H L B : ℕ) :
    ByteZk.Claims → ((∀ x : Cf, HCore (dec x)) × SaltRnd nF H L × (Fin B → Digest)) →
      ByteArray × Log ByteAns :=
  fun cl ρ =>
    let c := streamChal pk fuel dummy cl ρ.2.1 ρ.2.2
    progRun (hidingSingleProve pk (lay c (assemble (dec (toC c)) (V (toC c)) (ρ.1 (toC c))))
      (saltsOf ρ.2.1) cl fuel) [] (List.ofFn ρ.2.2)

end Simulator

/-! ## The named obligations -/

section Obligations

variable {n w S P R WR nF H L : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf] {β : Type}

/-- **The algebraic part of the honest proof is the image of the honest view at the run's
challenges.** For every oracle `G`, salt tapes and algebraic randomness `r`, the algebraic part
(`algPartOf`: opened values, accumulators, opened input rows, sibling values, final polynomial) of
the honest proof on `algOf wt r` is `pub c (realView C (dec x) (V x) t A₀ r)`, `c` the run's
challenges and `x = toC c`. As `HidingProver.AlgRealizes`, with the view map `V` indexed by the
run's challenge record (the FRI view depends on the folding challenges, which `HChal` does not
hold). -/
def AlgRealizesRun (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (cl : ByteZk.Claims) (fuel : ℕ)
    (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (wt : Wit n w P) : Prop :=
  ∀ (r : Rand C WR) (G : DomainSep.KeyedInput → Digest) (salts : HidingSalts),
    algPartOf (hidingSingleProofOf G pk (algOf wt r) salts cl fuel) =
      pub (runChalOf G pk (algOf wt r) salts cl fuel)
        (realView C (dec (toC (runChalOf G pk (algOf wt r) salts cl fuel)))
          (V (toC (runChalOf G pk (algOf wt r) salts cl fuel))) wt.1 wt.2 r)

/-- **The layout of a view opens that view.** If the honest run on `lay c v` draws the challenges
`c`, the algebraic part of its proof is `pub c v`. -/
def LayOpens (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey)
    (cl : ByteZk.Claims) (fuel : ℕ) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) : Prop :=
  ∀ c v (G : DomainSep.KeyedInput → Digest) (salts : HidingSalts),
    runChalOf G pk (lay c v) salts cl fuel = c →
      algPartOf (hidingSingleProofOf G pk (lay c v) salts cl fuel) = pub c v

/-- Two algebraic parts commit to matrices of the same dimensions at every challenge, so their
commitments make the same number of queries. -/
def SameDims (a b : HidingAlg) : Prop :=
  dimsOf a.stage1 = dimsOf b.stage1 ∧
    (∀ x y, dimsOf (a.stage2 x y) = dimsOf (b.stage2 x y)) ∧
    (∀ x y z, dimsOf (a.quotient x y z) = dimsOf (b.quotient x y z)) ∧
    ∀ ch sched betas i, dimsOf [a.friRound ch sched betas i] = dimsOf [b.friRound ch sched betas i]

/-- **The algebraic gap at a challenge record** is at most `g x`: against every test with values
in `[0, 1]`, the honest view of `wt` and the simulated view at `dec x` differ by at most `g x`. -/
def AlgGapLe (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (dec : Cf → HChal C WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β) (wt : Wit n w P) (g : Cf → ℝ) :
    Prop :=
  ∀ x (T : HView (dec x) β → ℝ), (∀ v, 0 ≤ T v) → (∀ v, T v ≤ 1) →
    |avg (fun r : Rand C WR => T (realView C (dec x) (V x) wt.1 wt.2 r)) -
      avg (fun core : HCore (dec x) => T (assemble (dec x) (V x) core))| ≤ g x

/-- **The salted Fiat–Shamir composition (the hybrid step).** For an honest witness whose
algebraic part the view realizes (`AlgRealizesRun`), a layout that opens its view (`LayOpens`)
and dimensions that agree (`SameDims`), and every bound `g` on the algebraic gap: every
distinguisher with at most `Q2` queries separates the whole prover (lazily sampled, uniform
algebraic randomness and salts) from `wholeProofSim` (its programmed log) by at most `εfs` plus
the average of `g` at the challenge record of the stream run on `dummy`.

The argument this asserts: (1) the lazily sampled honest run equals its stream run on `B`
uniform answers except when a query repeats a key (`abs_expect_sub_avg_stream`; the freshness of
every salted tree, `avg_prob_notFresh_mmcs`, and of the transcript chain); (2) with fresh
queries the stream runs on `algOf wt r`, `dummy` and `lay c v` draw the same challenges `c`, a
function of the answers; (3) the proof bytes and the log of a stream run are a function of the
answers, the opened rows and salts, the opened values and the entries of the unopened salted
leaves, which are hidden keys (`abs_avg_expect_agree_sub_le`, the hidden-leaf term of
`hvzkRom_mmcs`); (4) given `c`, the opened part is `pub c` of the honest view (resp. of the
simulated view), whose laws differ by at most `g (toC c)`. -/
def SaltedFsComposition (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (nF H L B Q2 : ℕ) (εfs : ℝ) :
    Prop :=
  ∀ cl wt, wholeRel C claimsOf cl wt →
    AlgRealizesRun C pk algOf cl fuel toC dec V pub wt → LayOpens C pk cl fuel toC dec lay pub →
    (∀ r c v, SameDims (algOf wt r) (lay c v)) → (∀ c v, SameDims dummy (lay c v)) →
    ∀ g : Cf → ℝ, (∀ x, 0 ≤ g x) → AlgGapLe C dec V wt g →
    ∀ D : ByteArray → OracleComp ByteAns Bool, (∀ π, (D π).QueryBound Q2) →
      |avg (fun ρ : Rand C WR × SaltRnd nF H L => expect (fun π P => expect accept (D π) P)
          (wholeProve C pk fuel algOf nF H L cl wt ρ) []) -
        avg (fun ρ' => expect accept
          (D (wholeProofSim C pk fuel dummy toC dec V lay nF H L B cl ρ').1)
          (wholeProofSim C pk fuel dummy toC dec V lay nF H L B cl ρ').2)| ≤
        εfs + avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
          g (toC (streamChal pk fuel dummy cl σω.1 σω.2)))

/-- **The bad-challenge bound of the stream run**: for every claims, the challenge record of the
stream run on `dummy` (uniform salts and answers) fails `Good` with probability at most `ε`. -/
def WholeBadBound (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) (toC : RunChal → Cf)
    (Good : Cf → Prop) (nF H L B : ℕ) (ε : ℝ) : Prop :=
  ∀ cl : ByteZk.Claims, avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
    DecodeZk.ind (¬ Good (toC (streamChal pk fuel dummy cl σω.1 σω.2)))) ≤ ε

/-- **The law of the algebraic sample of the stream run is close to uniform**: for every claims
and every test `f` with values in `[0, 1]`, the expectation of `f` at the algebraic sample
`toAlg (toC c)` of the stream run's challenges is at most its uniform average plus `δ`. This is
`ByteZk.AlgLawClose` for the whole transcript (`δ = chainBad nT + rejBad nBase` expected). -/
def StreamAlgLaw {kOpen : ℕ} (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (toC : RunChal → Cf) (toAlg : Cf → DecodeZk.AlgSample kOpen) (nF H L B : ℕ) (δ : ℝ) : Prop :=
  ∀ (cl : ByteZk.Claims) (f : DecodeZk.AlgSample kOpen → ℝ), (∀ a, 0 ≤ f a) → (∀ a, f a ≤ 1) →
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
      f (toAlg (toC (streamChal pk fuel dummy cl σω.1 σω.2)))) ≤ avg f + δ

end Obligations

/-! ## The algebraic gap -/

section Gap

variable {n w S P R WR : ℕ} {Cf : Type}

/-- Good challenge records: `HGood` and the FRI conditions of `hiding_hvzk_heights_fri`. -/
def FriGoodAt (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (dec : Cf → HChal C WR)
    (rs : Cf → List (ℕ × Fp3Model)) (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model)
    (s : Cf → Fin R → Fp3Model) (x : Cf) : Prop :=
  HGood C (dec x) ∧ ByteZk.FriGood C (dec x) (rs x) (Q x) (Pq x) (s x)

/-- The multi-arity FRI view at the record `x`, read through `er x`. -/
noncomputable def friV {β : Type} (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model)
    (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model) (s : Cf → Fin R → Fp3Model)
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β) (x : Cf) :
    Fp3Model[X] → (Fin R → Fp3Model[X]) → β :=
  fun G W => er x (friMap (rs x) (cw x) (Q x) (Pq x) (s x) G W)

/-- **The algebraic gap is the indicator of a bad record** (`hiding_hvzk_heights_fri`): on a good
record the honest and simulated views have the same law, elsewhere both tests lie in `[0, 1]`. -/
theorem algGapLe_friGood (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (hC : HShapeOk C)
    (hR : 0 < R) (dec : Cf → HChal C WR) (rs : Cf → List (ℕ × Fp3Model))
    (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model)
    (s : Cf → Fin R → Fp3Model) {β : Type} (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (wt : Wit n w P) (hw : HHonest C wt.1 wt.2) :
    AlgGapLe C dec (friV rs cw Q Pq s er) wt
      (fun x => DecodeZk.ind (¬ FriGoodAt C dec rs Q Pq s x)) := by
  intro x T hT0 hT1
  by_cases hg : FriGoodAt C dec rs Q Pq s x
  · obtain ⟨hG, hF⟩ := hg
    have hmass := fun y => hiding_hvzk_heights_fri hC hG hw hF.hlen hR hF.hrs hF.hA (cw x) (Q x)
      (Pq x) hF.hQP hF.hxQ hF.hβ hF.hinj hF.hdisj hF.hD hF.hEdeg (s x) hF.hPt hF.hnW y
    have heq := Zk.Hiding.avg_comp_eq_of_unifMass hmass
      (fun v => T (v.1, v.2.1, er x v.2.2))
    have e : avg (fun r : Rand C WR => T (realView C (dec x) (friV rs cw Q Pq s er x) wt.1 wt.2 r))
        = avg (fun core : HCore (dec x) => T (assemble (dec x) (friV rs cw Q Pq s er x) core)) :=
      heq
    rw [e, sub_self, abs_zero]
    exact DecodeZk.ind_nonneg _
  · have h1 : DecodeZk.ind (¬ FriGoodAt C dec rs Q Pq s x) = 1 := by
      unfold DecodeZk.ind
      simp [hg]
    show |_ - _| ≤ DecodeZk.ind (¬ FriGoodAt C dec rs Q Pq s x)
    rw [h1, abs_le]
    have a0 := le_avg_of_le (R := Rand C WR)
      (fun r => hT0 (realView C (dec x) (friV rs cw Q Pq s er x) wt.1 wt.2 r))
    have a1 := avg_le_of_le (R := Rand C WR)
      (fun r => hT1 (realView C (dec x) (friV rs cw Q Pq s er x) wt.1 wt.2 r))
    have b0 := le_avg_of_le (R := HCore (dec x))
      (fun core => hT0 (assemble (dec x) (friV rs cw Q Pq s er x) core))
    have b1 := avg_le_of_le (R := HCore (dec x))
      (fun core => hT1 (assemble (dec x) (friV rs cw Q Pq s er x) core))
    constructor <;> linarith

end Gap

/-! ## The bad-challenge bound from the law of the algebraic sample -/

section Bad

variable {n w S P R WR nF H L : ℕ} {Cf : Type}

/-- **`WholeBadBound` from the law of the algebraic sample**: if every record whose algebraic
sample is not bad is good, the stream run's record fails `Good` with probability at most
`algBad kOpen + 2 / p³ + δ`. -/
theorem wholeBadBound_of_law {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (pk : ProvingKey) (fuel : ℕ)
    (dummy : HidingAlg) (toC : RunChal → Cf) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Good : Cf → Prop)
    (hgood : ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) → Good x)
    {B : ℕ} {δ : ℝ} (hlaw : StreamAlgLaw pk fuel dummy toC toAlg nF H L B δ) :
    WholeBadBound pk fuel dummy toC Good nF H L B
      (algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 + δ) := by
  intro cl
  let f : DecodeZk.AlgSample kOpen → ℝ := fun a =>
    DecodeZk.ind (DecodeZk.AlgBad oR a ∨ DecodeZk.BetaBad a)
  have hf0 : ∀ a, 0 ≤ f a := fun a => DecodeZk.ind_nonneg _
  have hf1 : ∀ a, f a ≤ 1 := fun a => by
    show DecodeZk.ind _ ≤ 1
    unfold DecodeZk.ind
    split <;> norm_num
  have hpt : ∀ σω : SaltRnd nF H L × (Fin B → Digest),
      DecodeZk.ind (¬ Good (toC (streamChal pk fuel dummy cl σω.1 σω.2))) ≤
        f (toAlg (toC (streamChal pk fuel dummy cl σω.1 σω.2))) := fun σω =>
    DecodeZk.ind_mono fun hng => by
      by_contra hb
      exact hng (hgood _ hb)
  calc _ ≤ avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
          f (toAlg (toC (streamChal pk fuel dummy cl σω.1 σω.2)))) := avg_mono hpt
    _ ≤ avg f + δ := hlaw cl f hf0 hf1
    _ ≤ algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 + δ := by
        have := DecodeZk.avg_algBad_betaBad_le oR
        linarith

end Bad

/-! ## The theorem -/

section Main

variable {n w S P R WR nF H L : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

/-- **HVZK of the whole single proof.** From the hybrid step, the layout links and the
bad-challenge bound: `HvzkRom` of `wholeProve` against `wholeProofSim` with loss `εfs + εbad`. -/
theorem hvzkRom_hidingSingle (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (hC : HShapeOk C) (hR : 0 < R) (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey)
    (fuel : ℕ) (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg)
    (toC : RunChal → Cf) (dec : Cf → HChal C WR) (rs : Cf → List (ℕ × Fp3Model))
    (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model)
    (s : Cf → Fin R → Fp3Model) {β : Type} (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) {B Q2 : ℕ} {εfs εbad : ℝ}
    (hcomp : SaltedFsComposition C claimsOf pk fuel algOf dummy toC dec (friV rs cw Q Pq s er)
      lay pub nF H L B Q2 εfs)
    (hreal : ∀ cl wt, wholeRel C claimsOf cl wt →
      AlgRealizesRun C pk algOf cl fuel toC dec (friV rs cw Q Pq s er) pub wt)
    (hlay : ∀ cl, LayOpens C pk cl fuel toC dec lay pub)
    (hdimR : ∀ wt r c v, SameDims (algOf wt r) (lay c v)) (hdimD : ∀ c v, SameDims dummy (lay c v))
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAt C dec rs Q Pq s) nF H L B εbad) :
    HvzkRom (wholeRel C claimsOf) (wholeProve C pk fuel algOf nF H L)
      (wholeProofSim C pk fuel dummy toC dec (friV rs cw Q Pq s er) lay nF H L B) Q2
      (εfs + εbad) := by
  intro cl wt hR' D hD
  have hg := algGapLe_friGood C hC hR dec rs cw Q Pq s er wt hR'.1
  have h := hcomp cl wt hR' (hreal cl wt hR') (hlay cl) (hdimR wt) hdimD
    (fun x => DecodeZk.ind (¬ FriGoodAt C dec rs Q Pq s x)) (fun _ => DecodeZk.ind_nonneg _) hg
    D hD
  exact h.trans (add_le_add le_rfl (hbad cl))

open Classical in
/-- **Zero knowledge of the whole hiding single proof.** Against an adversary whose first phase
makes at most `Q1` queries and whose second at most `Q2`, the real game (the bytes of the honest
single proof, uniform algebraic randomness and salts) and the simulated game (`wholeProofSim`,
which sees the claims only) differ by at most `(εfs + εbad) + Q1 * (δP + δS)`. -/
theorem nizk_hidingSingle (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (hC : HShapeOk C) (hR : 0 < R) (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey)
    (fuel : ℕ) (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg)
    (toC : RunChal → Cf) (dec : Cf → HChal C WR) (rs : Cf → List (ℕ × Fp3Model))
    (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model)
    (s : Cf → Fin R → Fp3Model) {β : Type} (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) {B Q1 Q2 : ℕ}
    {εfs εbad δP δS : ℝ}
    (hcomp : SaltedFsComposition C claimsOf pk fuel algOf dummy toC dec (friV rs cw Q Pq s er)
      lay pub nF H L B Q2 εfs)
    (hreal : ∀ cl wt, wholeRel C claimsOf cl wt →
      AlgRealizesRun C pk algOf cl fuel toC dec (friV rs cw Q Pq s er) pub wt)
    (hlay : ∀ cl, LayOpens C pk cl fuel toC dec lay pub)
    (hdimR : ∀ wt r c v, SameDims (algOf wt r) (lay c v)) (hdimD : ∀ c v, SameDims dummy (lay c v))
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAt C dec rs Q Pq s) nF H L B εbad)
    (hP : ProverUnpredictable (wholeRel C claimsOf)
      (wholeProve C pk fuel algOf nF H L) δP)
    (hS : SimUnpredictable (wholeRel C claimsOf)
      (wholeProofSim C pk fuel dummy toC dec (friV rs cw Q Pq s er) lay nF H L B) δS)
    (hεfs : 0 ≤ εfs) (hεbad : 0 ≤ εbad) (hδP : 0 ≤ δP) (hδS : 0 ≤ δS) {St : Type}
    (A1 : OracleComp ByteAns (ByteZk.Claims × Wit n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : A1.QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (wholeRel C claimsOf) A1 A2
        (wholeProve C pk fuel algOf nF H L) -
      simGame (wholeRel C claimsOf) A1 A2
        (wholeProofSim C pk fuel dummy toC dec (friV rs cw Q Pq s er) lay nF H L B)| ≤
      (εfs + εbad) + Q1 * (δP + δS) :=
  nizk_of_hvzkRom _ A1 A2 _ _ hA1 hA2
    (hvzkRom_hidingSingle C hC hR claimsOf pk fuel algOf dummy toC dec rs cw Q Pq s er lay pub
      hcomp hreal hlay hdimR hdimD hbad) hP hS (by linarith) hδP hδS

end Main

/-! ## The closed-form loss -/

section Loss

/-- The salted Fiat–Shamir term, for `LS` salted hash inputs, `NN` compressions, `U` unopened
salted leaves, `nT` transcript and grinding queries (`M = LS + NN + nT` queries in all) and `Q2`
queries after the proof: a salted query hits a present key (`LS · M / 2¹²⁸`), a compression or a
transcript query does (`(NN + nT) · M / 2²⁵⁶`), and the unopened leaves are hidden keys of the
log for the `Q2 + M` later queries, on the honest and the simulated side
(`2 · (Q2 + M) · U / 2¹²⁸`). This is the shape of `hvzkRom_mmcs` summed over the trees, with the
transcript queries counted as compressions. -/
noncomputable def fsLoss (Q2 LS NN U nT : ℕ) : ℝ :=
  (LS : ℝ) * (((LS : ℝ) + NN + nT) / 2 ^ 128) + ((NN : ℝ) + nT) * (((LS : ℝ) + NN + nT) / 2 ^ 256)
    + 2 * (((Q2 : ℝ) + LS + NN + nT) * ((U : ℝ) / 2 ^ 128))

/-- The bad-challenge term: the uniform bound of `avg_algBad_betaBad_le` and the law of the byte
challenger (rejection failures and transcript chain collisions). -/
noncomputable def badLoss (kOpen nBase nT : ℕ) : ℝ :=
  algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 + rejBad nBase + chainBad nT

/-- The unpredictability term of one side: a fixed query is a salted input (`LS / 2¹²⁸`) or
starts with one of the uniform answers or the first commitment (`(NN + nT + 1) / 2²⁵⁶`). -/
noncomputable def unpredLoss (LS NN nT : ℕ) : ℝ :=
  (LS : ℝ) / 2 ^ 128 + ((NN : ℝ) + nT + 1) / 2 ^ 256

/-- **The loss of whole-proof zero knowledge.** -/
noncomputable def wholeZkLoss (Q1 Q2 kOpen nBase LS NN U nT : ℕ) : ℝ :=
  (fsLoss Q2 LS NN U nT + badLoss kOpen nBase nT) +
    Q1 * (unpredLoss LS NN nT + unpredLoss LS NN nT)

theorem fsLoss_nonneg (Q2 LS NN U nT : ℕ) : 0 ≤ fsLoss Q2 LS NN U nT := by
  unfold fsLoss; positivity

theorem badLoss_nonneg (kOpen nBase nT : ℕ) : 0 ≤ badLoss kOpen nBase nT := by
  unfold badLoss rejBad
  have h1 : 0 ≤ algBad kOpen := by unfold algBad; positivity
  have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) nBase)
    (ChallengerUniform.rejectProb_nonneg ChallengerState.rejectionFuel)
  have h3 : 0 ≤ chainBad nT := by unfold chainBad; positivity
  have h4 : (0 : ℝ) ≤ 2 / (Goldilocks.order : ℝ) ^ 3 := by positivity
  linarith

theorem unpredLoss_nonneg (LS NN nT : ℕ) : 0 ≤ unpredLoss LS NN nT := by
  unfold unpredLoss; positivity

/-- **The loss under explicit budgets**: at most `2⁶⁴` queries on either side, at most `2³⁷`
salted inputs, compressions and unopened leaves, at most `2⁴⁰` transcript and grinding queries,
at most `64` opening challenges and `2⁴⁰` base samples: the loss is below `2⁻²⁴`. The dominant
terms are the hidden leaves against `Q2` later queries and the salted keys against `Q1` earlier
queries, both `≈ 2⁶⁴ · 2³⁷ / 2¹²⁸` for 16-byte salts. -/
theorem wholeZkLoss_le {Q1 Q2 kOpen nBase LS NN U nT : ℕ} (hQ1 : Q1 ≤ 2 ^ 64) (hQ2 : Q2 ≤ 2 ^ 64)
    (hk : kOpen ≤ 64) (hb : nBase ≤ 2 ^ 40) (hLS : LS ≤ 2 ^ 37) (hNN : NN ≤ 2 ^ 37)
    (hU : U ≤ 2 ^ 37) (hnT : nT ≤ 2 ^ 40) :
    wholeZkLoss Q1 Q2 kOpen nBase LS NN U nT ≤ 1 / 2 ^ 24 := by
  have q1 : (Q1 : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hQ1
  have q2 : (Q2 : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hQ2
  have k : (kOpen : ℝ) ≤ 64 := by exact_mod_cast hk
  have b : (nBase : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hb
  have ls : (LS : ℝ) ≤ 2 ^ 37 := by exact_mod_cast hLS
  have nn : (NN : ℝ) ≤ 2 ^ 37 := by exact_mod_cast hNN
  have u : (U : ℝ) ≤ 2 ^ 37 := by exact_mod_cast hU
  have t : (nT : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hnT
  have q1' : (0 : ℝ) ≤ Q1 := Nat.cast_nonneg _
  have q2' : (0 : ℝ) ≤ Q2 := Nat.cast_nonneg _
  have k' : (0 : ℝ) ≤ kOpen := Nat.cast_nonneg _
  have b' : (0 : ℝ) ≤ nBase := Nat.cast_nonneg _
  have ls' : (0 : ℝ) ≤ LS := Nat.cast_nonneg _
  have nn' : (0 : ℝ) ≤ NN := Nat.cast_nonneg _
  have u' : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have t' : (0 : ℝ) ≤ nT := Nat.cast_nonneg _
  have hrej := ChallengerUniform.rejectProb_rejectionFuel_lt
  have hrej0 := ChallengerUniform.rejectProb_nonneg ChallengerState.rejectionFuel
  have hp : (Goldilocks.order : ℝ) = 2 ^ 64 - (2 ^ 32 - 1) := ChallengerUniform.order_real
  -- each term, bounded by its value at the budgets
  have hM : (LS : ℝ) + NN + nT ≤ 2 ^ 41 := by linarith
  have f1 : (LS : ℝ) * (((LS : ℝ) + NN + nT) / 2 ^ 128) ≤ 2 ^ 37 * (2 ^ 41 / 2 ^ 128) := by
    apply mul_le_mul ls (div_le_div_of_nonneg_right hM (by positivity)) (by positivity)
      (by positivity)
  have f2 : ((NN : ℝ) + nT) * (((LS : ℝ) + NN + nT) / 2 ^ 256) ≤
      2 ^ 41 * (2 ^ 41 / 2 ^ 256) := by
    apply mul_le_mul (by linarith) (div_le_div_of_nonneg_right hM (by positivity))
      (by positivity) (by positivity)
  have f3 : ((Q2 : ℝ) + LS + NN + nT) * ((U : ℝ) / 2 ^ 128) ≤
      (2 ^ 64 + 2 ^ 41) * (2 ^ 37 / 2 ^ 128) := by
    apply mul_le_mul (by linarith) (div_le_div_of_nonneg_right u (by positivity))
      (by positivity) (by positivity)
  have hfs : fsLoss Q2 LS NN U nT ≤ 2 ^ 37 * (2 ^ 41 / 2 ^ 128) + 2 ^ 41 * (2 ^ 41 / 2 ^ 256) +
      2 * ((2 ^ 64 + 2 ^ 41) * (2 ^ 37 / 2 ^ 128)) := by
    unfold fsLoss; linarith
  have hpos : (0 : ℝ) < Goldilocks.order := by rw [hp]; norm_num
  have g2 : 3 / (Goldilocks.order : ℝ) ^ 2 ≤ 3 / 2 ^ 126 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [hp]; norm_num
  have g3 : (kOpen : ℝ) / (Goldilocks.order : ℝ) ^ 3 ≤ 64 / 2 ^ 189 := by
    apply div_le_div₀ (by norm_num) k (by positivity)
    rw [hp]; norm_num
  have g3' : 2 / (Goldilocks.order : ℝ) ^ 3 ≤ 2 / 2 ^ 189 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [hp]; norm_num
  have hr : (nBase : ℝ) * ChallengerUniform.rejectProb ChallengerState.rejectionFuel ≤
      2 ^ 40 * (1 / 2 ^ 32) ^ 256 :=
    mul_le_mul b hrej.le hrej0 (by positivity)
  have hc : (nT : ℝ) ^ 2 / 2 ^ 256 ≤ (2 ^ 40) ^ 2 / 2 ^ 256 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ t' t 2) (by positivity)
  have hbad : badLoss kOpen nBase nT ≤ 3 / 2 ^ 126 + 64 / 2 ^ 189 + 2 / 2 ^ 189 +
      2 ^ 40 * (1 / 2 ^ 32) ^ 256 + (2 ^ 40) ^ 2 / 2 ^ 256 := by
    unfold badLoss algBad rejBad chainBad; linarith
  have hu : unpredLoss LS NN nT ≤ 2 ^ 37 / 2 ^ 128 + (2 ^ 41 + 1) / 2 ^ 256 := by
    unfold unpredLoss
    have e1 : (LS : ℝ) / 2 ^ 128 ≤ 2 ^ 37 / 2 ^ 128 :=
      div_le_div_of_nonneg_right ls (by positivity)
    have e2 : ((NN : ℝ) + nT + 1) / 2 ^ 256 ≤ (2 ^ 41 + 1) / 2 ^ 256 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hu0 := unpredLoss_nonneg LS NN nT
  have hq : (Q1 : ℝ) * (unpredLoss LS NN nT + unpredLoss LS NN nT) ≤
      2 ^ 64 * (2 * (2 ^ 37 / 2 ^ 128 + (2 ^ 41 + 1) / 2 ^ 256)) :=
    mul_le_mul q1 (by linarith) (by linarith) (by positivity)
  unfold wholeZkLoss
  have : (2 ^ 37 * (2 ^ 41 / 2 ^ 128) + 2 ^ 41 * (2 ^ 41 / 2 ^ 256) +
      2 * ((2 ^ 64 + 2 ^ 41) * (2 ^ 37 / 2 ^ 128)) : ℝ) +
      (3 / 2 ^ 126 + 64 / 2 ^ 189 + 2 / 2 ^ 189 + 2 ^ 40 * (1 / 2 ^ 32) ^ 256 +
        (2 ^ 40) ^ 2 / 2 ^ 256) +
      2 ^ 64 * (2 * (2 ^ 37 / 2 ^ 128 + (2 ^ 41 + 1) / 2 ^ 256)) ≤ 1 / 2 ^ 24 := by
    norm_num
  linarith

end Loss

/-! ## The shipped hiding presets -/

section Presets

variable {n w S P R WR nF H L : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

open Classical in
/-- **Zero knowledge of the whole single proof with the closed-form loss.** `nizk_hidingSingle`
with `εfs = fsLoss`, `εbad = badLoss`, `δP = δS = unpredLoss` at the counts `LS`, `NN`, `U`,
`nT`, `kOpen`, `nBase` of the run. -/
theorem nizk_hidingSingle_loss (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (hC : HShapeOk C) (hR : 0 < R) (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey)
    (fuel : ℕ) (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg)
    (toC : RunChal → Cf) (dec : Cf → HChal C WR) (rs : Cf → List (ℕ × Fp3Model))
    (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model)
    (s : Cf → Fin R → Fp3Model) {β : Type} (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) {B Q1 Q2 : ℕ}
    {kOpen nBase LS NN U nT : ℕ}
    (hcomp : SaltedFsComposition C claimsOf pk fuel algOf dummy toC dec (friV rs cw Q Pq s er)
      lay pub nF H L B Q2 (fsLoss Q2 LS NN U nT))
    (hreal : ∀ cl wt, wholeRel C claimsOf cl wt →
      AlgRealizesRun C pk algOf cl fuel toC dec (friV rs cw Q Pq s er) pub wt)
    (hlay : ∀ cl, LayOpens C pk cl fuel toC dec lay pub)
    (hdimR : ∀ wt r c v, SameDims (algOf wt r) (lay c v)) (hdimD : ∀ c v, SameDims dummy (lay c v))
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAt C dec rs Q Pq s) nF H L B
      (badLoss kOpen nBase nT))
    (hP : ProverUnpredictable (wholeRel C claimsOf)
      (wholeProve C pk fuel algOf nF H L) (unpredLoss LS NN nT))
    (hS : SimUnpredictable (wholeRel C claimsOf)
      (wholeProofSim C pk fuel dummy toC dec (friV rs cw Q Pq s er) lay nF H L B)
      (unpredLoss LS NN nT))
    {St : Type} (A1 : OracleComp ByteAns (ByteZk.Claims × Wit n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : A1.QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (wholeRel C claimsOf) A1 A2
        (wholeProve C pk fuel algOf nF H L) -
      simGame (wholeRel C claimsOf) A1 A2
        (wholeProofSim C pk fuel dummy toC dec (friV rs cw Q Pq s er) lay nF H L B)| ≤
      wholeZkLoss Q1 Q2 kOpen nBase LS NN U nT :=
  nizk_hidingSingle C hC hR claimsOf pk fuel algOf dummy toC dec rs cw Q Pq s er lay pub hcomp
    hreal hlay hdimR hdimD hbad hP hS (fsLoss_nonneg _ _ _ _ _) (badLoss_nonneg _ _ _)
    (unpredLoss_nonneg _ _ _) (unpredLoss_nonneg _ _ _) A1 A2 hA1 hA2

/-- The FRI parameters the hiding verifier ships with: `ultraCompact400KBZk` (the hiding profile
`Profile.ultraCompact400KBZk`), and `compact400KBBalanced`, `compact400KBFast`, at which the hiding
soundness theorems are also stated. The third entry is the record of `FriParams.compact400KBFast`
(`P3/UnpinnedMultiFast.lean`). -/
def hidingPresets : List FriParams :=
  [FriParams.ultraCompact400KBZk, FriParams.compact400KBBalanced,
    { logBlowup := 4, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 62,
      commitPowBits := 0, queryPowBits := 24 }]

open Classical in
/-- **Zero knowledge of the whole single proof at a shipped hiding preset.** For a key whose FRI
parameters are one of `hidingPresets`, within the count budgets of `wholeZkLoss_le` (`2³⁷`
salted inputs, compressions and unopened leaves: at most `32` trees of at most `2³²` leaves, the
LDE domain being at most `2³¹` rows; `2⁴⁰` transcript and grinding queries; `64` opening
challenges; `2⁴⁰` base samples) and against `2⁶⁴`-query adversaries, the real and simulated
games differ by less than `2⁻²⁴`. The loss depends on the preset only through these counts. -/
theorem nizk_hidingSingle_preset (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (hC : HShapeOk C) (hR : 0 < R) (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey)
    (_hfri : pk.pub.sys.fri ∈ hidingPresets)
    (fuel : ℕ) (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg)
    (toC : RunChal → Cf) (dec : Cf → HChal C WR) (rs : Cf → List (ℕ × Fp3Model))
    (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model)
    (s : Cf → Fin R → Fp3Model) {β : Type} (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) {B Q1 Q2 : ℕ}
    {kOpen nBase LS NN U nT : ℕ} (hQ1 : Q1 ≤ 2 ^ 64) (hQ2 : Q2 ≤ 2 ^ 64) (hk : kOpen ≤ 64)
    (hb : nBase ≤ 2 ^ 40) (hLS : LS ≤ 2 ^ 37) (hNN : NN ≤ 2 ^ 37) (hU : U ≤ 2 ^ 37)
    (hnT : nT ≤ 2 ^ 40)
    (hcomp : SaltedFsComposition C claimsOf pk fuel algOf dummy toC dec (friV rs cw Q Pq s er)
      lay pub nF H L B Q2 (fsLoss Q2 LS NN U nT))
    (hreal : ∀ cl wt, wholeRel C claimsOf cl wt →
      AlgRealizesRun C pk algOf cl fuel toC dec (friV rs cw Q Pq s er) pub wt)
    (hlay : ∀ cl, LayOpens C pk cl fuel toC dec lay pub)
    (hdimR : ∀ wt r c v, SameDims (algOf wt r) (lay c v)) (hdimD : ∀ c v, SameDims dummy (lay c v))
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAt C dec rs Q Pq s) nF H L B
      (badLoss kOpen nBase nT))
    (hP : ProverUnpredictable (wholeRel C claimsOf)
      (wholeProve C pk fuel algOf nF H L) (unpredLoss LS NN nT))
    (hS : SimUnpredictable (wholeRel C claimsOf)
      (wholeProofSim C pk fuel dummy toC dec (friV rs cw Q Pq s er) lay nF H L B)
      (unpredLoss LS NN nT))
    {St : Type} (A1 : OracleComp ByteAns (ByteZk.Claims × Wit n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : A1.QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (wholeRel C claimsOf) A1 A2
        (wholeProve C pk fuel algOf nF H L) -
      simGame (wholeRel C claimsOf) A1 A2
        (wholeProofSim C pk fuel dummy toC dec (friV rs cw Q Pq s er) lay nF H L B)| ≤ 1 / 2 ^ 24 :=
  (nizk_hidingSingle_loss C hC hR claimsOf pk fuel algOf dummy toC dec rs cw Q Pq s er lay pub
    hcomp hreal hlay hdimR hdimD hbad hP hS A1 A2 hA1 hA2).trans
    (wholeZkLoss_le hQ1 hQ2 hk hb hLS hNN hU hnT)

end Presets

end CertiFri.Zk.WholeProof
