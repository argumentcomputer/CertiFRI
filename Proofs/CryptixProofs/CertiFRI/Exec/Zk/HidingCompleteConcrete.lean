import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteBound
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfRollIns3
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfAccs
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshPhases
import CryptixProofs.CertiFRI.Exec.CompletenessChecks

/-!
# Completeness of the honest hiding prover on the engine with `n` published sums

`hidingSingleComplete_of` reduces the acceptance of the honest single proof against an oracle `G`
to obligations at the prover's challenges. This file discharges the ones that hold on every
oracle, separates the three events that hold only for good challenges, and names the algebraic
components that remain.

## Good events (functions of the challenges of the run against `G`)

* `PowOk`: every proof-of-work check of the run passed (the folding rounds and the query phase);
* `ZetaGood`: `ζ` is usable (`zetaOkZk`) and lies outside the base field;
* `DenGood den`: the claims accumulator accepts at `β`, `γ` (no vanishing denominator of the
  claims), and the engine's lookup denominators `den β γ` do not vanish.

## Proved on every oracle

* `prunedComplete` (`HidingCompletePruned.lean`): the pruned multi-openings are complete;
* `claimsCommitmentsHonest_of`: the claims commit to the salted roots of the batches, the fixed
  batch through the key's commitment to the salted root of its fixed tree;
* `size_indices_honest`, `indices_lt_honest`: `numQueries` query indices, in the first domain;
* `residual_honest_pubLast`: an engine with the public last sum has residual `0`;
* `friFaithful_pubLast`: appending the public sum keeps faithfulness of the folding rounds.

## Named components

* `StarkShapeOk`: the shape check, the residual and the tensor cap;
* `ConstraintsOk`: the AIR and the quotient identity at `ζ` (`constraintsOkZk`);
* `InputShapeOk`: the committed batches have the dimensions the claims give, are not empty,
  have rows of their widths and are opened inside;
* `FriRest`: the FRI checks other than proof of work and the query indices: uniform widths, the
  multi-arity shape, every query check and the round commitment checks;
* `FaithfulQueries`: for the engine, faithfulness of its folding rounds at the run challenges
  and `ζ` off the base field give `FriRest`.

## Main results

* `hidingSingleComplete_of_events`: **the single check accepts the honest proof** of any
  algebraic part from the named components and the good events;
* `hidingSingle_complete_det`: the same for `algHonest3N`, with the faithfulness of its folding
  rounds derived from `LevelMatch3` through `friFaithful3_of`.
-/

namespace Cryptix.CertiFRI.Zk.HidingComplete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

section Generic

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (alg : HidingAlg)
  (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

/-! ## Good events -/

/-- Every proof-of-work check of the run against `G` passed. -/
def PowOk : Prop :=
  (honestFri G pk alg salts claims fuel).rounds.powOk = true ∧
    (honestFri G pk alg salts claims fuel).queryPowOk = true

/-- `ζ` is usable for the verifier and lies outside the base field. -/
def ZetaGood : Prop :=
  zetaOkZk pk.pub.sys (hidingSingleProofOf G pk alg salts claims fuel)
      (starkRun G pk alg salts claims).ch.zeta = true ∧
    GoldilocksExt3.toModel (starkRun G pk alg salts claims).ch.zeta ∉
      (algebraMap GoldilocksField Fp3Model).range

/-- No denominator vanishes at `β`, `γ`: those of the claims accumulator, and the lookup
denominators `den β γ` of the engine. -/
def DenGood (den : Ext → Ext → Prop) : Prop :=
  (claimsAccumulator (starkRun G pk alg salts claims).ch.beta
      (starkRun G pk alg salts claims).ch.gamma claims).1 = true ∧
    den (starkRun G pk alg salts claims).ch.beta (starkRun G pk alg salts claims).ch.gamma

/-! ## Named components -/

/-- The shape check, the residual and the tensor cap of the honest proof. -/
def StarkShapeOk (hp : HidingParams) : Prop :=
  shapeOkZk hp pk.pub.sys (hidingSingleProofOf G pk alg salts claims fuel) = true ∧
    residual (hidingSingleProofOf G pk alg salts claims fuel) = 0 ∧
    tensorCapOk pk.pub.sys.fri (claimShape (honestClaims G pk alg salts claims)) = true

/-- **The AIR and the quotient identity at `ζ`**: the constraint check of the honest proof at the
prover's challenges. -/
def ConstraintsOk : Prop :=
  constraintsOkZk pk.pub.sys (hidingSingleProofOf G pk alg salts claims fuel)
    (starkRun G pk alg salts claims).ch.beta (starkRun G pk alg salts claims).ch.gamma
    (claimsAccumulator (starkRun G pk alg salts claims).ch.beta
      (starkRun G pk alg salts claims).ch.gamma claims).2
    (starkRun G pk alg salts claims).ch.alpha (starkRun G pk alg salts claims).ch.zeta = true

/-- The committed batches have the dimensions the claims give, are not empty, have rows of
their widths and are opened inside. -/
def InputShapeOk : Prop :=
  let bs := inputBatches pk alg salts (starkRun G pk alg salts claims).ch
  let shape := claimShape (honestClaims G pk alg salts claims)
  shape.length = bs.length ∧
    (∀ b (hb : b < bs.length),
      batchDims pk.pub.sys.fri.logBlowup (shape.getD b []) = dimsOf bs[b].1) ∧
    (∀ b ∈ bs, b.1 ≠ []) ∧
    (∀ b ∈ bs, ∀ M ∈ b.1, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width) ∧
    (∀ b ∈ bs, ∀ i ∈ inputIdx pk.pub.sys.fri shape (honestFri G pk alg salts claims fuel).indices
      b.1, i < 2 ^ Merkle.maxLogHeight (dimsOf b.1).toList)

/-- The FRI checks of the honest proof other than proof of work and the query indices: uniform
widths, the multi-arity shape, every query check and the round commitment checks. -/
def FriRest : Prop :=
  let p := hidingSingleProofOf G pk alg salts claims fuel
  let cl := honestClaims G pk alg salts claims
  let params := pk.pub.sys.fri
  let shape := claimShape cl
  let arities := honestArities G pk alg salts claims
  let fr := honestFri G pk alg salts claims fuel
  let ch : TensorChallenges Ext :=
    { schedule := fr.sched, betas := fr.rounds.betas, powOk := fr.rounds.powOk && fr.queryPowOk,
      indices := fr.indices }
  let n := logMaxHeight params.logBlowup shape
  let levelArr := Array.ofFn (n := arities.length + 1) fun r =>
    levelOpenings params.logBlowup shape n (cumLogArity arities r.val)
  let results := Array.ofFn (n := params.numQueries) fun t =>
    checkQueryTensorMulti (F := Goldilocks) params shape arities (fun r => levelArr.getD r [])
      (claimPoints cl) (claimValues cl) p.openingProof ch t.val (ch.indices.getD t.val 0)
  widthsUniform cl = true ∧
    shapeOkMultiArity (F := Goldilocks) arities params shape (cl.map (·.commitment))
      (claimPoints cl) (claimValues cl) p.openingProof = true ∧
    results.all (·.ok) = true ∧
    commitChecksMulti (zkFriMmcsOf .v6ZkSingle G) params.numQueries n arities
      p.openingProof.commitPhaseCommits p.openingProof.commitPhaseOpenings ch.indices
      (results.map (·.rows)) = true

/-! ## What holds on every oracle -/

/-- **The claims commit to the salted roots of the batches**, when the key's fixed commitment,
if any, is the salted root of its fixed tree. -/
theorem claimsCommitmentsHonest_of
    (hfix : ∀ c, pk.pub.sys.preprocessedCommit = some c →
      c = Merkle.root (inH G) (saltedMats pk.fixed pk.fixedSalt)) :
    ClaimsCommitmentsHonest G pk alg salts claims := by
  unfold ClaimsCommitmentsHonest
  rcases hpc : pk.pub.sys.preprocessedCommit with _ | c
  · simp [claimsOfRun, openingClaimsZk, shardWith, inputBatches, hpc, starkRun]
  · simp [claimsOfRun, openingClaimsZk, shardWith, inputBatches, hpc, starkRun, hfix c hpc]

/-- The run has `numQueries` query indices. -/
theorem size_indices_honest :
    (honestFri G pk alg salts claims fuel).indices.size = pk.pub.sys.fri.numQueries := by
  simp only [HidingProver.honestFri, friOut, List.size_toArray]
  exact Exec.CompletenessChecks.length_sampleIndices _ _ _ _

/-- The query indices of the run lie in the first domain. -/
theorem indices_lt_honest {t : ℕ} :
    (honestFri G pk alg salts claims fuel).indices.getD t 0 <
      2 ^ logMaxHeight pk.pub.sys.fri.logBlowup
        (claimShape (honestClaims G pk alg salts claims)) := by
  rw [Array.getD_eq_getD_getElem?]
  rcases hx : (honestFri G pk alg salts claims fuel).indices[t]? with _ | x
  · exact Nat.two_pow_pos _
  · have hm : x ∈ (honestFri G pk alg salts claims fuel).indices := Array.mem_of_getElem? hx
    simp only [HidingProver.honestFri, friOut, List.mem_toArray] at hm
    rw [← run_sampleIndicesO] at hm
    exact lt_of_mem_sampleIndicesO _ G _ _ _ x hm

/-- **The single check accepts the honest proof** of any algebraic part, from the named
components and the good events. -/
theorem hidingSingleComplete_of_events (Pf : Profile) (hmulti : Pf.multiArity = true)
    (den : Ext → Ext → Prop)
    (hsize : Pf.singleChecksZk pk.pub.sys claims
      (hidingSingleProofOf G pk alg salts claims fuel) = true)
    (hfix : ∀ c, pk.pub.sys.preprocessedCommit = some c →
      c = Merkle.root (inH G) (saltedMats pk.fixed pk.fixedSalt))
    (hshape : StarkShapeOk G pk alg salts claims fuel pk.pub.key.hidingParams)
    (hcons : ConstraintsOk G pk alg salts claims fuel)
    (hin : InputShapeOk G pk alg salts claims fuel)
    (hfri : FriRest G pk alg salts claims fuel)
    (hpow : PowOk G pk alg salts claims fuel) (hζ : ZetaGood G pk alg salts claims fuel)
    (hden : DenGood G pk alg salts claims den) :
    HidingSingleComplete Pf G pk alg salts claims fuel := by
  obtain ⟨h1, h2, h5⟩ := hshape
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨f1, f2, f6, f7⟩ := hfri
  refine hidingSingleComplete_of G pk alg salts claims fuel Pf hmulti hsize
    ⟨h1, h2, hden.1, hζ.1, h5, hcons⟩
    ⟨f1, f2, ?_, size_indices_honest G pk alg salts claims fuel,
      fun t _ => indices_lt_honest G pk alg salts claims fuel, f6, f7⟩
    prunedComplete (claimsCommitmentsHonest_of G pk alg salts claims hfix) i1 i2 i3 i4 i5
  show ((honestFri G pk alg salts claims fuel).rounds.powOk &&
    (honestFri G pk alg salts claims fuel).queryPowOk) = true
  rw [hpow.1, hpow.2]
  rfl

/-- An engine with the public last sum gives the honest proof residual `0`. -/
theorem residual_honest_pubLast (a : HidingAlg) :
    residual (hidingSingleProofOf G pk a.pubLast salts claims fuel) = 0 := by
  unfold Stark.residual
  show ((a.accs _ _).push 0).back?.getD 0 = 0
  exact back_push_zero _

end Generic

/-- Appending the public last sum keeps faithfulness of the folding rounds: the fold chain, the
round codewords and the final polynomial do not read the published sums. -/
theorem friFaithful_pubLast {pk : ProvingKey} {a : HidingAlg} {c : RunChal}
    (h : FriFaithful pk a c) : FriFaithful pk a.pubLast c := h

/-! ## The engine with `n` published sums -/

section Engine

variable {n w S P R WR kOpen mw mo nR : ℕ}

/-- **Faithfulness of the folding rounds gives the FRI checks.** For the algebraic part `a`: if
its folding rounds are faithful to the verifier at the run challenges against `G` and `ζ` lies
off the base field, the FRI checks other than proof of work and the query indices pass
(`FriRest`). The query checks are the fold chain ending on the final polynomial (faithfulness),
opened rows of the claimed widths, the opening points off the query points (`ζ` and `g ζ` are not
in the base field) and the constant-final-polynomial convention; the round commitment checks are
the completeness of the salted round trees at the rows the chain reconstructs, which are the
rows of the round codewords by faithfulness. -/
def FaithfulQueries (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (a : HidingAlg)
    (salts : HidingSalts) (claims : Claims) (fuel : ℕ) : Prop :=
  FriFaithful pk a (runChalOf G pk a salts claims fuel) →
    ZetaGood G pk a salts claims fuel → FriRest G pk a salts claims fuel

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey)
  (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (Dg : ℕ)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])
  (fp : ℕ → List GoldilocksField[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR)
  (salts : HidingSalts) (fuel : ℕ)

/-- The honest engine with `n` published sums and the rescalings `recSc`. -/
noncomputable abbrev engN : HidingAlg :=
  algHonest3N pk C₀ numAt cl pre L W (recSc pk.pub R) Dg fx claimsOf wt r

/-- The challenges of the honest run of the engine against `G`. -/
noncomputable abbrev chalN : RunChal :=
  runChalOf G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts (claimsOf wt) fuel

/-- **The folding rounds of the engine are faithful** at the run challenges against `G`, from the
key-level facts, the shape of the schedule, `ζ` off the base field, `LevelMatch3` and the degree
of the last layer (`friFaithful3_of`); the query indices lie in the first domain on every
oracle. -/
theorem friFaithful_engN (hk : KeyOk3 C₀ pk pre fp) (hn : pubLogMaxHeight pk.pub ≤ 32)
    (hsum : (pubSchedule pk.pub).sum ≤ pubLogMaxHeight pk.pub)
    (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) (hnR : (pubSchedule pk.pub).length ≤ nR)
    (hζ : ZetaGood G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts (claimsOf wt)
      fuel)
    (hm : LevelMatch3 pk C₀ numAt cl pre L fx fp claimsOf wt r
      (chalN G pk C₀ numAt cl pre L W Dg fx claimsOf wt r salts fuel))
    (hdeg : (layerOf3 pk C₀ numAt L (recSc pk.pub R) fx wt r
      (toCRec pk (claimsOf wt) (chalN G pk C₀ numAt cl pre L W Dg fx claimsOf wt r salts fuel))
      (pubSchedule pk.pub).length).natDegree < Dg) :
    FriFaithful pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r)
      (chalN G pk C₀ numAt cl pre L W Dg fx claimsOf wt r salts fuel) := by
  refine friFaithful_pubLast (friFaithful3_of pk C₀ numAt cl pre L W Dg fx fp claimsOf wt r _
    hk hn hsum hpos hnR (fun t _ => ?_) hζ.2 hm hdeg)
  have h := indices_lt_honest G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
    (claimsOf wt) fuel (t := t)
  rwa [logMaxHeight_claimsOfRun] at h

/-- **Completeness of the honest single prover on the engine, against an oracle `G`.** Under
`LevelMatch3` at the run challenges, the key-level facts, the shape of the schedule, the degree of
the last layer and the named components, the single check of a multi-arity profile accepts the
honest proof whenever every proof-of-work check passed, `ζ` is good and no denominator
vanishes. -/
theorem hidingSingle_complete_det (Pf : Profile) (hmulti : Pf.multiArity = true)
    (den : Ext → Ext → Prop) (hk : KeyOk3 C₀ pk pre fp) (hn : pubLogMaxHeight pk.pub ≤ 32)
    (hsum : (pubSchedule pk.pub).sum ≤ pubLogMaxHeight pk.pub)
    (hpos : ∀ a ∈ pubSchedule pk.pub, 0 < a) (hnR : (pubSchedule pk.pub).length ≤ nR)
    (hm : LevelMatch3 pk C₀ numAt cl pre L fx fp claimsOf wt r
      (chalN G pk C₀ numAt cl pre L W Dg fx claimsOf wt r salts fuel))
    (hdeg : (layerOf3 pk C₀ numAt L (recSc pk.pub R) fx wt r
      (toCRec pk (claimsOf wt) (chalN G pk C₀ numAt cl pre L W Dg fx claimsOf wt r salts fuel))
      (pubSchedule pk.pub).length).natDegree < Dg)
    (hsize : Pf.singleChecksZk pk.pub.sys (claimsOf wt)
      (hidingSingleProofOf G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
        (claimsOf wt) fuel) = true)
    (hfix : ∀ c, pk.pub.sys.preprocessedCommit = some c →
      c = Merkle.root (inH G) (saltedMats pk.fixed pk.fixedSalt))
    (hshape : StarkShapeOk G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
      (claimsOf wt) fuel pk.pub.key.hidingParams)
    (hcons : ConstraintsOk G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
      (claimsOf wt) fuel)
    (hin : InputShapeOk G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
      (claimsOf wt) fuel)
    (hfq : FaithfulQueries G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
      (claimsOf wt) fuel)
    (hpow : PowOk G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts (claimsOf wt)
      fuel)
    (hζ : ZetaGood G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts (claimsOf wt)
      fuel)
    (hden : DenGood G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts (claimsOf wt)
      den) :
    HidingSingleComplete Pf G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
      (claimsOf wt) fuel :=
  hidingSingleComplete_of_events G pk _ salts (claimsOf wt) fuel Pf hmulti den hsize hfix hshape
    hcons hin
    (hfq (friFaithful_engN G pk C₀ numAt cl pre L W Dg fx fp claimsOf wt r salts fuel hk hn hsum
      hpos hnR hζ hm hdeg) hζ)
    hpow hζ hden

end Engine

end Cryptix.CertiFRI.Zk.HidingComplete
