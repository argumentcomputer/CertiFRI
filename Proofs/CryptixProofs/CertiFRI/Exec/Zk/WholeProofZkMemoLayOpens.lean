import CryptixProofs.CertiFRI.Exec.Zk.WholeProofHybrid

/-!
# The algebraic part of the keyed proof, read off at the run's challenges

The algebraic part of a proof (`algPartOf`: opened values, accumulators, opened input rows,
sibling values of the folding rounds, final polynomial) carries no digest. For the memoized prover
on any table it is a function of the algebraic part `alg` and of the run's challenges `c` alone:

* `algPartAt pk alg c`: the opened values at `c.stark`, the accumulators at `(β, γ)`, the rows of
  the input matrices at the query positions of `c.indices`, the sibling values of each folding
  round's codeword (round `i` built from the first `i` folding challenges, `betasBefore`), the
  final polynomial at `c`;
* `algPartOf_proofK`: `algPartOf (proofK G pk fuel s alg salts) = algPartAt pk alg c`, `c` the
  challenges of the run against `G`, for every oracle, salt tapes and table.

The claim shape the openings read does not depend on the commitments of the run
(`claimShape_claimsOfRun_ch`), and the folding challenges of a round prefix the final ones
(`friRun_betas_eq_betasBefore`).

Consequences for the layout obligations of `nizk_hidingSingle`, in their single-circuit form (the
per-record forms are in `WholeProofZk.lean`):

* `layOpensK_algPartAt`: **`LayOpensK` holds for every layout** with the canonical
  `pub c v = algPartAt pk (lay c v) c`;
* `algRealizesRunK_of_reproduces`: with that `pub`, `AlgRealizesRunK` follows from
  `LayReproduces`, an oracle-free statement about the concrete maps: at every challenge `c` and
  randomness `r`, the honest algebraic part and the layout of its view at `c` have the same
  algebraic part at `c`;
* `layReproduces_const`: `LayReproduces` holds when `algOf` and `lay` are one constant algebraic
  part, so it is not contradictory.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.HidingHeights
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)
open Polynomial

/-! ## The claim shape and the folding challenges -/

section Shape

/-- The claim shape of a run depends on the run only through its challenges. -/
theorem claimShape_claimsOfRun_ch (pub : ByteZk.SinglePublic) (sr sr' : StarkRun) (op : Opened)
    (h : sr.ch = sr'.ch) :
    claimShape (claimsOfRun pub sr op) = claimShape (claimsOfRun pub sr' op) := by
  unfold claimsOfRun
  rw [h]
  unfold openingClaimsZk claimShape
  rcases pub.sys.preprocessedCommit with _ | c <;>
  simp only [Array.toList_append, List.map_append] <;> rfl

/-- The first `i` entries of an array. -/
def betasBefore (a : Array Ext) (i : ℕ) : Array Ext := (a.toList.take i).toArray

variable (G : DomainSep.KeyedInput → Digest) (alg : HidingAlg) (salts : HidingSalts)
  (ch : StarkChal) (sched : TensorSchedule Ext) (bits fuel : ℕ) (s : ChallengerState)

theorem friRun_betas_succ (i : ℕ) : ∃ b,
    (friRun G alg salts ch sched bits fuel s (i + 1)).betas.toList =
      (friRun G alg salts ch sched bits fuel s i).betas.toList ++ [b] :=
  by
    simp only [friRun, friStep, Array.toList_push]
    exact ⟨_, rfl⟩

theorem length_friRun_betas : ∀ i,
    (friRun G alg salts ch sched bits fuel s i).betas.toList.length = i
  | 0 => rfl
  | i + 1 => by
    obtain ⟨b, hb⟩ := friRun_betas_succ G alg salts ch sched bits fuel s i
    rw [hb, List.length_append, length_friRun_betas i, List.length_singleton]

theorem take_friRun_betas : ∀ n i, i ≤ n →
    (friRun G alg salts ch sched bits fuel s n).betas.toList.take i =
      (friRun G alg salts ch sched bits fuel s i).betas.toList
  | n, i, hi => by
    induction n with
    | zero =>
      obtain rfl : i = 0 := by omega
      rfl
    | succ n ih =>
      by_cases hin : i = n + 1
      · subst hin
        exact List.take_of_length_le (le_of_eq (length_friRun_betas G alg salts ch sched bits
          fuel s _))
      · obtain ⟨b, hb⟩ := friRun_betas_succ G alg salts ch sched bits fuel s n
        rw [hb, List.take_append_of_le_length
          (by rw [length_friRun_betas]; omega), ih (by omega)]

/-- **The folding challenges before round `i`** are the first `i` of the final ones. -/
theorem friRun_betas_eq_betasBefore {n i : ℕ} (hi : i ≤ n) :
    (friRun G alg salts ch sched bits fuel s i).betas =
      betasBefore (friRun G alg salts ch sched bits fuel s n).betas i := by
  unfold betasBefore
  rw [take_friRun_betas G alg salts ch sched bits fuel s n i hi, Array.toArray_toList]

end Shape

/-! ## The algebraic part at the challenges -/

section AlgPart

/-- A STARK run with the challenges `c.stark` and default commitments and states. -/
def srAt (c : RunChal) : StarkRun :=
  { stage1Commit := default, stage2Commit := default, quotientCommit := default, accs := #[],
    ch := c.stark, lookupState := default, state := default }

/-- The committed matrices of the input batches at the STARK challenges `ch`. -/
def inputMats (pk : ProvingKey) (alg : HidingAlg) (ch : StarkChal) :
    List (List (Matrix Goldilocks)) :=
  [alg.stage1, alg.stage2 ch.beta ch.gamma, alg.quotient ch.beta ch.gamma ch.alpha] ++
    match pk.pub.sys.preprocessedCommit with
    | some _ => [pk.fixed]
    | none => []

theorem map_inputPairs_mats (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (ch : StarkChal) (t1 t2 t3 fx : NodeTable) :
    (inputPairs pk alg salts ch t1 t2 t3 fx).map (fun e => e.1.1) = inputMats pk alg ch := by
  unfold inputPairs inputMats
  cases pk.pub.sys.preprocessedCommit <;> rfl

/-- The sibling values of folding round `i` with the codeword matrix `M`. -/
def sibVals (q : ℕ) (arities : List ℕ) (idx : Array ℕ) (M : Matrix Ext) (i : ℕ) :
    Array (Array Ext) :=
  Array.ofFn (n := q) fun t =>
    siblingsAt (M.row (idx.getD t.val 0 >>> cumLogArity arities (i + 1))) (arities.getD i 1)
      ((idx.getD t.val 0 >>> cumLogArity arities i) % 2 ^ arities.getD i 1)

/-- **The algebraic part of `alg` at the challenges `c`.** -/
def algPartAt (pk : ProvingKey) (alg : HidingAlg) (c : RunChal) : AlgPart :=
  let op := alg.opened c.stark
  let shape := claimShape (claimsOfRun pk.pub (srAt c) op)
  let arities := scheduleOfShape pk.pub.sys.fri shape
  { opened := op
    accs := alg.accs c.stark.beta c.stark.gamma
    inputRows := ((inputMats pk alg c.stark).map fun ms =>
      (inputIdx pk.pub.sys.fri shape c.indices ms).map (rowsAt ms)).toArray
    siblings := ((List.range arities.length).map fun i =>
      sibVals pk.pub.sys.fri.numQueries arities c.indices
        (alg.friRound c.stark c.sched (betasBefore c.betas i) i) i).toArray
    finalPoly := alg.finalPoly c.stark c.sched c.betas }

variable (G : DomainSep.KeyedInput → Digest)

theorem openedValues_run_inputOpeningMO (params : FriParams) (shape : ClaimShape)
    (idx : Array ℕ) (b : List (Matrix Goldilocks) × SaltTape) (t : NodeTable) :
    ((inputOpeningMO params shape idx b t).run G).openedValues =
      (inputIdx params shape idx b.1).map (rowsAt b.1) := by
  simp only [inputOpeningMO, OracleComp.run_bind, OracleComp.run_pure]

theorem siblingValues_run_roundOpeningMO (q : ℕ) (arities : List ℕ) (salts : HidingSalts)
    (idx : Array ℕ) (M : Matrix Ext) (i : ℕ) (t : NodeTable) :
    ((roundOpeningMO q arities salts idx M i t).run G).siblingValues =
      sibVals q arities idx M i := by
  simp only [roundOpeningMO, OracleComp.run_bind, OracleComp.run_pure]
  rfl

/-- **The algebraic part of the memoized proof is read off at the run's challenges**, on every
oracle, salt tapes and table. -/
theorem algPartOf_proofK (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (alg : HidingAlg)
    (salts : HidingSalts) :
    algPartOf (proofK G pk fuel s alg salts) =
      algPartAt pk alg (runChalOf G pk alg salts s.1 fuel) := by
  obtain ⟨hs1, -, -, -⟩ := run_starkRunMO G pk alg salts s.1
  unfold proofK hidingSingleProofMOWith
  simp only [OracleComp.run_bind, OracleComp.run_pure]
  rw [hs1]
  obtain ⟨hf1, hf2⟩ := run_friOutMO G pk.pub.sys.fri alg salts (starkRun G pk alg salts s.1).ch
    fuel (claimsOfRun pk.pub (starkRun G pk alg salts s.1)
      (alg.opened (starkRun G pk alg salts s.1).ch)) (starkRun G pk alg salts s.1).state
  rw [hf1, hf2, run_mapO, run_mapO]
  have hsh := claimShape_claimsOfRun_ch pk.pub (starkRun G pk alg salts s.1)
    (srAt (runChalOf G pk alg salts s.1 fuel)) (alg.opened (starkRun G pk alg salts s.1).ch) rfl
  unfold algPartOf shardWith algPartAt
  simp only [AlgPart.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩
  · simp only [List.map_toArray, List.map_map, Function.comp_def,
      openedValues_run_inputOpeningMO]
    rw [← map_inputPairs_mats pk alg salts _ _ _ _ s.2, List.map_map]
    rw [hsh]
    rfl
  · simp only [List.map_toArray, List.map_map, Function.comp_def,
      siblingValues_run_roundOpeningMO]
    rw [hsh]
    refine congrArg List.toArray (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    have hi'' : i < (scheduleOfShape pk.pub.sys.fri (claimShape (claimsOfRun pk.pub
        (starkRun G pk alg salts s.1) (alg.opened (starkRun G pk alg salts s.1).ch)))).length := by
      rw [hsh]; exact hi'
    rw [((run_friRunMO G alg salts _ _ _ _ _ _).2.2 i hi' _).1,
      friRun_betas_eq_betasBefore G alg salts _ _ _ _ _ hi''.le]
    rfl

end AlgPart

/-! ## The layout obligations -/

section Layout

variable {n w S P R WR : ℕ} {Cf : Type} {β : Type}

/-- **`LayOpensK` holds for every layout** with the canonical `pub`: the algebraic part of the
layout read off at the challenges it is laid out for. -/
theorem layOpensK_algPartAt (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) :
    LayOpensK C pk fuel s toC dec lay (fun c v => algPartAt pk (lay c v) c) :=
  fun c v G salts h => by rw [algPartOf_proofK, h]

/-- **The layout reproduces the honest algebraic part** (oracle-free): at every challenge `c`
and randomness `r`, the honest algebraic part `algOf wt r` and the layout of its view at `c`
have the same algebraic part at `c`. -/
def LayReproduces (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (wt : WitBG n w P) : Prop :=
  ∀ (c : RunChal) (r : Rand C WR),
    algPartAt pk (algOf wt r) c = algPartAt pk (lay c (viewAt C toC dec V wt c r)) c

/-- **`AlgRealizesRunK` from `LayReproduces`**, with the canonical `pub`. -/
theorem algRealizesRunK_of_reproduces (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C WR → HidingAlg) (s : KStmt)
    (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (wt : WitBG n w P)
    (h : LayReproduces C pk algOf toC dec V lay wt) :
    AlgRealizesRunK C pk fuel algOf s toC dec V (fun c v => algPartAt pk (lay c v) c) wt :=
  fun r G salts => by
    rw [algPartOf_proofK]
    exact h _ r

/-- `LayReproduces` holds for one constant algebraic part, so it is satisfiable. -/
theorem layReproduces_const (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (pk : ProvingKey) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β) (a : HidingAlg)
    (wt : WitBG n w P) :
    LayReproduces C pk (fun _ _ => a) toC dec V (fun _ _ => a) wt :=
  fun _ _ => rfl

end Layout

end Cryptix.CertiFRI.Zk.WholeProof
