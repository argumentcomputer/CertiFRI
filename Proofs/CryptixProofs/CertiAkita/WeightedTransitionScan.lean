import CryptixProofs.CertiAkita.WeightedTransition

/-!
# Exact challenge recovery at every later folding step

The executed transcript step and its recorded absorption agree at
the input state, challenge and output state. The same argument covers
all twelve steps, including the three before the terminal residual.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Transition

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

namespace Path

variable {D : Table} {k : ℕ} {t t' : V7Challenger} {v v' : EF} {xs : Array EF}
  (p : Path D k t v t' v' xs)

def msg (j : Fin 3) := (p.keys j).choose
def block (j : Fin 3) := (p.keys j).choose_spec.choose

theorem observed (j : Fin 3) :
    D (scHashKey (p.a j) (p.b j)) = some (p.msg j) ∧
    D (absorb1Key ((6*k+2).toUInt64 + (j.val+1).toUInt64) (p.ch j.castSucc).state
      (p.msg j 0)) = some (p.block j) ∧
    ChMeta (p.ch j.succ) ((6*k+2).toUInt64 + (j.val+1).toUInt64) (p.block j 0) .empty :=
  (p.keys j).choose_spec.choose_spec

theorem metadata (hm : ChMeta t (6*k+2).toUInt64 t.state .empty) (i : Fin 4) :
    ChMeta (p.ch i) ((6*k+2).toUInt64 + i.val.toUInt64) (p.ch i).state .empty := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [p.first]; simpa using hm
  · have after := (p.observed j).2.2
    rw [after.2.2.2.1]
    exact after

private theorem role (lo : 1 ≤ k) (hi : k < 5) (j : Fin 3) :
    isWhirAbsSqzRoundFor 5 ((6*k+2).toUInt64 + j.val.toUInt64 + 1) = true ∧
    (6*k+2).toUInt64 + (j.val+1).toUInt64 = (6*k+2).toUInt64 + j.val.toUInt64 + 1 := by
  interval_cases k <;> fin_cases j <;> decide +kernel

attribute [local irreducible] chFlushWith XofStreamAligned sampleChallengeExt5With
  observeTaggedWith scHashKey absorb1Key

theorem scan (nc : ¬DbHasCollision whirObs D) (lo : 1 ≤ k) (hi : k < 5)
    (hm : ChMeta t (6*k+2).toUInt64 t.state .empty)
    (j : Fin 3) {test : Fp5Model → Prop} (clean : ¬Inter.answer test (p.block j)) :
    ¬test xs[j.val]!.toModel ∧ ∃ n, xofScanExt5 (wordsOf (p.block j)) 0 = some (n,xs[j.val]!) := by
  let O := whirOracleOfDbFor 5 D
  let prior := p.ch j.castSucc
  obtain ⟨hash,key,_⟩ := p.observed j
  unfold scHashKey at hash
  have data : O.hashBytes .whirSumcheck (encodeSumcheckRound (p.a j) (p.b j)) = p.msg j 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) hash
  have pre : ChMeta (observeTaggedWith O prior .whirSumcheck (encodeSumcheckRound (p.a j) (p.b j)))
      ((6*k+2).toUInt64+j.val.toUInt64) prior.state (digest64Bytes (p.msg j 0)) := by
    unfold observeTaggedWith
    rw [data]
    exact observeDigest64_meta_empty (p.metadata hm j.castSucc) _
  rw [(role lo hi j).2] at key
  unfold absorb1Key at key
  have aligned := (chFlushWith_aligned_abs_for (R := 5) nc pre
    (by rw [digest64Bytes_size];decide) (role lo hi j).1 (absorbMsg_digest64_size_le _ _ _) key).2
  obtain ⟨n,x,scan,good⟩ := xofHit1_not_elim clean
  have eq := (sampleChallengeExt5With_eq_of_aligned_some aligned scan (p.run j).1).1
  rw [eq]
  exact ⟨good,n,scan⟩

end Path

end Cryptix.CertiAkita.BlindedHop.Weighted.Transition
