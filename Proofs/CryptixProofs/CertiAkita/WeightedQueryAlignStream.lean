import CryptixProofs.CertiAkita.WeightedQueryLeaf
import CryptixProofs.CertiAkita.WeightedTransitionStream
import CryptixProofs.CertiAkita.WeightedQueryRate

/-!
# The M22 round-zero root and work streams

The first two extension points are sampled from the root's absorption.
Only after both points were sampled are their two answers absorbed. The
resulting state is the input of the work check. The next absorption
uses the work stream for both the 123 query positions and the shift.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines

variable {D : Table} {c : TwoCursor} {t : V7Challenger} {v : EF}
  {root : Digest64} {γ ρ : EF} (nc : ¬ DbHasCollision whirObs D)
  (rd : Round D c t v root γ ρ) (keys : Keys rd)
  (hm : ChMeta rd.t1 5 rd.t1.state .empty)

include nc hm in
theorem root_stream :
    rd.nextOod.size = 2 ∧
    (∀ n x z, xofScanTwoExt5 (wordsOf keys.yRoot) 0 = some (n,x,z) →
      x = (rd.nextOod[0]!).1 ∧ z = (rd.nextOod[1]!).1) ∧
    ChMeta rd.t3 6 (keys.yRoot 0) (digest64PairBytes (keys.yOod0 0) (keys.yOod1 0)) := by
  exact Transition.root_stream nc rd keys hm (by decide +kernel)

include nc in
theorem query_stream (pending : ChMeta rd.t3 6 (keys.yRoot 0)
    (digest64PairBytes (keys.yOod0 0) (keys.yOod1 0))) :
    checkPowDigest 28 (keys.yPow 0) = true ∧
    rd.queries.size = 123 ∧
    (∀ i : Fin 123, rd.queries[i.val]! = (indices keys.yPow i).val) ∧
    (∀ n α, xofScanExt5 (wordsOf keys.yPow) 123 = some (n,α) → α = rd.shiftRand) := by
  let O := whirOracleOfDbFor 5 D
  obtain ⟨flushed,_,_,_⟩ := chFlushWith_meta_for (R := 5) pending
    (by rw [digest64PairBytes_size]; decide)
    (absorbMsg_digest64Pair_size_le _ _ _ _) keys.hFlDb
  have qs : sampleQueryIndicesWith O rd.t4 24 123 = some (rd.t5,rd.queries) := rd.hqs
  obtain ⟨pow,len,draws,aligned⟩ := Transition.work_stream (nonce := keys.nonce)
    nc (by decide) (by decide) (by decide +kernel) flushed keys.hPowDb keys.hAbsPowDb
    keys.hPowExt.2 qs
  refine ⟨pow,len,draws,?_⟩
  intro n α scan
  exact (sampleChallengeExt5With_eq_of_aligned_some aligned scan rd.hshift).1.symm

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
