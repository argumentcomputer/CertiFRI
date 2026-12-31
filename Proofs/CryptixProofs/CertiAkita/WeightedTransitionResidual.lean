import CryptixProofs.CertiAkita.WeightedTransitionWork

/-!
# Final residual at k = 4

The 256 decoded coefficients and every evaluation refer to the
residual absorbed at round 30. The recorded work challenge at round
31 is used both for the query test and for the leaf positions.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Transition

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

variable {D : Table} {c : TwoCursor} {t : V7Challenger} {v : EF} {root : Digest64}
  (rd : Last D c t v root) (keys : LastKeys rd)

theorem finalWork (nc : ¬DbHasCollision whirObs D)
    (hm : ChMeta rd.t1 29 rd.t1.state .empty) :
    checkPowDigest (Inter.stage 4).qpow (keys.yPow 0) = true ∧
    Draws rd.queries (positions (by decide : 1 ≤ 4) (by decide) keys.yPow) := by
  let O := whirOracleOfDbFor 5 D
  have hash : O.hashBytes .whirSumcheck rd.resBytes = keys.yRes 0 := by
    rw [rd.hresBytes]
    exact whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (resArrBytes_size_le keys.hResLe)
      keys.hResDb
  have prior : ChMeta (observeTaggedWith O rd.t1 .whirSumcheck rd.resBytes)
      29 rd.t1.state (digest64Bytes (keys.yRes 0)) := by
    unfold observeTaggedWith
    rw [hash]
    exact observeDigest64_meta_empty hm _
  obtain ⟨flushed,_,_,_⟩ := chFlushWith_meta_for (R := 5) prior
    (by rw [digest64Bytes_size]; decide) (absorbMsg_digest64_size_le _ _ _) keys.hResAbsDb
  have h := work (k := 4) (nonce := keys.nonce) nc (by decide) (by decide)
    (by decide +kernel) flushed keys.hPowDb keys.hPowAbsDb keys.hPowExt.2 rd.hqs
  exact ⟨h.1,h.2.1⟩

def state (w : Query.Weight 11) := (finalPath rd keys).out ⟨root,w,v.toModel⟩

attribute [local irreducible] Inter.terminalLeaves Inter.thirdWord Inter.positions Inter.point whirClaimSum polyTable
theorem residual {seed : Entry.Seed} {w : Query.Weight 11}
    (nc : ¬DbHasCollision whirObs D) (clean : ¬Later.Hit seed D)
    (hm : ChMeta t 26 t.state .empty)
    (entry : Entry.read seed 4 D t.state = some ⟨root,w,v.toModel⟩) :
    let u := state rd keys w
    Entry.beforeTerminal seed D rd.t1.state = some u ∧
    (rd.claimOut.toModel = whirClaimSum (Query.threeFolds rd.roundAlphas w)
      (polyTable 8 (polyOfArrayExt5 rd.residual)) →
    Inter.Final D u rd.residual (positions (by decide : 1 ≤ 4) (by decide) keys.yPow)) := by
  intro u
  have begin₄ : Entry.atRound seed 4 D t.state = some ⟨root,w,v.toModel⟩ :=
    Entry.atRound_eq seed (by decide +kernel) entry
  obtain ⟨db,good,after⟩ := (finalPath rd keys).triple nc clean (by decide) (by decide)
    hm begin₄
  have penultimate : Entry.beforeTerminal seed D rd.t1.state = some u := db
  have size : rd.residual.size = 256 := rd.hresSz
  have r := Entry.finalRes_eq seed (dbAbsorbInfo_of_noCol nc keys.hResAbsDb) penultimate
    (dbPreimageRes_of_noCol nc size keys.hResDb)
  have avoids := Later.no_final clean r keys.hPowDb
  obtain ⟨pow,draws⟩ := finalWork rd keys nc after
  refine ⟨penultimate,fun terminal => ⟨size,good,fun h => avoids ⟨pow,h⟩,
    agreement rd keys ⟨root,w,v.toModel⟩ rfl nc draws,?_⟩⟩
  exact ((finalPath rd keys).claim (e := ⟨root,w,v.toModel⟩) rfl).trans terminal

end Cryptix.CertiAkita.BlindedHop.Weighted.Transition
