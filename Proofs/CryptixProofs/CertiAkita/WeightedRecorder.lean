import CryptixProofs.CertiAkita.BlindedHopWeightedAir

/-!
# WHIR query recorder for the M22 weighted opening

The input commitment, mask target and subsequent data come from the
received proof. Four tagged observations precede one joint XOF draw
stream for ρ, γ, β and the two OOD points. The weighted terminal arithmetic
is local. It contributes no additional oracle calls to the five-round
WHIR traversal. This computation records queries and does not decide
acceptance.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Qrom

abbrev EF := GoldilocksExt5

/-- The last three observations are specific to the weighted branch. -/
def qWeightedObserve (ch : V7Challenger) (root : Digest64) (mask : EF)
    (em : ExtraMaskOpening) : WhirComp V7Challenger :=
  (qObserveTagged (ch.observeDigest64 root) .whirSumcheck (GoldilocksExt5.pushBytes .empty mask)).bind fun t =>
  (qObserveTagged t .whirSumcheck (GoldilocksExt5.pushBytes .empty em.msbCoord)).bind fun t =>
  (qObserveTagged t .whirSumcheck (encodeExt5Arr em.rDots)).bind fun t =>
  qObserveTagged t .whirSumcheck (GoldilocksExt5.pushBytes .empty em.maskEval)

def qCombine (point targets : Array EF) (cur : TwoCursor) (ch : V7Challenger) : WhirComp Unit :=
  (qFlush ch).bind fun p =>
    match sampleChallengeExt5With (xofOnlyOracle p.2) p.1 with
    | none => .pure ()
    | some (t, _) => qWhirCoreGen (context point targets) cur t (cert.params.numCols + 5)

/-- β and γ follow ρ under one flush. Each sample passes the updated
challenger, including any rejection-sampling consumption, to the next. -/
def qCoins (point targets : Array EF) (cur : TwoCursor) (ch : V7Challenger) : WhirComp Unit :=
  (qFlush ch).bind fun p =>
    let H := xofOnlyOracle p.2
    match sampleChallengeExt5With H p.1 with
    | none => .pure ()
    | some (t₃, _) =>
      match sampleChallengeExt5With H t₃ with
      | none => .pure ()
      | some (t₄, _) =>
        match sampleChallengeExt5With H t₄ with
        | none => .pure ()
        | some (t₅, _) =>
          (qReadOod2 cur t₅ p.2).bind fun o =>
            match o with
            | none => .pure ()
            | some (c,t) => qCombine point targets c t

def recorder (point targets : Array EF) (em : ExtraMaskOpening) (proof : ByteArray) :
    WhirComp Unit :=
  if point.size ≠ cert.params.logNumRows ∨ targets.size ≠ cert.params.numCols then .pure ()
  else
    match TwoCursor.init proof with
    | some (.zk,cur) =>
      (qInitChallenger cert.params point targets).bind fun ch =>
      match cur.readFrontDigest64 with
      | none => .pure ()
      | some (c₁,root) =>
        match c₁.readFrontExt5 with
        | none => .pure ()
        | some (c₂,mask) =>
          if em.rDots.size ≠ cert.params.numCols ∨ em.msbWeights.size > 2 ^ cert.params.logNumRows then
            qObserveTagged (ch.observeDigest64 root) .whirSumcheck
              (GoldilocksExt5.pushBytes .empty mask) |>.bind fun _ => .pure ()
          else
            (qWeightedObserve ch root mask em).bind (qCoins point targets c₂)
    | _ => .pure ()

theorem observe_budget (ch : V7Challenger) (root : Digest64) (mask : EF) (em : ExtraMaskOpening) :
    (qWeightedObserve ch root mask em).QueryBound 4 := by
  unfold qWeightedObserve
  refine (queryBound_qObserveTagged ..).bind (m := 3) fun t => ?_
  refine (queryBound_qObserveTagged ..).bind (m := 2) fun t => ?_
  exact (queryBound_qObserveTagged ..).bind (m := 1) fun _ => queryBound_qObserveTagged ..

theorem combine_budget (point targets : Array EF) (cur : TwoCursor) (ch : V7Challenger) :
    (qCombine point targets cur ch).QueryBound 32001 := by
  unfold qCombine
  refine (queryBound_qFlush ch).bind (m := 32000) fun p => ?_
  split
  · exact queryBound_pure_whir ..
  · exact queryBound_qWhirCoreGen (context_ok point targets) _ _ _

theorem coin_budget (point targets : Array EF) (cur : TwoCursor) (ch : V7Challenger) :
    (qCoins point targets cur ch).QueryBound 32004 := by
  unfold qCoins
  refine (queryBound_qFlush ch).bind (m := 32003) fun p => ?_
  dsimp only
  split
  · exact queryBound_pure_whir ..
  split
  · exact queryBound_pure_whir ..
  split
  · exact queryBound_pure_whir ..
  refine (queryBound_qReadOod2 ..).bind (m := 32001) fun o => ?_
  split
  · exact queryBound_pure_whir ..
  · exact combine_budget ..

theorem recorder_cost (point targets : Array EF) (em : ExtraMaskOpening) (proof : ByteArray) :
    (recorder point targets em proof).QueryBound 32010 := by
  unfold recorder
  split
  · exact queryBound_pure_whir ..
  split
  · refine (queryBound_qInitChallenger ..).bind (m := 32008) fun ch => ?_
    split
    · exact queryBound_pure_whir ..
    split
    · exact queryBound_pure_whir ..
    split
    · exact (queryBound_bind_zero (queryBound_qObserveTagged ..)
        (fun _ => queryBound_pure_whir () 0)).mono (by decide)
    · exact (observe_budget ..).bind (m := 32004) fun _ => coin_budget ..
  · exact queryBound_pure_whir ..

theorem recorder_bound (point targets : Array EF) (em : ExtraMaskOpening) (proof : ByteArray) :
    (recorder point targets em proof).QueryBound whirVerifierQueryBound :=
  (recorder_cost point targets em proof).mono (by decide)

end Cryptix.CertiAkita.BlindedHop.Weighted
