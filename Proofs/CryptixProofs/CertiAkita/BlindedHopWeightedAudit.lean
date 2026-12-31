import CryptixProofs.CertiAkita.BlindedHopWeightedAir

/-!
# Deterministic weighted opening and envelope locks

These results concern `some extraMask`. The ordinary WHIR QROM event
uses a different transcript and a zero MSB coordinate.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.combined : Cryptix.CertiFRI.P3.GoldilocksExt5 →
  Cryptix.CertiFRI.P3.GoldilocksExt5 →
    Cryptix.CertiFRI.P3.GoldilocksExt5 → Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.Fp5Model :=
fun γ ρ mask xs => ρ.toModel * mask.toModel + ∑ i, xs[↑i].toModel * γ.toModel ^ ↑i
-/
#guard_msgs (whitespace := lax) in
#print combined

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.observe : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiWHIR.WhirParams →
    Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
        Cryptix.CertiWHIR.ExtraMaskOpening →
          Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.V7.V7Challenger :=
fun H p point targets em root mask =>
  have base := (Cryptix.CertiWHIR.initWhirChallengerMultiWith H p point targets).observeDigest64 root;
  have mt :=
    Cryptix.CertiWHIR.observeTaggedWith H base Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck
      (Cryptix.CertiFRI.P3.GoldilocksExt5.pushBytes ByteArray.empty mask);
  have coord :=
    Cryptix.CertiWHIR.observeTaggedWith H mt Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck
      (Cryptix.CertiFRI.P3.GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord);
  have dots :=
    Cryptix.CertiWHIR.observeTaggedWith H coord Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck
      (Array.foldl (fun acc x => Cryptix.CertiFRI.P3.GoldilocksExt5.pushBytes acc x) ByteArray.empty em.rDots);
  Cryptix.CertiWHIR.observeTaggedWith H dots Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck
    (Cryptix.CertiFRI.P3.GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
-/
#guard_msgs (whitespace := lax) in
#print observe

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Started : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiWHIR.WhirParams →
    Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
        Cryptix.CertiWHIR.ExtraMaskOpening →
          ByteArray → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.GoldilocksExt5 → Prop :=
fun H p point targets em proof root mask =>
  ∃ c₁ c₂ c₃ t₃ t₄ t₅ t₆ t₇ ρ γ β ξ claim oods,
    { bytes := proof, front := 4, back := proof.size }.readFrontDigest64 = some (c₁, root) ∧
      c₁.readFrontExt5 = some (c₂, mask) ∧
        Cryptix.CertiWHIR.sampleChallengeExt5With H (observe H p point targets em root mask) = some (t₃, ρ) ∧
          Cryptix.CertiWHIR.sampleChallengeExt5With H t₃ = some (t₄, γ) ∧
            Cryptix.CertiWHIR.sampleChallengeExt5With H t₄ = some (t₅, β) ∧
              Cryptix.CertiWHIR.readOodSamplesWith H c₂ t₅ p.zkExtParams.oodSamples = some (c₃, t₆, oods) ∧
                Cryptix.CertiWHIR.sampleChallengeExt5With H t₆ = some (t₇, ξ) ∧
                  claim.toModel =
                      combined γ ρ mask targets + β.toModel * combined γ ρ em.maskEval em.rDots +
                        ∑ i, ξ.toModel ^ (1 + ↑i) * oods[↑i].2.toModel ∧
                    (Cryptix.CertiWHIR.runSumcheckRoundsWith H c₃ t₇ claim p.zkExtParams.foldingFactor).isSome = true
-/
#guard_msgs (whitespace := lax) in
#print Started

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.layout : Cryptix.CertiWHIR.Hop4Air.Hop4ZkMaskLayout :=
Cryptix.CertiWHIR.Hop4Air.Hop4ZkMaskLayout.build Cryptix.CertiAkita.BlindedHop.cert.params.logNumRows
-/
#guard_msgs (whitespace := lax) in
#print layout

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Linked : Cryptix.CertiWHIR.WhirHashOracle →
  ByteArray → ByteArray → Cryptix.CertiWHIR.Hop4Air.OuterAirZkResult → Cryptix.CertiFRI.P3.GoldilocksExt5 → Prop :=
fun H air body outer mask =>
  Cryptix.CertiWHIR.Qrom.proofRoot0 air = some outer.root0 ∧
    Cryptix.CertiWHIR.Qrom.proofRoot0 body = some outer.root0 ∧
      108 ≤ body.size ∧
        Cryptix.CertiFRI.P3.GoldilocksExt5.ofBytesAt? body 68 = some mask ∧
          outer.zWhir.size = 22 ∧
            outer.targetsExt.size = 20 ∧
              outer.extraMask.rDots.size = 20 ∧
                outer.extraMask.msbCoord ≠ Cryptix.CertiFRI.P3.GoldilocksExt5.one ∧
                  outer.extraMask.msbWeights.size = 982 ∧
                    Cryptix.CertiWHIR.verifyWhirZkWithWeightWith H Cryptix.CertiAkita.BlindedHop.cert.params outer.zWhir
                          outer.targetsExt (some outer.extraMask) body =
                        some (outer.root0, mask) ∧
                      Started H Cryptix.CertiAkita.BlindedHop.cert.params outer.zWhir outer.targetsExt outer.extraMask
                        body outer.root0 mask
-/
#guard_msgs (whitespace := lax) in
#print Linked

/--
info: combine_eq : ∀ (γ ρ mask : Cryptix.CertiFRI.P3.GoldilocksExt5) (xs : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  (combine γ ρ mask xs).toModel = combined γ ρ mask xs
-/
#guard_msgs (whitespace := lax) in
#check @combine_eq

/--
info: @started : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {p : Cryptix.CertiWHIR.WhirParams}
  {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5} {em : Cryptix.CertiWHIR.ExtraMaskOpening}
  {proof : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {mask : Cryptix.CertiFRI.P3.GoldilocksExt5},
  0 < p.zkExtParams.numRounds →
    Cryptix.CertiWHIR.verifyWhirZkWithWeightWith H p point targets (some em) proof = some (root, mask) →
      Started H p point targets em proof root mask
-/
#guard_msgs (whitespace := lax) in
#check @started

/--
info: layout_ok : Cryptix.CertiWHIR.Hop4Air.validateHop4ZkLayout Cryptix.CertiAkita.BlindedHop.cert.params = some layout
-/
#guard_msgs (whitespace := lax) in
#check @layout_ok

/--
info: shape : have p := Cryptix.CertiAkita.BlindedHop.cert.params;
layout.layers.size = 12 ∧
  layout.totalSlots = 982 ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor + 5 * (p.oodSamples + 8) + layout.totalSlots = 2016 ∧
      2016 ≤ 2 ^ p.logNumRows ∧ layout.totalSlots < 2 ^ (p.numRounds * p.foldingFactor)
-/
#guard_msgs (whitespace := lax) in
#check @shape

/--
info: @mask_at : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {p : Cryptix.CertiWHIR.WhirParams}
  {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5} {em : Cryptix.CertiWHIR.ExtraMaskOpening}
  {proof : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {mask : Cryptix.CertiFRI.P3.GoldilocksExt5},
  Started H p point targets em proof root mask →
    Cryptix.CertiWHIR.Qrom.proofRoot0 proof = some root ∧
      108 ≤ proof.size ∧ Cryptix.CertiFRI.P3.GoldilocksExt5.ofBytesAt? proof 68 = some mask
-/
#guard_msgs (whitespace := lax) in
#check @mask_at

/--
info: mask_size : ∀ (l : Cryptix.CertiWHIR.Hop4Air.Hop4ZkMaskLayout) (rat : Cryptix.CertiFRI.P3.GoldilocksExt5)
  (recs : Array Cryptix.CertiWHIR.Hop4Air.GkrZkLayerRecord) (rLu : Array Cryptix.CertiFRI.P3.GoldilocksExt5)
  (y a b off : Cryptix.CertiFRI.P3.GoldilocksExt5) (za : Array Cryptix.CertiFRI.P3.GoldilocksExt5)
  (value offset : Cryptix.CertiFRI.P3.GoldilocksExt5) (zs : Array Cryptix.CertiFRI.P3.GoldilocksExt5)
  (ev eta : Cryptix.CertiFRI.P3.GoldilocksExt5),
  (Cryptix.CertiWHIR.Hop4Air.buildHop4ZkMaskBatch l rat recs rLu y a b off za value offset zs ev eta).1.size =
    l.totalSlots
-/
#guard_msgs (whitespace := lax) in
#check @mask_size

/--
info: @air_start : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {evalAir :
    Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiFRI.P3.GoldilocksExt5 →
        Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiFRI.P3.GoldilocksExt5 →
          Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.GoldilocksExt5}
  {evalLeaves :
    Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Cryptix.CertiFRI.P3.GoldilocksExt5 →
        Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
          Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
            Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiFRI.P3.GoldilocksExt5 →
              Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiFRI.P3.GoldilocksExt5 →
                Option (Cryptix.CertiFRI.P3.GoldilocksExt5 × Cryptix.CertiFRI.P3.GoldilocksExt5)}
  {p : Cryptix.CertiWHIR.WhirParams} {l : Cryptix.CertiWHIR.Hop4Air.Hop4ZkMaskLayout} {pub air : ByteArray}
  {entries : Array Cryptix.CertiWHIR.Hop4Air.SignedPubEntry} {outer : Cryptix.CertiWHIR.Hop4Air.OuterAirZkResult},
  Cryptix.CertiWHIR.Hop4Air.verifyAirSectionZkWithSpec H evalAir evalLeaves p l pub entries air = some outer →
    Cryptix.CertiWHIR.Qrom.proofRoot0 air = some outer.root0 ∧
      outer.extraMask.msbCoord ≠ Cryptix.CertiFRI.P3.GoldilocksExt5.one ∧ outer.extraMask.msbWeights.size = l.totalSlots
-/
#guard_msgs (whitespace := lax) in
#check @air_start

/--
info: @program : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {cfg : Cryptix.CertiWHIR.Hop4Air.CoreProgramConfig}
  {vk claim prev : Cryptix.CertiFRI.P3.Digest64} {env : ByteArray},
  Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForProgWith H cfg Cryptix.CertiAkita.BlindedHop.cert.params vk claim prev
        env =
      true →
    cfg.isValid = true ∧
      ∃ air body outer mask,
        Cryptix.CertiWHIR.Hop4Air.unpackAirEnvelope env Cryptix.CertiWHIR.WhirMode.zk = some (air, body) ∧
          Cryptix.CertiWHIR.Hop4Air.verifyAirSectionZkWith H Cryptix.CertiAkita.BlindedHop.cert.params layout
                (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytes vk claim prev)
                (Cryptix.CertiWHIR.Hop4Air.hop4SignedPubEntries cfg vk claim prev) air =
              some outer ∧
            Linked H air body outer mask
-/
#guard_msgs (whitespace := lax) in
#check @program

/--
info: @whir_verifier : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {cfg : Cryptix.CertiWHIR.Hop4Air.WhirVerConfig}
  {vk claim prev : Cryptix.CertiFRI.P3.Digest64} {env : ByteArray} {bridge : Option Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith H cfg Cryptix.CertiAkita.BlindedHop.cert.params vk claim
        prev env bridge =
      true →
    cfg.isValid = true ∧
      ∃ air body outer mask,
        Cryptix.CertiWHIR.Hop4Air.unpackAirEnvelope env Cryptix.CertiWHIR.WhirMode.zk = some (air, body) ∧
          Cryptix.CertiWHIR.Hop4Air.verifyWhirVerAirSectionZkWith H cfg.phaseTable
                Cryptix.CertiAkita.BlindedHop.cert.params layout
                (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt vk claim prev bridge)
                (Cryptix.CertiWHIR.Hop4Air.hop4WhirVerSignedPubEntriesOpt cfg vk claim prev bridge) air =
              some outer ∧
            Linked H air body outer mask
-/
#guard_msgs (whitespace := lax) in
#check @whir_verifier

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.combine_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms combine_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.started' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms started

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.layout_ok' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms layout_ok

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.shape' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms shape

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.mask_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mask_at

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.mask_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mask_size

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.air_start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms air_start

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.program' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms program

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.whir_verifier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms whir_verifier
