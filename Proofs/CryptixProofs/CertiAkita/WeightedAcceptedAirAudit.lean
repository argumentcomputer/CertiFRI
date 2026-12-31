import CryptixProofs.CertiAkita.WeightedAcceptedAir

/-!
# Weighted opening witnesses in accepted envelopes

The proof binds each witness to the parsed AIR result in that envelope.
The clean database, scope and WHIR-query recording hypotheses are
explicit and refer to the same environment.
-/

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiAkita.BlindedHop Cryptix.CertiAkita.BlindedHop.Weighted
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir.programSection : Table →
  Hop4Air.CoreProgramConfig → Digest64 → Digest64 → Digest64 → AcceptedAir.Section :=
fun D cfg vk claim prev =>
  Hop4Air.verifyAirSectionZkWith (whirOracleOfDbFor 5 D) cert.params layout (Hop4Air.hop4PubIoBytes vk claim prev)
    (Hop4Air.hop4SignedPubEntries cfg vk claim prev)
-/
#guard_msgs (whitespace := lax) in
#print AcceptedAir.programSection

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir.verifierSection : Table →
  Hop4Air.WhirVerConfig → Digest64 → Digest64 → Digest64 → Option Digest64 → AcceptedAir.Section :=
fun D cfg vk claim prev bridge =>
  Hop4Air.verifyWhirVerAirSectionZkWith (whirOracleOfDbFor 5 D) cfg.phaseTable cert.params layout
    (Hop4Air.hop4PubIoBytesOpt vk claim prev bridge) (Hop4Air.hop4WhirVerSignedPubEntriesOpt cfg vk claim prev bridge)
-/
#guard_msgs (whitespace := lax) in
#print AcceptedAir.verifierSection

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir.input : Hop4Air.OuterAirZkResult → ByteArray → Input :=
fun outer body => { point := outer.zWhir, targets := outer.targetsExt, em := outer.extraMask, proof := body }
-/
#guard_msgs (whitespace := lax) in
#print AcceptedAir.input

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir.request? : AcceptedAir.Section → ByteArray → Option Input :=
fun parse env => do
  let __x ← Hop4Air.unpackAirEnvelope env WhirMode.zk
  match __x with
    | (air, body) => do
      let outer ← parse air
      pure (AcceptedAir.input outer body)
-/
#guard_msgs (whitespace := lax) in
#print AcceptedAir.request?

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir.InScope : Scope →
  Table → AcceptedAir.Section → ByteArray → Prop :=
fun scope D parse env =>
  match AcceptedAir.request? parse env with
  | none => False
  | some i => Aligned scope D i.point i.targets i.em
-/
#guard_msgs (whitespace := lax) in
#print AcceptedAir.InScope

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir.Stored : Answers →
  Table → AcceptedAir.Section → ByteArray → Prop :=
fun H D parse env =>
  match AcceptedAir.request? parse env with
  | none => False
  | some i => AllQueriesInDb H D (recorder i.point i.targets i.em i.proof)
-/
#guard_msgs (whitespace := lax) in
#print AcceptedAir.Stored

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir.Opened : Table → AcceptedAir.Section → ByteArray → Prop :=
fun D parse env =>
  ∃ air body outer mask,
    Hop4Air.unpackAirEnvelope env WhirMode.zk = some (air, body) ∧
      parse air = some outer ∧
        AcceptedAir.request? parse env = some (AcceptedAir.input outer body) ∧
          Linked (whirOracleOfDbFor 5 D) air body outer mask ∧
            ValidOpening D (AcceptedAir.input outer body) outer.root0 mask
-/
#guard_msgs (whitespace := lax) in
#print AcceptedAir.Opened

/--
info: @AcceptedAir.request_eq : ∀ {env air body : ByteArray} {outer : Hop4Air.OuterAirZkResult} {parse : AcceptedAir.Section},
  Hop4Air.unpackAirEnvelope env WhirMode.zk = some (air, body) →
    parse air = some outer → AcceptedAir.request? parse env = some (AcceptedAir.input outer body)
-/
#guard_msgs (whitespace := lax) in
#check @AcceptedAir.request_eq

/--
info: @AcceptedAir.opened : ∀ {D : Table} {scope : Scope} {H : Answers} {env air body : ByteArray}
  {outer : Hop4Air.OuterAirZkResult} {mask : EF} {parse : AcceptedAir.Section},
  ¬Trouble (Complete.mark scope) D →
    AcceptedAir.InScope scope D parse env →
      AcceptedAir.Stored H D parse env →
        Hop4Air.unpackAirEnvelope env WhirMode.zk = some (air, body) →
          parse air = some outer → Linked (whirOracleOfDbFor 5 D) air body outer mask → AcceptedAir.Opened D parse env
-/
#guard_msgs (whitespace := lax) in
#check @AcceptedAir.opened

/--
info: @AcceptedAir.program : ∀ {D : Table} {scope : Scope} {H : Answers} {env : ByteArray} {vk claim prev : Digest64}
  {cfg : Hop4Air.CoreProgramConfig},
  ¬Trouble (Complete.mark scope) D →
    AcceptedAir.InScope scope D (AcceptedAir.programSection D cfg vk claim prev) env →
      AcceptedAir.Stored H D (AcceptedAir.programSection D cfg vk claim prev) env →
        Hop4Air.verifyBoundHop4ZkForProgWith (whirOracleOfDbFor 5 D) cfg cert.params vk claim prev env = true →
          cfg.isValid = true ∧ AcceptedAir.Opened D (AcceptedAir.programSection D cfg vk claim prev) env
-/
#guard_msgs (whitespace := lax) in
#check @AcceptedAir.program

/--
info: @AcceptedAir.whir_verifier : ∀ {D : Table} {scope : Scope} {H : Answers} {env : ByteArray} {vk claim prev : Digest64}
  {cfg : Hop4Air.WhirVerConfig} {bridge : Option Digest64},
  ¬Trouble (Complete.mark scope) D →
    AcceptedAir.InScope scope D (AcceptedAir.verifierSection D cfg vk claim prev bridge) env →
      AcceptedAir.Stored H D (AcceptedAir.verifierSection D cfg vk claim prev bridge) env →
        Hop4Air.verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor 5 D) cfg cert.params vk claim prev env bridge =
            true →
          cfg.isValid = true ∧ AcceptedAir.Opened D (AcceptedAir.verifierSection D cfg vk claim prev bridge) env
-/
#guard_msgs (whitespace := lax) in
#check @AcceptedAir.whir_verifier

/--
info: @AcceptedAir.columns : ∀ {D : Table} {body : ByteArray} {outer : Hop4Air.OuterAirZkResult} {mask : EF},
  ValidOpening D (AcceptedAir.input outer body) outer.root0 mask →
    have x := Qrom.arrayToFinExt5 23 (outer.zWhir.push outer.extraMask.msbCoord);
    have w := outer.extraMask.msbWeights;
    ∃ B v g,
      B ⊆ dom ∧
        36318558 ≤ B.card ∧
          (∀ (i : Fin 20), (v i).degree < ↑8388608) ∧
            g.degree < ↑8388608 ∧
              (∀ (i : Fin 20), ∀ z ∈ B, dbExtractZkCols D cert.params outer.root0 i z = Polynomial.eval z (v i)) ∧
                (∀ z ∈ B, dbExtractZkMaskCol D cert.params outer.root0 z = Polynomial.eval z g) ∧
                  (∀ (i : Fin 20), base x (v i) = outer.targetsExt[↑i]!.toModel) ∧
                    base x g = GoldilocksExt5.toModel mask ∧
                      (∀ (i : Fin 20), high 22 w (v i) = outer.extraMask.rDots[↑i]!.toModel) ∧
                        high 22 w g = outer.extraMask.maskEval.toModel
-/
#guard_msgs (whitespace := lax) in
#check @AcceptedAir.columns

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir.request_eq' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms AcceptedAir.request_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir.opened' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AcceptedAir.opened

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir.program' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AcceptedAir.program

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir.whir_verifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AcceptedAir.whir_verifier

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir.columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AcceptedAir.columns
