import CryptixProofs.CertiAkita.WeightedAirEvent

/-!
# From accepted AIR failures to the exact WHIR opening event

These declarations pin both envelope verifier variants and their
requests. The implication holds on a single database and does not
assume the correctness of any opening.
-/

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiAkita.BlindedHop Cryptix.CertiAkita.BlindedHop.Weighted

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.AirEvent.Failed : Table → Input → Prop :=
fun D i =>
  ∃ root mask,
    verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params i.point i.targets (some i.em) i.proof =
        some (root, mask) ∧
      ¬ValidOpening D i root mask
-/
#guard_msgs (whitespace := lax) in
#print AirEvent.Failed

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.AirEvent.Bad : Table → Input → Prop :=
fun D i =>
  (∃ cfg vk claim prev env,
      Hop4Air.verifyBoundHop4ZkForProgWith (whirOracleOfDbFor 5 D) cfg cert.params vk claim prev env = true ∧
        ¬AcceptedAir.Opened D (AcceptedAir.programSection D cfg vk claim prev) env ∧
          AcceptedAir.request? (AcceptedAir.programSection D cfg vk claim prev) env = some i) ∨
    ∃ cfg vk claim prev env bridge,
      Hop4Air.verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor 5 D) cfg cert.params vk claim prev env bridge = true ∧
        ¬AcceptedAir.Opened D (AcceptedAir.verifierSection D cfg vk claim prev bridge) env ∧
          AcceptedAir.request? (AcceptedAir.verifierSection D cfg vk claim prev bridge) env = some i
-/
#guard_msgs (whitespace := lax) in
#print AirEvent.Bad

/--
info: @AirEvent.failed_of_linked : ∀ {D : Table} {i : Input} {env : ByteArray} {parse : AcceptedAir.Section}
  {air body : ByteArray} {outer : Hop4Air.OuterAirZkResult} {mask : EF},
  ¬AcceptedAir.Opened D parse env →
    AcceptedAir.request? parse env = some i →
      Hop4Air.unpackAirEnvelope env WhirMode.zk = some (air, body) →
        parse air = some outer → Linked (whirOracleOfDbFor 5 D) air body outer mask → AirEvent.Failed D i
-/
#guard_msgs (whitespace := lax) in
#check @AirEvent.failed_of_linked

/--
info: @AirEvent.program : ∀ {D : Table} {i : Input} {env : ByteArray} {vk claim prev : Digest64}
  {cfg : Hop4Air.CoreProgramConfig},
  Hop4Air.verifyBoundHop4ZkForProgWith (whirOracleOfDbFor 5 D) cfg cert.params vk claim prev env = true →
    ¬AcceptedAir.Opened D (AcceptedAir.programSection D cfg vk claim prev) env →
      AcceptedAir.request? (AcceptedAir.programSection D cfg vk claim prev) env = some i → AirEvent.Failed D i
-/
#guard_msgs (whitespace := lax) in
#check @AirEvent.program

/--
info: @AirEvent.whir_verifier : ∀ {D : Table} {i : Input} {env : ByteArray} {vk claim prev : Digest64}
  {cfg : Hop4Air.WhirVerConfig} {bridge : Option Digest64},
  Hop4Air.verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor 5 D) cfg cert.params vk claim prev env bridge = true →
    ¬AcceptedAir.Opened D (AcceptedAir.verifierSection D cfg vk claim prev bridge) env →
      AcceptedAir.request? (AcceptedAir.verifierSection D cfg vk claim prev bridge) env = some i → AirEvent.Failed D i
-/
#guard_msgs (whitespace := lax) in
#check @AirEvent.whir_verifier

/--
info: @AirEvent.failed : ∀ {D : Table} {i : Input}, AirEvent.Bad D i → AirEvent.Failed D i
-/
#guard_msgs (whitespace := lax) in
#check @AirEvent.failed

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.AirEvent.failed_of_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AirEvent.failed_of_linked

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.AirEvent.program' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AirEvent.program

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.AirEvent.whir_verifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AirEvent.whir_verifier

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.AirEvent.failed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AirEvent.failed
