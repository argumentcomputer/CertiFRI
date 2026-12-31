import CryptixProofs.CertiAkita.WeightedAcceptedAir

/-!
# Transferring an accepted envelope failure to its exact WHIR request

Either AIR verifier supplies the split, AIR result, root and mask.
Deterministic parsing identifies the request with the input to weighted
WHIR. If that input had a valid opening, the same witnesses would
establish `AcceptedAir.Opened` for the original envelope.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.AirEvent

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Hop4Air
  AcceptedAir

def Failed (D : Table) (i : Input) : Prop :=
  ∃ root mask, verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params
      i.point i.targets (some i.em) i.proof = some (root,mask) ∧
    ¬ValidOpening D i root mask

/-- Both branches require that this exact input came from the accepted
envelope. The configuration and all public digests may vary. -/
def Bad (D : Table) (i : Input) : Prop :=
  (∃ cfg vk claim prev env,
    verifyBoundHop4ZkForProgWith (whirOracleOfDbFor 5 D) cfg cert.params
      vk claim prev env = true ∧
    ¬Opened D (programSection D cfg vk claim prev) env ∧
    request? (programSection D cfg vk claim prev) env = some i) ∨
  (∃ cfg vk claim prev env bridge,
    verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor 5 D) cfg cert.params
      vk claim prev env bridge = true ∧
    ¬Opened D (verifierSection D cfg vk claim prev bridge) env ∧
    request? (verifierSection D cfg vk claim prev bridge) env = some i)

attribute [local irreducible] verifyWhirZkWithWeightWith ValidOpening request?

variable {D : Table} {i : Input} {env : ByteArray} {vk claim prev : Digest64}

theorem failed_of_linked {parse : Section} {air body : ByteArray}
    {outer : OuterAirZkResult} {mask : EF}
    (missing : ¬Opened D parse env) (req : request? parse env = some i)
    (split : unpackAirEnvelope env .zk = some (air,body))
    (read : parse air = some outer)
    (linked : Linked (whirOracleOfDbFor 5 D) air body outer mask) : Failed D i := by
  have parsed := request_eq split read
  rw [Option.some.inj (req.symm.trans parsed)]
  exact ⟨outer.root0,mask,linked.2.2.2.2.2.2.2.2.2.1,fun valid =>
    missing ⟨air,body,outer,mask,split,read,parsed,linked,valid⟩⟩

theorem program {cfg : CoreProgramConfig}
    (run : verifyBoundHop4ZkForProgWith (whirOracleOfDbFor 5 D) cfg cert.params
      vk claim prev env = true)
    (missing : ¬Opened D (programSection D cfg vk claim prev) env)
    (req : request? (programSection D cfg vk claim prev) env = some i) : Failed D i := by
  obtain ⟨_,a,b,o,m,split,read,linked⟩ := Weighted.program run
  exact failed_of_linked (outer := o) missing req split read linked

theorem whir_verifier {cfg : WhirVerConfig} {bridge : Option Digest64}
    (run : verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor 5 D) cfg cert.params
      vk claim prev env bridge = true)
    (missing : ¬Opened D (verifierSection D cfg vk claim prev bridge) env)
    (req : request? (verifierSection D cfg vk claim prev bridge) env = some i) : Failed D i := by
  obtain ⟨_,a,b,o,m,split,read,linked⟩ := Weighted.whir_verifier run
  exact failed_of_linked (outer := o) missing req split read linked

theorem failed (h : Bad D i) : Failed D i := by
  rcases h with ⟨_,_,_,_,_,run,missing,req⟩ | ⟨_,_,_,_,_,_,run,missing,req⟩
  · exact program run missing req
  · exact whir_verifier run missing req

end Cryptix.CertiAkita.BlindedHop.Weighted.AirEvent
