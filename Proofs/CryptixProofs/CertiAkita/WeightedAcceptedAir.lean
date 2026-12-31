import CryptixProofs.CertiAkita.WeightedComplete

/-!
# From M22 envelope acceptance to the weighted opening

Both verifiers use the same deterministic split and pass the point,
targets and extra mask from their own AIR section to WHIR. Recording
and scope alignment refer to the input obtained by replaying that
section on the original envelope. These hypotheses cover the WHIR
body. No assumption about a successful trace extractor is made.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Hop4Air

abbrev Section := ByteArray → Option OuterAirZkResult

def programSection (D : Table) (cfg : CoreProgramConfig) (vk claim prev : Digest64) : Section :=
  verifyAirSectionZkWith (whirOracleOfDbFor 5 D) cert.params layout
    (hop4PubIoBytes vk claim prev) (hop4SignedPubEntries cfg vk claim prev)

def verifierSection (D : Table) (cfg : WhirVerConfig) (vk claim prev : Digest64)
    (bridge : Option Digest64) : Section :=
  verifyWhirVerAirSectionZkWith (whirOracleOfDbFor 5 D) cfg.phaseTable cert.params layout
    (hop4PubIoBytesOpt vk claim prev bridge)
    (hop4WhirVerSignedPubEntriesOpt cfg vk claim prev bridge)

def input (outer : OuterAirZkResult) (body : ByteArray) : Input :=
  ⟨outer.zWhir,outer.targetsExt,outer.extraMask,body⟩

def request? (parse : Section) (env : ByteArray) : Option Input := do
  let (air,body) ← unpackAirEnvelope env .zk
  let outer ← parse air
  return input outer body

/-- Failed parses do not provide an aligned request or recorded input. -/
def InScope (scope : Scope) (D : Table) (parse : Section) (env : ByteArray) : Prop :=
  match request? parse env with
  | none => False
  | some i => Aligned scope D i.point i.targets i.em

def Stored (H : Answers) (D : Table) (parse : Section) (env : ByteArray) : Prop :=
  match request? parse env with
  | none => False
  | some i => AllQueriesInDb H D (recorder i.point i.targets i.em i.proof)

def Opened (D : Table) (parse : Section) (env : ByteArray) : Prop :=
  ∃ air body outer mask,
    unpackAirEnvelope env .zk = some (air,body) ∧
    parse air = some outer ∧ request? parse env = some (input outer body) ∧
    Linked (whirOracleOfDbFor 5 D) air body outer mask ∧
    ValidOpening D (input outer body) outer.root0 mask

variable {D : Table} {scope : Scope} {H : Answers} {env air body : ByteArray}
  {vk claim prev : Digest64} {outer : OuterAirZkResult} {mask : EF}

attribute [local irreducible] verifyWhirZkWithWeightWith AllQueriesInDb ValidOpening
  dbExtractZkCols dbExtractZkMaskCol recorder

theorem request_eq {parse : Section}
    (split : unpackAirEnvelope env .zk = some (air,body))
    (read : parse air = some outer) : request? parse env = some (input outer body) := by
  rw [request?,split,Steps.some_do]
  dsimp only
  rw [read]
  rfl

theorem opened {parse : Section} (clean : ¬Trouble (Complete.mark scope) D)
    (aligned : InScope scope D parse env) (keys : Stored H D parse env)
    (split : unpackAirEnvelope env .zk = some (air,body))
    (read : parse air = some outer)
    (linked : Linked (whirOracleOfDbFor 5 D) air body outer mask) :
    Opened D parse env := by
  have get := request_eq split read
  rw [InScope,get] at aligned
  rw [Stored,get] at keys
  refine ⟨air,body,outer,mask,split,read,get,linked,?_⟩
  have run := linked.2.2.2.2.2.2.2.2.2.1
  exact Complete.of_accept (i := input outer body) clean aligned run keys

theorem program {cfg : CoreProgramConfig}
    (clean : ¬Trouble (Complete.mark scope) D)
    (aligned : InScope scope D (programSection D cfg vk claim prev) env)
    (keys : Stored H D (programSection D cfg vk claim prev) env)
    (run : verifyBoundHop4ZkForProgWith (whirOracleOfDbFor 5 D) cfg cert.params
      vk claim prev env = true) :
    cfg.isValid = true ∧ Opened D (programSection D cfg vk claim prev) env := by
  obtain ⟨cfgOK,a,b,o,m,split,read,linked⟩ := Weighted.program run
  exact ⟨cfgOK,opened (outer := o) clean aligned keys split read linked⟩

theorem whir_verifier {cfg : WhirVerConfig} {bridge : Option Digest64}
    (clean : ¬Trouble (Complete.mark scope) D)
    (aligned : InScope scope D (verifierSection D cfg vk claim prev bridge) env)
    (keys : Stored H D (verifierSection D cfg vk claim prev bridge) env)
    (run : verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor 5 D) cfg cert.params
      vk claim prev env bridge = true) :
    cfg.isValid = true ∧ Opened D (verifierSection D cfg vk claim prev bridge) env := by
  obtain ⟨cfgOK,a,b,o,m,split,read,linked⟩ := Weighted.whir_verifier run
  exact ⟨cfgOK,opened (outer := o) clean aligned keys split read linked⟩

/-- The same agreement set supports all 20 ordinary claims, all 20
upper-half claims and both mask evaluations. Under `Linked` the 982 weights and the
last coordinate are the ones returned by the actual AIR verifier. -/
theorem columns (valid : ValidOpening D (input outer body) outer.root0 mask) :
    let x := Qrom.arrayToFinExt5 23 (outer.zWhir.push outer.extraMask.msbCoord)
    let w := outer.extraMask.msbWeights
    ∃ (B : Finset Fp5Model) (v : Fin 20 → Fp5Model[X]) (g : Fp5Model[X]),
      B ⊆ dom ∧ 36318558 ≤ B.card ∧
      (∀ i, (v i).degree < (8388608 : ℕ)) ∧ g.degree < (8388608 : ℕ) ∧
      (∀ i, ∀ z ∈ B, dbExtractZkCols D cert.params outer.root0 i z = (v i).eval z) ∧
      (∀ z ∈ B, dbExtractZkMaskCol D cert.params outer.root0 z = g.eval z) ∧
      (∀ i : Fin 20, base x (v i) = outer.targetsExt[i.val]!.toModel) ∧
      base x g = mask.toModel ∧
      (∀ i : Fin 20, high 22 w (v i) = outer.extraMask.rDots[i.val]!.toModel) ∧
      high 22 w g = outer.extraMask.maskEval.toModel := by
  unfold ValidOpening at valid
  obtain ⟨B,sub,large,v,g,deg,dg,cols,gcol,values,gm,dots,gd⟩ := valid
  rw [costs.2.1] at deg dg
  rw [costs.2.2.1] at large
  dsimp only [fromDb,input,Qrom.arrayToFinExt5] at cols gcol values gm dots gd
  exact ⟨B,v,g,sub,large,deg,dg,cols,gcol,values,gm,dots,gd⟩

end Cryptix.CertiAkita.BlindedHop.Weighted.AcceptedAir
