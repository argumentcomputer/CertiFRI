import CertiFriTest.Stark.Vector
import CertiFriP3.V6Zk

/-!
# Reading and checking the `v6-zk` test vectors

A decoder for the JSON files `CertiFriTest/vectors/stark_zk` writes (a `v6-zk`
system, claims, a proof made by multi-stark's `GoldilocksBlake3V6ZkConfig`, the
challenges multi-stark's transcript derives, and multi-stark's verdict on each
named tamper), the tampers themselves, and the checks the tests run on a
vector (`checks`). Used by the build-time tests (`CertiFriTest/Stark/Zk.lean`)
and by the executable `certifri-zk-diff` (`CertiFriTest/ZkDiff.lean`).

This is test code. The JSON format is this repository's own.
-/

namespace CertiFriTest.Stark.Zk

open Lean (Json)
open CertiFri CertiFri.Stark CertiFri.Fri CertiFri.P3 CertiFriTest.P3 CertiFriTest.Stark
open DomainSep (Salt16)

/-! ## Decoding -/

def parseExt3 (j : Json) : Parse GoldilocksExt3 := do
  match ← parseArray parseField j with
  | #[c0, c1, c2] => pure ⟨c0, c1, c2⟩
  | _ => throw "a cubic extension element has three coordinates"

def parseBytes (j : Json) : Parse ByteArray := do
  let bytes ← parseArray (fun b => do
    let n ← b.getNat?
    if n < 256 then pure n.toUInt8 else throw s!"{n} is not a byte") j
  pure (ByteArray.mk bytes)

def parseSalt (j : Json) : Parse Salt16 := do
  let b ← parseBytes j
  if b.size != 16 then throw "a salt has 16 bytes"
  let w (i : Nat) : UInt32 :=
    b[4 * i]!.toUInt32 ||| (b[4 * i + 1]!.toUInt32 <<< 8) ||| (b[4 * i + 2]!.toUInt32 <<< 16)
      ||| (b[4 * i + 3]!.toUInt32 <<< 24)
  pure ⟨w 0, w 1, w 2, w 3⟩

def parseHiding (j : Json) : Parse (HidingProof Digest) := do
  pure {
    salts := ← parseKey j "salts" (parseArray (parseArray parseSalt))
    pruned := ⟨← parseKey j "sibling_hashes" (parseArray parseDigest)⟩ }

def parseFriProof (j : Json) :
    Parse (FriProof Goldilocks GoldilocksExt3 Digest (HidingProof Digest) (HidingProof Digest)) := do
  pure {
    commitPhaseCommits := ← parseKey j "commit_phase_commits" (parseArray parseDigest)
    commitPowWitnesses := ← parseKey j "commit_pow_witnesses" (parseArray parseField)
    inputOpenings := ← parseKey j "input_openings" (parseArray fun o => do
      pure {
        openedValues := ← parseKey o "opened_values" (parseArray (parseArray (parseArray parseField)))
        openingProof := ← parseKey o "opening_proof" parseHiding })
    commitPhaseOpenings := ← parseKey j "commit_phase_openings" (parseArray fun o => do
      pure {
        logArity := ← parseKey o "log_arity" parseNat
        siblingValues := ← parseKey o "sibling_values" (parseArray (parseArray parseExt3))
        openingProof := ← parseKey o "opening_proof" parseHiding })
    finalPoly := ← parseKey j "final_poly" (parseArray parseExt3)
    queryPowWitness := ← parseKey j "query_pow_witness" parseField }

def parseOpened3 (j : Json) : Parse (Array (Array (Array GoldilocksExt3))) :=
  parseArray (parseArray (parseArray parseExt3)) j

def parseZkProof (j : Json) : Parse ZkProof := do
  let commitments ← j.getObjVal? "commitments"
  pure {
    active := ← parseKey j "active" (parseArray parseBool)
    stage1Commit := ← parseKey commitments "stage_1_trace" parseDigest
    stage2Commit := ← parseKey commitments "stage_2_trace" parseDigest
    quotientCommit := ← parseKey commitments "quotient_chunks" parseDigest
    intermediateAccumulators := ← parseKey j "intermediate_accumulators" (parseArray parseExt3)
    logDegrees := ← parseKey j "log_degrees" (parseArray parseNat)
    quotientOpened := ← parseKey j "quotient_opened_values" parseOpened3
    preprocessedOpened := (← parseOptKey j "preprocessed_opened_values" parseOpened3).getD #[]
    stage1Opened := ← parseKey j "stage_1_opened_values" parseOpened3
    stage2Opened := ← parseKey j "stage_2_opened_values" parseOpened3
    openingProof := ← parseKey j "opening_proof" parseFriProof }

/-- A `v6-zk` test vector. -/
structure ZkVector where
  name : String
  system : System Goldilocks Digest
  /-- The configuration values multi-stark reports. -/
  zk : ZkParams
  /-- The challenger seed multi-stark reports. -/
  seed : ByteArray
  vkDigest : Digest
  /-- For each circuit, multi-stark's `quotient_degree_for(true)`. -/
  quotientDegreesZk : Array Nat
  claims : Array (Array Goldilocks)
  proof : ZkProof
  beta : GoldilocksExt3
  gamma : GoldilocksExt3
  alpha : GoldilocksExt3
  zeta : GoldilocksExt3
  /-- multi-stark's verdict on each named tamper. -/
  tampers : Array (String × Bool)

def parseZkVector (text : String) : Parse ZkVector := do
  let j ← Json.parse text
  let system ← j.getObjVal? "system"
  let zk ← system.getObjVal? "zk"
  let debug ← j.getObjVal? "debug"
  let circuits ← parseKey system "circuits" (parseArray parseCircuit)
  let qz ← parseKey system "circuits" (parseArray fun c => parseKey c "quotient_degree_zk" parseNat)
  let fri ← parseKey system "params" parseParams
  let cap ← parseKey (← system.getObjVal? "params") "cap_height" parseNat
  if cap != 0 then throw "only cap height 0 is covered"
  pure {
    name := ← parseKey j "name" parseString
    system := {
      circuits := circuits.map (·.1)
      preprocessedCommit := ← parseOptKey system "preprocessed_commit" parseDigest
      preprocessedIndices := ← parseKey system "preprocessed_indices" (parseArray (parseOption parseNat))
      fri
      maxLogDegree := ← parseKey zk "max_log_degree" parseNat }
    zk := {
      randomizerWidth := ← parseKey zk "randomizer_width" parseNat
      minLogDegree := ← parseKey zk "min_log_degree" parseNat
      maxLogDegree := ← parseKey zk "max_log_degree" parseNat
      maxLogQuotientDomain := ← parseKey zk "max_log_quotient_domain" parseNat
      maxQuotientDegree := ← parseKey zk "max_quotient_degree" parseNat
      maxPowBits := 64 }
    seed := ← parseKey zk "challenger_seed" parseBytes
    vkDigest := ← parseKey system "vk_digest" parseDigest
    quotientDegreesZk := qz
    claims := ← parseKey j "claims" parseClaimList
    proof := ← parseKey j "proof" parseZkProof
    beta := ← parseKey debug "lookup_challenge" parseExt3
    gamma := ← parseKey debug "fingerprint_challenge" parseExt3
    alpha := ← parseKey debug "constraint_challenge" parseExt3
    zeta := ← parseKey debug "zeta" parseExt3
    tampers := ← parseKey j "tampers" (parseArray fun t => do
      pure (← parseKey t "tamper" parseString, ← parseKey t "accepts" parseBool)) }

/-! ## Running the verifier -/

/-- The arity-aware height floor of the vector's FRI parameters. -/
def arityFloor (v : ZkVector) : Nat :=
  minZkLogDegree v.system.fri.numQueries 3 v.system.fri.maxLogArity

/-- A vector made by the e815d47 multi-stark ix pins: its configuration (and
so its challenger seed) has the legacy floor, not the arity-aware one. -/
def legacy (v : ZkVector) : Bool := v.zk.minLogDegree != arityFloor v

/-- The configuration the verifier enforces: multi-stark's, with the
arity-aware floor (which ix enforces outside the seed for a legacy prover). -/
def enforced (v : ZkVector) : ZkParams :=
  { v.zk with minLogDegree := max v.zk.minLogDegree (arityFloor v) }

/-- The verifier on a vector's statement, with the enforced configuration and
the seed of the prover that made the vector. -/
def accepts (v : ZkVector) (claims : Array (Array Goldilocks)) (proof : ZkProof) : Bool :=
  verifyV6Zk (enforced v) v.zk.minLogDegree v.system v.vkDigest claims proof

/-- The challenger state before the lookup challenges, and the challenges
`β, γ, α, ζ` the Lean transcript derives. -/
def challenges (v : ZkVector) : GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3 × GoldilocksExt3 :=
  let chal := challenger3V6ZkSingle
  let init := v6ZkInit v.system.fri v.zk.randomizerWidth v.zk.minLogDegree v.vkDigest
  let lc := lookupChallenges chal (chal.observeAll init (firstMessage v.system v.proof v.claims))
  let ch := mainChallenges chal lc.2.2 v.proof
  (lc.1, lc.2.1, ch.alpha, ch.zeta)

/-- The parts of an accepting run, each on its own, to locate a disagreement. -/
def diagnose (v : ZkVector) : List (String × Bool) :=
  let sys := v.system
  let proof := v.proof
  let chal := challenger3V6ZkSingle
  let init := v6ZkInit sys.fri v.zk.randomizerWidth v.zk.minLogDegree v.vkDigest
  let lc := lookupChallenges chal (chal.observeAll init (firstMessage sys proof v.claims))
  let acc := claimsAccumulator lc.1 lc.2.1 v.claims
  let ch := mainChallenges chal lc.2.2 proof
  let claims := openingClaimsZk sys proof ch.zeta
  [("shapeOkZk", shapeOkZk (enforced v) sys proof),
    ("residual", residual proof == 0),
    ("powAdmissible", powAdmissible (enforced v) sys.fri proof.openingProof),
    ("claimsAccumulator", acc.1),
    ("zetaOkZk", zetaOkZk sys proof ch.zeta),
    ("tensorCapOk", tensorCapOk sys.fri (claimShape claims)),
    ("widthsUniform", widthsUniform claims),
    ("pcs", verifyClaimsFromTensorMultiArity zkInputMmcs zkFriMmcs chal ch.state sys.fri claims
      proof.openingProof),
    ("constraintsOkZk", constraintsOkZk sys proof lc.1 lc.2.1 acc.2 ch.alpha ch.zeta)]

/-! ## Tampers -/

def bumpE (x : GoldilocksExt3) : GoldilocksExt3 := x + 1
def bumpB (x : Goldilocks) : Goldilocks := x + 1
def flipD (d : Digest) : Digest := { d with w0 := d.w0 ^^^ 1 }
def flipS (s : Salt16) : Salt16 := { s with w0 := s.w0 ^^^ 1 }

/-- Bump entry `[i][j][k]` of opened values. -/
def bump3 (a : Array (Array (Array GoldilocksExt3))) (i j k : Nat) : Array (Array (Array GoldilocksExt3)) :=
  a.modify i fun m => m.modify j fun r => r.modify k bumpE

/-- Bump column 0 of the first (or, with `last`, the last) matrix row of query 0. -/
def bumpOpenedRow (last : Bool) (o : BatchOpening Goldilocks (HidingProof Digest)) :
    BatchOpening Goldilocks (HidingProof Digest) :=
  let vals := o.openedValues.modify 0 fun rows =>
    rows.modify (if last then rows.size - 1 else 0) fun r => r.modify 0 bumpB
  { o with openedValues := vals }

def onInputProof (f : HidingProof Digest → HidingProof Digest)
    (o : BatchOpening Goldilocks (HidingProof Digest)) : BatchOpening Goldilocks (HidingProof Digest) :=
  { o with openingProof := f o.openingProof }

def onStepProof (f : HidingProof Digest → HidingProof Digest)
    (s : CommitPhaseStep GoldilocksExt3 (HidingProof Digest)) :
    CommitPhaseStep GoldilocksExt3 (HidingProof Digest) :=
  { s with openingProof := f s.openingProof }

def flipFirstSalt (h : HidingProof Digest) : HidingProof Digest :=
  { h with salts := h.salts.modify 0 fun g => g.modify 0 flipS }

def extraSalt (h : HidingProof Digest) : HidingProof Digest :=
  { h with salts := h.salts.modify 0 fun g => g.push ⟨0, 0, 0, 0⟩ }

def flipFirstSibling (h : HidingProof Digest) : HidingProof Digest :=
  { h with pruned := ⟨h.pruned.siblingHashes.modify 0 flipD⟩ }

def bumpFirstSiblingValue (s : CommitPhaseStep GoldilocksExt3 (HidingProof Digest)) :
    CommitPhaseStep GoldilocksExt3 (HidingProof Digest) :=
  { s with siblingValues := s.siblingValues.modify 0 fun r => r.modify 0 bumpE }

/-- The named tampers, with the meaning of the generator's `tamper`
(`CertiFriTest/vectors/stark_zk/src/main.rs`). -/
def tamper (name : String) (claims : Array (Array Goldilocks)) (p : ZkProof) :
    Array (Array Goldilocks) × ZkProof :=
  let n := p.logDegrees.size
  let fri := p.openingProof
  let withFri (f : FriProof Goldilocks GoldilocksExt3 Digest (HidingProof Digest) (HidingProof Digest)) :
      ZkProof := { p with openingProof := f }
  let modInput (b : Nat) (g : BatchOpening Goldilocks (HidingProof Digest) →
      BatchOpening Goldilocks (HidingProof Digest)) : ZkProof :=
    withFri { fri with inputOpenings := fri.inputOpenings.modify b g }
  let modStep (g : CommitPhaseStep GoldilocksExt3 (HidingProof Digest) →
      CommitPhaseStep GoldilocksExt3 (HidingProof Digest)) : ZkProof :=
    withFri { fri with commitPhaseOpenings := fri.commitPhaseOpenings.modify 0 g }
  match name with
  | "claim" => (claims.modify 0 fun c => c.modify (c.size - 1) bumpB, p)
  | "accumulator" => (claims, { p with intermediateAccumulators := p.intermediateAccumulators.modify 0 bumpE })
  | "log_degree" => (claims, { p with logDegrees := p.logDegrees.modify 0 (· + 1) })
  | "active" =>
    match p.active.findIdx? (!·) with
    | some i => (claims, { p with active := p.active.set! i true })
    | none => (claims, p)
  | "stage1_commit" => (claims, { p with stage1Commit := flipD p.stage1Commit })
  | "stage2_commit" => (claims, { p with stage2Commit := flipD p.stage2Commit })
  | "quotient_commit" => (claims, { p with quotientCommit := flipD p.quotientCommit })
  | "stage1_opened" => (claims, { p with stage1Opened := bump3 p.stage1Opened 0 0 0 })
  | "stage1_opened_next" => (claims, { p with stage1Opened := bump3 p.stage1Opened 0 1 0 })
  | "stage2_opened" => (claims, { p with stage2Opened := bump3 p.stage2Opened 0 1 0 })
  | "mask_opened" => (claims, { p with stage2Opened := bump3 p.stage2Opened n 0 0 })
  | "quotient_opened" =>
    let w := ((p.quotientOpened.getD 0 #[]).getD 0 #[]).size
    (claims, { p with quotientOpened := bump3 p.quotientOpened 0 0 (w - 1) })
  | "randomizer_opened" => (claims, { p with quotientOpened := bump3 p.quotientOpened n 0 0 })
  | "preprocessed_opened" => (claims, { p with preprocessedOpened := bump3 p.preprocessedOpened 0 0 0 })
  | "input_value" => (claims, modInput 0 (bumpOpenedRow false))
  | "quotient_input_value" => (claims, modInput 2 (bumpOpenedRow true))
  | "input_salt" => (claims, modInput 0 (onInputProof (flipFirstSalt ·)))
  | "input_salt_extra" => (claims, modInput 0 (onInputProof (extraSalt ·)))
  | "input_sibling" => (claims, modInput 0 (onInputProof (flipFirstSibling ·)))
  | "fri_salt" => (claims, modStep (onStepProof (flipFirstSalt ·)))
  | "fri_sibling_value" => (claims, modStep bumpFirstSiblingValue)
  | "fri_commit" => (claims, withFri { fri with commitPhaseCommits := fri.commitPhaseCommits.modify 0 flipD })
  | "final_poly" => (claims, withFri { fri with finalPoly := fri.finalPoly.modify 0 bumpE })
  | "query_pow" => (claims, withFri { fri with queryPowWitness := bumpB fri.queryPowWitness })
  | "commit_pow" => (claims, withFri { fri with commitPowWitnesses := fri.commitPowWitnesses.modify 0 bumpB })
  | _ => (claims, p)

/-! ## The checks -/

/-- Everything the tests check on one vector, as named results; every entry
must be `true`.

* `seed`, `params`: the Lean seed and configuration are multi-stark's.
* `challenges`: `β, γ, α, ζ` are multi-stark's.
* `accepts`: the verifier accepts the honest proof (and `verifyEp1Zk` does, for
  an Endpoint 1 vector).
* `tamper:<name>`: the verifier's verdict on the tampered proof is
  multi-stark's.
* `reject:<what>`: statements multi-stark was not run on that must fail: a
  wrong verifying-key digest, the seed of the other height floor (legacy for
  a current vector, arity-aware for a vector of the e815d47 prover ix pins),
  a height floor above the proof's trace, and a wrong randomizer width.

A vector of the e815d47 prover (`legacy`) is checked with its own seed and the
arity-aware floor enforced, as ix 6cb0725a2 does. -/
def checks (v : ZkVector) : List (String × Bool) :=
  let zp := v6ZkParams v.system.fri
  let ch := challenges v
  let ep1 := v.name.startsWith "zk_ep1"
  let other := if legacy v then arityFloor v else minZkLogDegreeLegacy v.system.fri.numQueries 3
  [("seed", v6ZkSeed v.system.fri v.zk.randomizerWidth v.zk.minLogDegree == v.seed),
    ("params", { zp with minLogDegree := v.zk.minLogDegree } == v.zk
      && (!legacy v || v.zk.minLogDegree == minZkLogDegreeLegacy v.system.fri.numQueries 3)),
    ("quotientDegreesZk", v.system.circuits.map (·.quotientDegreeZk) == v.quotientDegreesZk),
    ("challenges", ch.1 == v.beta && ch.2.1 == v.gamma && ch.2.2.1 == v.alpha && ch.2.2.2 == v.zeta),
    ("accepts", accepts v v.claims v.proof),
    ("accepts:ep1", !ep1 || (if legacy v then verifyEp1ZkIxPin else verifyEp1Zk)
      v.system v.vkDigest v.claims v.proof)]
  ++ v.tampers.toList.map (fun (name, rust) =>
    let (c, p) := tamper name v.claims v.proof
    ("tamper:" ++ name, accepts v c p == rust))
  ++ [("reject:vk_digest",
      !verifyV6Zk (enforced v) v.zk.minLogDegree v.system (flipD v.vkDigest) v.claims v.proof),
    ("reject:other_seed", other == v.zk.minLogDegree
      || !verifyV6Zk (enforced v) other v.system v.vkDigest v.claims v.proof),
    ("reject:floor",
      !verifyV6Zk { enforced v with minLogDegree := (v.proof.logDegrees.foldl max 0) + 1 }
        v.zk.minLogDegree v.system v.vkDigest v.claims v.proof),
    ("reject:randomizer_width",
      !verifyV6Zk { enforced v with randomizerWidth := v.zk.randomizerWidth + 1 } v.zk.minLogDegree
        v.system v.vkDigest v.claims v.proof)]

/-- Whether every check passes. -/
def allPass (v : ZkVector) : Bool := (checks v).all (·.2)

/-- `allPass` on a vector given as text; `false` if it does not parse. -/
def checkText (text : String) : Bool :=
  match parseZkVector text with
  | .ok v => allPass v
  | .error _ => false

end CertiFriTest.Stark.Zk
