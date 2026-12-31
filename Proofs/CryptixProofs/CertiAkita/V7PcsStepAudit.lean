import CryptixProofs.CertiAkita.V7PcsStep

/-! Guards on the physical PCS suffix, restored paths, sampled row obligations and five alternatives. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.input : Cryptix.CertiAkita.V7.PcsStep.Run →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℕ → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model :=
fun u com => Cryptix.CertiFRI.PcsRbr.pcsInputTensor u.P.shift u.coord (u.P.claims (u.msg 0) com) u.r
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.input

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.word : Cryptix.CertiAkita.V7.PcsStep.Run →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℕ → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model :=
fun u com j => (u.P.read (j + 1) (u.msg (j + 1)) com).word
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.word

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.point : (u : Cryptix.CertiAkita.V7.PcsStep.Run) →
  Fin u.P.queries → Cryptix.CertiFRI.P3.Fp5Model :=
fun u t => Cryptix.CertiFRI.pointOfIndex u.P.ω u.P.n u.P.n (u.idx t)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.point

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.row : (u : Cryptix.CertiAkita.V7.PcsStep.Run) →
  ℕ → Fin u.P.queries → Array Cryptix.CertiFRI.P3.Fp5Model :=
fun u i t => u.P.commitRowTensor u.W u.M u.coord u.pf (u.msg 0) u.r u.β (u.idx t) t i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.row

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.InputFault : Cryptix.CertiAkita.V7.PcsStep.Run →
  Cryptix.CertiAkita.V7.DrawPins.Rows → Prop :=
fun u com =>
  ∃ t j,
    ∃ (_ : j ≤ u.P.rounds),
      ∃ k,
        have slot := u.P.slot j k;
        com ((u.msg 0).inputRoots slot.batch) (u.P.dims slot.batch) slot.matrix (u.idx t >>> u.P.cum j) ≠
          (u.pf.inputRows slot.batch t)[slot.matrix]?
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.InputFault

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.FriFault : Cryptix.CertiAkita.V7.PcsStep.Run →
  Cryptix.CertiAkita.V7.DrawPins.Rows → Prop :=
fun u com =>
  ∃ t i,
    ∃ (_ : i < u.P.rounds),
      com (u.msg (i + 1)).commitRoot (u.P.commitDims i) 0 (u.idx t >>> u.P.cum (i + 1)) ≠ some (u.P.encRow (u.row i t))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.FriFault

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.Final : Cryptix.CertiAkita.V7.PcsStep.Run → Prop :=
fun u => u.P.FinalCheckTensor u.W u.M u.coord u.pf u.msg u.r u.β u.idx
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.Final

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.BadClaims : Cryptix.CertiAkita.V7.PcsStep.Run →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun u com θ => Cryptix.CertiFRI.PcsRbr.ClaimsFailMulti u.P.ldt u.P.shift θ (u.P.claims (u.msg 0) com)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.BadClaims

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.TensorMiss : Cryptix.CertiAkita.V7.PcsStep.Run →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun u com θ => ∀ j ≤ u.P.rounds, Cryptix.CertiFRI.CloseToCode (u.P.ldt.domain j) (u.P.ldt.degree j) θ (u.input com j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.TensorMiss

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.pending : Cryptix.CertiAkita.V7.PcsStep.Run →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → ℕ → Prop :=
fun u com θ k => u.P.ldt.Doomed θ (u.input com) (u.word com) u.β k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.pending

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.FoldMiss : Cryptix.CertiAkita.V7.PcsStep.Run →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun u com θ => ∃ k < u.P.rounds, u.pending com θ k ∧ ¬u.pending com θ (k + 1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.FoldMiss

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.accepting : Cryptix.CertiAkita.V7.PcsStep.Run →
  Cryptix.CertiAkita.V7.DrawPins.Rows → Finset Cryptix.CertiFRI.P3.Fp5Model :=
fun u com =>
  Finset.filter (Cryptix.CertiFRI.QueryAcceptsMulti u.P.ldt (u.input com) (u.word com) u.β) (u.P.ldt.domain 0)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.accepting

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.QueryMiss : Cryptix.CertiAkita.V7.PcsStep.Run →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun u com θ =>
  u.pending com θ u.P.rounds ∧
    ↑(u.accepting com).card < θ * ↑(u.P.ldt.domain 0).card ∧ ∀ (t : Fin u.P.queries), u.point t ∈ u.accepting com
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.QueryMiss

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Run.Residual : Cryptix.CertiAkita.V7.PcsStep.Run →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun u com θ =>
  u.BadClaims com θ ∧ (u.InputFault com ∨ u.FriFault com ∨ u.TensorMiss com θ ∨ u.FoldMiss com θ ∨ u.QueryMiss com θ)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Run.Residual

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.shape : Cryptix.CertiAkita.V7.PcsStep.Frame → Cryptix.CertiFRI.Fri.ClaimShape :=
fun f => Cryptix.CertiFRI.Fri.claimShape f.claims
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.shape

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.arities : Cryptix.CertiAkita.V7.PcsStep.Frame → List ℕ :=
fun f => Cryptix.CertiFRI.Fri.scheduleOfShape f.params f.shape
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.arities

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.draws : Cryptix.CertiAkita.V7.PcsStep.Frame →
  Cryptix.CertiFRI.Fri.TensorChallenges Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun f =>
  Cryptix.CertiFRI.Fri.transcriptFromTensorMulti
    (Cryptix.CertiAkita.V7.Physical.challenger (Cryptix.CertiAkita.V7.WireHash.transcriptPart f.H)) f.state f.params
    f.shape f.arities f.values f.π.openingProof
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.draws

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.Passed : Cryptix.CertiAkita.V7.PcsStep.Frame → Prop :=
fun f =>
  Cryptix.CertiFRI.Fri.verifyClaimsFromTensorMultiArity
      (Cryptix.CertiFRI.P3.prunedMmcs
        (Cryptix.CertiFRI.Exec.inputHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel
          (Cryptix.CertiAkita.V7.WireHash.trees f.H)))
      (Cryptix.CertiFRI.P3.prunedMmcs
        (Cryptix.CertiFRI.Exec.friHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel
          (Cryptix.CertiAkita.V7.WireHash.trees f.H)))
      (Cryptix.CertiAkita.V7.Physical.challenger (Cryptix.CertiAkita.V7.WireHash.transcriptPart f.H)) f.state f.params
      f.claims f.π.openingProof =
    true
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.Passed

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.Shape : Cryptix.CertiAkita.V7.PcsStep.Frame → Prop :=
fun f =>
  Cryptix.CertiFRI.Fri.shapeOkMultiArity f.arities f.params f.shape f.roots f.points f.values f.π.openingProof = true
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.Shape

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.Accepted : Cryptix.CertiAkita.V7.PcsStep.Frame → Prop :=
fun f =>
  Cryptix.CertiFRI.Fri.verifyWithTensorMulti
      (Cryptix.CertiFRI.P3.prunedMmcs
        (Cryptix.CertiFRI.Exec.inputHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel
          (Cryptix.CertiAkita.V7.WireHash.trees f.H)))
      (Cryptix.CertiFRI.P3.prunedMmcs
        (Cryptix.CertiFRI.Exec.friHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel
          (Cryptix.CertiAkita.V7.WireHash.trees f.H)))
      f.params f.shape f.arities f.roots f.points f.values f.π.openingProof f.draws =
    true
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.Accepted

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.messages : (f : Cryptix.CertiAkita.V7.PcsStep.Frame) →
  ℕ → Cryptix.CertiFRI.Compiled.Msg Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64 (List.length f.shape) :=
fun f j =>
  Cryptix.CertiFRI.Exec.viewMulti Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel f.params f.shape f.arities
    (Cryptix.CertiFRI.Exec.messagesMulti f.params f.arities f.roots f.points f.values f.π.openingProof j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.messages

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.tensor : (f : Cryptix.CertiAkita.V7.PcsStep.Frame) →
  Cryptix.CertiFRI.PcsRbr.TensorChal Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.Fri.maxWidth f.shape)
    (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight f.params.logBlowup f.shape) :=
fun f =>
  (fun i => (f.draws.schedule.colChallenges.getD (↑i) 0).toModel, fun i =>
    (f.draws.schedule.openChallenges.getD (↑i) 0).toModel)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.tensor

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.beta : Cryptix.CertiAkita.V7.PcsStep.Frame → ℕ → Cryptix.CertiFRI.P3.Fp5Model :=
fun f i => (f.draws.betas.getD i 0).toModel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.beta

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.index : (f : Cryptix.CertiAkita.V7.PcsStep.Frame) →
  Fin f.params.numQueries → ℕ :=
fun f i => f.draws.indices.getD (↑i) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.index

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.paramsM : (f : Cryptix.CertiAkita.V7.PcsStep.Frame) →
  f.Shape → Cryptix.CertiFRI.Compiled.MultiParams Cryptix.CertiFRI.P3.Fp5Model :=
fun f ok =>
  Cryptix.CertiFRI.Exec.modelParamsMulti Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel f.params f.shape
    f.arities (Cryptix.CertiAkita.V7.PcsStep.Frame.paramsM._proof_1 f ok)
    (Cryptix.CertiAkita.V7.PcsStep.Frame.paramsM._proof_2 f ok)
    (Cryptix.CertiAkita.V7.PcsStep.Frame.paramsM._proof_3 f ok)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.paramsM

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.run : (f : Cryptix.CertiAkita.V7.PcsStep.Frame) →
  f.Shape →
    Cryptix.CertiAkita.V7.PcsStep.Paths → Cryptix.CertiAkita.V7.PcsStep.Paths → Cryptix.CertiAkita.V7.PcsStep.Run :=
fun f ok I C =>
  { P := f.paramsM ok, W := Cryptix.CertiFRI.Fri.maxWidth f.shape,
    M := Cryptix.CertiFRI.Fri.maxOpeningsPerHeight f.params.logBlowup f.shape,
    coord := Cryptix.CertiFRI.Exec.tensorCoordMulti f.params f.shape f.arities,
    pf :=
      Cryptix.CertiFRI.Exec.modelProofMulti Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel f.params f.shape
        (f.π.withPaths I C).openingProof,
    msg := f.messages, r := f.tensor, β := f.beta, idx := f.index }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.run

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.restoreInputs : (f : Cryptix.CertiAkita.V7.PcsStep.Frame) →
  f.Shape → Option (List (Array (List Cryptix.CertiFRI.P3.Digest64))) :=
fun f ok =>
  have u := f.run ok #[] #[];
  List.mapM id
    (List.map
      (fun b =>
        Cryptix.CertiFRI.P3.restorePaths (Cryptix.CertiAkita.V7.WireHash.trees f.H) (u.P.dims b)
          (Array.ofFn fun t => u.idx t >>> (u.P.n - Cryptix.CertiFRI.Merkle.maxLogHeight (u.P.dims b).toList))
          (Array.ofFn (u.pf.inputRows b))
          (match f.π.openingProof.inputOpenings[↑b]? with
          | some o => o.openingProof
          | none => { siblingHashes := #[] }))
      (List.finRange u.P.batches))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.restoreInputs

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.restoreFri : (f : Cryptix.CertiAkita.V7.PcsStep.Frame) →
  f.Shape → Option (List (Array (List Cryptix.CertiFRI.P3.Digest64))) :=
fun f ok =>
  have u := f.run ok #[] #[];
  List.mapM id
    (List.map
      (fun i =>
        Cryptix.CertiFRI.P3.restorePaths (Cryptix.CertiAkita.V7.WireHash.trees f.H) (u.P.commitDims i)
          (Array.ofFn fun t => u.idx t >>> u.P.cum (i + 1)) (Array.ofFn fun t => #[u.P.encRow (u.row i t)])
          (match f.π.openingProof.commitPhaseOpenings[i]? with
          | some o => o.openingProof
          | none => { siblingHashes := #[] }))
      (List.range u.P.rounds))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.restoreFri

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.inputs : (f : Cryptix.CertiAkita.V7.PcsStep.Frame) →
  f.Shape → Cryptix.CertiAkita.V7.PcsStep.Paths :=
fun f ok => ((f.restoreInputs ok).getD []).toArray
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.inputs

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.commits : (f : Cryptix.CertiAkita.V7.PcsStep.Frame) →
  f.Shape → Cryptix.CertiAkita.V7.PcsStep.Paths :=
fun f ok => ((f.restoreFri ok).getD []).toArray
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.commits

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.actual : (f : Cryptix.CertiAkita.V7.PcsStep.Frame) →
  f.Shape → Cryptix.CertiAkita.V7.PcsStep.Run :=
fun f ok => f.run ok (f.inputs ok) (f.commits ok)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.actual

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.BinaryAt : Cryptix.CertiAkita.V7.PcsStep.Frame →
  Cryptix.CertiFRI.Fri.ClaimShape → Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun f s com θ =>
  ∃ (h :
    Cryptix.CertiFRI.Fri.logMaxHeight f.params.logBlowup s ≤
      Cryptix.CertiFRI.TwoAdicOps.twoAdicity Cryptix.CertiFRI.P3.Goldilocks),
    let P :=
      Cryptix.CertiFRI.Exec.modelParams Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel f.params s
        (Cryptix.CertiAkita.V7.PcsStep.Frame.BinaryAt._proof_1 f s h);
    Cryptix.CertiFRI.PcsRbr.ClaimsFail P.ldt P.shift θ
      (P.claims
        (Cryptix.CertiFRI.Exec.view Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel f.params s
          (Cryptix.CertiFRI.Fri.firstMessage f.roots f.points f.values))
        com)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.BinaryAt

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.Binary : Cryptix.CertiAkita.V7.PcsStep.Frame →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun f => f.BinaryAt f.shape
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.Binary

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Frame.Event : Cryptix.CertiAkita.V7.PcsStep.Frame →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun f com θ => ∃ (ok : f.Shape), f.Restored ok ∧ (f.actual ok).Residual com θ
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Frame.Event

/--
info: def Cryptix.CertiAkita.V7.PcsStep.frame : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.WireHash.Table →
        ℕ → Cryptix.CertiAkita.V7.DrawPins.Shard → Cryptix.CertiAkita.V7.PcsStep.Frame :=
fun sys vk a H i π =>
  have main := Cryptix.CertiAkita.V7.DrawPins.main sys vk a H i π;
  have claims :=
    Cryptix.CertiFRI.Stark.openingClaimsPinned sys π main.zeta (Cryptix.CertiAkita.V7.DrawPins.first sys vk a H)
      (a.pinned.getD i #[]);
  { H := H, params := sys.fri, state := main.state, claims := claims, π := π }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.frame

/--
info: def Cryptix.CertiAkita.V7.PcsStep.Event : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun sys vk a H com θ =>
  ∃ hdr π,
    a.batch.preamble.headers[0]? = some hdr ∧
      a.batch.proofs[0]? = some π ∧ (Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H 0 π).Event com θ
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsStep.Event

/--
info: @Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.mk : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  f.restoreInputs ok = some (f.inputs ok).toList →
    f.restoreFri ok = some (f.commits ok).toList →
      f.draws.powOk = true →
        f.draws.indices.size = f.params.numQueries →
          (∀ (t : Fin (f.actual ok).P.queries), (f.actual ok).idx t < 2 ^ (f.actual ok).P.n) →
            (let u := f.actual ok;
              Cryptix.CertiFRI.Exec.modelChecksTensorMulti u.P u.W u.M u.coord
                  (Cryptix.CertiAkita.V7.WireHash.trees f.H) u.pf u.msg u.r u.β u.idx =
                true) →
              f.Restored ok
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.mk

/--
info: Cryptix.CertiAkita.V7.PcsStep.Run.codeword : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (com : Cryptix.CertiAkita.V7.DrawPins.Rows),
  Cryptix.CertiFRI.IsCodeword (u.P.ldt.domain u.P.rounds) (u.P.ldt.degree u.P.rounds) (u.word com u.P.rounds)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Run.codeword

/--
info: Cryptix.CertiAkita.V7.PcsStep.Run.reduced : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (com : Cryptix.CertiAkita.V7.DrawPins.Rows),
  ¬u.InputFault com →
    ∀ {t : Fin u.P.queries},
      u.idx t < 2 ^ u.P.n →
        ∀ {j : ℕ},
          j ≤ u.P.rounds →
            u.input com j (Cryptix.CertiFRI.pointOfIndex u.P.ω u.P.n (u.P.n - u.P.cum j) (u.idx t >>> u.P.cum j)) =
              u.P.reducedTensor u.W u.M u.coord (u.msg 0) (u.P.opened u.pf t) u.r (u.idx t) j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Run.reduced

/--
info: Cryptix.CertiAkita.V7.PcsStep.Run.round : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (com : Cryptix.CertiAkita.V7.DrawPins.Rows),
  ¬u.FriFault com →
    ∀ {t : Fin u.P.queries},
      u.idx t < 2 ^ u.P.n →
        ∀ {i : ℕ},
          i < u.P.rounds →
            have x := Cryptix.CertiFRI.pointOfIndex u.P.ω u.P.n (u.P.n - u.P.cum i) (u.idx t >>> u.P.cum i);
            u.word com i x = u.P.foldedTensor u.W u.M u.coord u.pf (u.msg 0) u.r u.β (u.idx t) t i ∧
              Cryptix.CertiFRI.foldAtPow (u.P.ldt.zeta i) (2 ^ u.P.logArity i) (u.word com i) (u.β i) x =
                Cryptix.CertiFRI.foldRowMultiM u.P.ω u.P.n (u.P.logArity i) (u.P.cum i)
                  (u.idx t >>> (u.P.cum i + u.P.logArity i)) (u.β i) (u.row i t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Run.round

/--
info: Cryptix.CertiAkita.V7.PcsStep.Run.query : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (com : Cryptix.CertiAkita.V7.DrawPins.Rows),
  ¬u.InputFault com →
    ¬u.FriFault com →
      u.Final →
        ∀ (t : Fin u.P.queries),
          u.idx t < 2 ^ u.P.n → Cryptix.CertiFRI.QueryAcceptsMulti u.P.ldt (u.input com) (u.word com) u.β (u.point t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Run.query

/--
info: Cryptix.CertiAkita.V7.PcsStep.Run.split : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (com : Cryptix.CertiAkita.V7.DrawPins.Rows) (θ : ℝ),
  u.BadClaims com θ → u.Final → (∀ (t : Fin u.P.queries), u.idx t < 2 ^ u.P.n) → u.Residual com θ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Run.split

/--
info: Cryptix.CertiAkita.V7.PcsStep.Frame.passed : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame),
  f.Passed → f.Shape ∧ f.Accepted
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Frame.passed

/--
info: Cryptix.CertiAkita.V7.PcsStep.Frame.sizes : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame),
  f.draws.schedule.colChallenges.size =
      Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxWidth f.shape) ∧
    f.draws.schedule.openChallenges.size =
      Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight f.params.logBlowup f.shape)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Frame.sizes

/--
info: Cryptix.CertiAkita.V7.PcsStep.Frame.work : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame),
  f.Accepted →
    f.draws.powOk = true ∧
      f.draws.indices.size = f.params.numQueries ∧
        ∀ (t : Fin f.params.numQueries),
          f.draws.indices.getD (↑t) 0 < 2 ^ Cryptix.CertiFRI.Fri.logMaxHeight f.params.logBlowup f.shape
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Frame.work

/--
info: Cryptix.CertiAkita.V7.PcsStep.Frame.geometry : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame),
  f.Shape →
    0 < f.params.maxLogArity ∧
      Cryptix.CertiFRI.Fri.logMaxHeight f.params.logBlowup f.shape ≤
          Cryptix.CertiFRI.TwoAdicOps.twoAdicity Cryptix.CertiFRI.P3.Goldilocks ∧
        Cryptix.CertiFRI.Fri.scheduleValid f.params f.shape f.arities = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Frame.geometry

/--
info: Cryptix.CertiAkita.V7.PcsStep.Frame.agree : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame)
  (I C : Cryptix.CertiAkita.V7.PcsStep.Paths),
  Cryptix.CertiFRI.Exec.AgreesTensorMulti Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel f.params f.shape
    f.arities f.roots f.points f.values (f.π.withPaths I C).openingProof f.draws f.messages f.tensor f.beta f.index
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Frame.agree

/--
info: Cryptix.CertiAkita.V7.PcsStep.Frame.restored : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame) (ok : f.Shape),
  f.Accepted → f.Restored ok
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Frame.restored

/--
info: @Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.final : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  f.Restored ok → (f.actual ok).Final
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.final

/--
info: @Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.input_open : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  f.Restored ok →
    have u := f.actual ok;
    ∀ (b : Fin u.P.batches),
      Cryptix.CertiFRI.Merkle.verifyOpenings (Cryptix.CertiAkita.V7.WireHash.trees f.H) ((u.msg 0).inputRoots b)
          (u.P.dims b)
          (Array.ofFn fun t => u.idx t >>> (u.P.n - Cryptix.CertiFRI.Merkle.maxLogHeight (u.P.dims b).toList))
          (Array.ofFn (u.pf.inputRows b)) (Array.ofFn (u.pf.inputPaths b)) =
        true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.input_open

/--
info: @Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.fri_open : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  f.Restored ok →
    have u := f.actual ok;
    ∀ i < u.P.rounds,
      Cryptix.CertiFRI.Merkle.verifyOpenings (Cryptix.CertiAkita.V7.WireHash.trees f.H) (u.msg (i + 1)).commitRoot
          (u.P.commitDims i) (Array.ofFn fun t => u.idx t >>> u.P.cum (i + 1))
          (Array.ofFn fun t => #[u.P.encRow (u.row i t)]) (Array.ofFn (u.pf.commitPaths i)) =
        true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.fri_open

/--
info: @Cryptix.CertiAkita.V7.PcsStep.Frame.binary_iff : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} (ok : f.Shape),
  θ ≤ 1 → (f.Binary com θ ↔ (f.actual ok).BadClaims com θ)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Frame.binary_iff

/--
info: @Cryptix.CertiAkita.V7.PcsStep.Frame.event_iff : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ}, f.Passed → θ ≤ 1 → (f.Event com θ ↔ f.Binary com θ)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.Frame.event_iff

/--
info: @Cryptix.CertiAkita.V7.PcsStep.passed : ∀ {sys : Cryptix.CertiAkita.V7.System5} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table} {i : ℕ}
  {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
    a.batch.preamble.headers[i]? = some hdr →
      a.batch.proofs[i]? = some π → (Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H i π).Passed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.passed

/--
info: @Cryptix.CertiAkita.V7.PcsStep.shape : ∀ {sys : Cryptix.CertiAkita.V7.System5} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table} {i : ℕ}
  {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
    a.batch.preamble.headers[i]? = some hdr →
      a.batch.proofs[i]? = some π →
        Cryptix.CertiFRI.Stark.System.FixedOk sys →
          (Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H i π).shape =
            Cryptix.CertiFRI.Exec.Stark.starkShapePinned sys Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.extData.d
              π.active π.logDegrees
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.shape

/--
info: @Cryptix.CertiAkita.V7.PcsStep.at_shard : ∀ {sys : Cryptix.CertiAkita.V7.System5} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {i : ℕ} {hdr : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
    a.batch.preamble.headers[i]? = some hdr →
      a.batch.proofs[i]? = some π →
        Cryptix.CertiFRI.Stark.System.FixedOk sys →
          θ ≤ 1 →
            ((Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H i π).Event com θ ↔
              Cryptix.CertiFRI.Exec.Stark.PinnedClaimsFail Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys θ com π
                (Cryptix.CertiAkita.V7.DrawPins.main sys vk a H i π).zeta
                (Cryptix.CertiAkita.V7.DrawPins.first sys vk a H) (a.pinned.getD i #[]))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.at_shard

/--
info: @Cryptix.CertiAkita.V7.PcsStep.event_iff : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ},
  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
    b.shards = 1 →
      Cryptix.CertiAkita.V7.Profile.covered sys b a = true →
        Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
          θ ≤ 1 →
            (Cryptix.CertiAkita.V7.PcsStep.Event (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H com θ ↔
              Cryptix.CertiAkita.V7.DrawPins.PcsBad (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H com θ)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.event_iff

/--
info: @Cryptix.CertiAkita.V7.PcsStep.reduce : ∀ {sys : Cryptix.CertiAkita.V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {H : Cryptix.CertiAkita.V7.WireHash.Table} {com : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      b.shards = 1 →
        Cryptix.CertiAkita.V7.Profile.covered sys b a = true →
          Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
            Cryptix.CertiAkita.V7.DrawPins.PcsBad (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H com
                (Cryptix.CertiAkita.V7.Profile.schedule sys).theta →
              Cryptix.CertiAkita.V7.PcsStep.Event (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H com
                (Cryptix.CertiAkita.V7.Profile.schedule sys).theta
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsStep.reduce

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Run.codeword' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Run.codeword

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Run.reduced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Run.reduced

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Run.round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Run.round

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Run.query' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Run.query

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Run.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Run.split

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Frame.passed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Frame.passed

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Frame.sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Frame.sizes

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Frame.work' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Frame.work

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Frame.geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Frame.geometry

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Frame.agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Frame.agree

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Frame.restored' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Frame.restored

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.final' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.final

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.input_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.input_open

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.fri_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Frame.Restored.fri_open

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Frame.binary_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Frame.binary_iff

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.Frame.event_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.Frame.event_iff

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.passed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.passed

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.shape

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.at_shard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.at_shard

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.event_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.event_iff

/--
info: 'Cryptix.CertiAkita.V7.PcsStep.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsStep.reduce
