import CryptixProofs.CertiAkita.V7TensorProjectionLocal

/-! Counter-row decoding, exact rejection policy, fixed-input law and tensor locality. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.TensorProjection.draw : Cryptix.CertiAkita.V7Sample.Tape 320 →
  Option Cryptix.CertiFRI.P3.Fp5Model :=
fun t => Option.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (Cryptix.CertiAkita.V7Sample.ext 64 t)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorProjection.draw

/--
info: @[reducible] def Cryptix.CertiAkita.V7.TensorProjection.Windows : ℕ → ℕ → Type :=
fun c o => (Fin c → Cryptix.CertiAkita.V7Sample.Tape 320) × (Fin o → Cryptix.CertiAkita.V7Sample.Tape 320)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorProjection.Windows

/--
info: def Cryptix.CertiAkita.V7.TensorProjection.windows : (c o : ℕ) →
  Cryptix.CertiAkita.V7Sample.Tape (0 + 320 * o + 320 * c) → Cryptix.CertiAkita.V7.TensorProjection.Windows c o :=
fun c o xs =>
  have split := (Cryptix.CertiAkita.V7Duplex.Pack.collect (0 + 320 * o) c c) xs;
  (split.1, ((Cryptix.CertiAkita.V7Duplex.Pack.collect 0 o o) split.2).1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorProjection.windows

/--
info: def Cryptix.CertiAkita.V7.TensorProjection.raw : (n : ℕ) →
  Cryptix.CertiAkita.V7.RecoverTensor.Row → Cryptix.CertiAkita.V7Sample.Tape n :=
fun n row => Cryptix.CertiAkita.V7.RecoverTensor.tape (Cryptix.CertiAkita.V7.RecoverTensor.extend row) n
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorProjection.raw

/--
info: def Cryptix.CertiAkita.V7.TensorProjection.vector : (c o : ℕ) →
  Cryptix.CertiAkita.V7.RecoverTensor.Row →
    Option ((Fin c → Cryptix.CertiFRI.P3.Fp5Model) × (Fin o → Cryptix.CertiFRI.P3.Fp5Model)) :=
fun c o row =>
  Cryptix.CertiAkita.V7.Fair.prod (Cryptix.CertiAkita.V7.Fair.collect c Cryptix.CertiAkita.V7.TensorProjection.draw)
    (Cryptix.CertiAkita.V7.Fair.collect o Cryptix.CertiAkita.V7.TensorProjection.draw)
    (Cryptix.CertiAkita.V7.TensorProjection.windows c o
      (Cryptix.CertiAkita.V7.TensorProjection.raw (0 + 320 * o + 320 * c) row))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorProjection.vector

/--
info: @[reducible] def Cryptix.CertiAkita.V7.TensorProjection.Coins : Cryptix.CertiFRI.FriParams →
  Cryptix.CertiFRI.Fri.ClaimShape → Type :=
fun p shape =>
  Cryptix.CertiFRI.PcsRbr.TensorChal Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.Fri.maxWidth shape)
    (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight p.logBlowup shape)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorProjection.Coins

/--
info: def Cryptix.CertiAkita.V7.TensorProjection.model : (p : Cryptix.CertiFRI.FriParams) →
  (shape : Cryptix.CertiFRI.Fri.ClaimShape) →
    Cryptix.CertiFRI.Fri.TensorSchedule Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Cryptix.CertiAkita.V7.TensorProjection.Coins p shape :=
fun p shape s => (fun i => (s.colChallenges.getD (↑i) 0).toModel, fun i => (s.openChallenges.getD (↑i) 0).toModel)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorProjection.model

/--
info: def Cryptix.CertiAkita.V7.TensorProjection.read : (p : Cryptix.CertiFRI.FriParams) →
  (shape : Cryptix.CertiFRI.Fri.ClaimShape) →
    Cryptix.CertiAkita.V7.RecoverTensor.Row → Option (Cryptix.CertiAkita.V7.TensorProjection.Coins p shape) :=
fun p shape row =>
  Option.map (Cryptix.CertiAkita.V7.TensorProjection.model p shape)
    (Cryptix.CertiAkita.V7.RecoverTensor.project? p shape (Cryptix.CertiAkita.V7.RecoverTensor.extend row))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorProjection.read

/--
info: def Cryptix.CertiAkita.V7.TensorProjection.test : Cryptix.CertiAkita.V7.Schedule →
  (f : Cryptix.CertiAkita.V7.PcsStep.Frame) →
    f.Shape → Cryptix.CertiAkita.V7.DrawPins.Rows → Cryptix.CertiAkita.V7.RecoverTensor.Row → Prop :=
fun s f ok com row =>
  ∃ r,
    Cryptix.CertiAkita.V7.TensorProjection.read f.params f.shape row = some r ∧
      Cryptix.CertiAkita.V7.TensorLaw.event s (f.actual ok) com r
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorProjection.test

/--
info: def Cryptix.CertiAkita.V7.TensorProjection.erased : (p : Cryptix.CertiFRI.FriParams) →
  (shape : Cryptix.CertiFRI.Fri.ClaimShape) →
    Cryptix.CertiAkita.V7.Recovery.Message →
      0 < p.maxLogArity →
        Cryptix.CertiFRI.Fri.logMaxHeight p.logBlowup shape ≤
            Cryptix.CertiFRI.TwoAdicOps.twoAdicity Cryptix.CertiFRI.P3.Goldilocks →
          Cryptix.CertiAkita.V7.PcsStep.Run :=
fun p shape raw arity height =>
  {
    P :=
      Cryptix.CertiFRI.Exec.modelParamsMulti Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel p shape
        (Cryptix.CertiFRI.Fri.scheduleOfShape p shape)
        (Cryptix.CertiFRI.Exec.Stark.StarkModel.wellFormed Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel p shape height)
        (Cryptix.CertiFRI.Exec.Stark.scheduleOfShape_pos arity)
        (Cryptix.CertiFRI.Exec.Stark.scheduleOfShape_sum_le arity),
    W := Cryptix.CertiFRI.Fri.maxWidth shape, M := Cryptix.CertiFRI.Fri.maxOpeningsPerHeight p.logBlowup shape,
    coord := Cryptix.CertiFRI.Exec.tensorCoordMulti p shape (Cryptix.CertiFRI.Fri.scheduleOfShape p shape),
    pf :=
      { inputRows := fun x x_1 => #[], inputPaths := fun x x_1 => [], siblings := fun x x_1 => #[],
        commitPaths := fun x x_1 => [] },
    msg := fun x =>
      Cryptix.CertiFRI.Exec.viewMulti Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel p shape
        (Cryptix.CertiFRI.Fri.scheduleOfShape p shape) raw,
    r := (fun x => 0, fun x => 0), β := fun x => 0, idx := fun x => 0 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorProjection.erased

/--
info: def Cryptix.CertiAkita.V7.TensorProjection.early : Cryptix.CertiAkita.V7.Schedule →
  Cryptix.CertiFRI.FriParams →
    Cryptix.CertiFRI.Fri.ClaimShape →
      Cryptix.CertiAkita.V7.Recovery.Message →
        Cryptix.CertiAkita.V7.DrawPins.Rows → Cryptix.CertiAkita.V7.RecoverTensor.Row → Prop :=
fun s p shape raw com row =>
  if h :
      0 < p.maxLogArity ∧
        Cryptix.CertiFRI.Fri.logMaxHeight p.logBlowup shape ≤
          Cryptix.CertiFRI.TwoAdicOps.twoAdicity Cryptix.CertiFRI.P3.Goldilocks then
    ∃ r,
      Cryptix.CertiAkita.V7.TensorProjection.read p shape row = some r ∧
        Cryptix.CertiAkita.V7.TensorLaw.event s
          (Cryptix.CertiAkita.V7.TensorProjection.erased p shape raw
            (Cryptix.CertiAkita.V7.TensorProjection.early._proof_1 p shape h)
            (Cryptix.CertiAkita.V7.TensorProjection.early._proof_2 p shape h))
          com r
  else False
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TensorProjection.early

/--
info: Cryptix.CertiAkita.V7.TensorProjection.draw_rate : Cryptix.CertiAkita.V7.Fair.Subuniform
  Cryptix.CertiAkita.V7.TensorProjection.draw
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorProjection.draw_rate

/--
info: Cryptix.CertiAkita.V7.TensorProjection.windows_balanced : ∀ (c o : ℕ),
  Cryptix.CertiFRI.Oracle.Balanced (Cryptix.CertiAkita.V7.TensorProjection.windows c o)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorProjection.windows_balanced

/--
info: @Cryptix.CertiAkita.V7.TensorProjection.raw_eq : ∀ {n : ℕ} (fit : n ≤ 1280 * 8)
  (row : Cryptix.CertiAkita.V7.RecoverTensor.Row),
  Cryptix.CertiAkita.V7.TensorProjection.raw n row =
    (Cryptix.CertiAkita.V7Sample.unpack 1280) (Cryptix.CertiBlake2b.P3Bridge.toP3Digest ∘ row) ∘ Fin.castLE fit
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorProjection.raw_eq

/--
info: @Cryptix.CertiAkita.V7.TensorProjection.raw_balanced : ∀ {n : ℕ},
  n ≤ 1280 * 8 → Cryptix.CertiFRI.Oracle.Balanced (Cryptix.CertiAkita.V7.TensorProjection.raw n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorProjection.raw_balanced

/--
info: @Cryptix.CertiAkita.V7.TensorProjection.vector_rate : ∀ {c o : ℕ},
  c + o ≤ 32 → Cryptix.CertiAkita.V7.Fair.Subuniform (Cryptix.CertiAkita.V7.TensorProjection.vector c o)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorProjection.vector_rate

/--
info: @Cryptix.CertiAkita.V7.TensorProjection.fields_read : ∀ {n m : ℕ} (t : Cryptix.CertiAkita.V7Sample.Tape (m + 320 * n))
  {xs : List Cryptix.CertiFRI.P3.GoldilocksExt5},
  (Cryptix.CertiAkita.V7.RecoverTensor.fields m n t).1 = some xs →
    Cryptix.CertiAkita.V7.Fair.collect n Cryptix.CertiAkita.V7.TensorProjection.draw
        ((Cryptix.CertiAkita.V7Duplex.Pack.collect m n n) t).1 =
      some fun i => (xs.toArray.getD (↑i) 0).toModel
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorProjection.fields_read

/--
info: Cryptix.CertiAkita.V7.TensorProjection.success : ∀ (p : Cryptix.CertiFRI.FriParams)
  (shape : Cryptix.CertiFRI.Fri.ClaimShape) (row : Cryptix.CertiAkita.V7.RecoverTensor.Row)
  {z : Cryptix.CertiAkita.V7.TensorProjection.Coins p shape},
  Cryptix.CertiAkita.V7.TensorProjection.read p shape row = some z →
    Cryptix.CertiAkita.V7.TensorProjection.vector
        (Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxWidth shape))
        (Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight p.logBlowup shape)) row =
      some z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorProjection.success

/--
info: Cryptix.CertiAkita.V7.TensorProjection.rate : ∀ (p : Cryptix.CertiFRI.FriParams)
  (shape : Cryptix.CertiFRI.Fri.ClaimShape),
  Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxWidth shape) +
        Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight p.logBlowup shape) ≤
      32 →
    ∀ {P : Cryptix.CertiAkita.V7.TensorProjection.Coins p shape → Prop} {ε : ℝ},
      Cryptix.CertiFRI.Oracle.FractionLE P ε →
        Cryptix.CertiFRI.Oracle.FractionLE
          (fun row => ∃ r, Cryptix.CertiAkita.V7.TensorProjection.read p shape row = some r ∧ P r) ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorProjection.rate

/--
info: @Cryptix.CertiAkita.V7.TensorProjection.actual : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
      0 < f.values.size →
        Cryptix.CertiAkita.V7.RecoverTensor.count f ≤ 32 →
          Cryptix.CertiAkita.V7.TensorProjection.read f.params f.shape
              (Cryptix.CertiAkita.V7.RecoverTensor.first1280 (Cryptix.CertiAkita.V7.RecoverTensor.stream f d)) =
            some f.tensor
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorProjection.actual

/--
info: Cryptix.CertiAkita.V7.TensorProjection.early_eq : ∀ (s : Cryptix.CertiAkita.V7.Schedule)
  (f : Cryptix.CertiAkita.V7.PcsStep.Frame) (ok : f.Shape) (com : Cryptix.CertiAkita.V7.DrawPins.Rows),
  Cryptix.CertiAkita.V7.TensorProjection.test s f ok com =
    Cryptix.CertiAkita.V7.TensorProjection.early s f.params f.shape ((Cryptix.CertiAkita.V7.Recovery.view f).raw 0) com
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorProjection.early_eq

/--
info: Cryptix.CertiAkita.V7.TensorProjection.test_eq : ∀ (s : Cryptix.CertiAkita.V7.Schedule)
  {f g : Cryptix.CertiAkita.V7.PcsStep.Frame} {com com' : Cryptix.CertiAkita.V7.DrawPins.Rows} (ok : f.Shape)
  (ok' : g.Shape),
  f.params = g.params →
    f.shape = g.shape →
      (Cryptix.CertiAkita.V7.Recovery.view f).raw 0 = (Cryptix.CertiAkita.V7.Recovery.view g).raw 0 →
        com = com' →
          Cryptix.CertiAkita.V7.TensorProjection.test s f ok com =
            Cryptix.CertiAkita.V7.TensorProjection.test s g ok' com'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorProjection.test_eq

/--
info: @Cryptix.CertiAkita.V7.TensorProjection.test_rate : ∀ {s : Cryptix.CertiAkita.V7.Schedule}
  {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape} {com : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.TensorLaw.Geometry (f.actual ok) s →
    Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.TensorProjection.test s f ok com)
      (Cryptix.CertiAkita.V7.RecoverPrice.tensorRate s)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorProjection.test_rate

/--
info: @Cryptix.CertiAkita.V7.TensorProjection.test_hit : ∀ {s : Cryptix.CertiAkita.V7.Schedule}
  {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape} {com : Cryptix.CertiAkita.V7.DrawPins.Rows}
  {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
      0 < f.values.size →
        Cryptix.CertiAkita.V7.RecoverTensor.count f ≤ 32 →
          (f.actual ok).BadClaims com s.physicalTheta →
            (f.actual ok).TensorMiss com s.physicalTheta →
              Cryptix.CertiAkita.V7.TensorProjection.test s f ok com
                (Cryptix.CertiAkita.V7.RecoverTensor.first1280 (Cryptix.CertiAkita.V7.RecoverTensor.stream f d))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TensorProjection.test_hit

/--
info: 'Cryptix.CertiAkita.V7.TensorProjection.draw_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorProjection.draw_rate

/--
info: 'Cryptix.CertiAkita.V7.TensorProjection.windows_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorProjection.windows_balanced

/--
info: 'Cryptix.CertiAkita.V7.TensorProjection.raw_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorProjection.raw_eq

/--
info: 'Cryptix.CertiAkita.V7.TensorProjection.raw_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorProjection.raw_balanced

/--
info: 'Cryptix.CertiAkita.V7.TensorProjection.vector_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorProjection.vector_rate

/--
info: 'Cryptix.CertiAkita.V7.TensorProjection.fields_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorProjection.fields_read

/--
info: 'Cryptix.CertiAkita.V7.TensorProjection.success' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorProjection.success

/--
info: 'Cryptix.CertiAkita.V7.TensorProjection.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorProjection.rate

/--
info: 'Cryptix.CertiAkita.V7.TensorProjection.actual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorProjection.actual

/--
info: 'Cryptix.CertiAkita.V7.TensorProjection.early_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorProjection.early_eq

/--
info: 'Cryptix.CertiAkita.V7.TensorProjection.test_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorProjection.test_eq

/--
info: 'Cryptix.CertiAkita.V7.TensorProjection.test_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorProjection.test_rate

/--
info: 'Cryptix.CertiAkita.V7.TensorProjection.test_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TensorProjection.test_hit
