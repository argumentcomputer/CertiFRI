import CryptixProofs.CertiAkita.V7FoldLaw

/-! Locks for the fixed-context fold predicate and its two-message projection. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.FoldLaw.event : Cryptix.CertiAkita.V7.Schedule →
  Cryptix.CertiAkita.V7.PcsStep.Run → Cryptix.CertiAkita.V7.DrawPins.Rows → ℕ → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun s u com i x =>
  ¬Cryptix.CertiFRI.GoodChallengeArity (2 ^ u.P.ldt.logArity i) (u.P.ldt.zeta i) (u.P.ldt.domain i)
      (u.P.ldt.domain (i + 1)) (u.P.ldt.degree (i + 1)) s.physicalTheta (u.input com (i + 1)) (u.word com i) x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.FoldLaw.event

/--
info: structure Cryptix.CertiAkita.V7.FoldLaw.Context : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.V7.FoldLaw.Context.params : Cryptix.CertiFRI.FriParams
  Cryptix.CertiAkita.V7.FoldLaw.Context.shape : Cryptix.CertiFRI.Fri.ClaimShape
  Cryptix.CertiAkita.V7.FoldLaw.Context.initial : Cryptix.CertiAkita.V7.Recovery.Message
  Cryptix.CertiAkita.V7.FoldLaw.Context.current : Cryptix.CertiAkita.V7.Recovery.Message
  Cryptix.CertiAkita.V7.FoldLaw.Context.sched : Cryptix.CertiFRI.Fri.TensorSchedule Cryptix.CertiFRI.P3.GoldilocksExt5
constructor:
  Cryptix.CertiAkita.V7.FoldLaw.Context.mk (params : Cryptix.CertiFRI.FriParams)
    (shape : Cryptix.CertiFRI.Fri.ClaimShape) (initial current : Cryptix.CertiAkita.V7.Recovery.Message)
    (sched : Cryptix.CertiFRI.Fri.TensorSchedule Cryptix.CertiFRI.P3.GoldilocksExt5) :
    Cryptix.CertiAkita.V7.FoldLaw.Context
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.FoldLaw.Context

/--
info: def Cryptix.CertiAkita.V7.FoldLaw.context : Cryptix.CertiAkita.V7.PcsStep.Frame →
  ℕ → Cryptix.CertiAkita.V7.FoldLaw.Context :=
fun f i =>
  { params := f.params, shape := f.shape, initial := (Cryptix.CertiAkita.V7.Recovery.view f).raw 0,
    current := (Cryptix.CertiAkita.V7.Recovery.view f).raw (i + 1), sched := f.draws.schedule }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.FoldLaw.context

/--
info: def Cryptix.CertiAkita.V7.FoldLaw.Context.Ok : Cryptix.CertiAkita.V7.FoldLaw.Context → Prop :=
fun c =>
  0 < c.params.maxLogArity ∧
    Cryptix.CertiFRI.Fri.logMaxHeight c.params.logBlowup c.shape ≤
      Cryptix.CertiFRI.TwoAdicOps.twoAdicity Cryptix.CertiFRI.P3.Goldilocks
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.FoldLaw.Context.Ok

/--
info: def Cryptix.CertiAkita.V7.FoldLaw.Context.test : Cryptix.CertiAkita.V7.FoldLaw.Context →
  Cryptix.CertiAkita.V7.Schedule → Cryptix.CertiAkita.V7.DrawPins.Rows → ℕ → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun c s com i =>
  if ok : c.Ok then
    let arities := Cryptix.CertiFRI.Fri.scheduleOfShape c.params c.shape;
    let p :=
      Cryptix.CertiFRI.Exec.modelParamsMulti Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel c.params c.shape
        arities (Cryptix.CertiAkita.V7.FoldLaw.Context.test._proof_1 c ok)
        (Cryptix.CertiAkita.V7.FoldLaw.Context.test._proof_2 c ok)
        (Cryptix.CertiAkita.V7.FoldLaw.Context.test._proof_3 c ok);
    have read :=
      Cryptix.CertiFRI.Exec.viewMulti Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel c.params c.shape
        arities;
    have r :=
      (fun j => (c.sched.colChallenges.getD (↑j) 0).toModel, fun j => (c.sched.openChallenges.getD (↑j) 0).toModel);
    have input :=
      Cryptix.CertiFRI.PcsRbr.pcsInputTensor p.shift (Cryptix.CertiFRI.Exec.tensorCoordMulti c.params c.shape arities)
        (p.claims (read c.initial) com) r;
    have word := (p.read (i + 1) (read c.current) com).word;
    fun x =>
    ¬Cryptix.CertiFRI.GoodChallengeArity (2 ^ p.ldt.logArity i) (p.ldt.zeta i) (p.ldt.domain i) (p.ldt.domain (i + 1))
        (p.ldt.degree (i + 1)) s.physicalTheta (input (i + 1)) word x
  else fun x => False
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.FoldLaw.Context.test

/--
info: @Cryptix.CertiAkita.V7.FoldLaw.domain : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run} {i : ℕ},
  i < u.P.rounds →
    Cryptix.CertiFRI.PowStep (2 ^ u.P.ldt.logArity i) (u.P.ldt.zeta i) (u.P.ldt.domain i) (u.P.ldt.domain (i + 1))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.FoldLaw.domain

/--
info: @Cryptix.CertiAkita.V7.FoldLaw.threshold : ∀ {s : Cryptix.CertiAkita.V7.Schedule}
  {u : Cryptix.CertiAkita.V7.PcsStep.Run} {i : ℕ},
  Cryptix.CertiAkita.V7.TensorLaw.Geometry u s →
    i < u.P.rounds →
      ↑(Cryptix.CertiFRI.CurveListCAProof.curveListThreshold (u.P.ldt.domain (i + 1)).card (u.P.ldt.degree (i + 1))
            ⌈s.physicalTheta * ↑(u.P.ldt.domain (i + 1)).card⌉₊ (2 ^ u.P.ldt.logArity i + 1)) ≤
        Cryptix.CertiAkita.V7.PhysicalCurve.ceiling s u.P.n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.FoldLaw.threshold

/--
info: @Cryptix.CertiAkita.V7.FoldLaw.step : ∀ {s : Cryptix.CertiAkita.V7.Schedule} {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {i : ℕ},
  Cryptix.CertiAkita.V7.TensorLaw.Geometry u s →
    i < u.P.rounds →
      Cryptix.CertiFRI.StepMCAArity (2 ^ u.P.ldt.logArity i) (u.P.ldt.zeta i) (u.P.ldt.domain i)
        (u.P.ldt.domain (i + 1)) (u.P.ldt.degree (i + 1)) s.physicalTheta
        (Cryptix.CertiAkita.V7.RecoverPrice.foldRate s)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.FoldLaw.step

/--
info: @Cryptix.CertiAkita.V7.FoldLaw.rate : ∀ {s : Cryptix.CertiAkita.V7.Schedule} {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {i : ℕ} {com : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.TensorLaw.Geometry u s →
    i < u.P.rounds →
      Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.FoldLaw.event s u com i)
        (Cryptix.CertiAkita.V7.RecoverPrice.foldRate s)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.FoldLaw.rate

/--
info: @Cryptix.CertiAkita.V7.FoldLaw.transition : ∀ {s : Cryptix.CertiAkita.V7.Schedule}
  {u : Cryptix.CertiAkita.V7.PcsStep.Run} {i : ℕ} {com : Cryptix.CertiAkita.V7.DrawPins.Rows},
  u.pending com s.physicalTheta i →
    (¬u.pending com s.physicalTheta (i + 1) ↔ Cryptix.CertiAkita.V7.FoldLaw.event s u com i (u.β i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.FoldLaw.transition

/--
info: @Cryptix.CertiAkita.V7.FoldLaw.occurs : ∀ {s : Cryptix.CertiAkita.V7.Schedule} {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows},
  u.FoldMiss com s.physicalTheta → ∃ i < u.P.rounds, Cryptix.CertiAkita.V7.FoldLaw.event s u com i (u.β i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.FoldLaw.occurs

/--
info: Cryptix.CertiAkita.V7.FoldLaw.test_eq : ∀ (s : Cryptix.CertiAkita.V7.Schedule) (f : Cryptix.CertiAkita.V7.PcsStep.Frame)
  (ok : f.Shape) (com : Cryptix.CertiAkita.V7.DrawPins.Rows) (i : ℕ),
  (Cryptix.CertiAkita.V7.FoldLaw.context f i).test s com i = Cryptix.CertiAkita.V7.FoldLaw.event s (f.actual ok) com i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.FoldLaw.test_eq

/--
info: @Cryptix.CertiAkita.V7.FoldLaw.congr : ∀ {s : Cryptix.CertiAkita.V7.Schedule}
  {f g : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape} {ok' : g.Shape}
  {com com' : Cryptix.CertiAkita.V7.DrawPins.Rows} {i : ℕ},
  f.params = g.params →
    f.shape = g.shape →
      (Cryptix.CertiAkita.V7.Recovery.view f).raw 0 = (Cryptix.CertiAkita.V7.Recovery.view g).raw 0 →
        (Cryptix.CertiAkita.V7.Recovery.view f).raw (i + 1) = (Cryptix.CertiAkita.V7.Recovery.view g).raw (i + 1) →
          f.draws.schedule = g.draws.schedule →
            com = com' →
              Cryptix.CertiAkita.V7.FoldLaw.event s (f.actual ok) com i =
                Cryptix.CertiAkita.V7.FoldLaw.event s (g.actual ok') com' i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.FoldLaw.congr

/--
info: 'Cryptix.CertiAkita.V7.FoldLaw.domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.FoldLaw.domain

/--
info: 'Cryptix.CertiAkita.V7.FoldLaw.threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.FoldLaw.threshold

/--
info: 'Cryptix.CertiAkita.V7.FoldLaw.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.FoldLaw.step

/--
info: 'Cryptix.CertiAkita.V7.FoldLaw.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.FoldLaw.rate

/--
info: 'Cryptix.CertiAkita.V7.FoldLaw.transition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.FoldLaw.transition

/--
info: 'Cryptix.CertiAkita.V7.FoldLaw.occurs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.FoldLaw.occurs

/--
info: 'Cryptix.CertiAkita.V7.FoldLaw.test_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.FoldLaw.test_eq

/--
info: 'Cryptix.CertiAkita.V7.FoldLaw.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.FoldLaw.congr
