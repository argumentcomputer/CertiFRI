import CryptixProofs.CertiAkita.V7RecoverTensorReceipt
import CryptixProofs.CertiAkita.V7RecoverTensorTest

/-! Physical tensor transcript, state, executable and finite projection. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.fields : (m n : ℕ) →
  Cryptix.CertiAkita.V7Sample.Tape (m + 320 * n) →
    Option (List Cryptix.CertiFRI.P3.GoldilocksExt5) × Cryptix.CertiAkita.V7Sample.Tape m :=
fun m n t =>
  have p := (Cryptix.CertiAkita.V7Duplex.Pack.collect m n n) t;
  (List.mapM (Cryptix.CertiAkita.V7Sample.ext 64) (List.ofFn p.1), p.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.fields

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes : Array Cryptix.CertiFRI.P3.GoldilocksExt5 → ByteArray :=
fun xs => Cryptix.CertiAkita.V7.Physical.bytes (List.map Cryptix.CertiFRI.Observation.ext xs.toList)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.readValues? : ByteArray → Option (Array Cryptix.CertiFRI.P3.GoldilocksExt5) :=
fun bs => (Cryptix.CertiFRI.P3.Wire.many Cryptix.CertiAkita.V7.DrawPins.quintic (bs.size / 40)).run bs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.readValues?

/--
info: @[reducible] def Cryptix.CertiAkita.V7.RecoverTensor.T : Cryptix.CertiAkita.V7.PcsStep.Frame →
  Cryptix.CertiAkita.V7.Physical.Key → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun f => Cryptix.CertiAkita.V7.WireHash.transcriptPart f.H
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.T

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.before : Cryptix.CertiAkita.V7.PcsStep.Frame →
  Cryptix.CertiAkita.V7.Physical.State :=
fun f =>
  (Cryptix.CertiAkita.V7.Physical.challenger (Cryptix.CertiAkita.V7.RecoverTensor.T f)).observeAll f.state
    (List.map Cryptix.CertiFRI.Observation.ext f.values.toList)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.before

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.key : Cryptix.CertiAkita.V7.PcsStep.Frame →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7.Physical.Key :=
fun f d => Cryptix.CertiAkita.V7.Physical.Key.absorb 6 d (Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes f.values)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.key

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.count : Cryptix.CertiAkita.V7.PcsStep.Frame → ℕ :=
fun f =>
  Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxWidth f.shape) +
    Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight f.params.logBlowup f.shape)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.count

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.sched : Cryptix.CertiAkita.V7.PcsStep.Frame →
  Cryptix.CertiFRI.Fri.TensorSchedule Cryptix.CertiFRI.P3.GoldilocksExt5 × Cryptix.CertiAkita.V7.Physical.State :=
fun f =>
  Cryptix.CertiFRI.Fri.TensorSchedule.sample
    (Cryptix.CertiAkita.V7.Physical.challenger (Cryptix.CertiAkita.V7.RecoverTensor.T f))
    (Cryptix.CertiAkita.V7.RecoverTensor.before f) (Cryptix.CertiFRI.Fri.maxWidth f.shape)
    (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight f.params.logBlowup f.shape)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.sched

/--
info: @[reducible] def Cryptix.CertiAkita.V7.RecoverTensor.Stream : Type :=
UInt64 → Cryptix.CertiFRI.P3.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.Stream

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.tape : Cryptix.CertiAkita.V7.RecoverTensor.Stream →
  (n : ℕ) → Cryptix.CertiAkita.V7Sample.Tape n :=
fun v n i => (Cryptix.CertiFRI.P3.V7.digest64Words (v (↑i / 8).toUInt64)).getD (↑i % 8) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.tape

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.project? : Cryptix.CertiFRI.FriParams →
  Cryptix.CertiFRI.Fri.ClaimShape →
    Cryptix.CertiAkita.V7.RecoverTensor.Stream →
      Option (Cryptix.CertiFRI.Fri.TensorSchedule Cryptix.CertiFRI.P3.GoldilocksExt5) :=
fun p shape v =>
  have W := Cryptix.CertiFRI.Fri.maxWidth shape;
  have M := Cryptix.CertiFRI.Fri.maxOpeningsPerHeight p.logBlowup shape;
  have c := Cryptix.CertiFRI.Fri.tensorNumChallenges W;
  have o := Cryptix.CertiFRI.Fri.tensorNumChallenges M;
  have split :=
    Cryptix.CertiAkita.V7.RecoverTensor.fields (0 + 320 * o) c
      (Cryptix.CertiAkita.V7.RecoverTensor.tape v (0 + 320 * o + 320 * c));
  do
  let col ← split.1
  let opn ← (Cryptix.CertiAkita.V7.RecoverTensor.fields 0 o split.2).1
  pure
      { colChallenges := col.toArray, openChallenges := opn.toArray,
        colWeights := Cryptix.CertiFRI.Fri.tensorWeights col.toArray W,
        openWeights := Cryptix.CertiFRI.Fri.tensorWeights opn.toArray M }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.project?

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.project : Cryptix.CertiFRI.FriParams →
  Cryptix.CertiFRI.Fri.ClaimShape →
    Cryptix.CertiAkita.V7.RecoverTensor.Stream →
      Cryptix.CertiFRI.Fri.TensorSchedule Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun p shape v =>
  (Cryptix.CertiAkita.V7.RecoverTensor.project? p shape v).getD
    { colChallenges := #[], openChallenges := #[], colWeights := #[], openWeights := #[] }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.project

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.stream : Cryptix.CertiAkita.V7.PcsStep.Frame →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7.RecoverTensor.Stream :=
fun f d i =>
  Cryptix.CertiAkita.V7.RecoverTensor.T f
    (Cryptix.CertiAkita.V7.Physical.Key.squeeze 6
      (Cryptix.CertiAkita.V7.RecoverTensor.T f (Cryptix.CertiAkita.V7.RecoverTensor.key f d)) i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.stream

/--
info: @[reducible] def Cryptix.CertiAkita.V7.RecoverTensor.Row : Type :=
Cryptix.CertiAkita.Qrom.Chain.Row 1279
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.Row

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.first1280 : Cryptix.CertiAkita.V7.RecoverTensor.Stream →
  Cryptix.CertiAkita.V7.RecoverTensor.Row :=
fun v i => Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (v (↑i).toUInt64)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.first1280

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.extend : Cryptix.CertiAkita.V7.RecoverTensor.Row →
  Cryptix.CertiAkita.V7.RecoverTensor.Stream :=
fun t i => if h : i.toNat < 1280 then Cryptix.CertiBlake2b.P3Bridge.toP3Digest (t ⟨i.toNat, h⟩) else default
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.extend

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.model : (p : Cryptix.CertiFRI.FriParams) →
  (shape : Cryptix.CertiFRI.Fri.ClaimShape) →
    Cryptix.CertiAkita.V7.RecoverTensor.Stream →
      Cryptix.CertiFRI.PcsRbr.TensorChal Cryptix.CertiFRI.P3.Fp5Model (Cryptix.CertiFRI.Fri.maxWidth shape)
        (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight p.logBlowup shape) :=
fun p shape v =>
  have t := Cryptix.CertiAkita.V7.RecoverTensor.project p shape v;
  (fun i => (t.colChallenges.getD (↑i) 0).toModel, fun i => (t.openChallenges.getD (↑i) 0).toModel)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.model

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.prior : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.WireHash.Table →
        Cryptix.CertiAkita.V7.DrawPins.Shard → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun sys vk a H π =>
  have t := Cryptix.CertiAkita.V7.WireHash.transcriptPart H;
  t (Cryptix.CertiAkita.V7.MainDraw.zetaKey t sys vk a 0 π)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.prior

/--
info: structure Cryptix.CertiAkita.V7.RecoverTensor.Receipt (f : Cryptix.CertiAkita.V7.PcsStep.Frame)
  (sys : Cryptix.CertiAkita.V7.System5) (d : Cryptix.CertiFRI.P3.Digest64) : Prop
number of parameters: 3
fields:
  Cryptix.CertiAkita.V7.RecoverTensor.Receipt.layout : Cryptix.CertiAkita.V7.RecoverLayout.Bounds f sys
  Cryptix.CertiAkita.V7.RecoverTensor.Receipt.prior_phase : Cryptix.CertiAkita.V7.LookupDraw.Phase
      (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty
  Cryptix.CertiAkita.V7.RecoverTensor.Receipt.absorbed : Cryptix.CertiAkita.V7.Physical.absorbKey
        (Cryptix.CertiAkita.V7.RecoverTensor.before f).inner =
      Cryptix.CertiAkita.V7.RecoverTensor.key f d
  Cryptix.CertiAkita.V7.RecoverTensor.Receipt.fits : (Cryptix.CertiAkita.V7.Physical.initialized
            (Cryptix.CertiAkita.V7.RecoverTensor.key f d)).2.size ≤
      Cryptix.CertiAkita.V7.RecoverLayout.cap sys
  Cryptix.CertiAkita.V7.RecoverTensor.Receipt.finish : Cryptix.CertiAkita.V7.LookupDraw.Phase
      (Cryptix.CertiAkita.V7.RecoverTensor.T f) (Cryptix.CertiAkita.V7.RecoverTensor.sched f).2 6
      (Cryptix.CertiAkita.V7.RecoverTensor.T f (Cryptix.CertiAkita.V7.RecoverTensor.key f d)) ByteArray.empty
  Cryptix.CertiAkita.V7.RecoverTensor.Receipt.schedule : Cryptix.CertiAkita.V7.RecoverTensor.project? f.params f.shape
        (Cryptix.CertiAkita.V7.RecoverTensor.extend
          (Cryptix.CertiAkita.V7.RecoverTensor.first1280 (Cryptix.CertiAkita.V7.RecoverTensor.stream f d))) =
      some f.draws.schedule
  Cryptix.CertiAkita.V7.RecoverTensor.Receipt.tensor : f.tensor =
      Cryptix.CertiAkita.V7.RecoverTensor.model f.params f.shape
        (Cryptix.CertiAkita.V7.RecoverTensor.extend
          (Cryptix.CertiAkita.V7.RecoverTensor.first1280 (Cryptix.CertiAkita.V7.RecoverTensor.stream f d)))
constructor:
  Cryptix.CertiAkita.V7.RecoverTensor.Receipt.mk {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
    {sys : Cryptix.CertiAkita.V7.System5} {d : Cryptix.CertiFRI.P3.Digest64}
    (layout : Cryptix.CertiAkita.V7.RecoverLayout.Bounds f sys)
    (prior_phase :
      Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty)
    (absorbed :
      Cryptix.CertiAkita.V7.Physical.absorbKey (Cryptix.CertiAkita.V7.RecoverTensor.before f).inner =
        Cryptix.CertiAkita.V7.RecoverTensor.key f d)
    (fits :
      (Cryptix.CertiAkita.V7.Physical.initialized (Cryptix.CertiAkita.V7.RecoverTensor.key f d)).2.size ≤
        Cryptix.CertiAkita.V7.RecoverLayout.cap sys)
    (finish :
      Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f)
        (Cryptix.CertiAkita.V7.RecoverTensor.sched f).2 6
        (Cryptix.CertiAkita.V7.RecoverTensor.T f (Cryptix.CertiAkita.V7.RecoverTensor.key f d)) ByteArray.empty)
    (schedule :
      Cryptix.CertiAkita.V7.RecoverTensor.project? f.params f.shape
          (Cryptix.CertiAkita.V7.RecoverTensor.extend
            (Cryptix.CertiAkita.V7.RecoverTensor.first1280 (Cryptix.CertiAkita.V7.RecoverTensor.stream f d))) =
        some f.draws.schedule)
    (tensor :
      f.tensor =
        Cryptix.CertiAkita.V7.RecoverTensor.model f.params f.shape
          (Cryptix.CertiAkita.V7.RecoverTensor.extend
            (Cryptix.CertiAkita.V7.RecoverTensor.first1280 (Cryptix.CertiAkita.V7.RecoverTensor.stream f d)))) :
    Cryptix.CertiAkita.V7.RecoverTensor.Receipt f sys d
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.Receipt

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.segment : (ℕ → UInt64) → ℕ → (n : ℕ) → Cryptix.CertiAkita.V7Sample.Tape n :=
fun u i n j => u (i + ↑j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.segment

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.inspect : {α : Type} →
  (ℕ → UInt64) → Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α) → ℕ → Option α × ℕ :=
fun {α} u x x_1 =>
  Cryptix.CertiFRI.P3.HonestRunOracle.Rd.brecOn (motive := fun x => ℕ → Option α × ℕ) x
    (Cryptix.CertiAkita.V7.RecoverTensor.inspect._f u) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.inspect

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.scan : (ℕ → UInt64) →
  ℕ → ℕ → Option (List Cryptix.CertiFRI.P3.GoldilocksExt5) × ℕ :=
fun u x x_1 =>
  Nat.brecOn (motive := fun x => ℕ → Option (List Cryptix.CertiFRI.P3.GoldilocksExt5) × ℕ) x
    (Cryptix.CertiAkita.V7.RecoverTensor.scan._f u) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.scan

/--
info: def Cryptix.CertiAkita.V7.RecoverTensor.evaluate? : Cryptix.CertiFRI.FriParams →
  Cryptix.CertiFRI.Fri.ClaimShape →
    Cryptix.CertiAkita.V7.RecoverTensor.Stream →
      Option (Cryptix.CertiFRI.Fri.TensorSchedule Cryptix.CertiFRI.P3.GoldilocksExt5) :=
fun p shape v =>
  have W := Cryptix.CertiFRI.Fri.maxWidth shape;
  have M := Cryptix.CertiFRI.Fri.maxOpeningsPerHeight p.logBlowup shape;
  have u := fun i => (Cryptix.CertiFRI.P3.V7.digest64Words (v (i / 8).toUInt64)).getD (i % 8) 0;
  have first := Cryptix.CertiAkita.V7.RecoverTensor.scan u (Cryptix.CertiFRI.Fri.tensorNumChallenges W) 0;
  do
  let col ← first.1
  let opn ← (Cryptix.CertiAkita.V7.RecoverTensor.scan u (Cryptix.CertiFRI.Fri.tensorNumChallenges M) first.2).1
  pure
      { colChallenges := col.toArray, openChallenges := opn.toArray,
        colWeights := Cryptix.CertiFRI.Fri.tensorWeights col.toArray W,
        openWeights := Cryptix.CertiFRI.Fri.tensorWeights opn.toArray M }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverTensor.evaluate?

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.cut_eq : ∀ {α : Type} {n : ℕ}
  {r : Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α)} (H : Cryptix.CertiAkita.V7.Physical.Hash) (m : ℕ),
  Cryptix.CertiAkita.V7Sample.Within n r →
    ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
      have t := (Cryptix.CertiAkita.V7Duplex.Pack.cut m n r) (Cryptix.CertiAkita.V7.Physical.input H (m + n) c);
      have actual := Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.V7.Physical.scan r c);
      Cryptix.CertiAkita.V7Sample.sample r t.1 = actual.2 ∧ t.2 = Cryptix.CertiAkita.V7.Physical.input H m actual.1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.cut_eq

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.fields_eq : ∀ {H : Cryptix.CertiAkita.V7.Physical.Hash}
  {s : Cryptix.CertiAkita.V7.Physical.State},
  ¬Cryptix.CertiAkita.V7.Physical.Aborted H →
    Cryptix.CertiAkita.V7.Physical.Reachable H s →
      ∀ (m n : ℕ),
        have p := Cryptix.CertiFRI.Fri.sampleExtMany (Cryptix.CertiAkita.V7.Physical.challenger H) n s;
        Cryptix.CertiAkita.V7.RecoverTensor.fields m n (Cryptix.CertiAkita.V7.Physical.input H (m + 320 * n) s.inner) =
          (some p.1, Cryptix.CertiAkita.V7.Physical.input H m p.2.inner)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.fields_eq

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.preserve : ∀ {H : Cryptix.CertiAkita.V7.Physical.Hash}
  {s : Cryptix.CertiAkita.V7.Physical.State} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase H s r d ByteArray.empty →
    Cryptix.CertiAkita.V7.LookupDraw.Phase H ((Cryptix.CertiAkita.V7.Physical.challenger H).sampleExt s).2 r d
      ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.preserve

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.preserve_many : ∀ {H : Cryptix.CertiAkita.V7.Physical.Hash}
  {s : Cryptix.CertiAkita.V7.Physical.State} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase H s r d ByteArray.empty →
    ∀ (n : ℕ),
      Cryptix.CertiAkita.V7.LookupDraw.Phase H
        (Cryptix.CertiFRI.Fri.sampleExtMany (Cryptix.CertiAkita.V7.Physical.challenger H) n s).2 r d ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.preserve_many

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.draws_state : ∀ {H : Cryptix.CertiAkita.V7.Physical.Hash}
  {s : Cryptix.CertiAkita.V7.Physical.State} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64} {m : ByteArray},
  Cryptix.CertiAkita.V7.LookupDraw.Phase H s r d m →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted H →
      m.size ≠ 0 →
        ∀ {n : ℕ},
          0 < n →
            Cryptix.CertiAkita.V7.LookupDraw.Phase H
              (Cryptix.CertiFRI.Fri.sampleExtMany (Cryptix.CertiAkita.V7.Physical.challenger H) n s).2 (r + 1)
              (H (Cryptix.CertiAkita.V7.Physical.Key.absorb (r + 1) d m)) ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.draws_state

/--
info: Cryptix.CertiAkita.V7.RecoverTensor.many_append : ∀ (H : Cryptix.CertiAkita.V7.Physical.Hash)
  (s : Cryptix.CertiAkita.V7.Physical.State) (a b : ℕ),
  (Cryptix.CertiFRI.Fri.sampleExtMany (Cryptix.CertiAkita.V7.Physical.challenger H) (a + b) s).2 =
    (Cryptix.CertiFRI.Fri.sampleExtMany (Cryptix.CertiAkita.V7.Physical.challenger H) b
        (Cryptix.CertiFRI.Fri.sampleExtMany (Cryptix.CertiAkita.V7.Physical.challenger H) a s).2).2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.many_append

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.tensor_state : ∀ {H : Cryptix.CertiAkita.V7.Physical.Hash}
  {s : Cryptix.CertiAkita.V7.Physical.State} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64} {m : ByteArray},
  Cryptix.CertiAkita.V7.LookupDraw.Phase H s r d m →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted H →
      m.size ≠ 0 →
        ∀ {W M : ℕ},
          0 < Cryptix.CertiFRI.Fri.tensorNumChallenges W + Cryptix.CertiFRI.Fri.tensorNumChallenges M →
            Cryptix.CertiAkita.V7.LookupDraw.Phase H
              (Cryptix.CertiFRI.Fri.TensorSchedule.sample (Cryptix.CertiAkita.V7.Physical.challenger H) s W M).2 (r + 1)
              (H (Cryptix.CertiAkita.V7.Physical.Key.absorb (r + 1) d m)) ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.tensor_state

/--
info: Cryptix.CertiAkita.V7.RecoverTensor.values_size : ∀ (xs : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  (Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes xs).size = 40 * xs.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.values_size

/--
info: Cryptix.CertiAkita.V7.RecoverTensor.read_values : ∀ (xs : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  Cryptix.CertiAkita.V7.RecoverTensor.readValues? (Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes xs) = some xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.read_values

/--
info: Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes_injective : Function.Injective
  Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes_injective

/--
info: Cryptix.CertiAkita.V7.RecoverTensor.draws_eq : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame),
  f.draws.schedule = (Cryptix.CertiAkita.V7.RecoverTensor.sched f).1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.draws_eq

/--
info: Cryptix.CertiAkita.V7.RecoverTensor.last_eq : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame),
  Cryptix.CertiAkita.V7.Tail.last f =
    Cryptix.CertiFRI.Fri.commitPhase
      (Cryptix.CertiAkita.V7.Physical.challenger (Cryptix.CertiAkita.V7.RecoverTensor.T f)) f.params.commitPowBits
      f.π.openingProof.commitPhaseCommits f.π.openingProof.commitPowWitnesses f.arities.length
      (Cryptix.CertiAkita.V7.RecoverTensor.sched f).2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.last_eq

/--
info: Cryptix.CertiAkita.V7.RecoverTensor.payload_size : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame)
  (d : Cryptix.CertiFRI.P3.Digest64),
  (Cryptix.CertiAkita.V7.Physical.payload (Cryptix.CertiAkita.V7.RecoverTensor.key f d)).size = 72 + 40 * f.values.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.payload_size

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.values_full : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame},
  0 < f.values.size → (Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes f.values).size ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.values_full

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.before_phase : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
      Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f)
        (Cryptix.CertiAkita.V7.RecoverTensor.before f) 5 d (Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes f.values)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.before_phase

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.absorb_key : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
      Cryptix.CertiAkita.V7.Physical.absorbKey (Cryptix.CertiAkita.V7.RecoverTensor.before f).inner =
        Cryptix.CertiAkita.V7.RecoverTensor.key f d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.absorb_key

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.fresh : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
      0 < f.values.size →
        Cryptix.CertiAkita.V7.Physical.Cursor (Cryptix.CertiAkita.V7.RecoverTensor.T f) 6
          (Cryptix.CertiAkita.V7.RecoverTensor.T f (Cryptix.CertiAkita.V7.RecoverTensor.key f d)) 0 0
          (Cryptix.CertiFRI.Oracle.OracleComp.run (Cryptix.CertiAkita.V7.RecoverTensor.T f)
            (Cryptix.CertiAkita.V7.Physical.flush (Cryptix.CertiAkita.V7.RecoverTensor.before f).inner))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.fresh

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.after_tensor : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
      0 < f.values.size →
        0 < Cryptix.CertiAkita.V7.RecoverTensor.count f →
          Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f)
            (Cryptix.CertiAkita.V7.RecoverTensor.sched f).2 6
            (Cryptix.CertiAkita.V7.RecoverTensor.T f (Cryptix.CertiAkita.V7.RecoverTensor.key f d)) ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.after_tensor

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.input_eq : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
      0 < f.values.size →
        ∀ (n : ℕ),
          Cryptix.CertiAkita.V7.Physical.input (Cryptix.CertiAkita.V7.RecoverTensor.T f) n
              (Cryptix.CertiAkita.V7.RecoverTensor.before f).inner =
            Cryptix.CertiAkita.V7.RecoverTensor.tape (Cryptix.CertiAkita.V7.RecoverTensor.stream f d) n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.input_eq

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.schedule_some : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
      0 < f.values.size →
        Cryptix.CertiAkita.V7.RecoverTensor.project? f.params f.shape (Cryptix.CertiAkita.V7.RecoverTensor.stream f d) =
          some f.draws.schedule
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.schedule_some

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.schedule_eq : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
      0 < f.values.size →
        f.draws.schedule =
          Cryptix.CertiAkita.V7.RecoverTensor.project f.params f.shape (Cryptix.CertiAkita.V7.RecoverTensor.stream f d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.schedule_eq

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.tape_congr : ∀ {u v : Cryptix.CertiAkita.V7.RecoverTensor.Stream} {n m : ℕ},
  (∀ j < m, u j.toUInt64 = v j.toUInt64) →
    n ≤ 8 * m → Cryptix.CertiAkita.V7.RecoverTensor.tape u n = Cryptix.CertiAkita.V7.RecoverTensor.tape v n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.tape_congr

/--
info: Cryptix.CertiAkita.V7.RecoverTensor.project_congr : ∀ (p : Cryptix.CertiFRI.FriParams)
  (shape : Cryptix.CertiFRI.Fri.ClaimShape) {u v : Cryptix.CertiAkita.V7.RecoverTensor.Stream},
  (∀
      j <
        40 *
          (Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxWidth shape) +
            Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight p.logBlowup shape)),
      u j.toUInt64 = v j.toUInt64) →
    Cryptix.CertiAkita.V7.RecoverTensor.project? p shape u = Cryptix.CertiAkita.V7.RecoverTensor.project? p shape v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.project_congr

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.schedule_prefix : ∀ {f g : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {d e : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T g) g.state 5 e ByteArray.empty →
      ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
        ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T g) →
          0 < f.values.size →
            0 < g.values.size →
              f.shape = g.shape →
                f.params = g.params →
                  (∀ j < 40 * Cryptix.CertiAkita.V7.RecoverTensor.count f,
                      Cryptix.CertiAkita.V7.RecoverTensor.stream f d j.toUInt64 =
                        Cryptix.CertiAkita.V7.RecoverTensor.stream g e j.toUInt64) →
                    f.draws.schedule = g.draws.schedule
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.schedule_prefix

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.schedule_congr : ∀ {f g : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {d e : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T g) g.state 5 e ByteArray.empty →
      ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
        ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T g) →
          0 < f.values.size →
            0 < g.values.size →
              f.shape = g.shape →
                f.params = g.params →
                  Cryptix.CertiAkita.V7.RecoverTensor.T f (Cryptix.CertiAkita.V7.RecoverTensor.key f d) =
                      Cryptix.CertiAkita.V7.RecoverTensor.T g (Cryptix.CertiAkita.V7.RecoverTensor.key g e) →
                    (∀ (j : UInt64),
                        Cryptix.CertiAkita.V7.RecoverTensor.T f
                            (Cryptix.CertiAkita.V7.Physical.Key.squeeze 6
                              (Cryptix.CertiAkita.V7.RecoverTensor.T f (Cryptix.CertiAkita.V7.RecoverTensor.key f d))
                              j) =
                          Cryptix.CertiAkita.V7.RecoverTensor.T g
                            (Cryptix.CertiAkita.V7.Physical.Key.squeeze 6
                              (Cryptix.CertiAkita.V7.RecoverTensor.T f (Cryptix.CertiAkita.V7.RecoverTensor.key f d))
                              j)) →
                      f.draws.schedule = g.draws.schedule
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.schedule_congr

/--
info: Cryptix.CertiAkita.V7.RecoverTensor.prefix_at : ∀ (v : Cryptix.CertiAkita.V7.RecoverTensor.Stream),
  ∀ i < 1280,
    Cryptix.CertiAkita.V7.RecoverTensor.extend (Cryptix.CertiAkita.V7.RecoverTensor.first1280 v) i.toUInt64 =
      v i.toUInt64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.prefix_at

/--
info: Cryptix.CertiAkita.V7.RecoverTensor.short : ∀ (p : Cryptix.CertiFRI.FriParams) (shape : Cryptix.CertiFRI.Fri.ClaimShape)
  (v : Cryptix.CertiAkita.V7.RecoverTensor.Stream),
  Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxWidth shape) +
        Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight p.logBlowup shape) ≤
      32 →
    Cryptix.CertiAkita.V7.RecoverTensor.project? p shape
        (Cryptix.CertiAkita.V7.RecoverTensor.extend (Cryptix.CertiAkita.V7.RecoverTensor.first1280 v)) =
      Cryptix.CertiAkita.V7.RecoverTensor.project? p shape v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.short

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.model_eq : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
      0 < f.values.size →
        f.tensor =
          Cryptix.CertiAkita.V7.RecoverTensor.model f.params f.shape (Cryptix.CertiAkita.V7.RecoverTensor.stream f d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.model_eq

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.finite_schedule : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
      0 < f.values.size →
        Cryptix.CertiAkita.V7.RecoverTensor.count f ≤ 32 →
          Cryptix.CertiAkita.V7.RecoverTensor.project? f.params f.shape
              (Cryptix.CertiAkita.V7.RecoverTensor.extend
                (Cryptix.CertiAkita.V7.RecoverTensor.first1280 (Cryptix.CertiAkita.V7.RecoverTensor.stream f d))) =
            some f.draws.schedule
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.finite_schedule

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.finite_model : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
    ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
      0 < f.values.size →
        Cryptix.CertiAkita.V7.RecoverTensor.count f ≤ 32 →
          f.tensor =
            Cryptix.CertiAkita.V7.RecoverTensor.model f.params f.shape
              (Cryptix.CertiAkita.V7.RecoverTensor.extend
                (Cryptix.CertiAkita.V7.RecoverTensor.first1280 (Cryptix.CertiAkita.V7.RecoverTensor.stream f d)))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.finite_model

/--
info: Cryptix.CertiAkita.V7.RecoverTensor.key_at : ∀ (sys : Cryptix.CertiAkita.V7.System5) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7.Sponge.Attempt) (H : Cryptix.CertiAkita.V7.WireHash.Table)
  (π : Cryptix.CertiAkita.V7.DrawPins.Shard) (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.RecoverTensor.key (Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H 0 π) d =
    Cryptix.CertiAkita.V7.Physical.Key.absorb 6 d
      (Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes
        (Cryptix.CertiFRI.Fri.claimValues (Cryptix.CertiFRI.Stark.openingClaimsPinned sys π 0 0 (a.pinned.getD 0 #[]))))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.key_at

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.of_layout : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {sys : Cryptix.CertiAkita.V7.System5} {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.RecoverLayout.Bounds f sys →
    Cryptix.CertiAkita.V7.LookupDraw.Phase (Cryptix.CertiAkita.V7.RecoverTensor.T f) f.state 5 d ByteArray.empty →
      ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.RecoverTensor.T f) →
        Cryptix.CertiAkita.V7.RecoverTensor.Receipt f sys d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.of_layout

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.sampled : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.FixedKey.check sys b = true →
    Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
      a.batch.preamble.headers[0]? = some hdr →
        a.batch.proofs[0]? = some π →
          ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.WireHash.transcriptPart H) →
            Cryptix.CertiAkita.V7.RecoverTensor.Receipt (Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H 0 π) sys
              (Cryptix.CertiAkita.V7.RecoverTensor.prior sys vk a H π)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.sampled

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.capped : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
    Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
      a.batch.preamble.headers[0]? = some hdr →
        a.batch.proofs[0]? = some π →
          ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.WireHash.transcriptPart H) →
            have s := Cryptix.CertiAkita.V7.Profile.capped sys;
            Cryptix.CertiAkita.V7.RecoverTensor.Receipt (Cryptix.CertiAkita.V7.PcsStep.frame s vk a H 0 π) s
              (Cryptix.CertiAkita.V7.RecoverTensor.prior s vk a H π)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.capped

/--
info: @Cryptix.CertiAkita.V7.RecoverTensor.cut_segment : ∀ {α : Type} {n : ℕ}
  {r : Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α)},
  Cryptix.CertiAkita.V7Sample.Within n r →
    ∀ (m : ℕ) (u : ℕ → UInt64) (i : ℕ),
      have t := (Cryptix.CertiAkita.V7Duplex.Pack.cut m n r) (Cryptix.CertiAkita.V7.RecoverTensor.segment u i (m + n));
      have answer := Cryptix.CertiAkita.V7.RecoverTensor.inspect u r i;
      Cryptix.CertiAkita.V7Sample.sample r t.1 = answer.1 ∧
        t.2 = Cryptix.CertiAkita.V7.RecoverTensor.segment u answer.2 m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.cut_segment

/--
info: Cryptix.CertiAkita.V7.RecoverTensor.fields_segment : ∀ (m n : ℕ) (u : ℕ → UInt64) (i : ℕ),
  Cryptix.CertiAkita.V7.RecoverTensor.fields m n (Cryptix.CertiAkita.V7.RecoverTensor.segment u i (m + 320 * n)) =
    ((Cryptix.CertiAkita.V7.RecoverTensor.scan u n i).1,
      Cryptix.CertiAkita.V7.RecoverTensor.segment u (Cryptix.CertiAkita.V7.RecoverTensor.scan u n i).2 m)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.fields_segment

/--
info: Cryptix.CertiAkita.V7.RecoverTensor.evaluate_eq : ∀ (p : Cryptix.CertiFRI.FriParams)
  (shape : Cryptix.CertiFRI.Fri.ClaimShape) (v : Cryptix.CertiAkita.V7.RecoverTensor.Stream),
  Cryptix.CertiAkita.V7.RecoverTensor.evaluate? p shape v = Cryptix.CertiAkita.V7.RecoverTensor.project? p shape v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverTensor.evaluate_eq

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.cut_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.cut_eq

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.fields_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.fields_eq

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.preserve

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.preserve_many' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.preserve_many

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.draws_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.draws_state

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.many_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.many_append

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.tensor_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.tensor_state

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.values_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.values_size

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.read_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.read_values

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes_injective

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.draws_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.draws_eq

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.last_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.last_eq

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.payload_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.payload_size

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.values_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.values_full

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.before_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.before_phase

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.absorb_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.absorb_key

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.fresh

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.after_tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.after_tensor

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.input_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.input_eq

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.schedule_some' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.schedule_some

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.schedule_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.schedule_eq

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.tape_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.tape_congr

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.project_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.project_congr

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.schedule_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.schedule_prefix

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.schedule_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.schedule_congr

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.prefix_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.prefix_at

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.short' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.short

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.model_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.model_eq

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.finite_schedule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.finite_schedule

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.finite_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.finite_model

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.key_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.key_at

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.of_layout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.of_layout

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.sampled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.sampled

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.capped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.capped

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.cut_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.cut_segment

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.fields_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.fields_segment

/--
info: 'Cryptix.CertiAkita.V7.RecoverTensor.evaluate_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverTensor.evaluate_eq
