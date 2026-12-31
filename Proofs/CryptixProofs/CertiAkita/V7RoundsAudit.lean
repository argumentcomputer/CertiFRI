import CryptixProofs.CertiAkita.V7Profile
import CryptixProofs.CertiAkita.V7Guard

/-!
# Locks for layout-8 parameter selection and round budgets
-/

open Cryptix.CertiAkita

set_option pp.proofs true
set_option exponentiation.threshold 512

/--
info: def Cryptix.CertiAkita.V7.Schedule.lb : V7.Schedule → ℕ :=
fun x =>
  match x with
  | V7.Schedule.inner => 3
  | V7.Schedule.wide => 4
  | V7.Schedule.ep1 => 4
-/
#guard_msgs (whitespace := lax) in
#print V7.Schedule.lb

/--
info: def Cryptix.CertiAkita.V7.Schedule.minimum : V7.Schedule → ℕ :=
fun x =>
  match x with
  | V7.Schedule.inner => 187
  | V7.Schedule.wide => 142
  | V7.Schedule.ep1 => 136
-/
#guard_msgs (whitespace := lax) in
#print V7.Schedule.minimum

/--
info: def Cryptix.CertiAkita.V7.Schedule.height : V7.Schedule → ℕ :=
fun x =>
  match x with
  | V7.Schedule.inner => 32
  | V7.Schedule.wide => 32
  | V7.Schedule.ep1 => 31
-/
#guard_msgs (whitespace := lax) in
#print V7.Schedule.height

/--
info: def Cryptix.CertiAkita.V7.Schedule.maximum : V7.Schedule → ℕ :=
fun s => s.height - s.lb
-/
#guard_msgs (whitespace := lax) in
#print V7.Schedule.maximum

/--
info: def Cryptix.CertiAkita.V7.Schedule.Admits : V7.Schedule → Cryptix.CertiFRI.FriParams → Prop :=
fun s p =>
  p.logBlowup = s.lb ∧
    p.logFinalPolyLen = 8 ∧
      p.commitPowBits = 0 ∧
        p.queryPowBits = 28 ∧
          match s with
          | V7.Schedule.ep1 => p.maxLogArity = 3 ∧ p.numQueries = 136
          | V7.Schedule.inner => (p.maxLogArity = 3 ∨ p.maxLogArity = 4) ∧ s.minimum ≤ p.numQueries
          | V7.Schedule.wide => (p.maxLogArity = 3 ∨ p.maxLogArity = 4) ∧ s.minimum ≤ p.numQueries
-/
#guard_msgs (whitespace := lax) in
#print V7.Schedule.Admits

/--
info: def Cryptix.CertiAkita.V7.Schedule.select : Cryptix.CertiFRI.FriParams → V7.Schedule :=
fun p => if p.logBlowup = 3 then V7.Schedule.inner else if p.numQueries = 136 then V7.Schedule.ep1 else V7.Schedule.wide
-/
#guard_msgs (whitespace := lax) in
#print V7.Schedule.select

/--
info: def Cryptix.CertiAkita.V7.allowance : ℝ :=
3 / 4 / 2 ^ 261
-/
#guard_msgs (whitespace := lax) in
#print V7.allowance

/--
info: def Cryptix.CertiAkita.V7.Schedule.theta : V7.Schedule → ℝ :=
fun x =>
  match x with
  | V7.Schedule.inner => 215 / 512
  | V7.Schedule.wide => 5 / 16
  | V7.Schedule.ep1 => 19 / 64
-/
#guard_msgs (whitespace := lax) in
#print V7.Schedule.theta

/--
info: def Cryptix.CertiAkita.V7.Schedule.price : V7.Schedule → ℕ :=
fun x =>
  match x with
  | V7.Schedule.inner => 3000000
  | V7.Schedule.wide => 3000000
  | V7.Schedule.ep1 => 6000000
-/
#guard_msgs (whitespace := lax) in
#print V7.Schedule.price

/--
info: def Cryptix.CertiAkita.V7.Schedule.lj : V7.Schedule → ℝ :=
fun s => (s.theta - (1 / 2) ^ s.lb) / (s.theta ^ 2 - (1 / 2) ^ s.lb)
-/
#guard_msgs (whitespace := lax) in
#print V7.Schedule.lj

/--
info: def Cryptix.CertiAkita.V7.Schedule.ceiling : V7.Schedule → ℕ → ℝ :=
fun s h => ↑s.price * 2 ^ h
-/
#guard_msgs (whitespace := lax) in
#print V7.Schedule.ceiling

/--
info: def Cryptix.CertiAkita.V7.Schedule.Coeff : V7.Schedule → Prop :=
fun s =>
  ∀ (n d : ℕ),
    256 ≤ d → n = 2 ^ s.lb * d → Cryptix.CertiFRI.CurveListCAProof.curveListCoeff n d ⌈s.theta * ↑n⌉₊ ≤ s.price * n
-/
#guard_msgs (whitespace := lax) in
#print V7.Schedule.Coeff

/--
info: def Cryptix.CertiAkita.V7.doomed : V7.Schedule →
  V7.System5 →
    V7.Variant5 →
      Cryptix.CertiFRI.Exec.Stark.Bounds →
        {fslots slots width : ℕ} →
          (i : ℕ) → Cryptix.CertiFRI.Oracle.Transcript V7.Msg (fun x => V7.Coins fslots slots width) i → Prop :=
fun s sys v b {fslots slots width} i t =>
  Cryptix.CertiFRI.Exec.Stark.sdoomedPinnedL Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys v s.theta b
    (Cryptix.CertiFRI.Exec.Stark.pinPcsMulti Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys s.theta)
    (Cryptix.CertiFRI.P3.GoldilocksExt5.transcriptMsgs t) (Cryptix.CertiFRI.P3.GoldilocksExt5.transcriptChals t)
-/
#guard_msgs (whitespace := lax) in
#print V7.doomed

/--
info: def Cryptix.CertiAkita.V7.RoundBudget : V7.System5 → Cryptix.CertiFRI.Exec.Stark.Bounds → Prop :=
fun sys b =>
  ∀ (i : ℕ),
    Cryptix.CertiFRI.Exec.Stark.roundErrP Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys b 10 V7.allowance i ≤
      V7.allowance
-/
#guard_msgs (whitespace := lax) in
#print V7.RoundBudget

/--
info: structure Cryptix.CertiAkita.V7.Recording.Reader (X Y : Type) (fslots slots width : ℕ) : Type
number of parameters: 5
fields:
  Cryptix.CertiAkita.V7.Recording.Reader.key : X → Option ((i : ℕ) × V7.Recording.T fslots slots width i × V7.Msg)
  Cryptix.CertiAkita.V7.Recording.Reader.answer : X → Y → Option (V7.Coins fslots slots width)
constructor:
  Cryptix.CertiAkita.V7.Recording.Reader.mk {X Y : Type} {fslots slots width : ℕ}
    (key : X → Option ((i : ℕ) × V7.Recording.T fslots slots width i × V7.Msg))
    (answer : X → Y → Option (V7.Coins fslots slots width)) : V7.Recording.Reader X Y fslots slots width
-/
#guard_msgs (whitespace := lax) in
#print V7.Recording.Reader

/--
info: def Cryptix.CertiAkita.V7.Recording.Fair : {X Y : Type} →
  {fslots slots width : ℕ} → V7.Recording.Reader X Y fslots slots width → [Fintype Y] → Prop :=
fun {X Y} {fslots slots width} d [Fintype Y] =>
  ∀ (x : X) (P : V7.Coins fslots slots width → Prop) (e : ℝ),
    Cryptix.CertiFRI.Oracle.FractionLE P e →
      Cryptix.CertiFRI.Oracle.FractionLE (fun y => ∃ c, d.answer x y = some c ∧ P c) e
-/
#guard_msgs (whitespace := lax) in
#print V7.Recording.Fair

/--
info: def Cryptix.CertiAkita.V7.Recording.mark : {X Y : Type} →
  {fslots slots width : ℕ} →
    V7.Recording.Reader X Y fslots slots width →
      V7.Schedule → V7.System5 → V7.Variant5 → Cryptix.CertiFRI.Exec.Stark.Bounds → ℕ → X → Y → Prop :=
fun {X Y} {fslots slots width} d s sys variant b r x y =>
  ∃ i t m c,
    d.key x = some ⟨i, (t, m)⟩ ∧
      d.answer x y = some c ∧
        i < r ∧
          V7.doomed s sys variant b i t ∧
            ¬V7.doomed s sys variant b (i + 1) (Cryptix.CertiFRI.Oracle.Transcript.snoc t m c)
-/
#guard_msgs (whitespace := lax) in
#print V7.Recording.mark

/--
info: def Cryptix.CertiAkita.V7.Recording.escape : {X Y W α : Type} →
  {fslots slots width : ℕ} →
    V7.Recording.Reader X Y fslots slots width →
      V7.Schedule →
        V7.System5 →
          V7.Variant5 →
            Cryptix.CertiFRI.Exec.Stark.Bounds →
              ℕ → (W → Cryptix.CertiFRI.Oracle.OracleComp (fun x => Y) α) → W → (X → Y) → Prop :=
fun {X Y W α} {fslots slots width} d s sys variant b r verifier w H =>
  ∃ i ≤ r, ∃ t, V7.Recording.Recorded d (OracleReplay.trace H (verifier w)) t ∧ ¬V7.doomed s sys variant b i t
-/
#guard_msgs (whitespace := lax) in
#print V7.Recording.escape

/--
info: def Cryptix.CertiAkita.V7.Profile.capped : V7.Profile.Key →
  Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64 :=
fun sys => V7Degree.reduce sys (V7.Profile.schedule sys).maximum
-/
#guard_msgs (whitespace := lax) in
#print V7.Profile.capped

/--
info: def Cryptix.CertiAkita.V7.Profile.prepared : V7.Profile.Key → Cryptix.CertiFRI.Stark.BatchBounds → Bool :=
fun sys bounds =>
  Cryptix.CertiWHIR.Hop3Air.meetsCdhz25FloorHop3 0 sys.fri &&
      decide ((V7.Profile.schedule sys).maximum ≤ sys.maxLogDegree) &&
    V7.Budget.check (V7.Profile.capped sys) bounds
-/
#guard_msgs (whitespace := lax) in
#print V7.Profile.prepared

/--
info: def Cryptix.CertiAkita.V7.Profile.covered : V7.Profile.Key →
  Cryptix.CertiFRI.Stark.BatchBounds → V7.Profile.Body → Bool :=
fun sys bounds pb =>
  Cryptix.CertiFRI.Stark.Admissible.batchCoveredOk bounds pb.batch &&
    Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk (V7.Profile.capped sys) bounds pb.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#print V7.Profile.covered

/--
info: def Cryptix.CertiAkita.V7.Profile.within : V7.Profile.Key →
  Cryptix.CertiFRI.Stark.BatchBounds → V7.Profile.Body → Bool :=
fun sys bounds pb =>
  V7.Profile.prepared sys bounds && V7.Profile.covered sys bounds pb &&
    decide (V7Degree.effective sys pb ≤ (V7.Profile.schedule sys).maximum)
-/
#guard_msgs (whitespace := lax) in
#print V7.Profile.within

/--
info: def Cryptix.CertiAkita.V7.Profile.verify : V7.Profile.Key →
  Cryptix.CertiFRI.Stark.BatchBounds →
    Cryptix.CertiFRI.P3.Digest64 → Array (Array Cryptix.CertiFRI.P3.Goldilocks) → V7.Profile.Body → Bool :=
fun sys bounds vk claims pb =>
  V7.Profile.prepared sys bounds && pb.batch.preamble.headers.size == 1 && V7.Profile.covered sys bounds pb &&
      decide (Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb = claims) &&
    Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core (V7.Profile.capped sys) vk
      (Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64 claims) pb
-/
#guard_msgs (whitespace := lax) in
#print V7.Profile.verify

/--
info: def Cryptix.CertiAkita.V7.Profile.Charge : V7.Profile.Key → Cryptix.CertiFRI.Stark.BatchBounds → Prop :=
fun sys b =>
  ∀ (X Y W α : Type) [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y] [DecidableEq Y] [Nonempty Y]
    [inst_5 : Fintype W] (fslots slots width : ℕ) (d : V7.Recording.Reader X Y fslots slots width)
    (variant : V7.Variant5) (r : ℕ) (verifier : W → Cryptix.CertiFRI.Oracle.OracleComp (fun x => Y) α)
    (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (_x₀ : X) (y₀ : Y) (Q Nv : ℕ),
    V7.Recording.Fair d →
      32 ≤ fslots →
        sys.fri.numQueries + 1 ≤ slots →
          32 ≤ width →
            (∀ (u : Y), (op u) y₀ = u) →
              (∀ (z : W), (verifier z).QueryBound Nv) →
                2 ^ 512 ≤ Fintype.card Y →
                  Qrom.probability A op Q
                      (V7.Recording.escape d (V7.Profile.schedule sys) (V7.Profile.capped sys) variant b.toBounds r
                        verifier) ≤
                    97 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#print V7.Profile.Charge

/--
info: structure Cryptix.CertiAkita.V7.Profile.Receipt (sys : V7.Profile.Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (claims : Array (Array Cryptix.CertiFRI.P3.Goldilocks)) (pb : V7.Profile.Body) :
  Prop
number of parameters: 5
fields:
  Cryptix.CertiAkita.V7.Profile.Receipt.key : V7.Profile.prepared sys b = true
  Cryptix.CertiAkita.V7.Profile.Receipt.one : pb.batch.preamble.headers.size = 1
  Cryptix.CertiAkita.V7.Profile.Receipt.values : Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb = claims
  Cryptix.CertiAkita.V7.Profile.Receipt.body : Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core sys vk
        (Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64 claims) pb =
      true
  Cryptix.CertiAkita.V7.Profile.Receipt.degree : V7Degree.effective sys pb ≤ (V7.Profile.schedule sys).maximum
  Cryptix.CertiAkita.V7.Profile.Receipt.height : Cryptix.CertiFRI.Stark.Admissible.heightOk (V7.Profile.capped sys) =
      true
  Cryptix.CertiAkita.V7.Profile.Receipt.preamble : Cryptix.CertiFRI.Stark.Admissible.batchCoveredOk b pb.batch = true
  Cryptix.CertiAkita.V7.Profile.Receipt.rows : Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk (V7.Profile.capped sys) b
        pb.batch.preamble =
      true
  Cryptix.CertiAkita.V7.Profile.Receipt.limits : V7.Budget.Valid (V7.Profile.capped sys) b.toBounds
  Cryptix.CertiAkita.V7.Profile.Receipt.rounds : V7.RoundBudget (V7.Profile.capped sys) b.toBounds
  Cryptix.CertiAkita.V7.Profile.Receipt.experiment : V7.Profile.Charge sys b
constructor:
  Cryptix.CertiAkita.V7.Profile.Receipt.mk {sys : V7.Profile.Key} {b : Cryptix.CertiFRI.Stark.BatchBounds}
    {vk : Cryptix.CertiFRI.P3.Digest64} {claims : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {pb : V7.Profile.Body}
    (key : V7.Profile.prepared sys b = true) (one : pb.batch.preamble.headers.size = 1)
    (values : Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb = claims)
    (body :
      Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core sys vk (Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64 claims) pb = true)
    (degree : V7Degree.effective sys pb ≤ (V7.Profile.schedule sys).maximum)
    (height : Cryptix.CertiFRI.Stark.Admissible.heightOk (V7.Profile.capped sys) = true)
    (preamble : Cryptix.CertiFRI.Stark.Admissible.batchCoveredOk b pb.batch = true)
    (rows : Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk (V7.Profile.capped sys) b pb.batch.preamble = true)
    (limits : V7.Budget.Valid (V7.Profile.capped sys) b.toBounds)
    (rounds : V7.RoundBudget (V7.Profile.capped sys) b.toBounds) (experiment : V7.Profile.Charge sys b) :
    V7.Profile.Receipt sys b vk claims pb
-/
#guard_msgs (whitespace := lax) in
#print V7.Profile.Receipt

/--
info: V7.Schedule.admits_iff : ∀ (p : Cryptix.CertiFRI.FriParams),
  Cryptix.CertiWHIR.Hop3Air.meetsCdhz25FloorHop3 0 p = true ↔ (V7.Schedule.select p).Admits p
-/
#guard_msgs (whitespace := lax) in
#check @V7.Schedule.admits_iff

/--
info: @V7.Schedule.Admits.excludes130 : ∀ {p : Cryptix.CertiFRI.FriParams} {s : V7.Schedule}, s.Admits p → p.numQueries ≠ 130
-/
#guard_msgs (whitespace := lax) in
#check @V7.Schedule.Admits.excludes130

/--
info: @V7.Schedule.obsolete : ∀ {s : V7.Schedule} {p : Cryptix.CertiFRI.FriParams},
  s.Admits p → p ≠ Cryptix.CertiFRI.P3.GoldilocksExt5.v7Ep1FriParams
-/
#guard_msgs (whitespace := lax) in
#check @V7.Schedule.obsolete

/--
info: V7.Schedule.query_floor : ∀ (s : V7.Schedule), s.theta ^ s.minimum / 2 ^ 28 ≤ V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @V7.Schedule.query_floor

/--
info: @V7.Schedule.Admits.query : ∀ {s : V7.Schedule} {p : Cryptix.CertiFRI.FriParams},
  s.Admits p → s.theta ^ p.numQueries / 2 ^ p.queryPowBits ≤ V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @V7.Schedule.Admits.query

/--
info: V7.Schedule.capacity : ∀ (s : V7.Schedule) (h k : ℕ),
  h ≤ s.height → k ≤ 32 → (s.ceiling h + s.loss h + 1) * 2 ^ k ≤ ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#check @V7.Schedule.capacity

/--
info: V7.Schedule.alpha : ∀ (s : V7.Schedule) (h k : ℕ),
  h ≤ s.height →
    k ≤ 32 → ↑k * (s.ceiling h + 2 * s.loss h) / ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model) ≤ V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @V7.Schedule.alpha

/--
info: V7.Schedule.beta : ∀ (s : V7.Schedule),
  ∀ h ≤ s.height, (s.ceiling h + s.loss h) / ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model) ≤ V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @V7.Schedule.beta

/--
info: V7.Schedule.coefficient : ∀ (s : V7.Schedule), s.Coeff
-/
#guard_msgs (whitespace := lax) in
#check @V7.Schedule.coefficient

/--
info: @V7.Schedule.batch : ∀ {s : V7.Schedule} {p : Cryptix.CertiFRI.FriParams} {arities : List ℕ} {H : ℕ},
  s.Admits p →
    arities.sum + p.logFinalHeight = H →
      s.Coeff →
        ∀ j ≤ arities.length,
          ↑(Cryptix.CertiFRI.CurveListCAProof.curveListThreshold (2 ^ (H - Cryptix.CertiFRI.Fri.cumLogArity arities j))
                (2 ^ (arities.sum - Cryptix.CertiFRI.Fri.cumLogArity arities j) * 2 ^ p.logFinalPolyLen)
                ⌈s.theta * 2 ^ (H - Cryptix.CertiFRI.Fri.cumLogArity arities j)⌉₊ 2) ≤
            s.ceiling H
-/
#guard_msgs (whitespace := lax) in
#check @V7.Schedule.batch

/--
info: @V7.Schedule.fold : ∀ {s : V7.Schedule} {p : Cryptix.CertiFRI.FriParams} {arities : List ℕ} {H : ℕ},
  s.Admits p →
    arities.sum + p.logFinalHeight = H →
      s.Coeff →
        ∀ i < arities.length,
          ↑(Cryptix.CertiFRI.CurveListCAProof.curveListThreshold
                (2 ^ (H - Cryptix.CertiFRI.Fri.cumLogArity arities (i + 1)))
                (2 ^ (arities.sum - Cryptix.CertiFRI.Fri.cumLogArity arities (i + 1)) * 2 ^ p.logFinalPolyLen)
                ⌈s.theta * 2 ^ (H - Cryptix.CertiFRI.Fri.cumLogArity arities (i + 1))⌉₊ (2 ^ arities.getD i 1 + 1)) ≤
            s.ceiling H
-/
#guard_msgs (whitespace := lax) in
#check @V7.Schedule.fold

/--
info: @V7.Schedule.pcs : ∀ {s : V7.Schedule} {p : Cryptix.CertiFRI.FriParams},
  s.Admits p →
    ∀ (shape : Cryptix.CertiFRI.Fri.ClaimShape) (arities : List ℕ)
      (height : Cryptix.CertiFRI.Fri.logMaxHeight p.logBlowup shape ≤ s.height) (pos : ∀ a ∈ arities, 0 < a)
      (full : arities.sum + p.logFinalHeight = Cryptix.CertiFRI.Fri.logMaxHeight p.logBlowup shape),
      Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxWidth shape) +
            Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight p.logBlowup shape) ≤
          32 →
        have wf := Cryptix.CertiFRI.P3.goldilocksExt5_wellFormed p shape (LE.le.trans height (V7.Schedule.height_le s));
        have le := Decidable.byContradiction fun a => V7.Schedule.pcs._proof_1 shape arities full a;
        have m :=
          Cryptix.CertiFRI.Exec.modelParamsMulti Cryptix.CertiFRI.P3.goldilocksExt5_fieldModel p shape arities wf pos
            le;
        Cryptix.CertiFRI.Oracle.RbrSound (m.rounds + 2)
          (Cryptix.CertiFRI.PcsRbr.grindDoomed (Cryptix.CertiFRI.Exec.powBitsMulti p arities)
            (Cryptix.CertiFRI.PcsRbr.doomedTensorMulti m.ldt m.shift
              (Cryptix.CertiFRI.Exec.tensorCoordMulti p shape arities) s.theta m.queries))
          fun x => V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @V7.Schedule.pcs

/--
info: @V7.pinned : ∀ {s : V7.Schedule}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64},
  s.Admits sys.fri →
    sys.maxLogDegree ≤ s.maximum →
      ∀ (hcap : 0 < sys.fri.maxLogArity)
        (v :
          Cryptix.CertiFRI.Exec.Stark.ShardView Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
            Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model)
        (hs : Cryptix.CertiFRI.Exec.Stark.SupportedP Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys v),
        Cryptix.CertiFRI.Oracle.RbrSound ((hs.paramsMulti hcap).rounds + 2)
          (Cryptix.CertiFRI.PcsRbr.grindDoomed
            (Cryptix.CertiFRI.Exec.powBitsMulti sys.fri
              (Cryptix.CertiFRI.Fri.scheduleOfShape sys.fri
                (Cryptix.CertiFRI.Exec.Stark.ShardView.pshape Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys v)))
            (Cryptix.CertiFRI.PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
              (Cryptix.CertiFRI.Exec.Stark.pinTensorCoordMulti Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys hs
                hcap)
              s.theta (hs.paramsMulti hcap).queries))
          fun x => V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @V7.pinned

/--
info: @V7.step : ∀ {s : V7.Schedule}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64},
  s.Admits sys.fri →
    sys.maxLogDegree ≤ s.maximum →
      ∀ {fslots slots width : ℕ},
        32 ≤ fslots →
          sys.fri.numQueries + 1 ≤ slots →
            32 ≤ width →
              Cryptix.CertiFRI.Exec.Stark.PinPcsStep
                (Cryptix.CertiFRI.Exec.Stark.pinPcsMulti Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys s.theta)
                V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @V7.step

/--
info: @V7.batch : ∀ {s : V7.Schedule} {sys : V7.System5} {b : Cryptix.CertiFRI.Exec.Stark.Bounds} {fslots slots width : ℕ},
  s.Admits sys.fri →
    sys.maxLogDegree ≤ s.maximum →
      V7.RoundBudget sys b →
        32 ≤ fslots →
          sys.fri.numQueries + 1 ≤ slots →
            32 ≤ width →
              ∀ (v : V7.Variant5) (r : ℕ),
                Cryptix.CertiFRI.Oracle.RbrSound r (V7.doomed s sys v b) fun x => V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @V7.batch

/--
info: @V7.Recording.recorded_bound : ∀ {X Y W α : Type} {fslots slots width : ℕ}
  (d : V7.Recording.Reader X Y fslots slots width) (s : V7.Schedule) (sys : V7.System5) (variant : V7.Variant5)
  (b : Cryptix.CertiFRI.Exec.Stark.Bounds) (r : ℕ) [inst : Fintype Y],
  V7.Recording.Fair d →
    s.Admits sys.fri →
      sys.maxLogDegree ≤ s.maximum →
        V7.RoundBudget sys b →
          32 ≤ fslots →
            sys.fri.numQueries + 1 ≤ slots →
              32 ≤ width →
                ∀ (verifier : W → Cryptix.CertiFRI.Oracle.OracleComp (fun x => Y) α) [inst_1 : Fintype X]
                  [inst_2 : DecidableEq X] [DecidableEq Y] [Nonempty Y] [inst_5 : Fintype W] (A : Qrom.Prover X Y W)
                  (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y),
                  (∀ (u : Y), (op u) y₀ = u) →
                    ∀ (Q Nv : ℕ),
                      (∀ (z : W), (verifier z).QueryBound Nv) →
                        Qrom.probability A op Q (V7.Recording.escape d s sys variant b r verifier) ≤
                          16 * ↑(Q + 1 + Nv) ^ 2 * V7.allowance + 2 * ↑Nv / ↑(Fintype.card Y)
-/
#guard_msgs (whitespace := lax) in
#check @V7.Recording.recorded_bound

/--
info: @V7.Recording.checked : ∀ {X Y W α : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y]
  [DecidableEq Y] [Nonempty Y] [inst_5 : Fintype W] {fslots slots width : ℕ} {s : V7.Schedule} {sys : V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds},
  s.Admits sys.fri →
    sys.maxLogDegree ≤ s.maximum →
      V7.Budget.check sys b = true →
        ∀ (d : V7.Recording.Reader X Y fslots slots width),
          V7.Recording.Fair d →
            32 ≤ fslots →
              sys.fri.numQueries + 1 ≤ slots →
                32 ≤ width →
                  ∀ (variant : V7.Variant5) (r : ℕ) (verifier : W → Cryptix.CertiFRI.Oracle.OracleComp (fun x => Y) α)
                    (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y),
                    (∀ (u : Y), (op u) y₀ = u) →
                      ∀ (Q Nv : ℕ),
                        (∀ (z : W), (verifier z).QueryBound Nv) →
                          2 ^ 512 ≤ Fintype.card Y →
                            Qrom.probability A op Q (V7.Recording.escape d s sys variant b.toBounds r verifier) ≤
                              97 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @V7.Recording.checked

/--
info: @V7.Recording.residual : ∀ {X Y W α : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y]
  [DecidableEq Y] [Nonempty Y] [inst_5 : Fintype W] {fslots slots width : ℕ} {s : V7.Schedule} {sys : V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds},
  s.Admits sys.fri →
    sys.maxLogDegree ≤ s.maximum →
      V7.Budget.check sys b = true →
        ∀ (d : V7.Recording.Reader X Y fslots slots width),
          V7.Recording.Fair d →
            32 ≤ fslots →
              sys.fri.numQueries + 1 ≤ slots →
                32 ≤ width →
                  ∀ (variant : V7.Variant5) (r : ℕ) (verifier : W → Cryptix.CertiFRI.Oracle.OracleComp (fun x => Y) α)
                    (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y),
                    (∀ (u : Y), (op u) y₀ = u) →
                      ∀ (Q Nv : ℕ),
                        (∀ (z : W), (verifier z).QueryBound Nv) →
                          2 ^ 512 ≤ Fintype.card Y →
                            ∀ (failure : W → (X → Y) → Prop),
                              have event := V7.Recording.escape d s sys variant b.toBounds r verifier;
                              Qrom.probability A op Q failure ≤
                                (Qrom.probability A op Q fun z H => failure z H ∧ ¬event z H) +
                                  97 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @V7.Recording.residual

/--
info: V7.Profile.charge : ∀ (sys : V7.Profile.Key) (b : Cryptix.CertiFRI.Stark.BatchBounds),
  V7.Profile.prepared sys b = true → V7.Profile.Charge sys b
-/
#guard_msgs (whitespace := lax) in
#check @V7.Profile.charge

/--
info: V7.Profile.receipt_iff : ∀ (sys : V7.Profile.Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  {vk : Cryptix.CertiFRI.P3.Digest64} {claims : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {pb : V7.Profile.Body},
  V7.Profile.verify sys b vk claims pb = true ↔ V7.Profile.Receipt sys b vk claims pb
-/
#guard_msgs (whitespace := lax) in
#check @V7.Profile.receipt_iff

/--
info: 'Cryptix.CertiAkita.V7.Schedule.admits_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Schedule.admits_iff

/--
info: 'Cryptix.CertiAkita.V7.Schedule.Admits.excludes130' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Schedule.Admits.excludes130

/--
info: 'Cryptix.CertiAkita.V7.Schedule.obsolete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Schedule.obsolete

/--
info: 'Cryptix.CertiAkita.V7.Schedule.query_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Schedule.query_floor

/--
info: 'Cryptix.CertiAkita.V7.Schedule.Admits.query' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Schedule.Admits.query

/--
info: 'Cryptix.CertiAkita.V7.Schedule.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Schedule.capacity

/--
info: 'Cryptix.CertiAkita.V7.Schedule.alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Schedule.alpha

/--
info: 'Cryptix.CertiAkita.V7.Schedule.beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Schedule.beta

/--
info: 'Cryptix.CertiAkita.V7.Schedule.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Schedule.coefficient

/--
info: 'Cryptix.CertiAkita.V7.Schedule.batch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Schedule.batch

/--
info: 'Cryptix.CertiAkita.V7.Schedule.fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Schedule.fold

/--
info: 'Cryptix.CertiAkita.V7.Schedule.pcs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Schedule.pcs

/--
info: 'Cryptix.CertiAkita.V7.pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.pinned

/--
info: 'Cryptix.CertiAkita.V7.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.step

/--
info: 'Cryptix.CertiAkita.V7.batch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.batch

/--
info: 'Cryptix.CertiAkita.V7.Recording.recorded_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Recording.recorded_bound

/--
info: 'Cryptix.CertiAkita.V7.Recording.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Recording.checked

/--
info: 'Cryptix.CertiAkita.V7.Recording.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Recording.residual

/--
info: 'Cryptix.CertiAkita.V7.Profile.charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Profile.charge

/--
info: 'Cryptix.CertiAkita.V7.Profile.receipt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Profile.receipt_iff
