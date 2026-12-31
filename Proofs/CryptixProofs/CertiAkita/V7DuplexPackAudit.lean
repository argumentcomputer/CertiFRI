import CryptixProofs.CertiAkita.V7DuplexReplay

/-!
# Consecutive v7 squeeze, output and simulation locks

These locks distinguish concrete deterministic replay from the
quantitative theorem for independent banks, which charges two oracle
calls per original query and retains the full verifier allowance.
-/

open Cryptix.CertiAkita.V7Duplex

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.unused : (m n : ℕ) →
  Cryptix.CertiAkita.V7Sample.Tape (m + n) ≃ Cryptix.CertiAkita.V7Sample.Tape n × Cryptix.CertiAkita.V7Sample.Tape m :=
fun m n =>
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl UInt64)).trans
    ((Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) UInt64).trans (Equiv.prodComm (Fin m → UInt64) (Fin n → UInt64)))
-/
#guard_msgs (whitespace := lax) in
#print Pack.unused

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.cut : {α : Type} →
  (m n : ℕ) →
    Cryptix.CertiFRI.P3.HonestRunOracle.Rd α →
      Cryptix.CertiAkita.V7Sample.Tape (m + n) ≃
        Cryptix.CertiAkita.V7Sample.Tape n × Cryptix.CertiAkita.V7Sample.Tape m :=
fun {α} m x x_1 =>
  Nat.brecOn (motive := fun x =>
    Cryptix.CertiFRI.P3.HonestRunOracle.Rd α →
      Cryptix.CertiAkita.V7Sample.Tape (m + x) ≃
        Cryptix.CertiAkita.V7Sample.Tape x × Cryptix.CertiAkita.V7Sample.Tape m)
    x (Pack.cut._f m) x_1
-/
#guard_msgs (whitespace := lax) in
#print Pack.cut

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.resize : {n m : ℕ} →
  n = m → Cryptix.CertiAkita.V7Sample.Tape n ≃ Cryptix.CertiAkita.V7Sample.Tape m :=
fun {n m} h => (finCongr h).arrowCongr (Equiv.refl UInt64)
-/
#guard_msgs (whitespace := lax) in
#print Pack.resize

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.collect : (m N : ℕ) →
  ℕ → Cryptix.CertiAkita.V7Sample.Tape (m + 320 * N) ≃ Pack.Output m N :=
fun m x x_1 =>
  Nat.brecOn (motive := fun x => ℕ → Cryptix.CertiAkita.V7Sample.Tape (m + 320 * x) ≃ Pack.Output m x) x
    (Pack.collect._f m) x_1
-/
#guard_msgs (whitespace := lax) in
#print Pack.collect

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.readout : (m N : ℕ) → ℕ → State → Pack.Output m N :=
fun m N n c => (Pack.collect m N n) (Cryptix.CertiAkita.V7Sample.stream (m + 320 * N) c.inner)
-/
#guard_msgs (whitespace := lax) in
#print Pack.readout

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.separate : (p : Cryptix.CertiFRI.FriParams) →
  Cryptix.CertiAkita.V7.Pool.Blocks p ≃
    Cryptix.CertiFRI.P3.Digest64 × Cryptix.CertiAkita.V7Sample.Blocks (Pack.tailSize p) :=
fun p => (Fin.consEquiv fun x => Cryptix.CertiFRI.P3.Digest64).symm
-/
#guard_msgs (whitespace := lax) in
#print Pack.separate

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.reorder : (p : Cryptix.CertiFRI.FriParams) →
  ℕ → Equiv.Perm (Cryptix.CertiAkita.V7Sample.Blocks (Pack.tailSize p)) :=
fun p n =>
  (Cryptix.CertiAkita.V7Sample.unpack (Pack.tailSize p)).trans
    ((Pack.resize ⋯).trans
      ((Pack.collect (Pack.bitCount p) 32 n).trans
        (((Equiv.piCongrRight fun x => (Cryptix.CertiAkita.V7Sample.unpack 40).symm).prodCongr
              (Equiv.refl (Cryptix.CertiAkita.V7Sample.Tape (Pack.bitCount p)))).trans
          (Cryptix.CertiAkita.V7.Tape.split (Cryptix.CertiAkita.V7.Tape.groups p)).symm)))
-/
#guard_msgs (whitespace := lax) in
#print Pack.reorder

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.repack : (p : Cryptix.CertiFRI.FriParams) →
  ℕ → Equiv.Perm (Cryptix.CertiAkita.V7.Pool.Blocks p) :=
fun p n =>
  (Pack.separate p).trans
    (((Equiv.refl Cryptix.CertiFRI.P3.Digest64).prodCongr (Pack.reorder p n)).trans (Pack.separate p).symm)
-/
#guard_msgs (whitespace := lax) in
#print Pack.repack

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.actual : (p : Cryptix.CertiFRI.FriParams) →
  Cryptix.CertiFRI.P3.Digest64 → State → Cryptix.CertiAkita.V7.Pool.Blocks p :=
fun p d c => (Pack.separate p).symm (d, Cryptix.CertiAkita.V7Sample.physical (Pack.tailSize p) c.inner)
-/
#guard_msgs (whitespace := lax) in
#print Pack.actual

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.bank : (p : Cryptix.CertiFRI.FriParams) →
  ℕ → Cryptix.CertiFRI.P3.Digest64 → State → Cryptix.CertiAkita.V7.Pool.Blocks p :=
fun p n d c => (Pack.repack p n) (Pack.actual p d c)
-/
#guard_msgs (whitespace := lax) in
#print Pack.bank

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.coins : (p : Cryptix.CertiFRI.FriParams) →
  ℕ → Cryptix.CertiFRI.P3.Digest64 → State → Answer (p.numQueries + 1) :=
fun p n d c => (Cryptix.CertiAkita.V7.Pool.raw p (Pack.bank p n d c)).2
-/
#guard_msgs (whitespace := lax) in
#print Pack.coins

/--
info: def Cryptix.CertiAkita.V7Duplex.Recode.control : {X Y W : Type} →
  (X → Equiv.Perm Y) → (Y → Equiv.Perm Y) → Equiv.Perm (Recode.State X Y W) :=
fun {X Y W} e op =>
  { toFun := fun s => (s.1, s.2.1, (op ((Equiv.symm (e s.1)) s.2.1)) s.2.2.1, s.2.2.2),
    invFun := fun s => (s.1, s.2.1, (Equiv.symm (op ((Equiv.symm (e s.1)) s.2.1))) s.2.2.1, s.2.2.2), left_inv := ⋯,
    right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print Recode.control

/--
info: def Cryptix.CertiAkita.V7Duplex.Recode.ask : {Y : Type} → Y → [DecidableEq Y] → Y → Equiv.Perm Y :=
fun {Y} blank [DecidableEq Y] u => Equiv.swap blank u
-/
#guard_msgs (whitespace := lax) in
#print Recode.ask

/--
info: def Cryptix.CertiAkita.V7Duplex.Recode.simulator : {X Y W : Type} →
  (X → Equiv.Perm Y) →
    (Y → Equiv.Perm Y) →
      Y →
        [inst : Fintype X] →
          [inst_1 : Fintype Y] →
            [inst_2 : Fintype W] →
              [DecidableEq Y] → Cryptix.CertiAkita.Qrom.Prover X Y W → Cryptix.CertiAkita.Qrom.Prover X Y (Y × W) :=
fun {X Y W} e op blank [Fintype X] [Fintype Y] [Fintype W] [DecidableEq Y] A =>
  { init := Recode.clean blank A.init, norm := ⋯,
    step := fun j =>
      if j % 2 = 0 then Recode.liftStep (A.step (j / 2)) else Cryptix.CertiFRI.Qrom.permUnitary (Recode.control e op),
    unitary := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print Recode.simulator

/--
info: def Cryptix.CertiAkita.V7Duplex.Recode.tables : {X Y : Type} → (X → Equiv.Perm Y) → (X → Y) ≃ (X → Y) :=
fun {X Y} e => Equiv.piCongrRight e
-/
#guard_msgs (whitespace := lax) in
#print Recode.tables

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.padded : (p : Cryptix.CertiFRI.FriParams) →
  ℕ → Equiv.Perm (Cryptix.CertiAkita.V7.Pool.Bank p) :=
fun p n =>
  have e :=
    Equiv.arrowProdEquivProdArrow (Fin (Cryptix.CertiAkita.V7.Pool.length p)) (fun x => Cryptix.CertiFRI.P3.Digest64)
      fun x => Cryptix.CertiFRI.P3.Fp5Model;
  e.trans
    ((Equiv.prodCongr (Pack.repack p n)
          (Equiv.refl (Fin (Cryptix.CertiAkita.V7.Pool.length p) → Cryptix.CertiFRI.P3.Fp5Model))).trans
      e.symm)
-/
#guard_msgs (whitespace := lax) in
#print Pack.padded

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.blocks : {sys : Cryptix.CertiAkita.V7.System5} →
  {b : Cryptix.CertiFRI.Stark.BatchBounds} →
    (Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ) →
      (Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64) →
        Cryptix.CertiAkita.V7.Sponge.X sys b →
          Cryptix.CertiFRI.P3.Digest64 × Cryptix.CertiAkita.V7.Coins 32 (sys.fri.numQueries + 1) 32 :=
fun {sys} {b} counts H x =>
  Cryptix.CertiAkita.V7.Pool.raw sys.fri ((Pack.repack sys.fri (counts x)) (Function.curry H x))
-/
#guard_msgs (whitespace := lax) in
#print Pack.blocks

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.last : {slots : ℕ} →
  Sponge slots → ℕ → Cryptix.CertiFRI.P3.Digest64 → List Pack.Chunk → Pack.Address :=
fun {slots} f x x_1 x_2 =>
  List.brecOn (motive := fun x => ℕ → Cryptix.CertiFRI.P3.Digest64 → Pack.Address) x_2 (Pack.last._f f) x x_1
-/
#guard_msgs (whitespace := lax) in
#print Pack.last

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.address : {slots : ℕ} →
  Cryptix.CertiFRI.P3.Digest64 → Sponge slots → Typed → Pack.Address :=
fun {slots} init f s =>
  have prev := Cryptix.CertiFRI.Exec.Stark.spongeRunMsgs f init (List.map s.hist (List.range s.round));
  Pack.last f prev.1 prev.2 (Cryptix.CertiFRI.Exec.Stark.splitToSponge s.cur)
-/
#guard_msgs (whitespace := lax) in
#print Pack.address

/--
info: @[reducible] def Cryptix.CertiAkita.V7Duplex.Pack.source : {sys : Cryptix.CertiAkita.V7.System5} →
  {b : Cryptix.CertiFRI.Stark.BatchBounds} →
    (Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ) →
      (Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64) →
        (q :
            Cryptix.CertiFRI.Oracle.SpongeQuery
              (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64)
              Cryptix.CertiFRI.P3.Digest64
              (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64)) →
          Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
            Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model 32 (sys.fri.numQueries + 1) 32 q :=
fun {sys} {b} counts H => Cryptix.CertiAkita.V7.Sponge.oracle sys b (Pack.blocks counts H)
-/
#guard_msgs (whitespace := lax) in
#print Pack.source

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.request : Cryptix.CertiFRI.P3.Digest64 →
  {sys : Cryptix.CertiAkita.V7.System5} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      (Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ) →
        (Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64) →
          Typed →
            Option
              (Cryptix.CertiFRI.Qrom.BoundedSpongeQuery Cryptix.CertiFRI.P3.Goldilocks
                Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model
                (Cryptix.CertiAkita.V7.Sponge.steps b) (Cryptix.CertiAkita.V7.Sponge.chunks sys b)
                (Cryptix.CertiAkita.V7.Sponge.rows sys)) :=
fun init {sys} {b} counts H s =>
  have a := Pack.address init (Pack.source counts H) s;
  Cryptix.CertiAkita.V7.Sponge.encode sys b (Cryptix.CertiFRI.Oracle.SpongeQuery.chal a.1 a.2.1 a.2.2)
-/
#guard_msgs (whitespace := lax) in
#print Pack.request

/--
info: structure Cryptix.CertiAkita.V7Duplex.Pack.Linked (init : Cryptix.CertiFRI.P3.Digest64)
  {sys : Cryptix.CertiAkita.V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  (counts : Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ)
  (H : Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64) (s : Typed) (c : State) (n : ℕ)
  (x : Cryptix.CertiAkita.V7.Sponge.X sys b) : Prop
number of parameters: 9
fields:
  Cryptix.CertiAkita.V7Duplex.Pack.Linked.hit : Pack.request init counts H s = some x
  Cryptix.CertiAkita.V7Duplex.Pack.Linked.count : counts x = n
  Cryptix.CertiAkita.V7Duplex.Pack.Linked.raw : ∀ (j : Fin (Pack.tailSize sys.fri)),
      H (x, j.succ) = Cryptix.CertiAkita.V7Sample.block c.inner.flushIfPending ↑j
constructor:
  Cryptix.CertiAkita.V7Duplex.Pack.Linked.mk {init : Cryptix.CertiFRI.P3.Digest64} {sys : Cryptix.CertiAkita.V7.System5}
    {b : Cryptix.CertiFRI.Stark.BatchBounds} {counts : Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ}
    {H : Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64} {s : Typed} {c : State} {n : ℕ}
    {x : Cryptix.CertiAkita.V7.Sponge.X sys b} (hit : Pack.request init counts H s = some x) (count : counts x = n)
    (raw :
      ∀ (j : Fin (Pack.tailSize sys.fri)),
        H (x, j.succ) = Cryptix.CertiAkita.V7Sample.block c.inner.flushIfPending ↑j) :
    Pack.Linked init counts H s c n x
-/
#guard_msgs (whitespace := lax) in
#print Pack.Linked

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.concrete : {sys : Cryptix.CertiAkita.V7.System5} →
  {b : Cryptix.CertiFRI.Stark.BatchBounds} →
    (Cryptix.CertiAkita.V7.Sponge.X sys b → Cryptix.CertiFRI.P3.V7.V7Challenger) →
      (Cryptix.CertiAkita.V7.Sponge.X sys b → Cryptix.CertiFRI.P3.Digest64) →
        Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64 :=
fun {sys} {b} state digest xi =>
  Fin.cases (digest xi.1) (fun j => Cryptix.CertiAkita.V7Sample.block (state xi.1) ↑j) xi.2
-/
#guard_msgs (whitespace := lax) in
#print Pack.concrete

/--
info: def Cryptix.CertiAkita.V7Duplex.Pack.rejected : {sys : Cryptix.CertiAkita.V7.System5} →
  {b : Cryptix.CertiFRI.Stark.BatchBounds} →
    (Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ) →
      (Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64) →
        Cryptix.CertiAkita.V7.Sponge.X sys b → Prop :=
fun {sys} {b} counts H x =>
  Cryptix.CertiAkita.V7.Pool.lost sys.fri ((Pack.repack sys.fri (counts x)) (Function.curry H x))
-/
#guard_msgs (whitespace := lax) in
#print Pack.rejected

/--
info: @Pack.cut_replay : ∀ {α : Type} {n : ℕ} (m : ℕ) {r : Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α)},
  Cryptix.CertiAkita.V7Sample.Within n r →
    ∀ {c c' : Cryptix.CertiFRI.P3.V7.V7Challenger} {a : Option α},
      Cryptix.CertiAkita.V7Sample.drive r c = some (c', a) →
        have p := (Pack.cut m n r) (Cryptix.CertiAkita.V7Sample.stream (m + n) c);
        Cryptix.CertiAkita.V7Sample.sample r p.1 = a ∧ p.2 = Cryptix.CertiAkita.V7Sample.stream m c'
-/
#guard_msgs (whitespace := lax) in
#check @Pack.cut_replay

/--
info: Pack.cut_ext : ∀ (m : ℕ) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  have p :=
    (Pack.cut m 320 (Cryptix.CertiAkita.V7Sample.extension 64)) (Cryptix.CertiAkita.V7Sample.stream (m + 320) c);
  Cryptix.CertiAkita.V7Sample.ext 64 p.1 = (Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 c).2 ∧
    p.2 = Cryptix.CertiAkita.V7Sample.stream m (Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 c).1
-/
#guard_msgs (whitespace := lax) in
#check @Pack.cut_ext

/--
info: Pack.field_read : ∀ (m N n : ℕ) (c : State) (i : Fin N),
  ↑i < n →
    (step c ↑i).ok = true →
      Option.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel
          (Cryptix.CertiAkita.V7Sample.ext 64 ((Pack.readout m N n c).1 i)) =
        field (step c ↑i)
-/
#guard_msgs (whitespace := lax) in
#check @Pack.field_read

/--
info: Pack.bit_read : ∀ (m N n : ℕ) (c : State),
  n ≤ N → (step c n).ok = true → (Pack.readout m N n c).2 = Cryptix.CertiAkita.V7Sample.stream m (step c n).inner
-/
#guard_msgs (whitespace := lax) in
#check @Pack.bit_read

/--
info: Pack.parts : ∀ (p : Cryptix.CertiFRI.FriParams) (n : ℕ) (ds : Cryptix.CertiAkita.V7.Pool.Blocks p),
  (Pack.separate p) ((Pack.repack p n) ds) = (ds 0, (Pack.reorder p n) ((Pack.separate p) ds).2)
-/
#guard_msgs (whitespace := lax) in
#check @Pack.parts

/--
info: Pack.digest : ∀ (p : Cryptix.CertiFRI.FriParams) (n : ℕ) (ds : Cryptix.CertiAkita.V7.Pool.Blocks p),
  (Cryptix.CertiAkita.V7.Pool.raw p ((Pack.repack p n) ds)).1 = ds 0
-/
#guard_msgs (whitespace := lax) in
#check @Pack.digest

/--
info: Pack.split : ∀ (p : Cryptix.CertiFRI.FriParams) (n : ℕ) {c : State} (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7Sample.Boundary c.inner →
    Cryptix.CertiAkita.V7.Pool.split p (Pack.bank p n d c) =
      have r := Pack.readout (Pack.bitCount p) 32 n c;
      (fun i => (Cryptix.CertiAkita.V7Sample.unpack 40).symm (r.1 i), r.2)
-/
#guard_msgs (whitespace := lax) in
#check @Pack.split

/--
info: Pack.window_value : ∀ (p : Cryptix.CertiFRI.FriParams) (n : ℕ) {c : State} (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7Sample.Boundary c.inner →
    ∀ {i : Fin 32},
      ↑i < n →
        (step c ↑i).ok = true →
          Cryptix.CertiAkita.V7Sample.extModel ((Cryptix.CertiAkita.V7.Pool.split p (Pack.bank p n d c)).1 i) =
            field (step c ↑i)
-/
#guard_msgs (whitespace := lax) in
#check @Pack.window_value

/--
info: Pack.bit_value : ∀ (p : Cryptix.CertiFRI.FriParams) (n : ℕ) {c : State} (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7Sample.Boundary c.inner →
    n ≤ 32 →
      (step c n).ok = true →
        ∀ {i b : ℕ},
          i < p.numQueries + 1 →
            b ≤ 32 →
              Cryptix.CertiFRI.Stark.UTensorAns.bits (Pack.coins p n d c) i b =
                (Cryptix.CertiAkita.V7Sample.wordAt i (step c n).inner).toNat % 2 ^ b
-/
#guard_msgs (whitespace := lax) in
#check @Pack.bit_value

/--
info: Pack.average : ∀ (p : Cryptix.CertiFRI.FriParams) (n : ℕ)
  (test : Cryptix.CertiFRI.P3.Digest64 × Answer (p.numQueries + 1) → ℝ),
  (Cryptix.CertiFRI.Oracle.Program.avg fun ds => test (Cryptix.CertiAkita.V7.Pool.raw p ((Pack.repack p n) ds))) =
    Cryptix.CertiFRI.Oracle.Program.avg fun ds => test (Cryptix.CertiAkita.V7.Pool.raw p ds)
-/
#guard_msgs (whitespace := lax) in
#check @Pack.average

/--
info: Pack.rate : ∀ (p : Cryptix.CertiFRI.FriParams) (n : ℕ),
  Cryptix.CertiFRI.Oracle.FractionLE (fun ds => Cryptix.CertiAkita.V7.Pool.lost p ((Pack.repack p n) ds))
    (160 / 2 ^ 2048)
-/
#guard_msgs (whitespace := lax) in
#check @Pack.rate

/--
info: Pack.fields_iff_live : ∀ (p : Cryptix.CertiFRI.FriParams) {c : State} {m n : ℕ} (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7Sample.Boundary c.inner →
    m ≤ n → m ≤ 32 → (¬FieldBad (Pack.coins p n d c) 0 m c ↔ (step c m).ok = true)
-/
#guard_msgs (whitespace := lax) in
#check @Pack.fields_iff_live

/--
info: Pack.failed : ∀ (p : Cryptix.CertiFRI.FriParams) {c : State} {m n : ℕ} (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7Sample.Boundary c.inner →
    c.ok = true → m ≤ n → m ≤ 32 → (step c m).ok = false → Cryptix.CertiAkita.V7.Pool.lost p (Pack.bank p n d c)
-/
#guard_msgs (whitespace := lax) in
#check @Pack.failed

/--
info: Pack.bits_clean : ∀ (p : Cryptix.CertiFRI.FriParams) {c : State} {m n : ℕ} (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7Sample.Boundary c.inner →
    n ≤ 32 →
      (step c n).ok = true → ∀ {b : ℕ}, b ≤ 32 → m ≤ p.numQueries + 1 → ¬BitBad (Pack.coins p n d c) 0 b m (step c n)
-/
#guard_msgs (whitespace := lax) in
#check @Pack.bits_clean

/--
info: Pack.schedule_clean : ∀ (p : Cryptix.CertiFRI.FriParams) {c : State} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Sponge (p.numQueries + 1)) (s : Typed) (W M : ℕ) (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7Sample.Boundary c.inner →
    s.nfields = 0 →
      answer init f s = Pack.coins p 32 d c →
        Cryptix.CertiFRI.Fri.tensorNumChallenges W + Cryptix.CertiFRI.Fri.tensorNumChallenges M ≤ 32 →
          (step c (Cryptix.CertiFRI.Fri.tensorNumChallenges W + Cryptix.CertiFRI.Fri.tensorNumChallenges M)).ok = true →
            ¬ScheduleBad init f W M s c
-/
#guard_msgs (whitespace := lax) in
#check @Pack.schedule_clean

/--
info: Pack.query_clean : ∀ (p : Cryptix.CertiFRI.FriParams) {c : State} (init : Cryptix.CertiFRI.P3.Digest64)
  (f : Sponge (p.numQueries + 1)) (s : Typed) (w : Cryptix.CertiFRI.P3.Goldilocks) (d : Cryptix.CertiFRI.P3.Digest64)
  {b : ℕ},
  b ≤ 32 →
    c.ok = true →
      p.queryPowBits = 28 →
        ((ideal init f).observe s (Cryptix.CertiFRI.Observation.base w)).nbits = 0 →
          answer init f ((ideal init f).observe s (Cryptix.CertiFRI.Observation.base w)) =
              Pack.coins p 0 d
                (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observe c (Cryptix.CertiFRI.Observation.base w)) →
            ¬QueryBad init f p.queryPowBits w b p.numQueries s c
-/
#guard_msgs (whitespace := lax) in
#check @Pack.query_clean

/--
info: @Recode.ask_blank : ∀ {Y : Type} (blank : Y) [inst : DecidableEq Y] (u : Y), (Recode.ask blank u) blank = u
-/
#guard_msgs (whitespace := lax) in
#check @Recode.ask_blank

/--
info: @Recode.lift_unitary : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  {F : Cryptix.CertiFRI.Qrom.QState (X × Y × W) → Cryptix.CertiFRI.Qrom.QState (X × Y × W)},
  Cryptix.CertiFRI.Qrom.IsUnitary F → Cryptix.CertiFRI.Qrom.IsUnitary (Recode.liftStep F)
-/
#guard_msgs (whitespace := lax) in
#check @Recode.lift_unitary

/--
info: @Recode.clean_norm : ∀ {X Y W : Type} (blank : Y) [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : DecidableEq Y] (ψ : Cryptix.CertiFRI.Qrom.QState (X × Y × W)),
  Cryptix.CertiFRI.Qrom.sqNorm (Recode.clean blank ψ) = Cryptix.CertiFRI.Qrom.sqNorm ψ
-/
#guard_msgs (whitespace := lax) in
#check @Recode.clean_norm

/--
info: @Recode.two_calls : ∀ {X Y W : Type} (e : X → Equiv.Perm Y) (op : Y → Equiv.Perm Y) (blank : Y) [inst : DecidableEq Y]
  (H : X → Y) (ψ : Cryptix.CertiFRI.Qrom.QState (X × Y × W)),
  have call := Cryptix.CertiFRI.Qrom.stdOraclePerm (Recode.ask blank) ((Recode.tables e) H);
  Cryptix.CertiFRI.Qrom.permUnitary call
      (Cryptix.CertiFRI.Qrom.permUnitary (Recode.control e op)
        (Cryptix.CertiFRI.Qrom.permUnitary call (Recode.clean blank ψ))) =
    Recode.clean blank (Cryptix.CertiFRI.Qrom.permUnitary (Cryptix.CertiFRI.Qrom.stdOraclePerm op H) ψ)
-/
#guard_msgs (whitespace := lax) in
#check @Recode.two_calls

/--
info: @Recode.run : ∀ {X Y W : Type} (e : X → Equiv.Perm Y) (op : Y → Equiv.Perm Y) (blank : Y) [inst : Fintype X]
  [inst_1 : Fintype Y] [inst_2 : Fintype W] [inst_3 : DecidableEq Y] (A : Cryptix.CertiAkita.Qrom.Prover X Y W)
  (H : X → Y) (Q : ℕ),
  Cryptix.CertiFRI.Qrom.runWithOracle ((Recode.tables e) H) (Recode.simulator e op blank A).step
      (Cryptix.CertiFRI.Qrom.permOracleV (Recode.ask blank)) (Recode.simulator e op blank A).init (2 * Q) =
    Recode.clean blank (Cryptix.CertiFRI.Qrom.runWithOracle H A.step (Cryptix.CertiFRI.Qrom.permOracleV op) A.init Q)
-/
#guard_msgs (whitespace := lax) in
#check @Recode.run

/--
info: @Recode.probability_eq : ∀ {X Y W : Type} (e : X → Equiv.Perm Y) (op : Y → Equiv.Perm Y) (blank : Y) [inst : Fintype X]
  [inst_1 : Fintype Y] [inst_2 : Fintype W] [inst_3 : DecidableEq Y] (A : Cryptix.CertiAkita.Qrom.Prover X Y W)
  [inst_4 : DecidableEq X] (Q : ℕ) (P : W → (X → Y) → Prop),
  (Cryptix.CertiAkita.Qrom.probability A op Q fun w H => P w ((Recode.tables e) H)) =
    Cryptix.CertiAkita.Qrom.probability (Recode.simulator e op blank A) (Recode.ask blank) (2 * Q) fun w H => P w.2 H
-/
#guard_msgs (whitespace := lax) in
#check @Recode.probability_eq

/--
info: Pack.padded_real : ∀ (p : Cryptix.CertiFRI.FriParams) (n : ℕ) (v : Cryptix.CertiAkita.V7.Pool.Bank p),
  Cryptix.CertiAkita.V7.Pool.real p ((Pack.padded p n) v) = (Pack.repack p n) (Cryptix.CertiAkita.V7.Pool.real p v)
-/
#guard_msgs (whitespace := lax) in
#check @Pack.padded_real

/--
info: @Pack.scalar_bound : ∀ {sys : Cryptix.CertiAkita.V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {s : Cryptix.CertiAkita.V7.Schedule} {W : Type} [inst : Fintype W] (counts : Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ)
  (init : Cryptix.CertiFRI.P3.Digest64) (attempt : W → Cryptix.CertiAkita.V7.Sponge.Attempt) (Q Nv : ℕ),
  s.Admits sys.fri →
    sys.maxLogDegree ≤ s.maximum →
      Cryptix.CertiAkita.V7.Budget.check sys b = true →
        Cryptix.CertiAkita.V7.FixedKey.check sys b = true →
          Cryptix.CertiAkita.V7.Sponge.calls sys b ≤ Nv →
            2 * Q + 1 + Nv ≤ 2 ^ 128 →
              ∀
                (A :
                  Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.Sponge.Scalar sys b)
                    Cryptix.CertiFRI.P3.Digest64 W)
                (op : Cryptix.CertiFRI.P3.Digest64 → Equiv.Perm Cryptix.CertiFRI.P3.Digest64),
                (Cryptix.CertiAkita.Qrom.probability A op Q fun w H =>
                    Cryptix.CertiAkita.V7.Sponge.forged sys b init (attempt w) (Pack.blocks counts H)) ≤
                  194 / 256 * (↑(2 * Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Pack.scalar_bound

/--
info: @Pack.last_eq : ∀ {slots : ℕ} (f : Sponge slots) (i : ℕ) (d : Cryptix.CertiFRI.P3.Digest64) (os : List Pack.Chunk),
  os ≠ [] →
    have a := Pack.last f i d os;
    (Cryptix.CertiFRI.Exec.Stark.spongeRunSteps f i d os).2.2 =
      (f (Cryptix.CertiFRI.Oracle.SpongeQuery.chal a.1 a.2.1 a.2.2)).2
-/
#guard_msgs (whitespace := lax) in
#check @Pack.last_eq

/--
info: @Pack.answer_eq : ∀ {slots : ℕ} (init : Cryptix.CertiFRI.P3.Digest64) (f : Sponge slots) (s : Typed),
  have a := Pack.address init f s;
  answer init f s = (f (Cryptix.CertiFRI.Oracle.SpongeQuery.chal a.1 a.2.1 a.2.2)).2
-/
#guard_msgs (whitespace := lax) in
#check @Pack.answer_eq

/--
info: Pack.request_eq : ∀ (init : Cryptix.CertiFRI.P3.Digest64) {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} (counts : Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ)
  (H : Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64) {s : Typed}
  {x : Cryptix.CertiAkita.V7.Sponge.X sys b},
  Pack.request init counts H s = some x → answer init (Pack.source counts H) s = (Pack.blocks counts H x).2
-/
#guard_msgs (whitespace := lax) in
#check @Pack.request_eq

/--
info: @Pack.Linked.reply : ∀ {init : Cryptix.CertiFRI.P3.Digest64} {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {counts : Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ}
  {H : Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64} {s : Typed} {c : State} {n : ℕ}
  {x : Cryptix.CertiAkita.V7.Sponge.X sys b},
  Pack.Linked init counts H s c n x → answer init (Pack.source counts H) s = Pack.coins sys.fri n (H (x, 0)) c
-/
#guard_msgs (whitespace := lax) in
#check @Pack.Linked.reply

/--
info: @Pack.Linked.tensor : ∀ {init : Cryptix.CertiFRI.P3.Digest64} {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {counts : Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ}
  {H : Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64} {s : Typed} {c : State}
  {x : Cryptix.CertiAkita.V7.Sponge.X sys b},
  Pack.Linked init counts H s c 32 x →
    ∀ (W M : ℕ),
      Cryptix.CertiAkita.V7Sample.Boundary c.inner →
        s.nfields = 0 →
          Cryptix.CertiFRI.Fri.tensorNumChallenges W + Cryptix.CertiFRI.Fri.tensorNumChallenges M ≤ 32 →
            (step c (Cryptix.CertiFRI.Fri.tensorNumChallenges W + Cryptix.CertiFRI.Fri.tensorNumChallenges M)).ok =
                true →
              ¬ScheduleBad init (Pack.source counts H) W M s c
-/
#guard_msgs (whitespace := lax) in
#check @Pack.Linked.tensor

/--
info: @Pack.Linked.indices : ∀ {init : Cryptix.CertiFRI.P3.Digest64} {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {counts : Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ}
  {H : Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64} {s : Typed} {c : State}
  {x : Cryptix.CertiAkita.V7.Sponge.X sys b} (w : Cryptix.CertiFRI.P3.Goldilocks) {height : ℕ},
  Pack.Linked init counts H ((ideal init (Pack.source counts H)).observe s (Cryptix.CertiFRI.Observation.base w))
      (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observe c (Cryptix.CertiFRI.Observation.base w)) 0 x →
    height ≤ 32 →
      c.ok = true →
        sys.fri.queryPowBits = 28 →
          ((ideal init (Pack.source counts H)).observe s (Cryptix.CertiFRI.Observation.base w)).nbits = 0 →
            ¬QueryBad init (Pack.source counts H) sys.fri.queryPowBits w height sys.fri.numQueries s c
-/
#guard_msgs (whitespace := lax) in
#check @Pack.Linked.indices

/--
info: @Pack.concrete_link : ∀ {sys : Cryptix.CertiAkita.V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {init : Cryptix.CertiFRI.P3.Digest64} {counts : Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ} {s : Typed} {c : State}
  {n : ℕ} {x : Cryptix.CertiAkita.V7.Sponge.X sys b}
  {state : Cryptix.CertiAkita.V7.Sponge.X sys b → Cryptix.CertiFRI.P3.V7.V7Challenger}
  {digest : Cryptix.CertiAkita.V7.Sponge.X sys b → Cryptix.CertiFRI.P3.Digest64},
  Pack.request init counts (Pack.concrete state digest) s = some x →
    counts x = n → state x = c.inner.flushIfPending → Pack.Linked init counts (Pack.concrete state digest) s c n x
-/
#guard_msgs (whitespace := lax) in
#check @Pack.concrete_link

/--
info: @Pack.Linked.exhausted : ∀ {sys : Cryptix.CertiAkita.V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {init : Cryptix.CertiFRI.P3.Digest64} {counts : Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ}
  {H : Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64} {s : Typed} {c : State} {n : ℕ}
  {x : Cryptix.CertiAkita.V7.Sponge.X sys b},
  Pack.Linked init counts H s c 32 x →
    Cryptix.CertiAkita.V7Sample.Boundary c.inner →
      c.ok = true → n ≤ 32 → (step c n).ok = false → Pack.rejected counts H x
-/
#guard_msgs (whitespace := lax) in
#check @Pack.Linked.exhausted

/--
info: @Pack.Linked.fields : ∀ {sys : Cryptix.CertiAkita.V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {init : Cryptix.CertiFRI.P3.Digest64} {counts : Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ}
  {H : Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64} {s : Typed} {c : State} {n : ℕ}
  {x : Cryptix.CertiAkita.V7.Sponge.X sys b},
  Pack.Linked init counts H s c 32 x →
    Cryptix.CertiAkita.V7Sample.Boundary c.inner →
      s.nfields = 0 → c.ok = true → n ≤ 32 → ¬Pack.rejected counts H x → ¬Fields init (Pack.source counts H) n s c
-/
#guard_msgs (whitespace := lax) in
#check @Pack.Linked.fields

/--
info: @Pack.Linked.schedule_or_reject : ∀ {sys : Cryptix.CertiAkita.V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {init : Cryptix.CertiFRI.P3.Digest64} {counts : Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ}
  {H : Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64} {s : Typed} {c : State}
  {x : Cryptix.CertiAkita.V7.Sponge.X sys b},
  Pack.Linked init counts H s c 32 x →
    ∀ (W M : ℕ),
      Cryptix.CertiAkita.V7Sample.Boundary c.inner →
        s.nfields = 0 →
          Cryptix.CertiFRI.Fri.tensorNumChallenges W + Cryptix.CertiFRI.Fri.tensorNumChallenges M ≤ 32 →
            c.ok = true →
              Pack.rejected counts H x ∨
                (Cryptix.CertiFRI.Fri.TensorSchedule.sample Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c W M).1 =
                    (Cryptix.CertiFRI.Fri.TensorSchedule.sample (ideal init (Pack.source counts H)) s W M).1 ∧
                  (Cryptix.CertiFRI.Fri.TensorSchedule.sample Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger c W M).2.ok =
                    true
-/
#guard_msgs (whitespace := lax) in
#check @Pack.Linked.schedule_or_reject

/--
info: @Pack.Linked.query_eq : ∀ {sys : Cryptix.CertiAkita.V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {init : Cryptix.CertiFRI.P3.Digest64} {counts : Cryptix.CertiAkita.V7.Sponge.X sys b → ℕ}
  {H : Cryptix.CertiAkita.V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64} {s : Typed} {c : State}
  {x : Cryptix.CertiAkita.V7.Sponge.X sys b} (w : Cryptix.CertiFRI.P3.Goldilocks) {height : ℕ},
  Pack.Linked init counts H ((ideal init (Pack.source counts H)).observe s (Cryptix.CertiFRI.Observation.base w))
      (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observe c (Cryptix.CertiFRI.Observation.base w)) 0 x →
    height ≤ 32 →
      c.ok = true →
        sys.fri.queryPowBits = 28 →
          ((ideal init (Pack.source counts H)).observe s (Cryptix.CertiFRI.Observation.base w)).nbits = 0 →
            have host := ideal init (Pack.source counts H);
            have dev := Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger;
            have a := dev.checkWitness c sys.fri.queryPowBits w;
            have b := host.checkWitness s sys.fri.queryPowBits w;
            a.1 = b.1 ∧
              dev.sampleIndices height sys.fri.numQueries a.2 = host.sampleIndices height sys.fri.numQueries b.2
-/
#guard_msgs (whitespace := lax) in
#check @Pack.Linked.query_eq

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.cut_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.cut_replay

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.cut_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.cut_ext

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.field_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.field_read

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.bit_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.bit_read

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.parts

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.digest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.digest

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.split

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.window_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.window_value

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.bit_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.bit_value

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.average

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.rate

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.fields_iff_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.fields_iff_live

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.failed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.failed

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.bits_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.bits_clean

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.schedule_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.schedule_clean

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.query_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.query_clean

/--
info: 'Cryptix.CertiAkita.V7Duplex.Recode.ask_blank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recode.ask_blank

/--
info: 'Cryptix.CertiAkita.V7Duplex.Recode.lift_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recode.lift_unitary

/--
info: 'Cryptix.CertiAkita.V7Duplex.Recode.clean_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recode.clean_norm

/--
info: 'Cryptix.CertiAkita.V7Duplex.Recode.two_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recode.two_calls

/--
info: 'Cryptix.CertiAkita.V7Duplex.Recode.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recode.run

/--
info: 'Cryptix.CertiAkita.V7Duplex.Recode.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recode.probability_eq

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.padded_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.padded_real

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.scalar_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.scalar_bound

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.last_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.last_eq

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.answer_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.answer_eq

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.request_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.request_eq

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.Linked.reply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.Linked.reply

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.Linked.tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.Linked.tensor

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.Linked.indices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.Linked.indices

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.concrete_link' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.concrete_link

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.Linked.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.Linked.exhausted

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.Linked.fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.Linked.fields

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.Linked.schedule_or_reject' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.Linked.schedule_or_reject

/--
info: 'Cryptix.CertiAkita.V7Duplex.Pack.Linked.query_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pack.Linked.query_eq
