import CryptixProofs.CertiAkita.ShellMatrixClient

/-!
# Locks for the byte-scoped matrix equality experiment
-/

open Cryptix.CertiAkita.Shallow.ShellMessageMatrix

set_option pp.proofs true

/--
info: structure Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch (u : Cryptix.CertiAkita.Fp128.UnitShell.Profile) : Type
number of parameters: 1
fields:
  Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch.count : ℕ
  Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch.stride : ℕ
  Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch.width : ℕ
  Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch.fits : self.count ≤ 2 ^ 64
  Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch.positive : 0 < self.stride
  Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch.lhs : Vector
      (Cryptix.CertiAkita.Fp128.UnitShell.Recover.Columns u self.stride self.width) self.count
  Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch.rhs : Vector
      (Cryptix.CertiAkita.Fp128.UnitShell.Recover.Columns u self.stride self.width) self.count
constructor:
  Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch.mk {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile}
    (count stride width : ℕ) (fits : count ≤ 2 ^ 64) (positive : 0 < stride)
    (lhs rhs : Vector (Cryptix.CertiAkita.Fp128.UnitShell.Recover.Columns u stride width) count) : Batch u
-/
#guard_msgs (whitespace := lax) in
#print Batch

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch.compare : {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile} →
  (b : Batch u) → Cryptix.CertiAkita.Fp128.UnitShell.Recover.Digests b.count → Bool :=
fun {u} b ds =>
  b.lhs != b.rhs &&
    Cryptix.CertiAkita.Fp128.UnitShell.Recover.fold u b.stride ds b.lhs ==
      Cryptix.CertiAkita.Fp128.UnitShell.Recover.fold u b.stride ds b.rhs
-/
#guard_msgs (whitespace := lax) in
#print Batch.compare

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) → Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M → Type :=
fun {M} p codec => (m : M) → Batch (p.levels.get (codec.level m))
-/
#guard_msgs (whitespace := lax) in
#print Family

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.address : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      (tables : Family p codec) →
        (m : M) →
          Cryptix.CertiBlake2b.Digest64 → Fin (tables m).count → Cryptix.CertiAkita.Shallow.ShellMessage.Scalar p M :=
fun {M} p codec tables m d j => (Sum.inr (codec.level m, d), Fin.castLE (address._proof_1 p codec tables m) j)
-/
#guard_msgs (whitespace := lax) in
#print address

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.evaluate : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      Family p codec →
        M → (Cryptix.CertiAkita.Shallow.ShellMessage.Scalar p M → Cryptix.CertiBlake2b.Digest64) → Bool :=
fun {M} p codec tables m H =>
  have d := H (Sum.inl m, 0);
  (tables m).compare (Vector.ofFn fun j => H (address p codec tables m d j))
-/
#guard_msgs (whitespace := lax) in
#print evaluate

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.native : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) → Family p codec → M → Bool :=
fun {M} p codec tables m => evaluate p codec tables m (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p codec)
-/
#guard_msgs (whitespace := lax) in
#print native

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.strand : {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile} →
  {h m n : ℕ} →
    Vector (Cryptix.CertiAkita.Fp128.UnitShell.Recover.Columns u h n) m →
      Fin n → Fin h → Fin m → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q u.d :=
fun {u} {h m n} xs j v i =>
  Cryptix.CertiAkita.Poly.select v (Cryptix.CertiAkita.Fp128.UnitShell.Recover.read (xs.get i) j)
-/
#guard_msgs (whitespace := lax) in
#print strand

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch.mark : {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile} →
  Batch u → Cryptix.CertiAkita.Shallow.Stream → Prop :=
fun {u} b answers => b.compare (Vector.ofFn (answers ∘ Fin.castLE b.fits)) = true
-/
#guard_msgs (whitespace := lax) in
#print Batch.mark

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.program : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      Family p codec → M → Cryptix.CertiAkita.Shallow.ShellLink.Program p M Bool :=
fun {M} p codec tables m =>
  Cryptix.CertiFRI.Oracle.OracleComp.queryBind (Sum.inl m, 0) fun d =>
    (Cryptix.CertiAkita.Shallow.ShellMessageRow.window (tables m).count (address p codec tables m d)).bind fun ds =>
      Cryptix.CertiFRI.Oracle.OracleComp.pure ((tables m).compare (Vector.ofFn ds))
-/
#guard_msgs (whitespace := lax) in
#print program

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.test : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      Family p codec → M → Cryptix.CertiAkita.Shallow.Stream → Prop :=
fun {M} p codec tables z => (tables z).mark
-/
#guard_msgs (whitespace := lax) in
#print test

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.discrepancy : {M W α : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      Family p codec →
        (W → Cryptix.CertiAkita.Shallow.ShellLink.Program p M α) →
          W → Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M → Prop :=
fun {M W α} p codec tables verify w G =>
  ∃ z, Cryptix.CertiAkita.Shallow.ShellLink.touched p codec.level G (verify w) z ∧ evaluate p codec tables z G = true
-/
#guard_msgs (whitespace := lax) in
#print discrepancy

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.packet : {M W : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      Family p codec → (W → Option M) → W → Cryptix.CertiAkita.Shallow.ShellLink.Program p M Bool :=
fun {M W} p codec tables choose w =>
  match choose w with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure false
  | some z => program p codec tables z
-/
#guard_msgs (whitespace := lax) in
#print packet

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.Label : Cryptix.CertiAkita.Shallow.Plan →
  ℕ → Type :=
fun p cap => Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap
-/
#guard_msgs (whitespace := lax) in
#print Bytes.Label

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.authorized? : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.Shallow.ShellMessage.Level p →
      Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → ByteArray → Option (Bytes.Label p cap) :=
fun p cap level expected bs => do
  let m ← Cryptix.CertiAkita.Shallow.ShellMessage.read? p cap level 0 bs
  if
        (Cryptix.CertiAkita.OuterAir.Paired.Public.scopeBytes m.2.1 !=
            Cryptix.CertiAkita.OuterAir.Paired.Public.scopeBytes expected) =
          true then
      none
    else pure m
-/
#guard_msgs (whitespace := lax) in
#print Bytes.authorized?

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.language : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.Shallow.ShellMessage.Level p →
      Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
        Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) → ByteArray → Prop :=
fun p cap level expected tables bs =>
  ∃ m,
    m.1 = level ∧
      m.2.1 = expected ∧
        Cryptix.CertiAkita.Shallow.ShellMessage.parentInput p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) m
              0 =
            bs ∧
          (tables m).lhs = (tables m).rhs
-/
#guard_msgs (whitespace := lax) in
#print Bytes.language

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.equal : {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile} →
  (b : Batch u) → Cryptix.CertiAkita.Fp128.UnitShell.Recover.Digests b.count → Bool :=
fun {u} b ds =>
  Cryptix.CertiAkita.Fp128.UnitShell.Recover.fold u b.stride ds b.lhs ==
    Cryptix.CertiAkita.Fp128.UnitShell.Recover.fold u b.stride ds b.rhs
-/
#guard_msgs (whitespace := lax) in
#print Bytes.equal

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.folded : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) →
      Bytes.Label p cap →
        (Cryptix.CertiAkita.Shallow.ShellMessage.Scalar p (Bytes.Label p cap) → Cryptix.CertiBlake2b.Digest64) → Bool :=
fun p cap tables m H =>
  have d := H (Sum.inl m, 0);
  Bytes.equal (tables m)
    (Vector.ofFn fun j => H (address p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables m d j))
-/
#guard_msgs (whitespace := lax) in
#print Bytes.folded

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.verifyWith : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.Shallow.ShellMessage.Level p →
      Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
        Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) →
          ByteArray →
            (Cryptix.CertiAkita.Shallow.ShellMessage.Scalar p (Bytes.Label p cap) → Cryptix.CertiBlake2b.Digest64) →
              Bool :=
fun p cap level expected tables bs H =>
  Option.any (fun m => Bytes.folded p cap tables m H) (Bytes.authorized? p cap level expected bs)
-/
#guard_msgs (whitespace := lax) in
#print Bytes.verifyWith

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.verify : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.Shallow.ShellMessage.Level p →
      Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
        Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) → ByteArray → Bool :=
fun p cap level expected tables bs =>
  Bytes.verifyWith p cap level expected tables bs
    (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
-/
#guard_msgs (whitespace := lax) in
#print Bytes.verify

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.Domain : Cryptix.CertiAkita.Shallow.Plan →
  ℕ → Type :=
fun p cap => Cryptix.CertiAkita.Shallow.ShellLink.Scalar p (Bytes.Label p cap)
-/
#guard_msgs (whitespace := lax) in
#print Bytes.Domain

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.action : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) →
      Bytes.Label p cap → Cryptix.CertiAkita.Shallow.ShellLink.Program p (Bytes.Label p cap) Bool :=
fun p cap tables m =>
  Cryptix.CertiFRI.Oracle.OracleComp.queryBind (Sum.inl m, 0) fun d =>
    (Cryptix.CertiAkita.Shallow.ShellMessageRow.window (tables m).count
          (address p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables m d)).bind
      fun ds => Cryptix.CertiFRI.Oracle.OracleComp.pure (Bytes.equal (tables m) (Vector.ofFn ds))
-/
#guard_msgs (whitespace := lax) in
#print Bytes.action

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.verifier : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.Shallow.ShellMessage.Level p →
      Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
        Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) →
          ByteArray → Cryptix.CertiAkita.Shallow.ShellLink.Program p (Bytes.Label p cap) Bool :=
fun p cap level expected tables bs =>
  match Bytes.authorized? p cap level expected bs with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure false
  | some m => Bytes.action p cap tables m
-/
#guard_msgs (whitespace := lax) in
#print Bytes.verifier

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.failure : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.Shallow.ShellMessage.Level p →
      Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
        Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) →
          ByteArray → Cryptix.CertiAkita.Shallow.ShellLink.Oracle p (Bytes.Label p cap) → Prop :=
fun p cap level expected tables bs H =>
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Bytes.verifier p cap level expected tables bs) = true ∧
    ¬Bytes.language p cap level expected tables bs
-/
#guard_msgs (whitespace := lax) in
#print Bytes.failure

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.Security : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.Shallow.ShellMessage.Level p →
      Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
        Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) → Prop :=
fun p cap level expected tables =>
  (∀ (input : ByteArray),
      Cryptix.CertiFRI.Oracle.OracleComp.run
          (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
          (Bytes.verifier p cap level expected tables input) =
        Bytes.verify p cap level expected tables input) ∧
    (∀ (input : ByteArray),
        Bytes.language p cap level expected tables input →
          ∀ (G : Cryptix.CertiAkita.Shallow.ShellLink.Scalar p (Bytes.Label p cap) → Cryptix.CertiBlake2b.Digest64),
            Cryptix.CertiFRI.Oracle.OracleComp.run G (Bytes.verifier p cap level expected tables input) = true) ∧
      ∀ (W : Type) [inst : Fintype W] (frame : W → ByteArray)
        (A : Cryptix.CertiAkita.Qrom.Prover (Bytes.Domain p cap) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ),
        (∀ (w : W) (m : Bytes.Label p cap),
            Bytes.authorized? p cap level expected (frame w) = some m → (tables m).count + 1 ≤ Nv) →
          Q + Nv + 1 ≤ 2 ^ 64 →
            (∀ (w : W),
                Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Bytes.verifier p cap level expected tables (frame w))
                  Nv) ∧
              (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w G =>
                    Bytes.failure p cap level expected tables (frame w) G) ≤
                  17 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2 ∧
                17 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2 ≤ 1 / 2 ^ 131
-/
#guard_msgs (whitespace := lax) in
#print Bytes.Security

/--
info: @Batch.compare_iff : ∀ {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile} (b : Batch u)
  (ds : Cryptix.CertiAkita.Fp128.UnitShell.Recover.Digests b.count),
  b.compare ds = true ↔
    b.lhs ≠ b.rhs ∧
      Cryptix.CertiAkita.Fp128.UnitShell.Recover.fold u b.stride ds b.lhs =
        Cryptix.CertiAkita.Fp128.UnitShell.Recover.fold u b.stride ds b.rhs
-/
#guard_msgs (whitespace := lax) in
#check @Batch.compare_iff

/--
info: @Batch.live : ∀ {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile} (b : Batch u)
  (ds : Cryptix.CertiAkita.Fp128.UnitShell.Recover.Digests b.count), b.compare ds = true → 0 < b.count
-/
#guard_msgs (whitespace := lax) in
#check @Batch.live

/--
info: @strand_eq : ∀ {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile} {h m n : ℕ},
  0 < h →
    ∀ (xs ys : Vector (Cryptix.CertiAkita.Fp128.UnitShell.Recover.Columns u h n) m),
      (∀ (j : Fin n) (v : Fin h), strand xs j v = strand ys j v) → xs = ys
-/
#guard_msgs (whitespace := lax) in
#check @strand_eq

/--
info: @projected : ∀ {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile} {h m n : ℕ}
  (xs : Vector (Cryptix.CertiAkita.Fp128.UnitShell.Recover.Columns u h n) m)
  (ds : Cryptix.CertiAkita.Fp128.UnitShell.Recover.Digests m) (j : Fin n) (v : Fin h),
  Cryptix.CertiAkita.Poly.select v
      (Cryptix.CertiAkita.Fp128.UnitShell.Recover.read (Cryptix.CertiAkita.Fp128.UnitShell.Recover.fold u h ds xs) j) =
    (Cryptix.CertiAkita.ShellRow.fold u (Vector.get ds) (strand xs j v)).get
-/
#guard_msgs (whitespace := lax) in
#check @projected

/--
info: @Batch.rate : ∀ {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile} (b : Batch u),
  Cryptix.CertiFRI.Oracle.FractionLE b.mark (1 / 2 ^ 265)
-/
#guard_msgs (whitespace := lax) in
#check @Batch.rate

/--
info: @calls : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Family p codec) (m : M),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (program p codec tables m) ((tables m).count + 1)
-/
#guard_msgs (whitespace := lax) in
#check @calls

/--
info: @run_eq : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Family p codec) (m : M) (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (program p codec tables m) = evaluate p codec tables m H
-/
#guard_msgs (whitespace := lax) in
#check @run_eq

/--
info: @concrete : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) (tables : Family p codec) (m : M),
  Cryptix.CertiFRI.Oracle.OracleComp.run (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p codec)
      (program p codec tables m) =
    native p codec tables m
-/
#guard_msgs (whitespace := lax) in
#check @concrete

/--
info: @history : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) (tables : Family p codec) (m : M)
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M),
  Cryptix.CertiAkita.OracleReplay.trace H (program p codec tables m) =
    ((Sum.inl m, 0), H (Sum.inl m, 0)) ::
      List.ofFn fun j =>
        have x := address p codec tables m (H (Sum.inl m, 0)) j;
        (x, H x)
-/
#guard_msgs (whitespace := lax) in
#check @history

/--
info: @touched : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) (tables : Family p codec) (m : M)
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M),
  evaluate p codec tables m H = true →
    Cryptix.CertiAkita.Shallow.ShellLink.touched p codec.level H (program p codec tables m) m
-/
#guard_msgs (whitespace := lax) in
#check @touched

/--
info: @test_eq : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) (tables : Family p codec) (m : M)
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M),
  (test p codec tables m fun j => H (Sum.inr (Cryptix.CertiAkita.Shallow.ShellLink.link p codec.level H m), j)) ↔
    evaluate p codec tables m H = true
-/
#guard_msgs (whitespace := lax) in
#check @test_eq

/--
info: @joint : ∀ {M W α : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) (tables : Family p codec) [inst : Fintype M]
  [inst_1 : DecidableEq M] [inst_2 : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Shallow.ShellLink.Scalar p M) Cryptix.CertiBlake2b.Digest64 W)
  (Q Nv : ℕ) (verify : W → Cryptix.CertiAkita.Shallow.ShellLink.Program p M α),
  (∀ (w : W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (verify w) Nv) →
    Q + Nv + 1 ≤ 2 ^ 64 →
      (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w G =>
          Cryptix.CertiAkita.Shallow.ShellLink.repeated p codec.level G (verify w) ∨
            discrepancy p codec tables verify w G) ≤
        17 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @joint

/--
info: @packet_concrete : ∀ {M W : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) (tables : Family p codec) (choose : W → Option M) (w : W),
  Cryptix.CertiFRI.Oracle.OracleComp.run (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p codec)
      (packet p codec tables choose w) =
    Option.any (native p codec tables) (choose w)
-/
#guard_msgs (whitespace := lax) in
#check @packet_concrete

/--
info: @bound : ∀ {M W : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) (tables : Family p codec) [inst : Fintype M]
  [inst_1 : DecidableEq M] [inst_2 : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Shallow.ShellLink.Scalar p M) Cryptix.CertiBlake2b.Digest64 W)
  (Q Nv : ℕ) (choose : W → Option M),
  (∀ (w : W) (z : M), choose w = some z → (tables z).count + 1 ≤ Nv) →
    Q + Nv + 1 ≤ 2 ^ 64 →
      (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w G =>
          Cryptix.CertiFRI.Oracle.OracleComp.run G (packet p codec tables choose w) = true) ≤
        17 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @bound

/--
info: Bytes.authorized_iff : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (level : Cryptix.CertiAkita.Shallow.ShellMessage.Level p)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement) (bs : ByteArray) (m : Bytes.Label p cap),
  Bytes.authorized? p cap level expected bs = some m ↔
    m.1 = level ∧
      m.2.1 = expected ∧
        Cryptix.CertiAkita.Shallow.ShellMessage.parentInput p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) m
            0 =
          bs
-/
#guard_msgs (whitespace := lax) in
#check @Bytes.authorized_iff

/--
info: Bytes.complete : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (level : Cryptix.CertiAkita.Shallow.ShellMessage.Level p)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables : Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap)) {bs : ByteArray},
  Bytes.language p cap level expected tables bs →
    ∀ (H : Cryptix.CertiAkita.Shallow.ShellMessage.Scalar p (Bytes.Label p cap) → Cryptix.CertiBlake2b.Digest64),
      Bytes.verifyWith p cap level expected tables bs H = true
-/
#guard_msgs (whitespace := lax) in
#check @Bytes.complete

/--
info: Bytes.run_action : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (tables : Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p (Bytes.Label p cap)) (m : Bytes.Label p cap),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Bytes.action p cap tables m) = Bytes.folded p cap tables m H
-/
#guard_msgs (whitespace := lax) in
#check @Bytes.run_action

/--
info: Bytes.replay : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (level : Cryptix.CertiAkita.Shallow.ShellMessage.Level p)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables : Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap)) (bs : ByteArray)
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p (Bytes.Label p cap)),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Bytes.verifier p cap level expected tables bs) =
    Bytes.verifyWith p cap level expected tables bs H
-/
#guard_msgs (whitespace := lax) in
#check @Bytes.replay

/--
info: Bytes.deployed : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (level : Cryptix.CertiAkita.Shallow.ShellMessage.Level p)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables : Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap)) (bs : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.run
      (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
      (Bytes.verifier p cap level expected tables bs) =
    Bytes.verify p cap level expected tables bs
-/
#guard_msgs (whitespace := lax) in
#check @Bytes.deployed

/--
info: Bytes.cost : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ) (level : Cryptix.CertiAkita.Shallow.ShellMessage.Level p)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables : Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap)) (bs : ByteArray) {Nv : ℕ},
  (∀ (m : Bytes.Label p cap), Bytes.authorized? p cap level expected bs = some m → (tables m).count + 1 ≤ Nv) →
    Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Bytes.verifier p cap level expected tables bs) Nv
-/
#guard_msgs (whitespace := lax) in
#check @Bytes.cost

/--
info: Bytes.language_iff : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (level : Cryptix.CertiAkita.Shallow.ShellMessage.Level p)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables : Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap)) (bs : ByteArray) (m : Bytes.Label p cap),
  Bytes.authorized? p cap level expected bs = some m →
    (Bytes.language p cap level expected tables bs ↔ (tables m).lhs = (tables m).rhs)
-/
#guard_msgs (whitespace := lax) in
#check @Bytes.language_iff

/--
info: Bytes.failure_iff : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (level : Cryptix.CertiAkita.Shallow.ShellMessage.Level p)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables : Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap)) (bs : ByteArray)
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p (Bytes.Label p cap)),
  Bytes.failure p cap level expected tables bs H ↔
    Cryptix.CertiFRI.Oracle.OracleComp.run H
        (packet p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables
          (Bytes.authorized? p cap level expected) bs) =
      true
-/
#guard_msgs (whitespace := lax) in
#check @Bytes.failure_iff

/--
info: Bytes.sound : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (level : Cryptix.CertiAkita.Shallow.ShellMessage.Level p)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables : Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap)) {W : Type} [inst : Fintype W]
  (frame : W → ByteArray) (A : Cryptix.CertiAkita.Qrom.Prover (Bytes.Domain p cap) Cryptix.CertiBlake2b.Digest64 W)
  (Q Nv : ℕ),
  (∀ (w : W) (m : Bytes.Label p cap),
      Bytes.authorized? p cap level expected (frame w) = some m → (tables m).count + 1 ≤ Nv) →
    Q + Nv + 1 ≤ 2 ^ 64 →
      (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w G =>
          Bytes.failure p cap level expected tables (frame w) G) ≤
        17 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Bytes.sound

/--
info: Bytes.security : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (level : Cryptix.CertiAkita.Shallow.ShellMessage.Level p)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables : Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap)),
  Bytes.Security p cap level expected tables
-/
#guard_msgs (whitespace := lax) in
#check @Bytes.security

/--
info: Bytes.sound_ep1 : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (level : Cryptix.CertiAkita.Shallow.ShellMessage.Level p)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables : Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap)) (bs : ByteArray),
  Bytes.verify p cap level expected tables bs = true →
    bs.size ≤ 384 + cap ∧
      (∃ m,
          m.1 = level ∧
            m.2.1 = expected ∧
              Cryptix.CertiAkita.Shallow.ShellMessage.parentInput p
                    (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) m 0 =
                  bs ∧
                Bytes.folded p cap tables m
                    (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p
                      (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap)) =
                  true) ∧
        Bytes.Security p cap level expected tables
-/
#guard_msgs (whitespace := lax) in
#check @Bytes.sound_ep1

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch.compare_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Batch.compare_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch.live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Batch.live

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.strand_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strand_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.projected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projected

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Batch.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Batch.rate

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms run_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms concrete

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.history' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms history

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.touched' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms touched

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.test_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms test_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joint

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.packet_concrete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packet_concrete

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.authorized_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Bytes.authorized_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Bytes.complete

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.run_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Bytes.run_action

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Bytes.replay

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.deployed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Bytes.deployed

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Bytes.cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.language_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Bytes.language_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.failure_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Bytes.failure_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Bytes.sound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.security' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Bytes.security

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.sound_ep1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Bytes.sound_ep1
