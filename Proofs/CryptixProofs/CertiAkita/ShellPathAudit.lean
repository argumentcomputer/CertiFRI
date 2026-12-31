import CryptixProofs.CertiAkita.ShellPathClient

/-!
# Locks for a complete byte-scoped path of public shell comparisons
-/

open Cryptix.CertiAkita.Shallow.ShellPath

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.draws : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) →
        (m : M) →
          (Cryptix.CertiAkita.Shallow.ShellMessage.Scalar p M → Cryptix.CertiBlake2b.Digest64) →
            Digests p codec tables m :=
fun {M} p codec tables m H =>
  have parent := H (Sum.inl m, 0);
  Vector.ofFn fun j => H (Cryptix.CertiAkita.Shallow.ShellMessageMatrix.address p codec tables m parent j)
-/
#guard_msgs (whitespace := lax) in
#print draws

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellPath.Edge : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec → Type :=
fun {M} p codec tables => (m : M) → Digests p codec tables m → M → Bool
-/
#guard_msgs (whitespace := lax) in
#print Edge

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.loop : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) →
        Edge p codec tables →
          (Cryptix.CertiAkita.Shallow.ShellMessage.Scalar p M → Cryptix.CertiBlake2b.Digest64) → M → List M → Bool :=
fun {M} p codec tables edge H x x_1 => List.brecOn (motive := fun x => M → Bool) x_1 (loop._f p codec tables edge H) x
-/
#guard_msgs (whitespace := lax) in
#print loop

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.replay : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) →
        Edge p codec tables →
          (Cryptix.CertiAkita.Shallow.ShellMessage.Scalar p M → Cryptix.CertiBlake2b.Digest64) → List M → Bool :=
fun {M} p codec tables edge H x =>
  match x with
  | [] => false
  | m :: ms => loop p codec tables edge H m ms
-/
#guard_msgs (whitespace := lax) in
#print replay

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.native : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) → Edge p codec tables → List M → Bool :=
fun {M} p codec tables edge ms =>
  replay p codec tables edge (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p codec) ms
-/
#guard_msgs (whitespace := lax) in
#print native

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.Valid : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) →
        Edge p codec tables →
          (Cryptix.CertiAkita.Shallow.ShellMessage.Scalar p M → Cryptix.CertiBlake2b.Digest64) → M → List M → Prop :=
fun {M} p codec tables edge H x x_1 => List.brecOn (motive := fun x => M → Prop) x_1 (Valid._f p codec tables edge H) x
-/
#guard_msgs (whitespace := lax) in
#print Valid

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.Reflects : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) → Edge p codec tables → Prop :=
fun {M} p codec tables edge =>
  ∀ (m : M) (ds : Digests p codec tables m) (z : M),
    edge m ds z = true →
      (tables z).lhs = (tables z).rhs → Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.equal (tables m) ds = true
-/
#guard_msgs (whitespace := lax) in
#print Reflects

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.Preserves : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) → Edge p codec tables → Prop :=
fun {M} p codec tables edge =>
  ∀ (m : M) (ds : Digests p codec tables m) (z : M),
    edge m ds z = true →
      Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.equal (tables m) ds = true → (tables z).lhs = (tables z).rhs
-/
#guard_msgs (whitespace := lax) in
#print Preserves

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.Same : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec → M → Prop :=
fun {M} p codec tables m => (tables m).lhs = (tables m).rhs
-/
#guard_msgs (whitespace := lax) in
#print Same

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.claim : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
      Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) →
        ByteArray → Prop :=
fun p cap expected tables bs =>
  ∃ m ms,
    Cryptix.CertiAkita.Shallow.ShellFrames.read? p cap expected bs = some (m :: ms) ∧ (tables m).lhs = (tables m).rhs
-/
#guard_msgs (whitespace := lax) in
#print claim

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.check : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
      (tables :
          Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p
            (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap)) →
        Edge p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables → ByteArray → Bool :=
fun p cap expected tables edge bs =>
  Option.any (native p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables edge)
    (Cryptix.CertiAkita.Shallow.ShellFrames.read? p cap expected bs)
-/
#guard_msgs (whitespace := lax) in
#print check

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.repack : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    (tables :
        Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p
          (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap)) →
      (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step) →
        Edge p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables :=
fun p cap tables step m ds z => Cryptix.CertiAkita.Shallow.ShellRepack.link (step m) (tables m) ds (tables z)
-/
#guard_msgs (whitespace := lax) in
#print repack

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.verify : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
      Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) →
        (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step) →
          ByteArray → Bool :=
fun p cap expected tables step bs => check p cap expected tables (repack p cap tables step) bs
-/
#guard_msgs (whitespace := lax) in
#print verify

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.read : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) →
        (m : M) → Cryptix.CertiAkita.Shallow.ShellLink.Program p M (Digests p codec tables m) :=
fun {M} p codec tables m =>
  Cryptix.CertiFRI.Oracle.OracleComp.queryBind (Sum.inl m, 0) fun d =>
    (Cryptix.CertiAkita.Shallow.ShellMessageRow.window (tables m).count
          (Cryptix.CertiAkita.Shallow.ShellMessageMatrix.address p codec tables m d)).bind
      fun ds => Cryptix.CertiFRI.Oracle.OracleComp.pure (Vector.ofFn ds)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Shallow.ShellPath.read

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.steps : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) →
        Edge p codec tables → M → List M → Cryptix.CertiAkita.Shallow.ShellLink.Program p M Bool :=
fun {M} p codec tables edge x x_1 =>
  List.brecOn (motive := fun x => M → Cryptix.CertiAkita.Shallow.ShellLink.Program p M Bool) x_1
    (steps._f p codec tables edge) x
-/
#guard_msgs (whitespace := lax) in
#print steps

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.queries : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec → List M → ℕ :=
fun {M} p codec tables ms => (List.map (fun m => (tables m).count + 1) ms).sum
-/
#guard_msgs (whitespace := lax) in
#print queries

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.process : {M W : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) →
        Edge p codec tables → (W → Option (List M)) → W → Cryptix.CertiAkita.Shallow.ShellLink.Program p M Bool :=
fun {M W} p codec tables edge choose w =>
  match choose w with
  | some (m :: ms) => steps p codec tables edge m ms
  | x => Cryptix.CertiFRI.Oracle.OracleComp.pure false
-/
#guard_msgs (whitespace := lax) in
#print process

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.agrees : {M W : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec → (W → Option (List M)) → W → Prop :=
fun {M W} p codec tables choose w => ∃ m ms, choose w = some (m :: ms) ∧ Same p codec tables m
-/
#guard_msgs (whitespace := lax) in
#print agrees

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.failure : {M W : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) →
        Edge p codec tables → (W → Option (List M)) → W → Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M → Prop :=
fun {M W} p codec tables edge choose w H =>
  Cryptix.CertiFRI.Oracle.OracleComp.run H (process p codec tables edge choose w) = true ∧
    ¬agrees p codec tables choose w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Shallow.ShellPath.failure

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.used : {M W : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M) →
      Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec → (W → Option (List M)) → W → ℕ :=
fun {M W} p codec tables choose w => (Option.map (queries p codec tables) (choose w)).getD 0
-/
#guard_msgs (whitespace := lax) in
#print used

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.verifier : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
      Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) →
        (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step) →
          ByteArray →
            Cryptix.CertiAkita.Shallow.ShellLink.Program p (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)
              Bool :=
fun p cap expected tables step =>
  process p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables (repack p cap tables step)
    (Cryptix.CertiAkita.Shallow.ShellFrames.read? p cap expected)
-/
#guard_msgs (whitespace := lax) in
#print verifier

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.calls : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
      Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) →
        ByteArray → ℕ :=
fun p cap expected tables =>
  used p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables
    (Cryptix.CertiAkita.Shallow.ShellFrames.read? p cap expected)
-/
#guard_msgs (whitespace := lax) in
#print calls

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.violation : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
      Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) →
        (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step) →
          {W : Type} →
            (W → ByteArray) →
              W →
                Cryptix.CertiAkita.Shallow.ShellLink.Oracle p (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap) →
                  Prop :=
fun p cap expected tables step {W} frame w H =>
  Cryptix.CertiFRI.Oracle.OracleComp.run H (verifier p cap expected tables step (frame w)) = true ∧
    ¬claim p cap expected tables (frame w)
-/
#guard_msgs (whitespace := lax) in
#print violation

/--
info: def Cryptix.CertiAkita.Shallow.ShellPath.Security : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) →
    Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
      Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) →
        (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step) → Prop :=
fun p cap expected tables step =>
  (∀ (b : ByteArray),
      Cryptix.CertiFRI.Oracle.OracleComp.run
          (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
          (verifier p cap expected tables step b) =
        verify p cap expected tables step b) ∧
    (∀ (b : ByteArray)
        (H :
          Cryptix.CertiAkita.Shallow.ShellLink.Scalar p (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap) →
            Cryptix.CertiBlake2b.Digest64),
        (Cryptix.CertiAkita.OracleReplay.trace H (verifier p cap expected tables step b)).length =
          calls p cap expected tables b) ∧
      (∀ (k : ℕ),
          (∀ (m : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap), (tables m).count ≤ k) →
            ∀ (b : ByteArray), calls p cap expected tables b ≤ (p.depth + 1) * (k + 1)) ∧
        ∀ (W : Type) [inst : Fintype W] (frame : W → ByteArray)
          (A :
            Cryptix.CertiAkita.Qrom.Prover
              (Cryptix.CertiAkita.Shallow.ShellLink.Scalar p (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap))
              Cryptix.CertiBlake2b.Digest64 W)
          (Q Nv : ℕ),
          (∀ (w : W), calls p cap expected tables (frame w) ≤ Nv) →
            Q + Nv + 1 ≤ 2 ^ 64 →
              Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                    (violation p cap expected tables step frame) ≤
                  17 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2 ∧
                17 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2 ≤ 1 / 2 ^ 131
-/
#guard_msgs (whitespace := lax) in
#print Security

/--
info: @equal : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (m : M) (ds : Digests p codec tables m),
  Same p codec tables m → Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Bytes.equal (tables m) ds = true
-/
#guard_msgs (whitespace := lax) in
#check @equal

/--
info: @valid : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (edge : Edge p codec tables)
  (H : Cryptix.CertiAkita.Shallow.ShellMessage.Scalar p M → Cryptix.CertiBlake2b.Digest64) (m : M) (ms : List M),
  loop p codec tables edge H m ms = true → Valid p codec tables edge H m ms
-/
#guard_msgs (whitespace := lax) in
#check @valid

/--
info: @complete : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (edge : Edge p codec tables)
  (H : Cryptix.CertiAkita.Shallow.ShellMessage.Scalar p M → Cryptix.CertiBlake2b.Digest64),
  Preserves p codec tables edge →
    ∀ (m : M) (ms : List M),
      Valid p codec tables edge H m ms → Same p codec tables m → loop p codec tables edge H m ms = true
-/
#guard_msgs (whitespace := lax) in
#check @complete

/--
info: check_iff : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (edge : Edge p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables) (bs : ByteArray),
  check p cap expected tables edge bs = true ↔
    ∃ m ms,
      Cryptix.CertiAkita.Shallow.ShellFrames.read? p cap expected bs = some (m :: ms) ∧
        loop p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables edge
            (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
            m ms =
          true
-/
#guard_msgs (whitespace := lax) in
#check @check_iff

/--
info: short : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (edge : Edge p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables) {bs : ByteArray},
  check p cap expected tables edge bs = true → bs.size ≤ Cryptix.CertiAkita.Shallow.ShellFrames.bound p cap
-/
#guard_msgs (whitespace := lax) in
#check @short

/--
info: unique : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (edge : Edge p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables) {bs : ByteArray},
  check p cap expected tables edge bs = true →
    ∀ (more : ByteArray), more ≠ ByteArray.empty → check p cap expected tables edge (bs ++ more) = false
-/
#guard_msgs (whitespace := lax) in
#check @unique

/--
info: honest : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (edge : Edge p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables),
  Preserves p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables edge →
    ∀ (m : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)
      (ms : List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)),
      List.map Prod.fst (m :: ms) = List.finRange p.levels.length →
        (∀ z ∈ m :: ms, z.2.1 = expected) →
          Valid p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables edge
              (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p
                (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
              m ms →
            (tables m).lhs = (tables m).rhs →
              check p cap expected tables edge (Cryptix.CertiAkita.Shallow.ShellFrames.encode p cap (m :: ms)) = true
-/
#guard_msgs (whitespace := lax) in
#check @honest

/--
info: reflects : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (step : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step),
  Reflects p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables (repack p cap tables step)
-/
#guard_msgs (whitespace := lax) in
#check @reflects

/--
info: preserves : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (step : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step),
  Preserves p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables (repack p cap tables step)
-/
#guard_msgs (whitespace := lax) in
#check @preserves

/--
info: built : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (step : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step)
  (m : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)
  (ms : List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)),
  List.map Prod.fst (m :: ms) = List.finRange p.levels.length →
    (∀ z ∈ m :: ms, z.2.1 = expected) →
      Valid p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables (repack p cap tables step)
          (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap)) m
          ms →
        (tables m).lhs = (tables m).rhs →
          verify p cap expected tables step (Cryptix.CertiAkita.Shallow.ShellFrames.encode p cap (m :: ms)) = true
-/
#guard_msgs (whitespace := lax) in
#check @built

/--
info: @read_run : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec)
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M) (m : M),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.Shallow.ShellPath.read p codec tables m) =
    draws p codec tables m H
-/
#guard_msgs (whitespace := lax) in
#check @read_run

/--
info: @read_trace : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec)
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M) (m : M),
  Cryptix.CertiAkita.OracleReplay.trace H (Cryptix.CertiAkita.Shallow.ShellPath.read p codec tables m) =
    Cryptix.CertiAkita.OracleReplay.trace H (Cryptix.CertiAkita.Shallow.ShellMessageMatrix.program p codec tables m)
-/
#guard_msgs (whitespace := lax) in
#check @read_trace

/--
info: @read_cost : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (m : M),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Cryptix.CertiAkita.Shallow.ShellPath.read p codec tables m)
    ((tables m).count + 1)
-/
#guard_msgs (whitespace := lax) in
#check @read_cost

/--
info: @steps_cost : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (edge : Edge p codec tables) (m : M)
  (ms : List M),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (steps p codec tables edge m ms) (queries p codec tables (m :: ms))
-/
#guard_msgs (whitespace := lax) in
#check @steps_cost

/--
info: @steps_run : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (edge : Edge p codec tables)
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M) (m : M) (ms : List M),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (steps p codec tables edge m ms) = loop p codec tables edge H m ms
-/
#guard_msgs (whitespace := lax) in
#check @steps_run

/--
info: @steps_trace : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (edge : Edge p codec tables)
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M) (m : M) (ms : List M),
  Cryptix.CertiAkita.OracleReplay.trace H (steps p codec tables edge m ms) =
    List.flatMap
      (fun z =>
        Cryptix.CertiAkita.OracleReplay.trace H
          (Cryptix.CertiAkita.Shallow.ShellMessageMatrix.program p codec tables z))
      (m :: ms)
-/
#guard_msgs (whitespace := lax) in
#check @steps_trace

/--
info: @steps_length : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (edge : Edge p codec tables)
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M) (m : M) (ms : List M),
  (Cryptix.CertiAkita.OracleReplay.trace H (steps p codec tables edge m ms)).length = queries p codec tables (m :: ms)
-/
#guard_msgs (whitespace := lax) in
#check @steps_length

/--
info: @failure_site : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (edge : Edge p codec tables)
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M),
  Reflects p codec tables edge →
    ∀ (m : M) (ms : List M),
      loop p codec tables edge H m ms = true →
        ¬Same p codec tables m →
          ∃ z ∈ m :: ms, Cryptix.CertiAkita.Shallow.ShellMessageMatrix.evaluate p codec tables z H = true
-/
#guard_msgs (whitespace := lax) in
#check @failure_site

/--
info: @witnessed : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (edge : Edge p codec tables)
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M),
  Reflects p codec tables edge →
    ∀ (m : M) (ms : List M),
      Cryptix.CertiFRI.Oracle.OracleComp.run H (steps p codec tables edge m ms) = true →
        ¬Same p codec tables m →
          Cryptix.CertiAkita.Shallow.ShellLink.hit p codec.level
            (Cryptix.CertiAkita.Shallow.ShellMessageMatrix.test p codec tables) H (steps p codec tables edge m ms)
-/
#guard_msgs (whitespace := lax) in
#check @witnessed

/--
info: @process_run : ∀ {M W : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (edge : Edge p codec tables)
  (choose : W → Option (List M)) (w : W) (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (process p codec tables edge choose w) =
    Option.any (replay p codec tables edge H) (choose w)
-/
#guard_msgs (whitespace := lax) in
#check @process_run

/--
info: @process_cost : ∀ {M W : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (edge : Edge p codec tables)
  (choose : W → Option (List M)) (w : W),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (process p codec tables edge choose w) (used p codec tables choose w)
-/
#guard_msgs (whitespace := lax) in
#check @process_cost

/--
info: @process_length : ∀ {M W : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (edge : Edge p codec tables)
  (choose : W → Option (List M)) (w : W) (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M),
  (Cryptix.CertiAkita.OracleReplay.trace H (process p codec tables edge choose w)).length = used p codec tables choose w
-/
#guard_msgs (whitespace := lax) in
#check @process_length

/--
info: @query_limit : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (ms : List M) {K : ℕ},
  (∀ m ∈ ms, (tables m).count ≤ K) → queries p codec tables ms ≤ ms.length * (K + 1)
-/
#guard_msgs (whitespace := lax) in
#check @query_limit

/--
info: @included : ∀ {M W : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (edge : Edge p codec tables)
  (choose : W → Option (List M)),
  Reflects p codec tables edge →
    ∀ (w : W) (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p M),
      Cryptix.CertiAkita.Shallow.ShellPath.failure p codec tables edge choose w H →
        Cryptix.CertiAkita.Shallow.ShellLink.issue p codec.level
          (Cryptix.CertiAkita.Shallow.ShellMessageMatrix.test p codec tables) (process p codec tables edge choose) w H
-/
#guard_msgs (whitespace := lax) in
#check @included

/--
info: @bound : ∀ {M W : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (codec : Cryptix.CertiAkita.Shallow.ShellMessage.Codec p M)
  (tables : Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p codec) (edge : Edge p codec tables)
  (choose : W → Option (List M)) [inst : Fintype M] [inst_1 : DecidableEq M] [inst_2 : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Shallow.ShellLink.Scalar p M) Cryptix.CertiBlake2b.Digest64 W)
  (Q Nv : ℕ),
  Reflects p codec tables edge →
    (∀ (w : W), used p codec tables choose w ≤ Nv) →
      Q + Nv + 1 ≤ 2 ^ 64 →
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
            (Cryptix.CertiAkita.Shallow.ShellPath.failure p codec tables edge choose) ≤
          17 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @bound

/--
info: verifier_eq : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (step : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step)
  (bs : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.run
      (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
      (verifier p cap expected tables step bs) =
    verify p cap expected tables step bs
-/
#guard_msgs (whitespace := lax) in
#check @verifier_eq

/--
info: cost : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (step : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step)
  (bs : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (verifier p cap expected tables step bs)
    (calls p cap expected tables bs)
-/
#guard_msgs (whitespace := lax) in
#check @cost

/--
info: exact_calls : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (step : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step)
  (bs : ByteArray)
  (H : Cryptix.CertiAkita.Shallow.ShellLink.Oracle p (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)),
  (Cryptix.CertiAkita.OracleReplay.trace H (verifier p cap expected tables step bs)).length =
    calls p cap expected tables bs
-/
#guard_msgs (whitespace := lax) in
#check @exact_calls

/--
info: batch_cost : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (bs : ByteArray) {ms : List (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap)},
  Cryptix.CertiAkita.Shallow.ShellFrames.read? p cap expected bs = some ms →
    calls p cap expected tables bs = (List.map (fun m => (tables m).count + 1) ms).sum
-/
#guard_msgs (whitespace := lax) in
#check @batch_cost

/--
info: limit : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (bs : ByteArray) {k : ℕ},
  (∀ (m : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap), (tables m).count ≤ k) →
    calls p cap expected tables bs ≤ p.levels.length * (k + 1)
-/
#guard_msgs (whitespace := lax) in
#check @limit

/--
info: exact_depth : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (k : ℕ),
  p.levels.length * (k + 1) = (p.depth + 1) * (k + 1) ∧ p.levels.length * (k + 1) ≤ 3 * (k + 1)
-/
#guard_msgs (whitespace := lax) in
#check @exact_depth

/--
info: valid_links : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (step : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step)
  (bs : ByteArray),
  verify p cap expected tables step bs = true →
    ∃ m ms,
      List.map Prod.fst (m :: ms) = List.finRange p.levels.length ∧
        (∀ z ∈ m :: ms, z.2.1 = expected) ∧
          Cryptix.CertiAkita.Shallow.ShellFrames.encode p cap (m :: ms) = bs ∧
            Valid p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables (repack p cap tables step)
              (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p
                (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
              m ms
-/
#guard_msgs (whitespace := lax) in
#check @valid_links

/--
info: sound : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (step : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step)
  {W : Type} [inst : Fintype W] (frame : W → ByteArray)
  (A :
    Cryptix.CertiAkita.Qrom.Prover
      (Cryptix.CertiAkita.Shallow.ShellLink.Scalar p (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap))
      Cryptix.CertiBlake2b.Digest64 W)
  (Q Nv : ℕ),
  (∀ (w : W), calls p cap expected tables (frame w) ≤ Nv) →
    Q + Nv + 1 ≤ 2 ^ 64 →
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (violation p cap expected tables step frame) ≤
        17 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @sound

/--
info: curve : ∀ (Q Nv : ℕ), Q + Nv + 1 ≤ 2 ^ 64 → 17 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2 ≤ 1 / 2 ^ 131
-/
#guard_msgs (whitespace := lax) in
#check @curve

/--
info: security : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (step : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step),
  Security p cap expected tables step
-/
#guard_msgs (whitespace := lax) in
#check @security

/--
info: sound_ep1 : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (step : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step)
  (bs : ByteArray),
  verify p cap expected tables step bs = true →
    bs.size ≤ Cryptix.CertiAkita.Shallow.ShellFrames.bound p cap ∧
      (∀ (more : ByteArray), more ≠ ByteArray.empty → verify p cap expected tables step (bs ++ more) = false) ∧
        (∃ m ms,
            List.map Prod.fst (m :: ms) = List.finRange p.levels.length ∧
              (∀ z ∈ m :: ms, z.2.1 = expected) ∧
                Cryptix.CertiAkita.Shallow.ShellFrames.encode p cap (m :: ms) = bs ∧
                  Valid p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap) tables (repack p cap tables step)
                    (Cryptix.CertiAkita.Shallow.ShellMessage.concrete p
                      (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
                    m ms) ∧
          Security p cap expected tables step
-/
#guard_msgs (whitespace := lax) in
#check @sound_ep1

/--
info: two_blocks : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ)
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (tables :
    Cryptix.CertiAkita.Shallow.ShellMessageMatrix.Family p (Cryptix.CertiAkita.Shallow.ShellMessage.bounded p cap))
  (step : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap → Cryptix.CertiAkita.Shallow.ShellRepack.Step)
  {W : Type} [inst : Fintype W] (frame : W → ByteArray)
  (A :
    Cryptix.CertiAkita.Qrom.Prover
      (Cryptix.CertiAkita.Shallow.ShellLink.Scalar p (Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap))
      Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ),
  (∀ (m : Cryptix.CertiAkita.Shallow.ShellMessage.Message p cap), (tables m).count ≤ 2) →
    Q + 10 ≤ 2 ^ 64 →
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (violation p cap expected tables step frame) ≤
        1 / 2 ^ 131
-/
#guard_msgs (whitespace := lax) in
#check @two_blocks

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.equal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms equal

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms valid

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms complete

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms check_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.short' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms short

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unique

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms honest

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.reflects' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflects

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms preserves

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.built' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms built

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.read_run' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_run

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.read_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_trace

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.read_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.steps_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms steps_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.steps_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms steps_run

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.steps_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms steps_trace

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.steps_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms steps_length

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.failure_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms failure_site

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.witnessed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witnessed

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.process_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms process_run

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.process_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms process_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.process_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms process_length

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.query_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms query_limit

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.included' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms included

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.verifier_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verifier_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.exact_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.batch_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms batch_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limit

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.exact_depth' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_depth

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.valid_links' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms valid_links

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.curve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curve

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.security' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms security

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.sound_ep1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sound_ep1

/--
info: 'Cryptix.CertiAkita.Shallow.ShellPath.two_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_blocks
