import CryptixProofs.CertiAkita.PairedPublicReplay

/-!
# Audit of the public APQ2 transcript replay

Fix the public program, per-branch costs, equality on arbitrary oracles
and replay on the exact personalized BLAKE2b inputs. The last checks
pin the parsed statement used by the verifier and every query it sends.
-/

open Cryptix.CertiAkita.OuterAir.Paired

/--
info: @[reducible] def Cryptix.CertiAkita.OuterAir.Paired.Public.Domain : Type :=
Family.Domain Public.Statement
-/
#guard_msgs (whitespace := lax) in
#print Public.Domain

/--
info: @[reducible] def Cryptix.CertiAkita.OuterAir.Paired.Public.Hash : Type :=
Family.Hash Public.Statement
-/
#guard_msgs (whitespace := lax) in
#print Public.Hash

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.finalCheck : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterAir.Commitment →
    Proof → Cryptix.CertiAkita.OuterAir.Request → Cryptix.CertiAkita.Fp128.QuadraticRoot.Point → Answers → Bool :=
fun s cm o r p h => checkAt (fun k => h k.2) s cm r p o
-/
#guard_msgs (whitespace := lax) in
#print Public.finalCheck

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.rows : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterAir.Commitment →
    Proof → Cryptix.CertiAkita.OuterAir.Request → Cryptix.CertiAkita.OuterAir.Sequence.Comp Pinned.Lane Bool :=
fun s cm o r =>
  match Cryptix.CertiAkita.Fp128.QuadraticRoot.Point.ofCoords? r.point with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure false
  | some p =>
    Cryptix.CertiFRI.Oracle.OracleComp.bind (Pinned.collect 17 fun i => (ticket cm r p o, i)) fun h =>
      Cryptix.CertiFRI.Oracle.OracleComp.pure (Public.finalCheck s cm o r p h)
-/
#guard_msgs (whitespace := lax) in
#print Public.rows

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.body : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterGkr.Context →
    Cryptix.CertiAkita.OuterAir.Commitment → ByteArray → Cryptix.CertiAkita.OuterAir.Sequence.Comp Pinned.Domain Bool :=
fun s ctx cm b =>
  match decode? b with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure false
  | some o =>
    Cryptix.CertiFRI.Oracle.OracleComp.bind
      (Cryptix.CertiAkita.OuterAir.Sequence.move Sum.inl
        (Cryptix.CertiAkita.OuterAir.Sequence.reanswer Cryptix.CertiAkita.OuterAir.Work.filter
          (Cryptix.CertiAkita.OuterAir.program 9 ctx cm o.pre)))
      fun r =>
      match r with
      | none => Cryptix.CertiFRI.Oracle.OracleComp.pure false
      | some req => Cryptix.CertiAkita.OuterAir.Sequence.move Sum.inr (Public.rows s cm o req)
-/
#guard_msgs (whitespace := lax) in
#print Public.body

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.program : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
    ByteArray → Cryptix.CertiAkita.OuterAir.Sequence.Comp Public.Domain Bool :=
fun s context bs =>
  match Public.parse? bs with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure false
  | some (st, b) =>
    Cryptix.CertiAkita.OuterAir.Sequence.move (Family.address st) (Public.body s (context st.claim) st.cm b)
-/
#guard_msgs (whitespace := lax) in
#print Public.program

/--
info: Public.rows_cost : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (cm : Cryptix.CertiAkita.OuterAir.Commitment)
  (o : Proof) (r : Cryptix.CertiAkita.OuterAir.Request),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Public.rows s cm o r) 17
-/
#guard_msgs (whitespace := lax) in
#check @Public.rows_cost

/--
info: Public.body_cost : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (ctx : Cryptix.CertiAkita.OuterGkr.Context)
  (cm : Cryptix.CertiAkita.OuterAir.Commitment) (b : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Public.body s ctx cm b) 100
-/
#guard_msgs (whitespace := lax) in
#check @Public.body_cost

/--
info: Public.rows_run : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (cm : Cryptix.CertiAkita.OuterAir.Commitment)
  (o : Proof) (r : Cryptix.CertiAkita.OuterAir.Request) (G : Coins),
  Cryptix.CertiFRI.Oracle.OracleComp.run G (Public.rows s cm o r) =
    Option.any (fun p => checkAt G s cm r p o) (Cryptix.CertiAkita.Fp128.QuadraticRoot.Point.ofCoords? r.point)
-/
#guard_msgs (whitespace := lax) in
#check @Public.rows_run

/--
info: Public.body_run : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (ctx : Cryptix.CertiAkita.OuterGkr.Context)
  (cm : Cryptix.CertiAkita.OuterAir.Commitment) (b : ByteArray) (H : Pinned.Hash),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Public.body s ctx cm b) =
    verifyWith (Cryptix.CertiAkita.OuterAir.Work.coins (H ∘ Sum.inl)) (H ∘ Sum.inr) s ctx cm b
-/
#guard_msgs (whitespace := lax) in
#check @Public.body_run

/--
info: Public.program_cost : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (bs : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Public.program s context bs) 100
-/
#guard_msgs (whitespace := lax) in
#check @Public.program_cost

/--
info: Public.program_run : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (bs : ByteArray) (H : Public.Hash),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Public.program s context bs) =
    Public.verifyWith (fun st k => H (Sum.inl (st, k))) (fun st k => H (Sum.inr ((st, k.1), k.2))) s context bs
-/
#guard_msgs (whitespace := lax) in
#check @Public.program_run

/--
info: Public.executable : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (bs : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.run Family.concrete (Public.program s context bs) = Public.verify s context bs
-/
#guard_msgs (whitespace := lax) in
#check @Public.executable

/--
info: Public.at_label : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (bs : ByteArray) (H : Public.Hash)
  {st : Public.Statement} {b : ByteArray},
  Public.parse? bs = some (st, b) →
    Cryptix.CertiFRI.Oracle.OracleComp.run H (Public.program s context bs) =
      verifyWith (Family.airCoins (H ∘ Sum.inl) st) (Family.last (H ∘ Sum.inr) st) s (context st.claim) st.cm b
-/
#guard_msgs (whitespace := lax) in
#check @Public.at_label

/--
info: Public.trace_label : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (bs : ByteArray) (H : Public.Hash)
  {st : Public.Statement} {b : ByteArray},
  Public.parse? bs = some (st, b) →
    ∀ {k : Public.Domain} {d : Cryptix.CertiBlake2b.Digest64},
      (k, d) ∈ Cryptix.CertiAkita.OracleReplay.trace H (Public.program s context bs) → (Family.parts k).1 = st
-/
#guard_msgs (whitespace := lax) in
#check @Public.trace_label

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.rows_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.rows_cost

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.body_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.body_cost

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.rows_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.rows_run

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.body_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.body_run

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.program_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.program_cost

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.program_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.program_run

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.executable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.executable

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.at_label' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.at_label

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.trace_label' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.trace_label
