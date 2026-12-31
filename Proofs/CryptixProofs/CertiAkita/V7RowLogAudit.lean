import CryptixProofs.CertiAkita.V7RowLogPart

/-! Authentication, missing calls and collisions in the submitted paths. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.V7.RowLog.Query : Type :=
Cryptix.CertiAkita.V7.Merkle.Query
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Query

/--
info: @[reducible] def Cryptix.CertiAkita.V7.RowLog.Log : Type :=
List (Cryptix.CertiAkita.V7.RowLog.Query × Cryptix.CertiFRI.P3.Digest64)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Log

/--
info: @[reducible] def Cryptix.CertiAkita.V7.RowLog.Answer : Cryptix.CertiFRI.Oracle.FSQuery Empty (fun x => PUnit.{1})
    (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64) →
  Type :=
Cryptix.CertiFRI.Sponge.HashOnlyAnswer Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Answer

/--
info: @[reducible] def Cryptix.CertiAkita.V7.RowLog.Program : Type → Type :=
fun α => Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiAkita.V7.RowLog.Answer α
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Program

/--
info: @[reducible] def Cryptix.CertiAkita.V7.RowLog.Tree : Type :=
Cryptix.CertiAkita.V7.PrefixPrice.Tree
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Tree

/--
info: def Cryptix.CertiAkita.V7.RowLog.key : Cryptix.CertiAkita.V7.RowLog.Query → Cryptix.CertiAkita.V7.WireHash.Label :=
fun q => Cryptix.CertiAkita.V7.WireHash.label (Sum.inr (Sum.inl q))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.key

/--
info: def Cryptix.CertiAkita.V7.RowLog.entry : Cryptix.CertiAkita.V7.RowLog.Query × Cryptix.CertiFRI.P3.Digest64 →
  Sigma Cryptix.CertiAkita.V7.RowLog.Answer :=
fun x => ⟨Cryptix.CertiFRI.Oracle.FSQuery.other x.1, x.2⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.entry

/--
info: def Cryptix.CertiAkita.V7.RowLog.entries : Cryptix.CertiAkita.V7.RowLog.Log →
  Cryptix.CertiFRI.Oracle.Log Cryptix.CertiAkita.V7.RowLog.Answer :=
fun l => List.map Cryptix.CertiAkita.V7.RowLog.entry l
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.entries

/--
info: def Cryptix.CertiAkita.V7.RowLog.lookup : Cryptix.CertiAkita.V7.RowLog.Log →
  Cryptix.CertiAkita.V7.RowLog.Query → Option Cryptix.CertiFRI.P3.Digest64 :=
fun l q => Cryptix.CertiFRI.Oracle.hashLookup (Cryptix.CertiAkita.V7.RowLog.entries l) q
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.lookup

/--
info: def Cryptix.CertiAkita.V7.RowLog.com : Cryptix.CertiAkita.V7.RowLog.Log → Cryptix.CertiAkita.V7.DrawPins.Rows :=
fun l => Cryptix.CertiFRI.Oracle.committedRow (Cryptix.CertiAkita.V7.RowLog.entries l)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.com

/--
info: def Cryptix.CertiAkita.V7.RowLog.Collision : Cryptix.CertiAkita.V7.RowLog.Log → Prop :=
fun l => ∃ q r d, (q, d) ∈ l ∧ (r, d) ∈ l ∧ q ≠ r
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Collision

/--
info: def Cryptix.CertiAkita.V7.RowLog.Coherent : Cryptix.CertiAkita.V7.RowLog.Log →
  Cryptix.CertiAkita.V7.RowLog.Tree → Prop :=
fun l T => ∀ (q : Cryptix.CertiAkita.V7.RowLog.Query) (d : Cryptix.CertiFRI.P3.Digest64), (q, d) ∈ l → T q = d
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Coherent

/--
info: def Cryptix.CertiAkita.V7.RowLog.Distinct : Cryptix.CertiAkita.V7.RowLog.Log → Prop :=
fun l => (List.map Prod.fst l).Nodup
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Distinct

/--
info: def Cryptix.CertiAkita.V7.RowLog.answer : Cryptix.CertiAkita.V7.RowLog.Tree →
  (q :
      Cryptix.CertiFRI.Oracle.FSQuery Empty (fun x => PUnit.{1})
        (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64)) →
    Cryptix.CertiAkita.V7.RowLog.Answer q :=
fun T x =>
  match x with
  | Cryptix.CertiFRI.Oracle.FSQuery.chal t m => m.elim
  | Cryptix.CertiFRI.Oracle.FSQuery.other q => T q
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.answer

/--
info: def Cryptix.CertiAkita.V7.RowLog.calls : {α : Type} →
  Cryptix.CertiAkita.V7.RowLog.Program α →
    Cryptix.CertiFRI.Oracle.OracleComp (fun x => Cryptix.CertiFRI.P3.Digest64) α :=
fun {α} x => Cryptix.CertiFRI.Oracle.OracleComp.brecOn x Cryptix.CertiAkita.V7.RowLog.calls._f
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.calls

/--
info: def Cryptix.CertiAkita.V7.RowLog.wire : {α : Type} →
  Cryptix.CertiAkita.V7.RowLog.Program α →
    Cryptix.CertiFRI.Oracle.OracleComp (fun x => Cryptix.CertiAkita.V7.WireHash.Reply) α :=
fun {α} x => Cryptix.CertiFRI.Oracle.OracleComp.brecOn x Cryptix.CertiAkita.V7.RowLog.wire._f
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.wire

/--
info: def Cryptix.CertiAkita.V7.RowLog.history : {α : Type} →
  Cryptix.CertiAkita.V7.RowLog.Tree →
    Cryptix.CertiAkita.V7.RowLog.Program α → List (Cryptix.CertiAkita.V7.Merkle.Query × Cryptix.CertiFRI.P3.Digest64) :=
fun {α} T p => Cryptix.CertiAkita.OracleReplay.trace T (Cryptix.CertiAkita.V7.RowLog.calls p)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.history

/--
info: def Cryptix.CertiAkita.V7.RowLog.encode : Cryptix.CertiAkita.V7.RowLog.Query × Cryptix.CertiFRI.P3.Digest64 →
  Cryptix.CertiAkita.V7.WireHash.Label × Cryptix.CertiAkita.V7.WireHash.Reply :=
fun e => (Cryptix.CertiAkita.V7.RowLog.key e.1, Cryptix.CertiBlake2b.P3Bridge.ofP3Digest e.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.encode

/--
info: def Cryptix.CertiAkita.V7.RowLog.Missing : {α : Type} →
  Cryptix.CertiAkita.V7.RowLog.Log →
    Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.RowLog.Program α → Prop :=
fun {α} l H p =>
  ∃ q,
    (q, Cryptix.CertiAkita.V7.WireHash.merklePart H q) ∈
        Cryptix.CertiAkita.V7.RowLog.history (Cryptix.CertiAkita.V7.WireHash.merklePart H) p ∧
      Cryptix.CertiAkita.V7.RowLog.lookup l q ≠ some (Cryptix.CertiAkita.V7.WireHash.merklePart H q)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Missing

/--
info: structure Cryptix.CertiAkita.V7.RowLog.Opening : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.V7.RowLog.Opening.root : Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.V7.RowLog.Opening.dims : Array Cryptix.CertiFRI.Dimensions
  Cryptix.CertiAkita.V7.RowLog.Opening.idx : ℕ
  Cryptix.CertiAkita.V7.RowLog.Opening.rows : Array (Array Cryptix.CertiFRI.P3.Fp5Model)
  Cryptix.CertiAkita.V7.RowLog.Opening.path : List Cryptix.CertiFRI.P3.Digest64
constructor:
  Cryptix.CertiAkita.V7.RowLog.Opening.mk (root : Cryptix.CertiFRI.P3.Digest64)
    (dims : Array Cryptix.CertiFRI.Dimensions) (idx : ℕ) (rows : Array (Array Cryptix.CertiFRI.P3.Fp5Model))
    (path : List Cryptix.CertiFRI.P3.Digest64) : Cryptix.CertiAkita.V7.RowLog.Opening
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Opening

/--
info: def Cryptix.CertiAkita.V7.RowLog.Opening.program : Cryptix.CertiAkita.V7.RowLog.Opening →
  Cryptix.CertiAkita.V7.RowLog.Program Bool :=
fun o => Cryptix.CertiFRI.Oracle.verifyOpeningM o.root o.dims o.idx o.rows o.path
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Opening.program

/--
info: def Cryptix.CertiAkita.V7.RowLog.Opening.Valid : Cryptix.CertiAkita.V7.RowLog.Opening →
  Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun o H =>
  Cryptix.CertiFRI.Merkle.verifyOpening (Cryptix.CertiAkita.V7.WireHash.trees H) o.root o.dims o.idx o.rows o.path =
    true
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Opening.Valid

/--
info: def Cryptix.CertiAkita.V7.RowLog.Opening.cost : Cryptix.CertiAkita.V7.RowLog.Opening → ℕ :=
fun o => 3 * Cryptix.CertiFRI.Merkle.maxLogHeight o.dims.toList + 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Opening.cost

/--
info: def Cryptix.CertiAkita.V7.RowLog.inputPath : (u : Cryptix.CertiAkita.V7.PcsStep.Run) →
  Fin u.P.queries → Fin u.P.batches → Cryptix.CertiAkita.V7.RowLog.Opening :=
fun u t b =>
  { root := (u.msg 0).inputRoots b, dims := u.P.dims b,
    idx := u.idx t >>> (u.P.n - Cryptix.CertiFRI.Merkle.maxLogHeight (u.P.dims b).toList), rows := u.pf.inputRows b t,
    path := u.pf.inputPaths b t }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.inputPath

/--
info: def Cryptix.CertiAkita.V7.RowLog.friPath : (u : Cryptix.CertiAkita.V7.PcsStep.Run) →
  Fin u.P.queries → ℕ → Cryptix.CertiAkita.V7.RowLog.Opening :=
fun u t i =>
  { root := (u.msg (i + 1)).commitRoot, dims := u.P.commitDims i, idx := u.idx t >>> u.P.cum (i + 1),
    rows := #[u.P.encRow (u.row i t)], path := u.pf.commitPaths i t }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.friPath

/--
info: def Cryptix.CertiAkita.V7.RowLog.InputMiss : Cryptix.CertiAkita.V7.RowLog.Log →
  Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.PcsStep.Run → Prop :=
fun l H u =>
  ∃ t j,
    ∃ (_ : j ≤ u.P.rounds),
      ∃ k,
        Cryptix.CertiAkita.V7.RowLog.Missing l H
          (Cryptix.CertiAkita.V7.RowLog.inputPath u t (u.P.slot j k).batch).program
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.InputMiss

/--
info: def Cryptix.CertiAkita.V7.RowLog.FriMiss : Cryptix.CertiAkita.V7.RowLog.Log →
  Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.PcsStep.Run → Prop :=
fun l H u =>
  ∃ t i,
    ∃ (_ : i < u.P.rounds),
      Cryptix.CertiAkita.V7.RowLog.Missing l H (Cryptix.CertiAkita.V7.RowLog.friPath u t i).program
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.FriMiss

/--
info: def Cryptix.CertiAkita.V7.RowLog.snapshot : Finset Cryptix.CertiAkita.V7.RowLog.Query →
  Cryptix.CertiAkita.V7.RowLog.Tree → Cryptix.CertiAkita.V7.RowLog.Log :=
fun S T => List.map (fun q => (q, T q)) S.toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.snapshot

/--
info: def Cryptix.CertiAkita.V7.RowLog.Clash : Finset Cryptix.CertiAkita.V7.RowLog.Query →
  Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun S H =>
  ∃ q ∈ S,
    ∃ r ∈ S,
      Cryptix.CertiAkita.V7.RowLog.key q ≠ Cryptix.CertiAkita.V7.RowLog.key r ∧
        H (Cryptix.CertiAkita.V7.RowLog.key q) = H (Cryptix.CertiAkita.V7.RowLog.key r)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Clash

/--
info: def Cryptix.CertiAkita.V7.RowLog.Outside : Finset Cryptix.CertiAkita.V7.RowLog.Query →
  Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.RowLog.Opening → Prop :=
fun S H o =>
  o.Valid H ∧
    Cryptix.CertiAkita.V7.Support.Rows.Plain o.rows.toList ∧
      (Cryptix.CertiAkita.V7.RowLog.wire o.program).QueryBound 97 ∧
        ∃ q ∉ S,
          (Cryptix.CertiAkita.V7.RowLog.key q, H (Cryptix.CertiAkita.V7.RowLog.key q)) ∈
            Cryptix.CertiAkita.OracleReplay.trace H (Cryptix.CertiAkita.V7.RowLog.wire o.program)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Outside

/--
info: def Cryptix.CertiAkita.V7.RowLog.InputOutside : Finset Cryptix.CertiAkita.V7.RowLog.Query →
  Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.PcsStep.Run → Prop :=
fun S H u =>
  ∃ t j,
    ∃ (_ : j ≤ u.P.rounds),
      ∃ k, Cryptix.CertiAkita.V7.RowLog.Outside S H (Cryptix.CertiAkita.V7.RowLog.inputPath u t (u.P.slot j k).batch)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.InputOutside

/--
info: def Cryptix.CertiAkita.V7.RowLog.FriOutside : Finset Cryptix.CertiAkita.V7.RowLog.Query →
  Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.PcsStep.Run → Prop :=
fun S H u =>
  ∃ t i, ∃ (_ : i < u.P.rounds), Cryptix.CertiAkita.V7.RowLog.Outside S H (Cryptix.CertiAkita.V7.RowLog.friPath u t i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.FriOutside

/--
info: @[reducible] def Cryptix.CertiAkita.V7.RowLog.Selector : Type :=
Cryptix.CertiAkita.V7.RowLog.Tree → Cryptix.CertiAkita.V7.PinDraw.Pre → Finset Cryptix.CertiAkita.V7.RowLog.Query
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Selector

/--
info: def Cryptix.CertiAkita.V7.RowLog.interpret : Cryptix.CertiAkita.V7.RowLog.Selector →
  Cryptix.CertiAkita.V7.PrefixPrice.Interpret :=
fun choose T p => Cryptix.CertiAkita.V7.RowLog.com (Cryptix.CertiAkita.V7.RowLog.snapshot (choose T p) T)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.interpret

/--
info: @[reducible] def Cryptix.CertiAkita.V7.RowLog.Alternative : Type :=
Finset Cryptix.CertiAkita.V7.RowLog.Query →
  Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.PcsStep.Run → Prop
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Alternative

/--
info: def Cryptix.CertiAkita.V7.RowLog.exposure : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.RowLog.Selector →
            {W : Type} →
              (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                Cryptix.CertiAkita.V7.RowLog.Alternative → W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra b vk fallback choose {W} read alt w T =>
  ∃ a hdr π,
    read w = some a ∧
      Cryptix.CertiAkita.V7.PrefixPrice.accepted sys extra b vk fallback a T ∧
        a.batch.preamble.headers[0]? = some hdr ∧
          a.batch.proofs[0]? = some π ∧
            have H := Cryptix.CertiAkita.V7.PrefixPrice.physical sys extra fallback T;
            have S := choose (Cryptix.CertiAkita.V7.WireHash.merklePart H) a.batch.preamble;
            have f := Cryptix.CertiAkita.V7.PcsStep.frame (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H 0 π;
            ∃ (ok : f.Shape), f.Restored ok ∧ (Cryptix.CertiAkita.V7.RowLog.Clash S H ∨ alt S H (f.actual ok))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.exposure

/--
info: def Cryptix.CertiAkita.V7.RowLog.Limit : Cryptix.CertiAkita.V7.System5 →
  ℕ →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.RowLog.Selector → Cryptix.CertiAkita.V7.RowLog.Alternative → ℕ → ℝ → Prop :=
fun sys extra b vk fallback choose alt Q ε =>
  ∀ (U : Type) [inst : Fintype U] (attempt : U → Option Cryptix.CertiAkita.V7.Sponge.Attempt)
    (A :
      Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
        Cryptix.CertiAkita.V7.WireHash.Reply U),
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
        (Cryptix.CertiAkita.V7.RowLog.exposure sys extra b vk fallback choose attempt alt) ≤
      ε
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.Limit

/--
info: Cryptix.CertiAkita.V7.RowLog.key_injective : Function.Injective Cryptix.CertiAkita.V7.RowLog.key
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.key_injective

/--
info: Cryptix.CertiAkita.V7.RowLog.evaluation : ∀ (H : Cryptix.CertiAkita.V7.WireHash.Table)
  (q : Cryptix.CertiAkita.V7.RowLog.Query),
  Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H (Cryptix.CertiAkita.V7.RowLog.key q)) =
    Cryptix.CertiAkita.V7.WireHash.merklePart H q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.evaluation

/--
info: @Cryptix.CertiAkita.V7.RowLog.clean : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log},
  ¬Cryptix.CertiAkita.V7.RowLog.Collision l →
    ¬Cryptix.CertiFRI.Oracle.LogCollision Cryptix.CertiFRI.Oracle.hashObs (Cryptix.CertiAkita.V7.RowLog.entries l)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.clean

/--
info: @Cryptix.CertiAkita.V7.RowLog.lookup_mem : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log}
  {q : Cryptix.CertiAkita.V7.RowLog.Query} {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.RowLog.lookup l q = some d → (q, d) ∈ l
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.lookup_mem

/--
info: @Cryptix.CertiAkita.V7.RowLog.nodup : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log},
  Cryptix.CertiAkita.V7.RowLog.Distinct l → List.NodupKeys (Cryptix.CertiAkita.V7.RowLog.entries l)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.nodup

/--
info: @Cryptix.CertiAkita.V7.RowLog.lookup_of_mem : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log}
  {q : Cryptix.CertiAkita.V7.RowLog.Query} {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.RowLog.Distinct l → (q, d) ∈ l → Cryptix.CertiAkita.V7.RowLog.lookup l q = some d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.lookup_of_mem

/--
info: @Cryptix.CertiAkita.V7.RowLog.of_lookup : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log}
  {q : Cryptix.CertiAkita.V7.RowLog.Query} {d : Cryptix.CertiFRI.P3.Digest64} {r : Cryptix.CertiAkita.V7.RowLog.Query},
  Cryptix.CertiAkita.V7.RowLog.lookup l q = some d →
    Cryptix.CertiAkita.V7.RowLog.lookup l r = some d → q ≠ r → Cryptix.CertiAkita.V7.RowLog.Collision l
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.of_lookup

/--
info: @Cryptix.CertiAkita.V7.RowLog.physical_collision : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log}
  {H : Cryptix.CertiAkita.V7.WireHash.Table},
  Cryptix.CertiAkita.V7.RowLog.Coherent l (Cryptix.CertiAkita.V7.WireHash.merklePart H) →
    Cryptix.CertiAkita.V7.RowLog.Collision l →
      ∃ q r d,
        (q, d) ∈ l ∧
          (r, d) ∈ l ∧
            Cryptix.CertiAkita.V7.RowLog.key q ≠ Cryptix.CertiAkita.V7.RowLog.key r ∧
              H (Cryptix.CertiAkita.V7.RowLog.key q) = H (Cryptix.CertiAkita.V7.RowLog.key r)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.physical_collision

/--
info: @Cryptix.CertiAkita.V7.RowLog.calls_result : ∀ {α : Type} (T : Cryptix.CertiAkita.V7.RowLog.Tree)
  (p : Cryptix.CertiAkita.V7.RowLog.Program α),
  Cryptix.CertiFRI.Oracle.OracleComp.run T (Cryptix.CertiAkita.V7.RowLog.calls p) =
    Cryptix.CertiFRI.Oracle.OracleComp.run (Cryptix.CertiAkita.V7.RowLog.answer T) p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.calls_result

/--
info: @Cryptix.CertiAkita.V7.RowLog.wire_result : ∀ {α : Type} (H : Cryptix.CertiAkita.V7.WireHash.Table)
  (p : Cryptix.CertiAkita.V7.RowLog.Program α),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.V7.RowLog.wire p) =
    Cryptix.CertiFRI.Oracle.OracleComp.run
      (Cryptix.CertiAkita.V7.RowLog.answer (Cryptix.CertiAkita.V7.WireHash.merklePart H)) p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.wire_result

/--
info: @Cryptix.CertiAkita.V7.RowLog.wire_trace : ∀ {α : Type} (H : Cryptix.CertiAkita.V7.WireHash.Table)
  (p : Cryptix.CertiAkita.V7.RowLog.Program α),
  Cryptix.CertiAkita.OracleReplay.trace H (Cryptix.CertiAkita.V7.RowLog.wire p) =
    List.map Cryptix.CertiAkita.V7.RowLog.encode
      (Cryptix.CertiAkita.V7.RowLog.history (Cryptix.CertiAkita.V7.WireHash.merklePart H) p)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.wire_trace

/--
info: @Cryptix.CertiAkita.V7.RowLog.history_coherent : ∀ {α : Type} (T : Cryptix.CertiAkita.V7.RowLog.Tree)
  (p : Cryptix.CertiAkita.V7.RowLog.Program α),
  Cryptix.CertiAkita.V7.RowLog.Coherent (Cryptix.CertiAkita.V7.RowLog.history T p) T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.history_coherent

/--
info: @Cryptix.CertiAkita.V7.RowLog.wire_bound : ∀ {α : Type} (p : Cryptix.CertiAkita.V7.RowLog.Program α) {n : ℕ},
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound p n → (Cryptix.CertiAkita.V7.RowLog.wire p).QueryBound n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.wire_bound

/--
info: @Cryptix.CertiAkita.V7.RowLog.history_bound : ∀ {α : Type} (H : Cryptix.CertiAkita.V7.WireHash.Table)
  (p : Cryptix.CertiAkita.V7.RowLog.Program α) {n : ℕ},
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound p n →
    (Cryptix.CertiAkita.V7.RowLog.history (Cryptix.CertiAkita.V7.WireHash.merklePart H) p).length ≤ n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.history_bound

/--
info: @Cryptix.CertiAkita.V7.RowLog.physical_call : ∀ {α : Type} (H : Cryptix.CertiAkita.V7.WireHash.Table)
  (p : Cryptix.CertiAkita.V7.RowLog.Program α) (q : Cryptix.CertiAkita.V7.RowLog.Query),
  (q, Cryptix.CertiAkita.V7.WireHash.merklePart H q) ∈
      Cryptix.CertiAkita.V7.RowLog.history (Cryptix.CertiAkita.V7.WireHash.merklePart H) p →
    (Cryptix.CertiAkita.V7.RowLog.key q, H (Cryptix.CertiAkita.V7.RowLog.key q)) ∈
      Cryptix.CertiAkita.OracleReplay.trace H (Cryptix.CertiAkita.V7.RowLog.wire p)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.physical_call

/--
info: @Cryptix.CertiAkita.V7.RowLog.recorded : ∀ {α : Type} (H : Cryptix.CertiAkita.V7.WireHash.Table)
  (p : Cryptix.CertiAkita.V7.RowLog.Program α) {l : Cryptix.CertiAkita.V7.RowLog.Log},
  ¬Cryptix.CertiAkita.V7.RowLog.Missing l H p →
    Cryptix.CertiFRI.Oracle.OracleComp.Outcome p (Cryptix.CertiAkita.V7.RowLog.entries l)
      (Cryptix.CertiFRI.Oracle.OracleComp.run
        (Cryptix.CertiAkita.V7.RowLog.answer (Cryptix.CertiAkita.V7.WireHash.merklePart H)) p)
      (Cryptix.CertiAkita.V7.RowLog.entries l)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.recorded

/--
info: @Cryptix.CertiAkita.V7.RowLog.absent : ∀ {α : Type} (H : Cryptix.CertiAkita.V7.WireHash.Table)
  (p : Cryptix.CertiAkita.V7.RowLog.Program α) {l : Cryptix.CertiAkita.V7.RowLog.Log},
  Cryptix.CertiAkita.V7.RowLog.Distinct l →
    Cryptix.CertiAkita.V7.RowLog.Missing l H p →
      ∃ q,
        (Cryptix.CertiAkita.V7.RowLog.key q, H (Cryptix.CertiAkita.V7.RowLog.key q)) ∈
            Cryptix.CertiAkita.OracleReplay.trace H (Cryptix.CertiAkita.V7.RowLog.wire p) ∧
          (q, Cryptix.CertiAkita.V7.WireHash.merklePart H q) ∉ l
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.absent

/--
info: Cryptix.CertiAkita.V7.RowLog.Opening.result : ∀ (o : Cryptix.CertiAkita.V7.RowLog.Opening)
  (H : Cryptix.CertiAkita.V7.WireHash.Table),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.V7.RowLog.wire o.program) =
    Cryptix.CertiFRI.Merkle.verifyOpening (Cryptix.CertiAkita.V7.WireHash.trees H) o.root o.dims o.idx o.rows o.path
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.Opening.result

/--
info: Cryptix.CertiAkita.V7.RowLog.Opening.budget : ∀ (o : Cryptix.CertiAkita.V7.RowLog.Opening),
  (Cryptix.CertiAkita.V7.RowLog.wire o.program).QueryBound o.cost
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.Opening.budget

/--
info: Cryptix.CertiAkita.V7.RowLog.Opening.bound : ∀ (o : Cryptix.CertiAkita.V7.RowLog.Opening)
  (H : Cryptix.CertiAkita.V7.WireHash.Table),
  (Cryptix.CertiAkita.OracleReplay.trace H (Cryptix.CertiAkita.V7.RowLog.wire o.program)).length ≤ o.cost
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.Opening.bound

/--
info: Cryptix.CertiAkita.V7.RowLog.Opening.plain : ∀ (o : Cryptix.CertiAkita.V7.RowLog.Opening),
  Cryptix.CertiAkita.V7.Support.Rows.Plain o.rows.toList →
    Cryptix.CertiAkita.V7.Support.Only Cryptix.CertiAkita.V7.Support.Rows.Query o.program
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.Opening.plain

/--
info: Cryptix.CertiAkita.V7.RowLog.Opening.shown : ∀ (o : Cryptix.CertiAkita.V7.RowLog.Opening)
  (H : Cryptix.CertiAkita.V7.WireHash.Table) {l : Cryptix.CertiAkita.V7.RowLog.Log},
  o.Valid H →
    ¬Cryptix.CertiAkita.V7.RowLog.Missing l H o.program →
      Cryptix.CertiFRI.Oracle.Opens (Cryptix.CertiAkita.V7.RowLog.entries l) o.root o.dims o.idx o.rows
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.Opening.shown

/--
info: Cryptix.CertiAkita.V7.RowLog.Opening.actual : ∀ (H : Cryptix.CertiAkita.V7.WireHash.Table) {n : ℕ}
  {root : Cryptix.CertiFRI.P3.Digest64} {dims : Array Cryptix.CertiFRI.Dimensions} {indices : Fin n → ℕ}
  {rows : Fin n → Array (Array Cryptix.CertiFRI.P3.Fp5Model)} {paths : Fin n → List Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiFRI.Merkle.verifyOpenings (Cryptix.CertiAkita.V7.WireHash.trees H) root dims (Array.ofFn indices)
        (Array.ofFn rows) (Array.ofFn paths) =
      true →
    ∀ (t : Fin n), { root := root, dims := dims, idx := indices t, rows := rows t, path := paths t }.Valid H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.Opening.actual

/--
info: @Cryptix.CertiAkita.V7.RowLog.input_valid : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  f.Restored ok →
    ∀ (t : Fin (f.actual ok).P.queries) (b : Fin (f.actual ok).P.batches),
      (Cryptix.CertiAkita.V7.RowLog.inputPath (f.actual ok) t b).Valid f.H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.input_valid

/--
info: @Cryptix.CertiAkita.V7.RowLog.fri_valid : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  f.Restored ok →
    ∀ (t : Fin (f.actual ok).P.queries) {i : ℕ},
      i < (f.actual ok).P.rounds → (Cryptix.CertiAkita.V7.RowLog.friPath (f.actual ok) t i).Valid f.H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.fri_valid

/--
info: Cryptix.CertiAkita.V7.RowLog.input_cost : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run) (t : Fin u.P.queries)
  (b : Fin u.P.batches), (Cryptix.CertiAkita.V7.RowLog.inputPath u t b).cost ≤ 3 * u.P.n + 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.input_cost

/--
info: Cryptix.CertiAkita.V7.RowLog.fri_cost : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run) (t : Fin u.P.queries) (i : ℕ),
  (Cryptix.CertiAkita.V7.RowLog.friPath u t i).cost ≤ 3 * u.P.n + 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.fri_cost

/--
info: @Cryptix.CertiAkita.V7.RowLog.input_plain : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape}
  (t : Fin (f.actual ok).P.queries) (b : Fin (f.actual ok).P.batches),
  Cryptix.CertiAkita.V7.Support.Rows.Plain (Cryptix.CertiAkita.V7.RowLog.inputPath (f.actual ok) t b).rows.toList
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.input_plain

/--
info: @Cryptix.CertiAkita.V7.RowLog.fri_plain : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape}
  (t : Fin (f.actual ok).P.queries) (i : ℕ),
  Cryptix.CertiAkita.V7.Support.Rows.Plain (Cryptix.CertiAkita.V7.RowLog.friPath (f.actual ok) t i).rows.toList
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.fri_plain

/--
info: @Cryptix.CertiAkita.V7.RowLog.input_row : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log}
  (u : Cryptix.CertiAkita.V7.PcsStep.Run) (t : Fin u.P.queries) {j : ℕ},
  j ≤ u.P.rounds →
    ∀ (k : Fin (u.P.numClaims j)),
      ¬Cryptix.CertiAkita.V7.RowLog.Collision l →
        (have o := Cryptix.CertiAkita.V7.RowLog.inputPath u t (u.P.slot j k).batch;
          Cryptix.CertiFRI.Oracle.Opens (Cryptix.CertiAkita.V7.RowLog.entries l) o.root o.dims o.idx o.rows) →
          have slot := u.P.slot j k;
          Cryptix.CertiAkita.V7.RowLog.com l ((u.msg 0).inputRoots slot.batch) (u.P.dims slot.batch) slot.matrix
              (u.idx t >>> u.P.cum j) =
            (u.pf.inputRows slot.batch t)[slot.matrix]?
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.input_row

/--
info: @Cryptix.CertiAkita.V7.RowLog.fri_row : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log} (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (t : Fin u.P.queries) (i : ℕ),
  ¬Cryptix.CertiAkita.V7.RowLog.Collision l →
    (have o := Cryptix.CertiAkita.V7.RowLog.friPath u t i;
      Cryptix.CertiFRI.Oracle.Opens (Cryptix.CertiAkita.V7.RowLog.entries l) o.root o.dims o.idx o.rows) →
      Cryptix.CertiAkita.V7.RowLog.com l (u.msg (i + 1)).commitRoot (u.P.commitDims i) 0 (u.idx t >>> u.P.cum (i + 1)) =
        some (u.P.encRow (u.row i t))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.fri_row

/--
info: @Cryptix.CertiAkita.V7.RowLog.input : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log} {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {ok : f.Shape},
  f.Restored ok →
    (f.actual ok).InputFault (Cryptix.CertiAkita.V7.RowLog.com l) →
      Cryptix.CertiAkita.V7.RowLog.Collision l ∨ Cryptix.CertiAkita.V7.RowLog.InputMiss l f.H (f.actual ok)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.input

/--
info: @Cryptix.CertiAkita.V7.RowLog.fri : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log} {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {ok : f.Shape},
  f.Restored ok →
    (f.actual ok).FriFault (Cryptix.CertiAkita.V7.RowLog.com l) →
      Cryptix.CertiAkita.V7.RowLog.Collision l ∨ Cryptix.CertiAkita.V7.RowLog.FriMiss l f.H (f.actual ok)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.fri

/--
info: @Cryptix.CertiAkita.V7.RowLog.present : ∀ {S : Finset Cryptix.CertiAkita.V7.RowLog.Query}
  {T : Cryptix.CertiAkita.V7.RowLog.Tree} {q : Cryptix.CertiAkita.V7.RowLog.Query} {d : Cryptix.CertiFRI.P3.Digest64},
  (q, d) ∈ Cryptix.CertiAkita.V7.RowLog.snapshot S T ↔ q ∈ S ∧ T q = d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.present

/--
info: Cryptix.CertiAkita.V7.RowLog.coherent : ∀ (S : Finset Cryptix.CertiAkita.V7.RowLog.Query)
  (T : Cryptix.CertiAkita.V7.RowLog.Tree),
  Cryptix.CertiAkita.V7.RowLog.Coherent (Cryptix.CertiAkita.V7.RowLog.snapshot S T) T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.coherent

/--
info: Cryptix.CertiAkita.V7.RowLog.distinct : ∀ (S : Finset Cryptix.CertiAkita.V7.RowLog.Query)
  (T : Cryptix.CertiAkita.V7.RowLog.Tree),
  Cryptix.CertiAkita.V7.RowLog.Distinct (Cryptix.CertiAkita.V7.RowLog.snapshot S T)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.distinct

/--
info: Cryptix.CertiAkita.V7.RowLog.clash_iff : ∀ (S : Finset Cryptix.CertiAkita.V7.RowLog.Query)
  (H : Cryptix.CertiAkita.V7.WireHash.Table),
  Cryptix.CertiAkita.V7.RowLog.Collision
      (Cryptix.CertiAkita.V7.RowLog.snapshot S (Cryptix.CertiAkita.V7.WireHash.merklePart H)) ↔
    Cryptix.CertiAkita.V7.RowLog.Clash S H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.clash_iff

/--
info: @Cryptix.CertiAkita.V7.RowLog.outside : ∀ {S : Finset Cryptix.CertiAkita.V7.RowLog.Query}
  {H : Cryptix.CertiAkita.V7.WireHash.Table} {o : Cryptix.CertiAkita.V7.RowLog.Opening},
  o.Valid H →
    Cryptix.CertiAkita.V7.Support.Rows.Plain o.rows.toList →
      o.cost ≤ 97 →
        Cryptix.CertiAkita.V7.RowLog.Missing
            (Cryptix.CertiAkita.V7.RowLog.snapshot S (Cryptix.CertiAkita.V7.WireHash.merklePart H)) H o.program →
          Cryptix.CertiAkita.V7.RowLog.Outside S H o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.outside

/--
info: @Cryptix.CertiAkita.V7.RowLog.input_physical : ∀ {S : Finset Cryptix.CertiAkita.V7.RowLog.Query}
  {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  f.Restored ok →
    (f.actual ok).InputFault
        (Cryptix.CertiAkita.V7.RowLog.com
          (Cryptix.CertiAkita.V7.RowLog.snapshot S (Cryptix.CertiAkita.V7.WireHash.merklePart f.H))) →
      Cryptix.CertiAkita.V7.RowLog.Clash S f.H ∨ Cryptix.CertiAkita.V7.RowLog.InputOutside S f.H (f.actual ok)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.input_physical

/--
info: @Cryptix.CertiAkita.V7.RowLog.fri_physical : ∀ {S : Finset Cryptix.CertiAkita.V7.RowLog.Query}
  {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  f.Restored ok →
    (f.actual ok).FriFault
        (Cryptix.CertiAkita.V7.RowLog.com
          (Cryptix.CertiAkita.V7.RowLog.snapshot S (Cryptix.CertiAkita.V7.WireHash.merklePart f.H))) →
      Cryptix.CertiAkita.V7.RowLog.Clash S f.H ∨ Cryptix.CertiAkita.V7.RowLog.FriOutside S f.H (f.actual ok)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.fri_physical

/--
info: Cryptix.CertiAkita.V7.RowLog.input_part : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (fallback : Cryptix.CertiAkita.V7.WireHash.Table) (choose : Cryptix.CertiAkita.V7.RowLog.Selector) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) (w : W) (T : Cryptix.CertiAkita.V7.PinDraw.World sys extra),
  Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk fallback (Cryptix.CertiAkita.V7.RowLog.interpret choose) read
      Cryptix.CertiAkita.V7.PcsPart.Site.input w T →
    Cryptix.CertiAkita.V7.RowLog.exposure sys extra b vk fallback choose read Cryptix.CertiAkita.V7.RowLog.InputOutside
      w T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.input_part

/--
info: Cryptix.CertiAkita.V7.RowLog.fri_part : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (fallback : Cryptix.CertiAkita.V7.WireHash.Table) (choose : Cryptix.CertiAkita.V7.RowLog.Selector) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) (w : W) (T : Cryptix.CertiAkita.V7.PinDraw.World sys extra),
  Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk fallback (Cryptix.CertiAkita.V7.RowLog.interpret choose) read
      Cryptix.CertiAkita.V7.PcsPart.Site.fri w T →
    Cryptix.CertiAkita.V7.RowLog.exposure sys extra b vk fallback choose read Cryptix.CertiAkita.V7.RowLog.FriOutside w
      T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.fri_part

/--
info: @Cryptix.CertiAkita.V7.RowLog.input_limit : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {fallback : Cryptix.CertiAkita.V7.WireHash.Table} {choose : Cryptix.CertiAkita.V7.RowLog.Selector} {Q : ℕ} {ε : ℝ},
  Cryptix.CertiAkita.V7.RowLog.Limit sys extra b vk fallback choose Cryptix.CertiAkita.V7.RowLog.InputOutside Q ε →
    Cryptix.CertiAkita.V7.PcsPart.Limit sys extra b vk fallback (Cryptix.CertiAkita.V7.RowLog.interpret choose) Q
      Cryptix.CertiAkita.V7.PcsPart.Site.input ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.input_limit

/--
info: @Cryptix.CertiAkita.V7.RowLog.fri_limit : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {fallback : Cryptix.CertiAkita.V7.WireHash.Table} {choose : Cryptix.CertiAkita.V7.RowLog.Selector} {Q : ℕ} {ε : ℝ},
  Cryptix.CertiAkita.V7.RowLog.Limit sys extra b vk fallback choose Cryptix.CertiAkita.V7.RowLog.FriOutside Q ε →
    Cryptix.CertiAkita.V7.PcsPart.Limit sys extra b vk fallback (Cryptix.CertiAkita.V7.RowLog.interpret choose) Q
      Cryptix.CertiAkita.V7.PcsPart.Site.fri ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.fri_limit

/--
info: 'Cryptix.CertiAkita.V7.RowLog.key_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.key_injective

/--
info: 'Cryptix.CertiAkita.V7.RowLog.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.evaluation

/--
info: 'Cryptix.CertiAkita.V7.RowLog.clean' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.clean

/--
info: 'Cryptix.CertiAkita.V7.RowLog.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.lookup_mem

/--
info: 'Cryptix.CertiAkita.V7.RowLog.nodup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.nodup

/--
info: 'Cryptix.CertiAkita.V7.RowLog.lookup_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.lookup_of_mem

/--
info: 'Cryptix.CertiAkita.V7.RowLog.of_lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.of_lookup

/--
info: 'Cryptix.CertiAkita.V7.RowLog.physical_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.physical_collision

/--
info: 'Cryptix.CertiAkita.V7.RowLog.calls_result' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.calls_result

/--
info: 'Cryptix.CertiAkita.V7.RowLog.wire_result' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.wire_result

/--
info: 'Cryptix.CertiAkita.V7.RowLog.wire_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.wire_trace

/--
info: 'Cryptix.CertiAkita.V7.RowLog.history_coherent' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.history_coherent

/--
info: 'Cryptix.CertiAkita.V7.RowLog.wire_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.wire_bound

/--
info: 'Cryptix.CertiAkita.V7.RowLog.history_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.history_bound

/--
info: 'Cryptix.CertiAkita.V7.RowLog.physical_call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.physical_call

/--
info: 'Cryptix.CertiAkita.V7.RowLog.recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.recorded

/--
info: 'Cryptix.CertiAkita.V7.RowLog.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.absent

/--
info: 'Cryptix.CertiAkita.V7.RowLog.Opening.result' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.Opening.result

/--
info: 'Cryptix.CertiAkita.V7.RowLog.Opening.budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.Opening.budget

/--
info: 'Cryptix.CertiAkita.V7.RowLog.Opening.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.Opening.bound

/--
info: 'Cryptix.CertiAkita.V7.RowLog.Opening.plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.Opening.plain

/--
info: 'Cryptix.CertiAkita.V7.RowLog.Opening.shown' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.Opening.shown

/--
info: 'Cryptix.CertiAkita.V7.RowLog.Opening.actual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.Opening.actual

/--
info: 'Cryptix.CertiAkita.V7.RowLog.input_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.input_valid

/--
info: 'Cryptix.CertiAkita.V7.RowLog.fri_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.fri_valid

/--
info: 'Cryptix.CertiAkita.V7.RowLog.input_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.input_cost

/--
info: 'Cryptix.CertiAkita.V7.RowLog.fri_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.fri_cost

/--
info: 'Cryptix.CertiAkita.V7.RowLog.input_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.input_plain

/--
info: 'Cryptix.CertiAkita.V7.RowLog.fri_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.fri_plain

/--
info: 'Cryptix.CertiAkita.V7.RowLog.input_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.input_row

/--
info: 'Cryptix.CertiAkita.V7.RowLog.fri_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.fri_row

/--
info: 'Cryptix.CertiAkita.V7.RowLog.input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.input

/--
info: 'Cryptix.CertiAkita.V7.RowLog.fri' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.fri

/--
info: 'Cryptix.CertiAkita.V7.RowLog.present' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.present

/--
info: 'Cryptix.CertiAkita.V7.RowLog.coherent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.coherent

/--
info: 'Cryptix.CertiAkita.V7.RowLog.distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.distinct

/--
info: 'Cryptix.CertiAkita.V7.RowLog.clash_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.clash_iff

/--
info: 'Cryptix.CertiAkita.V7.RowLog.outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.outside

/--
info: 'Cryptix.CertiAkita.V7.RowLog.input_physical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.input_physical

/--
info: 'Cryptix.CertiAkita.V7.RowLog.fri_physical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.fri_physical

/--
info: 'Cryptix.CertiAkita.V7.RowLog.input_part' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.input_part

/--
info: 'Cryptix.CertiAkita.V7.RowLog.fri_part' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.fri_part

/--
info: 'Cryptix.CertiAkita.V7.RowLog.input_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.input_limit

/--
info: 'Cryptix.CertiAkita.V7.RowLog.fri_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.fri_limit
