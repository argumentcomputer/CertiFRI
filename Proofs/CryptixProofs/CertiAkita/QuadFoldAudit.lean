import CryptixProofs.CertiAkita.QuadFoldHonest

/-! First-fold authentication events, error budget and honest response. -/

set_option pp.proofs true
set_option pp.proofs.threshold 4096
attribute [local irreducible] Cryptix.CertiAkita.QuadLane.price Cryptix.CertiAkita.QuadDraw.cost

/--
info: def Cryptix.CertiAkita.QuadFold.sourceRow : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F →
    Cryptix.CertiAkita.QuadRoot.Profile → Vector Cryptix.CertiAkita.QuadField.F 256 :=
fun s cells a =>
  Cryptix.CertiAkita.QuadMatrixCommit.outer s (Cryptix.CertiAkita.QuadMatrixCommit.images s cells a.width a.width)
    a.width
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.sourceRow

/--
info: def Cryptix.CertiAkita.QuadFold.commitment : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F → Cryptix.CertiAkita.QuadRoot.Profile → Cryptix.CertiAkita.QuadRoot.Row :=
fun s cells a => Cryptix.CertiAkita.QuadCompress.compress s (Cryptix.CertiAkita.QuadFold.sourceRow s cells a)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.commitment

/--
info: def Cryptix.CertiAkita.QuadFold.base : Cryptix.CertiAkita.QuadRoot.Packet → Cryptix.CertiAkita.QuadRoot.Packet :=
fun b => { ctx := b.ctx, cm := b.cm, air := b.air, tail := b.tail.extract 0 (b.tail.size - 256) }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.base

/--
info: def Cryptix.CertiAkita.QuadFold.image : Cryptix.CertiAkita.QuadRoot.Packet → ByteArray :=
fun b => b.tail.extract (b.tail.size - 256) b.tail.size
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.image

/--
info: structure Cryptix.CertiAkita.QuadFold.Statement : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadFold.Statement.root : Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.QuadFold.Statement.request : Cryptix.CertiAkita.QuadWire.Request
  Cryptix.CertiAkita.QuadFold.Statement.opening : Cryptix.CertiAkita.QuadRoot.Row
constructor:
  Cryptix.CertiAkita.QuadFold.Statement.mk (root : Cryptix.CertiFRI.P3.Digest64)
    (request : Cryptix.CertiAkita.QuadWire.Request) (opening : Cryptix.CertiAkita.QuadRoot.Row) :
    Cryptix.CertiAkita.QuadFold.Statement
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Statement

/--
info: def Cryptix.CertiAkita.QuadFold.foldTag : String :=
"IX.Akita.QFold01"
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.foldTag

/--
info: def Cryptix.CertiAkita.QuadFold.Statement.parts : Cryptix.CertiAkita.QuadFold.Statement → List ByteArray :=
fun s =>
  [s.root.toBytes, s.request.bytes, Cryptix.CertiAkita.QuadProduct.encodeRow s.opening, Cryptix.CertiAkita.Fp128.le 4 0]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Statement.parts

/--
info: def Cryptix.CertiAkita.QuadFold.seed : Cryptix.CertiAkita.QuadFold.Statement → Cryptix.CertiFRI.P3.Digest64 :=
fun s => Cryptix.CertiAkita.WideAir.hashParts Cryptix.CertiAkita.QuadFold.foldTag s.parts
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.seed

/--
info: def Cryptix.CertiAkita.QuadFold.lane : Cryptix.CertiFRI.P3.Digest64 →
  Fin 2048 → Cryptix.CertiAkita.QuadShell.Challenge :=
fun d i =>
  Cryptix.CertiAkita.QuadShell.draw
    (Cryptix.CertiBlake2b.P3Bridge.ofP3Digest
      (Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.QLane01" [d.toBytes, Cryptix.CertiAkita.Fp128.le 8 ↑i]))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.lane

/--
info: structure Cryptix.CertiAkita.QuadFold.Issue : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadFold.Issue.air : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult
  Cryptix.CertiAkita.QuadFold.Issue.checked : Cryptix.CertiAkita.QuadKernel.Checked
  Cryptix.CertiAkita.QuadFold.Issue.opening : Cryptix.CertiAkita.QuadRoot.Row
  Cryptix.CertiAkita.QuadFold.Issue.challenge : Cryptix.CertiFRI.P3.Digest64
constructor:
  Cryptix.CertiAkita.QuadFold.Issue.mk (air : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult)
    (checked : Cryptix.CertiAkita.QuadKernel.Checked) (opening : Cryptix.CertiAkita.QuadRoot.Row)
    (challenge : Cryptix.CertiFRI.P3.Digest64) : Cryptix.CertiAkita.QuadFold.Issue
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Issue

/--
info: def Cryptix.CertiAkita.QuadFold.Issue.statement : Cryptix.CertiAkita.QuadFold.Issue →
  Cryptix.CertiAkita.QuadFold.Statement :=
fun out => { root := out.air.root0, request := out.checked.request, opening := out.opening }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Issue.statement

/--
info: def Cryptix.CertiAkita.QuadFold.issueWith : Cryptix.CertiWHIR.WhirHashOracle →
  (Cryptix.CertiAkita.QuadRoot.Key → Cryptix.CertiFRI.P3.Digest64) →
    Cryptix.CertiAkita.QuadWire.Channel →
      (Cryptix.CertiAkita.QuadFold.Statement → Cryptix.CertiFRI.P3.Digest64) →
        Cryptix.CertiAkita.WideAir.Public →
          Cryptix.CertiAkita.QuadRoot.Packet → Option Cryptix.CertiAkita.QuadFold.Issue :=
fun A R H S x b => do
  guard (b.size < 100000)
  let row ← Cryptix.CertiAkita.QuadRoot.parse? (Cryptix.CertiAkita.QuadFold.image b)
  let __x ← Cryptix.CertiAkita.QuadRoot.reduceWith A R H x (Cryptix.CertiAkita.QuadFold.base b)
  match __x with
    | (o, c) =>
      pure
        { air := o, checked := c, opening := row,
          challenge := S { root := o.root0, request := c.request, opening := row } }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.issueWith

/--
info: def Cryptix.CertiAkita.QuadFold.Ready : {W : Type} →
  Cryptix.CertiAkita.QuadFold.Policy →
    Cryptix.CertiAkita.QuadFold.Reader W →
      W →
        Cryptix.CertiAkita.LinkPath.Hash →
          Cryptix.CertiAkita.QuadRoot.Key →
            Cryptix.CertiAkita.QuadFold.Issue → Array Cryptix.CertiAkita.QuadField.F → Prop :=
fun {W} P read w H k out s =>
  have p := P.trial H out;
  Cryptix.CertiAkita.QuadSetup.Receipt k.profile.capacity s ∧
    Cryptix.CertiAkita.QuadFold.TableOpens s k (P.table H out) ∧
      Cryptix.CertiAkita.QuadFold.Checks s k out H p (read w H p)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Ready

/--
info: def Cryptix.CertiAkita.QuadFold.Conflict : {W : Type} →
  Cryptix.CertiAkita.QuadFold.Policy →
    Cryptix.CertiAkita.QuadFold.Reader W →
      W →
        Cryptix.CertiAkita.LinkPath.Hash →
          Cryptix.CertiAkita.QuadRoot.Key →
            Cryptix.CertiAkita.QuadFold.Issue → Array Cryptix.CertiAkita.QuadField.F → Prop :=
fun {W} P read w H k out s =>
  have p := P.trial H out;
  Cryptix.CertiAkita.QuadFold.SourceConflict s k.profile (P.table H out).cells p.cells ∨
    Cryptix.CertiAkita.QuadFold.ResponseConflict s p H out.challenge (read w H p)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Conflict

/--
info: def Cryptix.CertiAkita.QuadFold.Unresolved : {W : Type} →
  Cryptix.CertiAkita.QuadFold.Policy →
    Cryptix.CertiAkita.QuadFold.Reader W →
      Cryptix.CertiWHIR.WhirHashOracle →
        Cryptix.CertiAkita.WideAir.Public →
          W → Cryptix.CertiAkita.QuadRoot.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun {W} P read A x w b H =>
  ∃ out k,
    Cryptix.CertiAkita.QuadFold.issue A H x b = some out ∧
      (Cryptix.CertiAkita.QuadFold.base b).key? = some k ∧
        ((¬∃ s, Cryptix.CertiAkita.QuadFold.Ready P read w H k out s) ∨
          ∃ s,
            Cryptix.CertiAkita.QuadFold.Ready P read w H k out s ∧
              Cryptix.CertiAkita.QuadFold.Conflict P read w H k out s)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Unresolved

/--
info: def Cryptix.CertiAkita.QuadFold.Failure : Cryptix.CertiAkita.QuadFold.Policy →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.QuadRoot.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun P A x b H =>
  ∃ out,
    Cryptix.CertiAkita.QuadFold.issue A H x b = some out ∧
      ¬Cryptix.CertiAkita.QuadGame.Correct (P.source (Cryptix.CertiAkita.QuadRootSplit.roots H)) out.air out.checked
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Failure

/--
info: def Cryptix.CertiAkita.QuadFold.LinkFault : Cryptix.CertiAkita.QuadFold.Policy →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.QuadRoot.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun P A x b H =>
  have X := P.source (Cryptix.CertiAkita.QuadRootSplit.roots H);
  Cryptix.CertiAkita.QuadGame.Failure X A x (Cryptix.CertiAkita.QuadFold.base b).link H ∧
    ¬Cryptix.CertiAkita.QuadGame.OpeningError X A x (Cryptix.CertiAkita.QuadFold.base b).link H
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.LinkFault

/--
info: structure Cryptix.CertiAkita.QuadFold.Table : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadFold.Table.profile : Cryptix.CertiAkita.QuadRoot.Profile
  Cryptix.CertiAkita.QuadFold.Table.cells : Array Cryptix.CertiAkita.QuadField.F
constructor:
  Cryptix.CertiAkita.QuadFold.Table.mk (profile : Cryptix.CertiAkita.QuadRoot.Profile)
    (cells : Array Cryptix.CertiAkita.QuadField.F) : Cryptix.CertiAkita.QuadFold.Table
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Table

/--
info: def Cryptix.CertiAkita.QuadFold.extent : Cryptix.CertiAkita.QuadRoot.Profile → ℕ :=
fun a => a.width * a.width * 1024
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.extent

/--
info: def Cryptix.CertiAkita.QuadFold.Table.atCell : Cryptix.CertiAkita.QuadFold.Table →
  ℕ → ℕ → Cryptix.CertiAkita.QuadField.K :=
fun t i j => Cryptix.CertiAkita.QuadField.scalar (t.cells.getD (i + 2 ^ (t.profile.nv / 2) * j) 0)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Table.atCell

/--
info: structure Cryptix.CertiAkita.QuadFold.Policy : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadFold.Policy.tables : Cryptix.CertiAkita.LinkPath.Hash →
      Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.QuadFold.Table
  Cryptix.CertiAkita.QuadFold.Policy.book : Cryptix.CertiAkita.QuadFold.Book
constructor:
  Cryptix.CertiAkita.QuadFold.Policy.mk
    (tables : Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.QuadFold.Table)
    (book : Cryptix.CertiAkita.QuadFold.Book) : Cryptix.CertiAkita.QuadFold.Policy
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Policy

/--
info: @[reducible] def Cryptix.CertiAkita.QuadFold.Reader : Type → Type :=
fun W =>
  W →
    Cryptix.CertiAkita.LinkPath.Hash →
      (p : Cryptix.CertiAkita.QuadFold.Problem) → Cryptix.CertiAkita.QuadPartial.Response p.profile
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Reader

/--
info: def Cryptix.CertiAkita.QuadFold.Policy.source : Cryptix.CertiAkita.QuadFold.Policy →
  Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.QuadColumn.Source :=
fun P G d => (P.tables G d).atCell
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Policy.source

/--
info: def Cryptix.CertiAkita.QuadFold.Policy.table : Cryptix.CertiAkita.QuadFold.Policy →
  Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.QuadFold.Issue → Cryptix.CertiAkita.QuadFold.Table :=
fun P H out => P.tables (Cryptix.CertiAkita.QuadRootSplit.roots H) out.air.root0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Policy.table

/--
info: def Cryptix.CertiAkita.QuadFold.Policy.trial : Cryptix.CertiAkita.QuadFold.Policy →
  Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.QuadFold.Issue → Cryptix.CertiAkita.QuadFold.Problem :=
fun P H out => P.book (Cryptix.CertiAkita.QuadLane.rest H) out.challenge
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Policy.trial

/--
info: def Cryptix.CertiAkita.QuadFold.Small : (p : Cryptix.CertiAkita.QuadFold.Problem) →
  Cryptix.CertiAkita.QuadPartial.Response p.profile → Prop :=
fun p z => ∀ (j : Fin (8 * p.profile.width)) (k : Fin 1024), (ZMod.valMinAbs (z j k)).natAbs ≤ 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Small

/--
info: def Cryptix.CertiAkita.QuadFold.Problem.response : (p : Cryptix.CertiAkita.QuadFold.Problem) →
  Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.QuadPartial.Response p.profile :=
fun p H d => Cryptix.CertiAkita.QuadPartial.Z p.profile p.cells (p.challenges H d)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Problem.response

/--
info: structure Cryptix.CertiAkita.QuadFold.TableOpens (s : Array Cryptix.CertiAkita.QuadField.F)
  (k : Cryptix.CertiAkita.QuadRoot.Key) (t : Cryptix.CertiAkita.QuadFold.Table) : Prop
number of parameters: 3
fields:
  Cryptix.CertiAkita.QuadFold.TableOpens.profile : t.profile = k.profile
  Cryptix.CertiAkita.QuadFold.TableOpens.fits : t.cells.size ≤ Cryptix.CertiAkita.QuadFold.extent k.profile
  Cryptix.CertiAkita.QuadFold.TableOpens.source : Cryptix.CertiAkita.QuadFold.commitment s t.cells k.profile = k.row
constructor:
  Cryptix.CertiAkita.QuadFold.TableOpens.mk {s : Array Cryptix.CertiAkita.QuadField.F}
    {k : Cryptix.CertiAkita.QuadRoot.Key} {t : Cryptix.CertiAkita.QuadFold.Table} (profile : t.profile = k.profile)
    (fits : t.cells.size ≤ Cryptix.CertiAkita.QuadFold.extent k.profile)
    (source : Cryptix.CertiAkita.QuadFold.commitment s t.cells k.profile = k.row) :
    Cryptix.CertiAkita.QuadFold.TableOpens s k t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.TableOpens

/--
info: structure Cryptix.CertiAkita.QuadFold.Checks (s : Array Cryptix.CertiAkita.QuadField.F)
  (k : Cryptix.CertiAkita.QuadRoot.Key) (out : Cryptix.CertiAkita.QuadFold.Issue) (H : Cryptix.CertiAkita.LinkPath.Hash)
  (p : Cryptix.CertiAkita.QuadFold.Problem) (z : Cryptix.CertiAkita.QuadPartial.Response p.profile) : Prop
number of parameters: 6
fields:
  Cryptix.CertiAkita.QuadFold.Checks.profile : p.profile = k.profile
  Cryptix.CertiAkita.QuadFold.Checks.fits : p.cells.size ≤ Cryptix.CertiAkita.QuadFold.extent k.profile
  Cryptix.CertiAkita.QuadFold.Checks.point : p.point =
      List.map Cryptix.CertiAkita.QuadField.model out.checked.request.point.toList
  Cryptix.CertiAkita.QuadFold.Checks.source : Cryptix.CertiAkita.QuadFold.commitment s p.cells k.profile = k.row
  Cryptix.CertiAkita.QuadFold.Checks.opening : Cryptix.CertiAkita.QuadPartial.opening s p.profile p.reported =
      out.opening
  Cryptix.CertiAkita.QuadFold.Checks.direct : Cryptix.CertiAkita.QuadPartial.dEval p.profile p.point p.reported =
      Cryptix.CertiAkita.QuadField.model out.checked.request.value
  Cryptix.CertiAkita.QuadFold.Checks.height : Cryptix.CertiAkita.QuadFold.Small p z
  Cryptix.CertiAkita.QuadFold.Checks.image : Cryptix.CertiAkita.QuadPartial.A s p.profile z = fun j =>
      ∑ i,
        Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.iota (p.challenges H out.challenge i))
          (Cryptix.CertiAkita.QuadPartial.T s p.cells p.profile i) j
  Cryptix.CertiAkita.QuadFold.Checks.folded : Cryptix.CertiAkita.QuadPartial.contract p.profile p.point
        (Cryptix.CertiAkita.QuadPartial.G p.profile z) =
      fun j =>
      ∑ i,
        Cryptix.CertiAkita.QuadTrace.convolution
          (Cryptix.CertiAkita.QuadPartial.liftCarrier (p.challenges H out.challenge i)) (p.reported i) j
constructor:
  Cryptix.CertiAkita.QuadFold.Checks.mk {s : Array Cryptix.CertiAkita.QuadField.F} {k : Cryptix.CertiAkita.QuadRoot.Key}
    {out : Cryptix.CertiAkita.QuadFold.Issue} {H : Cryptix.CertiAkita.LinkPath.Hash}
    {p : Cryptix.CertiAkita.QuadFold.Problem} {z : Cryptix.CertiAkita.QuadPartial.Response p.profile}
    (profile : p.profile = k.profile) (fits : p.cells.size ≤ Cryptix.CertiAkita.QuadFold.extent k.profile)
    (point : p.point = List.map Cryptix.CertiAkita.QuadField.model out.checked.request.point.toList)
    (source : Cryptix.CertiAkita.QuadFold.commitment s p.cells k.profile = k.row)
    (opening : Cryptix.CertiAkita.QuadPartial.opening s p.profile p.reported = out.opening)
    (direct :
      Cryptix.CertiAkita.QuadPartial.dEval p.profile p.point p.reported =
        Cryptix.CertiAkita.QuadField.model out.checked.request.value)
    (height : Cryptix.CertiAkita.QuadFold.Small p z)
    (image :
      Cryptix.CertiAkita.QuadPartial.A s p.profile z = fun j =>
        ∑ i,
          Cryptix.CertiAkita.QuadTrace.convolution
            (Cryptix.CertiAkita.QuadPartial.iota (p.challenges H out.challenge i))
            (Cryptix.CertiAkita.QuadPartial.T s p.cells p.profile i) j)
    (folded :
      Cryptix.CertiAkita.QuadPartial.contract p.profile p.point (Cryptix.CertiAkita.QuadPartial.G p.profile z) =
        fun j =>
        ∑ i,
          Cryptix.CertiAkita.QuadTrace.convolution
            (Cryptix.CertiAkita.QuadPartial.liftCarrier (p.challenges H out.challenge i)) (p.reported i) j) :
    Cryptix.CertiAkita.QuadFold.Checks s k out H p z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Checks

/--
info: def Cryptix.CertiAkita.QuadFold.SourceConflict : Array Cryptix.CertiAkita.QuadField.F →
  Cryptix.CertiAkita.QuadRoot.Profile →
    Array Cryptix.CertiAkita.QuadField.F → Array Cryptix.CertiAkita.QuadField.F → Prop :=
fun s a cells other =>
  Cryptix.CertiAkita.QuadMatrixCommit.Collision s cells other a.width a.width ∨
    Cryptix.CertiAkita.QuadCompress.Collision s (Cryptix.CertiAkita.QuadFold.sourceRow s cells a)
      (Cryptix.CertiAkita.QuadFold.sourceRow s other a)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.SourceConflict

/--
info: def Cryptix.CertiAkita.QuadFold.ResponseConflict : Array Cryptix.CertiAkita.QuadField.F →
  (p : Cryptix.CertiAkita.QuadFold.Problem) →
    Cryptix.CertiAkita.LinkPath.Hash →
      Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.QuadPartial.Response p.profile → Prop :=
fun s p H d z =>
  have y := p.response H d;
  z ≠ y ∧
    Cryptix.CertiAkita.QuadFold.Small p z ∧
      Cryptix.CertiAkita.QuadFold.Small p y ∧
        Cryptix.CertiAkita.QuadPartial.A s p.profile z = Cryptix.CertiAkita.QuadPartial.A s p.profile y
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.ResponseConflict

/--
info: def Cryptix.CertiAkita.QuadFold.point : Cryptix.CertiAkita.QuadFold.Issue → List Cryptix.CertiAkita.QuadField.L :=
fun out => List.map Cryptix.CertiAkita.QuadField.model out.checked.request.point.toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.point

/--
info: def Cryptix.CertiAkita.QuadFold.honest : Cryptix.CertiAkita.QuadRoot.Profile →
  Array Cryptix.CertiAkita.QuadField.F → List Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadFold.Problem :=
fun a cells pt => { profile := a, cells := cells, point := pt, reported := Cryptix.CertiAkita.QuadPartial.e a cells pt }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.honest

/--
info: def Cryptix.CertiAkita.QuadFold.answers : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiAkita.QuadFold.Issue →
    (a : Cryptix.CertiAkita.QuadRoot.Profile) → Fin a.width → Cryptix.CertiBlake2b.Digest64 :=
fun H out a i => H (Cryptix.CertiAkita.QuadLane.addr out.challenge (Cryptix.CertiAkita.QuadLane.index a i))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.answers

/--
info: def Cryptix.CertiAkita.QuadFold.lanes : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiAkita.QuadFold.Issue →
    (a : Cryptix.CertiAkita.QuadRoot.Profile) → Cryptix.CertiAkita.QuadPartial.Challenges a :=
fun H out a => Cryptix.CertiAkita.QuadPartial.draws a (Cryptix.CertiAkita.QuadFold.answers H out a)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.lanes

/--
info: def Cryptix.CertiAkita.QuadFold.response : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiAkita.QuadFold.Issue →
    (a : Cryptix.CertiAkita.QuadRoot.Profile) →
      Array Cryptix.CertiAkita.QuadField.F → Cryptix.CertiAkita.QuadPartial.Response a :=
fun H out a cells => Cryptix.CertiAkita.QuadPartial.Z a cells (Cryptix.CertiAkita.QuadFold.lanes H out a)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.response

/--
info: structure Cryptix.CertiAkita.QuadFold.SourceData (s cells : Array Cryptix.CertiAkita.QuadField.F)
  (k : Cryptix.CertiAkita.QuadRoot.Key) (out : Cryptix.CertiAkita.QuadFold.Issue) : Prop
number of parameters: 4
fields:
  Cryptix.CertiAkita.QuadFold.SourceData.setup : Cryptix.CertiAkita.QuadSetup.derive? k.profile.capacity = some s
  Cryptix.CertiAkita.QuadFold.SourceData.fits : cells.size ≤ Cryptix.CertiAkita.QuadFold.extent k.profile
  Cryptix.CertiAkita.QuadFold.SourceData.commitment : Cryptix.CertiAkita.QuadFold.commitment s cells k.profile = k.row
  Cryptix.CertiAkita.QuadFold.SourceData.opening : Cryptix.CertiAkita.QuadPartial.opening s k.profile
        (Cryptix.CertiAkita.QuadPartial.e k.profile cells (Cryptix.CertiAkita.QuadFold.point out)) =
      out.opening
  Cryptix.CertiAkita.QuadFold.SourceData.value : Cryptix.CertiAkita.QuadCube.evaluate k.profile.nv
        (Cryptix.CertiAkita.QuadDot.embedded (Cryptix.CertiAkita.QuadPartial.grid k.profile cells))
        (Cryptix.CertiAkita.QuadFold.point out) =
      Cryptix.CertiAkita.QuadField.model out.checked.request.value
constructor:
  Cryptix.CertiAkita.QuadFold.SourceData.mk {s cells : Array Cryptix.CertiAkita.QuadField.F}
    {k : Cryptix.CertiAkita.QuadRoot.Key} {out : Cryptix.CertiAkita.QuadFold.Issue}
    (setup : Cryptix.CertiAkita.QuadSetup.derive? k.profile.capacity = some s)
    (fits : cells.size ≤ Cryptix.CertiAkita.QuadFold.extent k.profile)
    (commitment : Cryptix.CertiAkita.QuadFold.commitment s cells k.profile = k.row)
    (opening :
      Cryptix.CertiAkita.QuadPartial.opening s k.profile
          (Cryptix.CertiAkita.QuadPartial.e k.profile cells (Cryptix.CertiAkita.QuadFold.point out)) =
        out.opening)
    (value :
      Cryptix.CertiAkita.QuadCube.evaluate k.profile.nv
          (Cryptix.CertiAkita.QuadDot.embedded (Cryptix.CertiAkita.QuadPartial.grid k.profile cells))
          (Cryptix.CertiAkita.QuadFold.point out) =
        Cryptix.CertiAkita.QuadField.model out.checked.request.value) :
    Cryptix.CertiAkita.QuadFold.SourceData s cells k out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.SourceData

/--
info: def Cryptix.CertiAkita.QuadFold.Limbs : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Cryptix.CertiAkita.QuadPartial.Response a → Prop :=
fun a z =>
  ∀ (j : Fin (8 * a.width)) (k : Fin 1024),
    (ZMod.valMinAbs (z j k)).natAbs ≤ a.width * 64 * 32768 ∧
      a.width * 64 * 32768 ≤ 2 ^ 32 ∧
        ∑ i, 65536 ^ ↑i * Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadPartial.shortDigit (z j k) i) =
          z j k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Limbs

/--
info: def Cryptix.CertiAkita.QuadFold.Honest : Cryptix.CertiAkita.QuadFold.Issue →
  Cryptix.CertiAkita.QuadRoot.Key → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun out k H =>
  ∀ (s cells : Array Cryptix.CertiAkita.QuadField.F),
    Cryptix.CertiAkita.QuadFold.SourceData s cells k out →
      have u := Cryptix.CertiAkita.QuadFold.sourceRow s cells k.profile;
      have z := Cryptix.CertiAkita.QuadFold.response H out k.profile cells;
      Cryptix.CertiAkita.QuadSetup.Receipt k.profile.capacity s ∧
        Cryptix.CertiAkita.QuadMatrixCommit.Receipt s cells k.profile.width k.profile.width u.toArray ∧
          Cryptix.CertiAkita.QuadFold.TableOpens s k { profile := k.profile, cells := cells } ∧
            Cryptix.CertiAkita.QuadFold.Checks s k out H
                (Cryptix.CertiAkita.QuadFold.honest k.profile cells (Cryptix.CertiAkita.QuadFold.point out)) z ∧
              Cryptix.CertiAkita.QuadPartial.FirstFold s cells k.profile (Cryptix.CertiAkita.QuadFold.point out)
                  (Cryptix.CertiAkita.QuadFold.lanes H out k.profile) z ∧
                Cryptix.CertiAkita.QuadFold.Limbs k.profile z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Honest

/--
info: def Cryptix.CertiAkita.QuadFold.Problem.predicted : Cryptix.CertiAkita.QuadFold.Problem →
  Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.QuadShell.Challenge :=
fun p H d => if hit : ∃ v, p.Solves H d v then Classical.choose hit else Vector.replicate 256 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Problem.predicted

/--
info: @[reducible] def Cryptix.CertiAkita.QuadFold.Book : Type :=
Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.QuadFold.Problem
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Book

/--
info: def Cryptix.CertiAkita.QuadFold.pick : Cryptix.CertiAkita.QuadFold.Book → Cryptix.CertiAkita.QuadLane.Pick :=
fun P G d =>
  have p := P G d;
  Cryptix.CertiAkita.QuadLane.index p.profile p.choose
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.pick

/--
info: def Cryptix.CertiAkita.QuadFold.target : Cryptix.CertiAkita.QuadFold.Book →
  Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.QuadLane.Target :=
fun P G d x => (P (Cryptix.CertiAkita.QuadLane.rest G) d).predicted G d
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.target

/--
info: def Cryptix.CertiAkita.QuadFold.Predicted : Cryptix.CertiAkita.QuadFold.Book →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun P d H =>
  have i := Cryptix.CertiAkita.QuadFold.pick P (Cryptix.CertiAkita.QuadLane.rest H) d;
  Cryptix.CertiAkita.QuadLane.draw H d i =
    Cryptix.CertiAkita.QuadFold.target P (Cryptix.CertiAkita.QuadLane.mask (Cryptix.CertiAkita.QuadFold.pick P) H) d i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Predicted

/--
info: def Cryptix.CertiAkita.QuadFold.selected : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAir.Public →
    Cryptix.CertiAkita.QuadRoot.Packet → Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiFRI.P3.Digest64 :=
fun A x b H =>
  (Option.map Cryptix.CertiAkita.QuadFold.Issue.challenge (Cryptix.CertiAkita.QuadFold.issue A H x b)).getD default
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.selected

/--
info: structure Cryptix.CertiAkita.QuadFold.Problem : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadFold.Problem.profile : Cryptix.CertiAkita.QuadRoot.Profile
  Cryptix.CertiAkita.QuadFold.Problem.cells : Array Cryptix.CertiAkita.QuadField.F
  Cryptix.CertiAkita.QuadFold.Problem.point : List Cryptix.CertiAkita.QuadField.L
  Cryptix.CertiAkita.QuadFold.Problem.reported : Cryptix.CertiAkita.QuadPartial.Partial self.profile
constructor:
  Cryptix.CertiAkita.QuadFold.Problem.mk (profile : Cryptix.CertiAkita.QuadRoot.Profile)
    (cells : Array Cryptix.CertiAkita.QuadField.F) (point : List Cryptix.CertiAkita.QuadField.L)
    (reported : Cryptix.CertiAkita.QuadPartial.Partial profile) : Cryptix.CertiAkita.QuadFold.Problem
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Problem

/--
info: def Cryptix.CertiAkita.QuadFold.Problem.honest : (p : Cryptix.CertiAkita.QuadFold.Problem) →
  Cryptix.CertiAkita.QuadPartial.Partial p.profile :=
fun p => Cryptix.CertiAkita.QuadPartial.e p.profile p.cells p.point
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Problem.honest

/--
info: def Cryptix.CertiAkita.QuadFold.Problem.diff : (p : Cryptix.CertiAkita.QuadFold.Problem) →
  Fin p.profile.width → Fin 256 → Cryptix.CertiAkita.QuadField.L :=
fun p i => p.reported i - p.honest i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Problem.diff

/--
info: def Cryptix.CertiAkita.QuadFold.Problem.choose : (p : Cryptix.CertiAkita.QuadFold.Problem) → Fin p.profile.width :=
fun p =>
  if h : ∃ i, p.diff i ≠ 0 then Classical.choose h else ⟨0, Cryptix.CertiAkita.QuadFold.Problem.choose._proof_1 p⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Problem.choose

/--
info: def Cryptix.CertiAkita.QuadFold.Problem.term : (p : Cryptix.CertiAkita.QuadFold.Problem) →
  Fin p.profile.width → Cryptix.CertiAkita.QuadShell.Challenge → Fin 256 → Cryptix.CertiAkita.QuadField.L :=
fun p i v =>
  Cryptix.CertiAkita.QuadTrace.convolution
    (Cryptix.CertiAkita.QuadPartial.liftCarrier (Cryptix.CertiAkita.QuadProduct.lift (Vector.get v))) (p.diff i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Problem.term

/--
info: def Cryptix.CertiAkita.QuadFold.Problem.drawAt : (p : Cryptix.CertiAkita.QuadFold.Problem) →
  Cryptix.CertiAkita.LinkPath.Hash →
    Cryptix.CertiFRI.P3.Digest64 → Fin p.profile.width → Cryptix.CertiAkita.QuadShell.Challenge :=
fun p H d i => Cryptix.CertiAkita.QuadLane.draw H d (Cryptix.CertiAkita.QuadLane.index p.profile i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Problem.drawAt

/--
info: def Cryptix.CertiAkita.QuadFold.Problem.challenges : (p : Cryptix.CertiAkita.QuadFold.Problem) →
  Cryptix.CertiAkita.LinkPath.Hash →
    Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.QuadPartial.Challenges p.profile :=
fun p H d i => Cryptix.CertiAkita.QuadProduct.lift (Vector.get (p.drawAt H d i))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Problem.challenges

/--
info: def Cryptix.CertiAkita.QuadFold.Problem.Vanishes : Cryptix.CertiAkita.QuadFold.Problem →
  Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiFRI.P3.Digest64 → Prop :=
fun p H d => ∑ i, p.term i (p.drawAt H d i) = 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Problem.Vanishes

/--
info: def Cryptix.CertiAkita.QuadFold.Problem.Folded : Cryptix.CertiAkita.QuadFold.Problem →
  Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiFRI.P3.Digest64 → Prop :=
fun p H d =>
  have c := p.challenges H d;
  Cryptix.CertiAkita.QuadPartial.contract p.profile p.point
      (Cryptix.CertiAkita.QuadPartial.G p.profile (Cryptix.CertiAkita.QuadPartial.Z p.profile p.cells c)) =
    fun j =>
    ∑ i, Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.liftCarrier (c i)) (p.reported i) j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Problem.Folded

/--
info: def Cryptix.CertiAkita.QuadFold.Problem.others : Cryptix.CertiAkita.QuadFold.Problem →
  Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiFRI.P3.Digest64 → Fin 256 → Cryptix.CertiAkita.QuadField.L :=
fun p H d => ∑ i ∈ Finset.univ.erase p.choose, p.term i (p.drawAt H d i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Problem.others

/--
info: def Cryptix.CertiAkita.QuadFold.Problem.Solves : Cryptix.CertiAkita.QuadFold.Problem →
  Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.QuadShell.Challenge → Prop :=
fun p H d v => Cryptix.CertiAkita.QuadShell.Valid v ∧ p.term p.choose v + p.others H d = 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Problem.Solves

/--
info: def Cryptix.CertiAkita.QuadFold.Live : Cryptix.CertiAkita.QuadFold.Statement → Prop :=
fun s => s.request.point.size = 30 ∨ s.request.point.size = 32
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Live

/--
info: def Cryptix.CertiAkita.QuadFold.address : (s : Cryptix.CertiAkita.QuadFold.Statement) →
  Cryptix.CertiAkita.QuadFold.Live s → Cryptix.CertiAkita.LinkDigest.Space :=
fun s live =>
  { personal := Cryptix.CertiAkita.QuadFold.foldTag.toUTF8, message := Cryptix.CertiAkita.LinkDigest.payload s.parts,
    personalSize := Cryptix.CertiAkita.QuadFold.address._proof_2,
    messageBound := Cryptix.CertiAkita.QuadFold.address._proof_3 s live }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.address

/--
info: def Cryptix.CertiAkita.QuadFold.oracle : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiAkita.QuadFold.Statement → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun H s =>
  if live : Cryptix.CertiAkita.QuadFold.Live s then
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H (Cryptix.CertiAkita.QuadFold.address s live))
  else Cryptix.CertiAkita.QuadFold.seed s
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.oracle

/--
info: def Cryptix.CertiAkita.QuadFold.issue : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.LinkPath.Hash →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.QuadRoot.Packet → Option Cryptix.CertiAkita.QuadFold.Issue :=
fun A H x b =>
  Cryptix.CertiAkita.QuadFold.issueWith A (Cryptix.CertiAkita.QuadRoot.oracle H) (Cryptix.CertiAkita.QuadPath.channel H)
    (Cryptix.CertiAkita.QuadFold.oracle H) x b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.issue

/--
info: structure Cryptix.CertiAkita.QuadFold.Run (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (b : Cryptix.CertiAkita.QuadRoot.Packet) (H : Cryptix.CertiAkita.LinkPath.Hash)
  (out : Cryptix.CertiAkita.QuadFold.Issue) (k : Cryptix.CertiAkita.QuadRoot.Key)
  (a : Cryptix.CertiAkita.LinkAxis.Axes) : Prop
number of parameters: 7
fields:
  Cryptix.CertiAkita.QuadFold.Run.cap : b.size < 100000
  Cryptix.CertiAkita.QuadFold.Run.image : Cryptix.CertiAkita.QuadFold.image b =
      Cryptix.CertiAkita.QuadProduct.encodeRow out.opening
  Cryptix.CertiAkita.QuadFold.Run.source : Cryptix.CertiAkita.QuadRoot.Run A x (Cryptix.CertiAkita.QuadFold.base b) H
      out.air out.checked k a
  Cryptix.CertiAkita.QuadFold.Run.live : Cryptix.CertiAkita.QuadFold.Live out.statement
  Cryptix.CertiAkita.QuadFold.Run.challenge : out.challenge =
      Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H (Cryptix.CertiAkita.QuadFold.address out.statement self.live))
constructor:
  Cryptix.CertiAkita.QuadFold.Run.mk {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
    {b : Cryptix.CertiAkita.QuadRoot.Packet} {H : Cryptix.CertiAkita.LinkPath.Hash}
    {out : Cryptix.CertiAkita.QuadFold.Issue} {k : Cryptix.CertiAkita.QuadRoot.Key}
    {a : Cryptix.CertiAkita.LinkAxis.Axes} (cap : b.size < 100000)
    (image : Cryptix.CertiAkita.QuadFold.image b = Cryptix.CertiAkita.QuadProduct.encodeRow out.opening)
    (source : Cryptix.CertiAkita.QuadRoot.Run A x (Cryptix.CertiAkita.QuadFold.base b) H out.air out.checked k a)
    (live : Cryptix.CertiAkita.QuadFold.Live out.statement)
    (challenge :
      out.challenge =
        Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H (Cryptix.CertiAkita.QuadFold.address out.statement live))) :
    Cryptix.CertiAkita.QuadFold.Run A x b H out k a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Run

/--
info: def Cryptix.CertiAkita.QuadFold.cost : ℕ → ℝ :=
fun Q => Cryptix.CertiAkita.QuadDraw.cost Q + Cryptix.CertiAkita.QuadLane.price Q
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.cost

/--
info: def Cryptix.CertiAkita.QuadFold.Supported : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.QuadRoot.Packet → Cryptix.CertiAkita.QuadFold.Issue → Prop :=
fun H A x b out =>
  ∃ s,
    s.card ≤ 264344 ∧
      ∑ z ∈ s, Cryptix.CertiAkita.LinkCoin.Calls.blocks z ≤ 272728 ∧
        (out.checked.header.nv = 30 → s.card ≤ 132244 ∧ ∑ z ∈ s, Cryptix.CertiAkita.LinkCoin.Calls.blocks z ≤ 140626) ∧
          ∀ (G : Cryptix.CertiAkita.LinkPath.Hash),
            (∀ q ∈ s, G q = H q) →
              Cryptix.CertiAkita.QuadFold.issue A G x b = some out ∧
                ∀ (i : Fin 2048),
                  (↑i < if out.checked.header.nv = 30 then 1024 else 2048) →
                    Cryptix.CertiAkita.QuadLane.draw G out.challenge i =
                      Cryptix.CertiAkita.QuadLane.draw H out.challenge i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFold.Supported

/--
info: Cryptix.CertiAkita.QuadFold.issue_iff : ∀ (A : Cryptix.CertiWHIR.WhirHashOracle)
  (R : Cryptix.CertiAkita.QuadRoot.Key → Cryptix.CertiFRI.P3.Digest64) (H : Cryptix.CertiAkita.QuadWire.Channel)
  (S : Cryptix.CertiAkita.QuadFold.Statement → Cryptix.CertiFRI.P3.Digest64) (x : Cryptix.CertiAkita.WideAir.Public)
  (b : Cryptix.CertiAkita.QuadRoot.Packet) (out : Cryptix.CertiAkita.QuadFold.Issue),
  Cryptix.CertiAkita.QuadFold.issueWith A R H S x b = some out ↔
    b.size < 100000 ∧
      Cryptix.CertiAkita.QuadRoot.parse? (Cryptix.CertiAkita.QuadFold.image b) = some out.opening ∧
        Cryptix.CertiAkita.QuadRoot.reduceWith A R H x (Cryptix.CertiAkita.QuadFold.base b) =
            some (out.air, out.checked) ∧
          out.challenge = S out.statement
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.issue_iff

/--
info: @Cryptix.CertiAkita.QuadFold.Checks.matches : ∀ {s : Array Cryptix.CertiAkita.QuadField.F}
  {k : Cryptix.CertiAkita.QuadRoot.Key} {p : Cryptix.CertiAkita.QuadFold.Problem}
  {t : Cryptix.CertiAkita.QuadFold.Table} {out : Cryptix.CertiAkita.QuadFold.Issue}
  {H : Cryptix.CertiAkita.LinkPath.Hash} {z : Cryptix.CertiAkita.QuadPartial.Response p.profile}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.QuadRoot.Packet} {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.QuadFold.Checks s k out H p z →
    Cryptix.CertiAkita.QuadFold.TableOpens s k t →
      Cryptix.CertiAkita.QuadFold.Run A x b H out k a →
        ∀ (X : Cryptix.CertiAkita.QuadColumn.Source),
          X out.air.root0 = t.atCell →
            (∀ (i : ℕ), t.cells.getD i 0 = p.cells.getD i 0) →
              p.reported = p.honest → Cryptix.CertiAkita.QuadGame.Matches X out.air out.checked
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.Checks.matches

/--
info: @Cryptix.CertiAkita.QuadFold.link_fault : ∀ {out : Cryptix.CertiAkita.QuadFold.Issue}
  {H : Cryptix.CertiAkita.LinkPath.Hash} {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.QuadRoot.Packet} {P : Cryptix.CertiAkita.QuadFold.Policy},
  Cryptix.CertiAkita.QuadFold.issue A H x b = some out →
    ¬Cryptix.CertiAkita.QuadGame.Correct (P.source (Cryptix.CertiAkita.QuadRootSplit.roots H)) out.air out.checked →
      Cryptix.CertiAkita.QuadGame.Matches (P.source (Cryptix.CertiAkita.QuadRootSplit.roots H)) out.air out.checked →
        Cryptix.CertiAkita.QuadFold.LinkFault P A x b H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.link_fault

/--
info: @Cryptix.CertiAkita.QuadFold.split : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.QuadRoot.Packet} {W : Type}
  {P : Cryptix.CertiAkita.QuadFold.Policy} (read : Cryptix.CertiAkita.QuadFold.Reader W) (w : W),
  Cryptix.CertiAkita.QuadFold.Failure P A x b H →
    Cryptix.CertiAkita.QuadFold.Unresolved P read A x w b H ∨
      Cryptix.CertiAkita.QuadFold.LinkFault P A x b H ∨
        Cryptix.CertiAkita.QuadFold.Predicted P.book (Cryptix.CertiAkita.QuadFold.selected A x b H) H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.split

/--
info: Cryptix.CertiAkita.QuadFold.Problem.small : ∀ (p : Cryptix.CertiAkita.QuadFold.Problem)
  (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.QuadFold.Small p (p.response H d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.Problem.small

/--
info: @Cryptix.CertiAkita.QuadFold.Checks.source_cases : ∀ {s : Array Cryptix.CertiAkita.QuadField.F}
  {k : Cryptix.CertiAkita.QuadRoot.Key} {p : Cryptix.CertiAkita.QuadFold.Problem}
  {t : Cryptix.CertiAkita.QuadFold.Table} {out : Cryptix.CertiAkita.QuadFold.Issue}
  {H : Cryptix.CertiAkita.LinkPath.Hash} {z : Cryptix.CertiAkita.QuadPartial.Response p.profile},
  Cryptix.CertiAkita.QuadFold.TableOpens s k t →
    Cryptix.CertiAkita.QuadFold.Checks s k out H p z →
      (∀ (i : ℕ), t.cells.getD i 0 = p.cells.getD i 0) ∨
        Cryptix.CertiAkita.QuadFold.SourceConflict s k.profile t.cells p.cells
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.Checks.source_cases

/--
info: @Cryptix.CertiAkita.QuadFold.Checks.response_cases : ∀ {s : Array Cryptix.CertiAkita.QuadField.F}
  {k : Cryptix.CertiAkita.QuadRoot.Key} {p : Cryptix.CertiAkita.QuadFold.Problem}
  {out : Cryptix.CertiAkita.QuadFold.Issue} {H : Cryptix.CertiAkita.LinkPath.Hash}
  {z : Cryptix.CertiAkita.QuadPartial.Response p.profile},
  Cryptix.CertiAkita.QuadFold.Checks s k out H p z →
    p.Folded H out.challenge ∨ Cryptix.CertiAkita.QuadFold.ResponseConflict s p H out.challenge z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.Checks.response_cases

/--
info: Cryptix.CertiAkita.QuadFold.lane_blake : ∀ (out : Cryptix.CertiAkita.QuadFold.Issue)
  (a : Cryptix.CertiAkita.QuadRoot.Profile) (i : Fin a.width),
  Cryptix.CertiAkita.QuadShell.draw (Cryptix.CertiAkita.QuadFold.answers Cryptix.CertiAkita.LinkDigest.blake out a i) =
    Cryptix.CertiAkita.QuadFold.lane out.challenge (Cryptix.CertiAkita.QuadLane.index a i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.lane_blake

/--
info: Cryptix.CertiAkita.QuadFold.limbs : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (out : Cryptix.CertiAkita.QuadFold.Issue)
  (a : Cryptix.CertiAkita.QuadRoot.Profile) (cells : Array Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadFold.Limbs a (Cryptix.CertiAkita.QuadFold.response H out a cells)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.limbs

/--
info: Cryptix.CertiAkita.QuadFold.shape : ∀ (k : Cryptix.CertiAkita.QuadRoot.Key)
  (s cells : Array Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadSetup.Receipt k.profile.capacity s →
    cells.size ≤ Cryptix.CertiAkita.QuadFold.extent k.profile →
      Cryptix.CertiAkita.QuadMatrixCommit.Shape s cells k.profile.width k.profile.width
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.shape

/--
info: @Cryptix.CertiAkita.QuadFold.honest_of_run : ∀ {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.QuadRoot.Packet}
  {H : Cryptix.CertiAkita.LinkPath.Hash} {out : Cryptix.CertiAkita.QuadFold.Issue} {k : Cryptix.CertiAkita.QuadRoot.Key}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.QuadFold.Run A x b H out k a → Cryptix.CertiAkita.QuadFold.Honest out k H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.honest_of_run

/--
info: @Cryptix.CertiAkita.QuadFold.Problem.unique : ∀ {p : Cryptix.CertiAkita.QuadFold.Problem}
  {H : Cryptix.CertiAkita.LinkPath.Hash} {d : Cryptix.CertiFRI.P3.Digest64},
  p.reported ≠ p.honest → ∀ {u v : Cryptix.CertiAkita.QuadShell.Challenge}, p.Solves H d u → p.Solves H d v → u = v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.Problem.unique

/--
info: @Cryptix.CertiAkita.QuadFold.Problem.predicted_eq : ∀ {p : Cryptix.CertiAkita.QuadFold.Problem}
  {H : Cryptix.CertiAkita.LinkPath.Hash} {d : Cryptix.CertiFRI.P3.Digest64},
  p.reported ≠ p.honest → ∀ {v : Cryptix.CertiAkita.QuadShell.Challenge}, p.Solves H d v → v = p.predicted H d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.Problem.predicted_eq

/--
info: Cryptix.CertiAkita.QuadFold.Problem.others_masked : ∀ (p : Cryptix.CertiAkita.QuadFold.Problem)
  (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64) (pick : Cryptix.CertiAkita.QuadLane.Pick),
  pick (Cryptix.CertiAkita.QuadLane.rest H) d = Cryptix.CertiAkita.QuadLane.index p.profile p.choose →
    p.others (Cryptix.CertiAkita.QuadLane.mask pick H) d = p.others H d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.Problem.others_masked

/--
info: Cryptix.CertiAkita.QuadFold.Problem.hit : ∀ (p : Cryptix.CertiAkita.QuadFold.Problem)
  (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64) (pick : Cryptix.CertiAkita.QuadLane.Pick),
  pick (Cryptix.CertiAkita.QuadLane.rest H) d = Cryptix.CertiAkita.QuadLane.index p.profile p.choose →
    p.reported ≠ p.honest →
      p.Folded H d →
        Cryptix.CertiAkita.QuadLane.draw H d (pick (Cryptix.CertiAkita.QuadLane.rest H) d) =
          p.predicted (Cryptix.CertiAkita.QuadLane.mask pick H) d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.Problem.hit

/--
info: @Cryptix.CertiAkita.QuadFold.predicted : ∀ {P : Cryptix.CertiAkita.QuadFold.Book} {d : Cryptix.CertiFRI.P3.Digest64}
  {H : Cryptix.CertiAkita.LinkPath.Hash} (p : Cryptix.CertiAkita.QuadFold.Problem),
  P (Cryptix.CertiAkita.QuadLane.rest H) d = p →
    p.reported ≠ p.honest → p.Folded H d → Cryptix.CertiAkita.QuadFold.Predicted P d H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.predicted

/--
info: Cryptix.CertiAkita.QuadFold.rest_oracle : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash),
  Cryptix.CertiAkita.QuadFold.oracle (Cryptix.CertiAkita.QuadLane.rest H) = Cryptix.CertiAkita.QuadFold.oracle H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.rest_oracle

/--
info: Cryptix.CertiAkita.QuadFold.issue_rest : ∀ (A : Cryptix.CertiWHIR.WhirHashOracle) (H : Cryptix.CertiAkita.LinkPath.Hash)
  (x : Cryptix.CertiAkita.WideAir.Public) (b : Cryptix.CertiAkita.QuadRoot.Packet),
  Cryptix.CertiAkita.QuadFold.issue A (Cryptix.CertiAkita.QuadLane.rest H) x b =
    Cryptix.CertiAkita.QuadFold.issue A H x b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.issue_rest

/--
info: @Cryptix.CertiAkita.QuadFold.predicted_bound : ∀ {W : Type} [inst : Fintype W] (A : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (P : Cryptix.CertiAkita.QuadFold.Book)
  (bytes : W → Cryptix.CertiAkita.QuadRoot.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.QuadFold.Predicted P (Cryptix.CertiAkita.QuadFold.selected A x (bytes w) H) H) ≤
    Cryptix.CertiAkita.QuadLane.price Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.predicted_bound

/--
info: Cryptix.CertiAkita.QuadFold.Problem.chosen : ∀ (p : Cryptix.CertiAkita.QuadFold.Problem),
  p.reported ≠ p.honest → p.diff p.choose ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.Problem.chosen

/--
info: Cryptix.CertiAkita.QuadFold.Problem.vanishes : ∀ (p : Cryptix.CertiAkita.QuadFold.Problem)
  {H : Cryptix.CertiAkita.LinkPath.Hash} {d : Cryptix.CertiFRI.P3.Digest64}, p.Folded H d → p.Vanishes H d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.Problem.vanishes

/--
info: Cryptix.CertiAkita.QuadFold.Problem.solves : ∀ (p : Cryptix.CertiAkita.QuadFold.Problem)
  {H : Cryptix.CertiAkita.LinkPath.Hash} {d : Cryptix.CertiFRI.P3.Digest64},
  p.Vanishes H d → p.Solves H d (p.drawAt H d p.choose)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.Problem.solves

/--
info: Cryptix.CertiAkita.QuadFold.length : ∀ (s : Cryptix.CertiAkita.QuadFold.Statement),
  (Cryptix.CertiAkita.LinkDigest.payload s.parts).size = s.request.point.size * 32 + 452
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.length

/--
info: Cryptix.CertiAkita.QuadFold.seed_blocks : ∀ (s : Cryptix.CertiAkita.QuadFold.Statement)
  (live : Cryptix.CertiAkita.QuadFold.Live s),
  Cryptix.CertiAkita.LinkCoin.Calls.blocks (Cryptix.CertiAkita.QuadFold.address s live) = 12
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.seed_blocks

/--
info: Cryptix.CertiAkita.QuadFold.oracle_blake : Cryptix.CertiAkita.QuadFold.oracle Cryptix.CertiAkita.LinkDigest.blake =
  Cryptix.CertiAkita.QuadFold.seed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.oracle_blake

/--
info: Cryptix.CertiAkita.QuadFold.issue_blake : ∀ (A : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (b : Cryptix.CertiAkita.QuadRoot.Packet),
  Cryptix.CertiAkita.QuadFold.issue A Cryptix.CertiAkita.LinkDigest.blake x b =
    Cryptix.CertiAkita.QuadFold.issueWith A Cryptix.CertiAkita.QuadRoot.hash Cryptix.CertiAkita.QuadWire.concrete
      Cryptix.CertiAkita.QuadFold.seed x b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.issue_blake

/--
info: @Cryptix.CertiAkita.QuadFold.run : ∀ {A : Cryptix.CertiWHIR.WhirHashOracle} {H : Cryptix.CertiAkita.LinkPath.Hash}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.QuadRoot.Packet}
  {out : Cryptix.CertiAkita.QuadFold.Issue},
  Cryptix.CertiAkita.QuadFold.issue A H x b = some out → ∃ k a, Cryptix.CertiAkita.QuadFold.Run A x b H out k a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.run

/--
info: @Cryptix.CertiAkita.QuadFold.Run.point : ∀ {A : Cryptix.CertiWHIR.WhirHashOracle} {H : Cryptix.CertiAkita.LinkPath.Hash}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.QuadRoot.Packet}
  {out : Cryptix.CertiAkita.QuadFold.Issue} {k : Cryptix.CertiAkita.QuadRoot.Key}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.QuadFold.Run A x b H out k a → out.checked.request.point.size = k.profile.nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.Run.point

/--
info: @Cryptix.CertiAkita.QuadFold.Run.bytes : ∀ {A : Cryptix.CertiWHIR.WhirHashOracle} {H : Cryptix.CertiAkita.LinkPath.Hash}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.QuadRoot.Packet}
  {out : Cryptix.CertiAkita.QuadFold.Issue} {k : Cryptix.CertiAkita.QuadRoot.Key}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.QuadFold.Run A x b H out k a →
    b.ctx = k.ctx ∧
      b.cm = Cryptix.CertiAkita.QuadProduct.encodeRow k.row ∧
        b.tail.size = Cryptix.CertiAkita.QuadWire.size k.profile.nv + 32 + 256 ∧
          b.tail =
            (Cryptix.CertiAkita.QuadFold.base b).link.quad ++
                Cryptix.CertiAkita.QuadField.encode out.checked.request.value ++
              Cryptix.CertiAkita.QuadProduct.encodeRow out.opening
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.Run.bytes

/--
info: Cryptix.CertiAkita.QuadFold.lane_price_le : ∀ (Q : ℕ),
  Cryptix.CertiAkita.QuadLane.price Q ≤ (↑(Q + 36) / 2 ^ 128) ^ 2 / 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.lane_price_le

/--
info: Cryptix.CertiAkita.QuadFold.cost_le : ∀ (Q : ℕ),
  Q + 36 ≤ 2 ^ 64 → Cryptix.CertiAkita.QuadFold.cost Q ≤ 5 / 128 * (↑(Q + 36) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.cost_le

/--
info: @Cryptix.CertiAkita.QuadFold.reduction : ∀ {W : Type} [inst : Fintype W] (P : Cryptix.CertiAkita.QuadFold.Policy)
  (read : Cryptix.CertiAkita.QuadFold.Reader W) (A : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (bytes : W → Cryptix.CertiAkita.QuadRoot.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
      Cryptix.CertiAkita.QuadFold.Failure P A x (bytes w)) ≤
    (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
        Cryptix.CertiAkita.QuadFold.Unresolved P read A x w (bytes w)) +
      Cryptix.CertiAkita.QuadFold.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.reduction

/--
info: @Cryptix.CertiAkita.QuadFold.explicit_reduction : ∀ {W : Type} [inst : Fintype W]
  (P : Cryptix.CertiAkita.QuadFold.Policy) (read : Cryptix.CertiAkita.QuadFold.Reader W)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (bytes : W → Cryptix.CertiAkita.QuadRoot.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Q + 36 ≤ 2 ^ 64 →
    (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
        Cryptix.CertiAkita.QuadFold.Failure P A x (bytes w)) ≤
      (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
          Cryptix.CertiAkita.QuadFold.Unresolved P read A x w (bytes w)) +
        5 / 128 * (↑(Q + 36) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.explicit_reduction

/--
info: @Cryptix.CertiAkita.QuadFold.supported : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.QuadRoot.Packet}
  {out : Cryptix.CertiAkita.QuadFold.Issue},
  Cryptix.CertiAkita.QuadFold.issue A H x b = some out → Cryptix.CertiAkita.QuadFold.Supported H A x b out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFold.supported

/--
info: 'Cryptix.CertiAkita.QuadFold.issue_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.issue_iff

/--
info: 'Cryptix.CertiAkita.QuadFold.Checks.matches' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.Checks.matches

/--
info: 'Cryptix.CertiAkita.QuadFold.link_fault' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.link_fault

/--
info: 'Cryptix.CertiAkita.QuadFold.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.split

/--
info: 'Cryptix.CertiAkita.QuadFold.Problem.small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.Problem.small

/--
info: 'Cryptix.CertiAkita.QuadFold.Checks.source_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.Checks.source_cases

/--
info: 'Cryptix.CertiAkita.QuadFold.Checks.response_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.Checks.response_cases

/--
info: 'Cryptix.CertiAkita.QuadFold.lane_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.lane_blake

/--
info: 'Cryptix.CertiAkita.QuadFold.limbs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.limbs

/--
info: 'Cryptix.CertiAkita.QuadFold.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.shape

/--
info: 'Cryptix.CertiAkita.QuadFold.honest_of_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.honest_of_run

/--
info: 'Cryptix.CertiAkita.QuadFold.Problem.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.Problem.unique

/--
info: 'Cryptix.CertiAkita.QuadFold.Problem.predicted_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.Problem.predicted_eq

/--
info: 'Cryptix.CertiAkita.QuadFold.Problem.others_masked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.Problem.others_masked

/--
info: 'Cryptix.CertiAkita.QuadFold.Problem.hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.Problem.hit

/--
info: 'Cryptix.CertiAkita.QuadFold.predicted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.predicted

/--
info: 'Cryptix.CertiAkita.QuadFold.rest_oracle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.rest_oracle

/--
info: 'Cryptix.CertiAkita.QuadFold.issue_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.issue_rest

/--
info: 'Cryptix.CertiAkita.QuadFold.predicted_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.predicted_bound

/--
info: 'Cryptix.CertiAkita.QuadFold.Problem.chosen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.Problem.chosen

/--
info: 'Cryptix.CertiAkita.QuadFold.Problem.vanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.Problem.vanishes

/--
info: 'Cryptix.CertiAkita.QuadFold.Problem.solves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.Problem.solves

/--
info: 'Cryptix.CertiAkita.QuadFold.length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.length

/--
info: 'Cryptix.CertiAkita.QuadFold.seed_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.seed_blocks

/--
info: 'Cryptix.CertiAkita.QuadFold.oracle_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.oracle_blake

/--
info: 'Cryptix.CertiAkita.QuadFold.issue_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.issue_blake

/--
info: 'Cryptix.CertiAkita.QuadFold.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.run

/--
info: 'Cryptix.CertiAkita.QuadFold.Run.point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.Run.point

/--
info: 'Cryptix.CertiAkita.QuadFold.Run.bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.Run.bytes

/--
info: 'Cryptix.CertiAkita.QuadFold.lane_price_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.lane_price_le

/--
info: 'Cryptix.CertiAkita.QuadFold.cost_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.cost_le

/--
info: 'Cryptix.CertiAkita.QuadFold.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.reduction

/--
info: 'Cryptix.CertiAkita.QuadFold.explicit_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.explicit_reduction

/--
info: 'Cryptix.CertiAkita.QuadFold.supported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFold.supported
