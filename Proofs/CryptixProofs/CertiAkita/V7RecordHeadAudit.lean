import CryptixProofs.CertiAkita.V7RecordPhase

/-! Recorded tensor input after the five main fields. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Recovery.Message : Type :=
List
  (Cryptix.CertiFRI.Observation Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
    Cryptix.CertiFRI.P3.Digest64)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Message

/--
info: structure Cryptix.CertiAkita.V7.Recovery.View : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.V7.Recovery.View.p : Cryptix.CertiFRI.FriParams
  Cryptix.CertiAkita.V7.Recovery.View.shape : Cryptix.CertiFRI.Fri.ClaimShape
  Cryptix.CertiAkita.V7.Recovery.View.raw : ℕ → Cryptix.CertiAkita.V7.Recovery.Message
  Cryptix.CertiAkita.V7.Recovery.View.cols : Array Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiAkita.V7.Recovery.View.opens : Array Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiAkita.V7.Recovery.View.betas : Array Cryptix.CertiFRI.P3.GoldilocksExt5
constructor:
  Cryptix.CertiAkita.V7.Recovery.View.mk (p : Cryptix.CertiFRI.FriParams) (shape : Cryptix.CertiFRI.Fri.ClaimShape)
    (raw : ℕ → Cryptix.CertiAkita.V7.Recovery.Message) (cols opens betas : Array Cryptix.CertiFRI.P3.GoldilocksExt5) :
    Cryptix.CertiAkita.V7.Recovery.View
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.View

/--
info: def Cryptix.CertiAkita.V7.Recovery.view : Cryptix.CertiAkita.V7.PcsStep.Frame → Cryptix.CertiAkita.V7.Recovery.View :=
fun f =>
  { p := f.params, shape := f.shape,
    raw := Cryptix.CertiFRI.Exec.messagesMulti f.params f.arities f.roots f.points f.values f.π.openingProof,
    cols := f.draws.schedule.colChallenges, opens := f.draws.schedule.openChallenges, betas := f.draws.betas }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.view

/--
info: def Cryptix.CertiAkita.V7.Recovery.View.Ok : Cryptix.CertiAkita.V7.Recovery.View → Prop :=
fun v =>
  0 < v.p.maxLogArity ∧
    Cryptix.CertiFRI.Fri.logMaxHeight v.p.logBlowup v.shape ≤
        Cryptix.CertiFRI.TwoAdicOps.twoAdicity Cryptix.CertiFRI.P3.Goldilocks ∧
      v.p.numQueries ≤ 187
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.View.Ok

/--
info: def Cryptix.CertiAkita.V7.Recovery.View.model : (v : Cryptix.CertiAkita.V7.Recovery.View) →
  v.Ok → Cryptix.CertiAkita.V7.PcsStep.Run :=
fun v ok =>
  {
    P :=
      Cryptix.CertiFRI.Exec.modelParamsMulti Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel v.p v.shape
        (Cryptix.CertiFRI.Fri.scheduleOfShape v.p v.shape) (Cryptix.CertiAkita.V7.Recovery.View.model._proof_1 v ok)
        (Cryptix.CertiAkita.V7.Recovery.View.model._proof_2 v ok)
        (Cryptix.CertiAkita.V7.Recovery.View.model._proof_3 v ok),
    W := Cryptix.CertiFRI.Fri.maxWidth v.shape, M := Cryptix.CertiFRI.Fri.maxOpeningsPerHeight v.p.logBlowup v.shape,
    coord := Cryptix.CertiFRI.Exec.tensorCoordMulti v.p v.shape (Cryptix.CertiFRI.Fri.scheduleOfShape v.p v.shape),
    pf :=
      { inputRows := fun x x_1 => #[], inputPaths := fun x x_1 => [], siblings := fun x x_1 => #[],
        commitPaths := fun x x_1 => [] },
    msg := fun j =>
      Cryptix.CertiFRI.Exec.viewMulti Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel v.p v.shape
        (Cryptix.CertiFRI.Fri.scheduleOfShape v.p v.shape) (v.raw j),
    r := (fun i => (v.cols.getD (↑i) 0).toModel, fun i => (v.opens.getD (↑i) 0).toModel),
    β := fun j => (v.betas.getD j 0).toModel, idx := fun x => 0 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.View.model

/--
info: def Cryptix.CertiAkita.V7.Recovery.View.test : Cryptix.CertiAkita.V7.Recovery.View →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Cryptix.CertiAkita.Qrom.Chain.Row 23 → Prop :=
fun v com θ =>
  if h : v.Ok then
    Cryptix.CertiAkita.V7.TailSet.miss (v.model h) com θ (Cryptix.CertiAkita.V7.Recovery.View.test._proof_1 v h)
  else fun x => False
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.View.test

/--
info: def Cryptix.CertiAkita.V7.Recovery.ending : List ℕ → Cryptix.CertiAkita.V7.DrawPins.Shard → ByteArray :=
fun ar π =>
  Cryptix.CertiAkita.V7.Physical.bytes (Cryptix.CertiFRI.Fri.finalMessageMulti ar π.openingProof.finalPoly) ++
    Cryptix.CertiAkita.V7.Physical.observed (Cryptix.CertiFRI.Observation.base π.openingProof.queryPowWitness)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.ending

/--
info: def Cryptix.CertiAkita.V7.Recovery.arityBytes : List ℕ → ByteArray :=
fun ar =>
  Cryptix.CertiAkita.V7.Physical.bytes
    (List.map (fun n => Cryptix.CertiFRI.Observation.base (Cryptix.CertiFRI.fieldOfNat n)) ar)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.arityBytes

/--
info: def Cryptix.CertiAkita.V7.Recovery.target : Fin 33 → UInt64 :=
fun k => (7 + ↑k).toUInt64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.target

/--
info: def Cryptix.CertiAkita.V7.Recovery.cap : Cryptix.CertiAkita.V7.System5 → Cryptix.CertiFRI.Stark.BatchBounds → ℕ :=
fun sys b =>
  max (Cryptix.CertiAkita.V7.PrefixChain.cap sys b)
    (Cryptix.CertiAkita.V7.RecoverLayout.cap (Cryptix.CertiAkita.V7.Profile.capped sys))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.cap

/--
info: def Cryptix.CertiAkita.V7.Recovery.arities : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.DrawPins.Header → List ℕ :=
fun sys hdr =>
  Cryptix.CertiFRI.Fri.scheduleOfShape sys.fri
    (Cryptix.CertiAkita.V7.RecoverLayout.shape (Cryptix.CertiAkita.V7.Profile.capped sys) hdr)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.arities

/--
info: def Cryptix.CertiAkita.V7.Recovery.valueMsg : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.Sponge.Attempt → Cryptix.CertiAkita.V7.DrawPins.Shard → ByteArray :=
fun sys a π =>
  Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes
    (Cryptix.CertiFRI.Fri.claimValues
      (Cryptix.CertiFRI.Stark.openingClaimsPinned (Cryptix.CertiAkita.V7.Profile.capped sys) π 0 0
        (a.pinned.getD 0 #[])))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.valueMsg

/--
info: def Cryptix.CertiAkita.V7.Recovery.sixth : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.DrawPins.Shard →
        Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra :=
fun sys extra a π => Cryptix.CertiAkita.V7.PrefixChain.put sys extra 5 (Cryptix.CertiAkita.V7.Recovery.valueMsg sys a π)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.sixth

/--
info: structure Cryptix.CertiAkita.V7.Recovery.Witness (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (k : Fin 33)
  (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)) : Type
number of parameters: 7
fields:
  Cryptix.CertiAkita.V7.Recovery.Witness.F : Cryptix.CertiAkita.V7.PrefixChain.Active sys extra
  Cryptix.CertiAkita.V7.Recovery.Witness.a : Cryptix.CertiAkita.V7.Sponge.Attempt
  Cryptix.CertiAkita.V7.Recovery.Witness.hdr : Cryptix.CertiAkita.V7.DrawPins.Header
  Cryptix.CertiAkita.V7.Recovery.Witness.π : Cryptix.CertiAkita.V7.DrawPins.Shard
  Cryptix.CertiAkita.V7.Recovery.Witness.load : Cryptix.CertiAkita.V7.PrefixChain.Loaded sys extra vk outside self.a b
      (Cryptix.CertiAkita.V7.PrefixChain.world sys extra (Cryptix.CertiAkita.V7.Recovery.target k) G self.F) self.hdr
      self.π
  Cryptix.CertiAkita.V7.Recovery.Witness.yes : Cryptix.CertiAkita.V7.WireHash.execute
        (Cryptix.CertiAkita.V7.Profile.capped sys) vk self.a
        (Cryptix.CertiAkita.V7.PrefixPrice.physical sys extra outside
          (Cryptix.CertiAkita.V7.PrefixChain.world sys extra (Cryptix.CertiAkita.V7.Recovery.target k) G self.F)) =
      true
  Cryptix.CertiAkita.V7.Recovery.Witness.fixed : Cryptix.CertiAkita.V7.FixedKey.check
        (Cryptix.CertiAkita.V7.Profile.capped sys) b =
      true
  Cryptix.CertiAkita.V7.Recovery.Witness.prepared : Cryptix.CertiAkita.V7.Profile.prepared sys b = true
  Cryptix.CertiAkita.V7.Recovery.Witness.room : Cryptix.CertiAkita.V7.Recovery.cap sys b ≤
      Cryptix.CertiAkita.V7.WireHash.span sys extra
constructor:
  Cryptix.CertiAkita.V7.Recovery.Witness.mk {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
    {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
    {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
    {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
    (F : Cryptix.CertiAkita.V7.PrefixChain.Active sys extra) (a : Cryptix.CertiAkita.V7.Sponge.Attempt)
    (hdr : Cryptix.CertiAkita.V7.DrawPins.Header) (π : Cryptix.CertiAkita.V7.DrawPins.Shard)
    (load :
      Cryptix.CertiAkita.V7.PrefixChain.Loaded sys extra vk outside a b
        (Cryptix.CertiAkita.V7.PrefixChain.world sys extra (Cryptix.CertiAkita.V7.Recovery.target k) G F) hdr π)
    (yes :
      Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a
          (Cryptix.CertiAkita.V7.PrefixPrice.physical sys extra outside
            (Cryptix.CertiAkita.V7.PrefixChain.world sys extra (Cryptix.CertiAkita.V7.Recovery.target k) G F)) =
        true)
    (fixed : Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true)
    (prepared : Cryptix.CertiAkita.V7.Profile.prepared sys b = true)
    (room : Cryptix.CertiAkita.V7.Recovery.cap sys b ≤ Cryptix.CertiAkita.V7.WireHash.span sys extra) :
    Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.full : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                Cryptix.CertiAkita.V7.WireHash.Right sys extra → Cryptix.CertiAkita.V7.WireHash.Reply :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u =>
  Cryptix.CertiAkita.V7.PrefixChain.world sys extra (Cryptix.CertiAkita.V7.Recovery.target k) G u.F
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.full

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.H : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                Cryptix.CertiAkita.V7.WireHash.Label → Cryptix.CertiAkita.V7.WireHash.Reply :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u => Cryptix.CertiAkita.V7.PrefixPrice.physical sys extra outside u.full
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.H

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.T : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                Cryptix.CertiAkita.V7.Physical.Key → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u =>
  Cryptix.CertiAkita.V7.PrefixChain.transcript sys extra (Cryptix.CertiAkita.V7.Recovery.target k) outside G u.F
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.T

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.f : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G → Cryptix.CertiAkita.V7.PcsStep.Frame :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u =>
  Cryptix.CertiAkita.V7.PcsStep.frame (Cryptix.CertiAkita.V7.Profile.capped sys) vk u.a u.H 0 u.π
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.f

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.x5 : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u =>
  Cryptix.CertiAkita.V7.PrefixChain.fifth sys extra u.a
    (u.F
      (Sum.inl
        (Cryptix.CertiAkita.V7.PrefixChain.x₄ sys extra vk outside u.a (Cryptix.CertiAkita.V7.Recovery.target k) G
          u.F)))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.x5

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.x6 : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u =>
  Cryptix.CertiAkita.V7.Recovery.sixth sys extra u.a u.π (u.F (Sum.inl u.x5))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.x6

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.head : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u =>
  [u.x6, u.x5,
    Cryptix.CertiAkita.V7.PrefixChain.x₄ sys extra vk outside u.a (Cryptix.CertiAkita.V7.Recovery.target k) G u.F,
    Cryptix.CertiAkita.V7.PrefixChain.x₃ sys extra vk outside u.a (Cryptix.CertiAkita.V7.Recovery.target k) G u.F,
    Cryptix.CertiAkita.V7.PrefixChain.x₂ sys extra vk u.a (Cryptix.CertiAkita.V7.Recovery.target k) G u.F,
    Cryptix.CertiAkita.V7.PrefixChain.x₁ sys extra vk u.a (Cryptix.CertiAkita.V7.Recovery.target k) G]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.head

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.d5 : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u => Cryptix.CertiBlake2b.P3Bridge.toP3Digest (u.F (Sum.inl u.x5))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.d5

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.d6 : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G →
                Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u => Cryptix.CertiBlake2b.P3Bridge.toP3Digest (u.F (Sum.inl u.x6))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.d6

/--
info: def Cryptix.CertiAkita.V7.Recovery.Witness.AtEnd : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {k : Fin 33} →
            {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)} →
              Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G → Prop :=
fun {sys} {extra} {b} {vk} {outside} {k} {G} u => (Cryptix.CertiAkita.V7.Recovery.arities sys u.hdr).length = ↑k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Witness.AtEnd

/--
info: Cryptix.CertiAkita.V7.Recovery.test_eq : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame) (ok : f.Shape)
  (q : f.params.numQueries ≤ 187) (com : Cryptix.CertiAkita.V7.DrawPins.Rows) (θ : ℝ),
  (Cryptix.CertiAkita.V7.Recovery.view f).test com θ = Cryptix.CertiAkita.V7.TailSet.miss (f.actual ok) com θ q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.test_eq

/--
info: Cryptix.CertiAkita.V7.Recovery.ending_eq : ∀ (ar : List ℕ) (π : Cryptix.CertiAkita.V7.DrawPins.Shard),
  Cryptix.CertiAkita.V7.Recovery.ending ar π =
    Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes π.openingProof.finalPoly ++
      (Cryptix.CertiAkita.V7.Recovery.arityBytes ar ++
        Cryptix.CertiAkita.V7.Physical.observed (Cryptix.CertiFRI.Observation.base π.openingProof.queryPowWitness))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.ending_eq

/--
info: Cryptix.CertiAkita.V7.Recovery.arity_size : ∀ (ar : List ℕ),
  (Cryptix.CertiAkita.V7.Recovery.arityBytes ar).size = 8 * ar.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.arity_size

/--
info: Cryptix.CertiAkita.V7.Recovery.shape_last : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame),
  f.Shape →
    f.π.openingProof.finalPoly.size = f.params.finalPolyLen ∧
      f.π.openingProof.commitPhaseCommits.size = f.arities.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.shape_last

/--
info: Cryptix.CertiAkita.V7.Recovery.end_size : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame),
  f.Shape →
    f.params.logFinalPolyLen = 8 →
      f.arities.length ≤ 32 → (Cryptix.CertiAkita.V7.Recovery.ending f.arities f.π).size ≤ 10504
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.end_size

/--
info: @Cryptix.CertiAkita.V7.Recovery.ending_inj : ∀ {ar : List ℕ} {π ρ : Cryptix.CertiAkita.V7.DrawPins.Shard},
  π.openingProof.finalPoly.size = ρ.openingProof.finalPoly.size →
    Cryptix.CertiAkita.V7.Recovery.ending ar π = Cryptix.CertiAkita.V7.Recovery.ending ar ρ →
      π.openingProof.finalPoly = ρ.openingProof.finalPoly ∧
        π.openingProof.queryPowWitness = ρ.openingProof.queryPowWitness
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.ending_inj

/--
info: Cryptix.CertiAkita.V7.Recovery.target_ne : ∀ (k : Fin 33) {i : ℕ},
  i < 7 + ↑k → i.toUInt64 ≠ Cryptix.CertiAkita.V7.Recovery.target k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.target_ne

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.safe : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G), ¬Cryptix.CertiAkita.V7.Physical.Aborted u.T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.safe

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.layout : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.V7.RecoverLayout.Bounds u.f (Cryptix.CertiAkita.V7.Profile.capped sys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.layout

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.shape : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G), u.f.Shape
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.shape

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.schedule : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  u.f.arities = Cryptix.CertiAkita.V7.Recovery.arities sys u.hdr
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.schedule

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.length : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G), u.AtEnd → u.f.arities.length = ↑k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.length

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.admits : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  (Cryptix.CertiAkita.V7.Profile.schedule sys).Admits u.f.params
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.admits

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.value_bytes : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.V7.Recovery.valueMsg sys u.a u.π = Cryptix.CertiAkita.V7.RecoverTensor.valuesBytes u.f.values
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.value_bytes

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.value_fits : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  (Cryptix.CertiAkita.V7.Recovery.valueMsg sys u.a u.π).size ≤ Cryptix.CertiAkita.V7.WireHash.span sys extra - 72
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.value_fits

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.ne2 : ∀ {k : Fin 33}, 2 ≠ Cryptix.CertiAkita.V7.Recovery.target k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.ne2

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.ne3 : ∀ {k : Fin 33}, 3 ≠ Cryptix.CertiAkita.V7.Recovery.target k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.ne3

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.ne5 : ∀ {k : Fin 33}, 5 ≠ Cryptix.CertiAkita.V7.Recovery.target k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.ne5

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.ne6 : ∀ {k : Fin 33}, 6 ≠ Cryptix.CertiAkita.V7.Recovery.target k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.ne6

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.fifth : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.V7.PrefixChain.parent sys extra u.x5 =
    Cryptix.CertiAkita.V7.MainDraw.zetaKey u.T (Cryptix.CertiAkita.V7.Profile.capped sys) vk u.a 0 u.π
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.fifth

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.fifth_digest : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  u.T (Cryptix.CertiAkita.V7.MainDraw.zetaKey u.T (Cryptix.CertiAkita.V7.Profile.capped sys) vk u.a 0 u.π) = u.d5
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.fifth_digest

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.at_five : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.V7.LookupDraw.Phase u.T u.f.state 5 u.d5 ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.at_five

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.sixth_key : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.V7.PrefixChain.parent sys extra u.x6 = Cryptix.CertiAkita.V7.RecoverTensor.key u.f u.d5
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.sixth_key

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.sixth_digest : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  u.T (Cryptix.CertiAkita.V7.RecoverTensor.key u.f u.d5) = u.d6
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.sixth_digest

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.equalT : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.V7.RecoverTensor.T u.f = u.T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.equalT

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.at_six : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.V7.LookupDraw.Phase u.T (Cryptix.CertiAkita.V7.RecoverTensor.sched u.f).2 6 u.d6 ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.at_six

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.zeta : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.V7.PrefixChain.prior sys extra outside (Cryptix.CertiAkita.V7.Recovery.target k) G 5
      (Cryptix.CertiAkita.V7.PrefixChain.prev sys extra u.x6) =
    some (Cryptix.CertiAkita.V7.DrawPins.main (Cryptix.CertiAkita.V7.Profile.capped sys) vk u.a u.H 0 u.π).zeta.toModel
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.zeta

/--
info: @Cryptix.CertiAkita.V7.Recovery.Witness.info : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {k : Fin 33}
  {G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra (Cryptix.CertiAkita.V7.Recovery.target k)}
  (u : Cryptix.CertiAkita.V7.Recovery.Witness sys extra b vk outside k G),
  Cryptix.CertiAkita.V7.PrefixChain.decode sys extra vk outside (Cryptix.CertiAkita.V7.Recovery.target k) G
      (Cryptix.CertiAkita.V7.PrefixChain.x₁ sys extra vk u.a (Cryptix.CertiAkita.V7.Recovery.target k) G)
      (Cryptix.CertiAkita.V7.PrefixChain.x₂ sys extra vk u.a (Cryptix.CertiAkita.V7.Recovery.target k) G u.F)
      (Cryptix.CertiAkita.V7.PrefixChain.x₃ sys extra vk outside u.a (Cryptix.CertiAkita.V7.Recovery.target k) G u.F)
      (Cryptix.CertiAkita.V7.PrefixChain.x₄ sys extra vk outside u.a (Cryptix.CertiAkita.V7.Recovery.target k) G u.F) =
    some (Cryptix.CertiAkita.V7.PrefixChain.info sys extra vk outside u.a u.full u.hdr u.π)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Witness.info

/--
info: 'Cryptix.CertiAkita.V7.Recovery.test_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.test_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.ending_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.ending_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.arity_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.arity_size

/--
info: 'Cryptix.CertiAkita.V7.Recovery.shape_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.shape_last

/--
info: 'Cryptix.CertiAkita.V7.Recovery.end_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.end_size

/--
info: 'Cryptix.CertiAkita.V7.Recovery.ending_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.ending_inj

/--
info: 'Cryptix.CertiAkita.V7.Recovery.target_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.target_ne

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.safe

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.layout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.layout

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.shape

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.schedule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.schedule

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.length

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.admits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.admits

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.value_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.value_bytes

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.value_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.value_fits

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.ne2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.ne2

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.ne3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.ne3

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.ne5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.ne5

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.ne6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.ne6

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.fifth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.fifth

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.fifth_digest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.fifth_digest

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.at_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.at_five

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.sixth_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.sixth_key

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.sixth_digest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.sixth_digest

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.equalT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.equalT

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.at_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.at_six

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.zeta

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Witness.info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Witness.info
