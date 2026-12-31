import CryptixProofs.CertiAkita.V7DrawLabelTest

/-! Canonical one-shard reconstruction, policy, field and size bounds. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.activeWord : Bool → List UInt8 :=
fun b => Cryptix.CertiFRI.P3.Wire.encU64 (if b = true then 1 else 0)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.activeWord

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.messages : Cryptix.CertiAkita.V7.DrawLabel.BatchMessages →
  List Cryptix.CertiAkita.V7.Physical.Obs :=
fun ms =>
  Cryptix.CertiFRI.Stark.observeNat (Array.size ms) ::
    List.flatMap
      (fun m =>
        Cryptix.CertiFRI.Stark.observeNat m.args.size :: List.map Cryptix.CertiFRI.Observation.base m.args.toList ++
          [Cryptix.CertiFRI.Observation.base m.multiplicity])
      ms.toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.messages

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.front : Cryptix.CertiAkita.V7.Physical.Sys →
  Cryptix.CertiFRI.P3.Digest64 → ByteArray :=
fun sys vk =>
  Cryptix.CertiAkita.V7.Physical.bytes (Cryptix.CertiAkita.V7.Physical.header vk) ++
    Cryptix.CertiAkita.V7.Physical.bytes
      (Cryptix.CertiFRI.Stark.shapeMessage sys ++ Cryptix.CertiFRI.Stark.fixedMessage sys ++
        [Cryptix.CertiFRI.Stark.observeNat 1])
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.front

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.pending : Cryptix.CertiAkita.V7.Physical.Sys →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7.DrawLabel.Pre → ByteArray :=
fun sys vk pre =>
  Cryptix.CertiAkita.V7.Physical.bytes (Cryptix.CertiAkita.V7.Physical.header vk) ++
    Cryptix.CertiAkita.V7.Physical.bytes (Cryptix.CertiFRI.Stark.batchFirstMessage sys pre)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.pending

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.suffix : Cryptix.CertiAkita.V7.DrawLabel.Header →
  Cryptix.CertiAkita.V7.DrawLabel.BatchMessages → List UInt8 :=
fun h ms =>
  Cryptix.CertiFRI.P3.Wire.encMany Cryptix.CertiAkita.V7.DrawLabel.activeWord h.active ++
    (Cryptix.CertiAkita.V7.Prefix.words h.stage1Commit ++
      (Cryptix.CertiFRI.P3.Wire.encVec Cryptix.CertiFRI.P3.Wire.encU64 h.logDegrees ++
        (Cryptix.CertiFRI.P3.Wire.encClaims h.claims ++ Cryptix.CertiFRI.P3.Wire.encMessages ms)))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.suffix

/--
info: structure Cryptix.CertiAkita.V7.DrawLabel.Fits (sys : Cryptix.CertiAkita.V7.Physical.Sys)
  (h : Cryptix.CertiAkita.V7.DrawLabel.Header) (ms : Cryptix.CertiAkita.V7.DrawLabel.BatchMessages) : Prop
number of parameters: 3
fields:
  Cryptix.CertiAkita.V7.DrawLabel.Fits.active : h.active.size = sys.circuits.size
  Cryptix.CertiAkita.V7.DrawLabel.Fits.count : h.logDegrees.size < Cryptix.CertiFRI.P3.Goldilocks.order
  Cryptix.CertiAkita.V7.DrawLabel.Fits.degrees : ∀ i ∈ h.logDegrees, i < Cryptix.CertiFRI.P3.Goldilocks.order
  Cryptix.CertiAkita.V7.DrawLabel.Fits.claimCount : h.claims.size < Cryptix.CertiFRI.P3.Goldilocks.order
  Cryptix.CertiAkita.V7.DrawLabel.Fits.lengths : ∀ r ∈ h.claims, r.size < Cryptix.CertiFRI.P3.Goldilocks.order
  Cryptix.CertiAkita.V7.DrawLabel.Fits.messageCount : Array.size ms < Cryptix.CertiFRI.P3.Goldilocks.order
  Cryptix.CertiAkita.V7.DrawLabel.Fits.arguments : ∀ m ∈ ms, m.args.size < Cryptix.CertiFRI.P3.Goldilocks.order
constructor:
  Cryptix.CertiAkita.V7.DrawLabel.Fits.mk {sys : Cryptix.CertiAkita.V7.Physical.Sys}
    {h : Cryptix.CertiAkita.V7.DrawLabel.Header} {ms : Cryptix.CertiAkita.V7.DrawLabel.BatchMessages}
    (active : h.active.size = sys.circuits.size) (count : h.logDegrees.size < Cryptix.CertiFRI.P3.Goldilocks.order)
    (degrees : ∀ i ∈ h.logDegrees, i < Cryptix.CertiFRI.P3.Goldilocks.order)
    (claimCount : h.claims.size < Cryptix.CertiFRI.P3.Goldilocks.order)
    (lengths : ∀ r ∈ h.claims, r.size < Cryptix.CertiFRI.P3.Goldilocks.order)
    (messageCount : Array.size ms < Cryptix.CertiFRI.P3.Goldilocks.order)
    (arguments : ∀ m ∈ ms, m.args.size < Cryptix.CertiFRI.P3.Goldilocks.order) :
    Cryptix.CertiAkita.V7.DrawLabel.Fits sys h ms
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.Fits

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.Ready : Cryptix.CertiAkita.V7.Physical.Sys →
  Cryptix.CertiAkita.V7.DrawLabel.Pre → Prop :=
fun sys p => ∃ h, p.headers = #[h] ∧ Cryptix.CertiAkita.V7.DrawLabel.Fits sys h p.messages
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.Ready

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.readFlag : Cryptix.CertiFRI.P3.Wire.Decoder Bool :=
do
  let x ← Cryptix.CertiFRI.P3.Wire.u64
  Cryptix.CertiFRI.P3.Wire.Decoder.ensure (decide (x ≤ 1))
  pure (x == 1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.readFlag

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.decoder : ℕ →
  Cryptix.CertiFRI.P3.Wire.Decoder Cryptix.CertiAkita.V7.DrawLabel.Pre :=
fun n => do
  let bits ← Cryptix.CertiFRI.P3.Wire.many Cryptix.CertiAkita.V7.DrawLabel.readFlag n
  let root ← Cryptix.CertiAkita.V7.Prefix.digest64
  let logs ← Cryptix.CertiFRI.P3.Wire.vec Cryptix.CertiFRI.P3.Wire.u64
  let cs ← Cryptix.CertiFRI.P3.Wire.claims
  let ms ← Cryptix.CertiFRI.P3.Wire.messages
  pure { headers := #[{ active := bits, stage1Commit := root, logDegrees := logs, claims := cs }], messages := ms }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.decoder

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.read? : Cryptix.CertiAkita.V7.Physical.Sys →
  Cryptix.CertiFRI.P3.Digest64 → ByteArray → Option Cryptix.CertiAkita.V7.DrawLabel.Pre :=
fun sys vk bs =>
  have fixed := Cryptix.CertiAkita.V7.DrawLabel.front sys vk;
  if (bs.extract 0 fixed.size != fixed) = true then none
  else do
    let p ← (Cryptix.CertiAkita.V7.DrawLabel.decoder sys.circuits.size).run (bs.extract fixed.size bs.size)
    if Cryptix.CertiAkita.V7.DrawLabel.pending sys vk p = bs then pure p else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.read?

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.readKey? : Cryptix.CertiAkita.V7.Physical.Sys →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7.Physical.Key → Option Cryptix.CertiAkita.V7.DrawLabel.Pre :=
fun sys vk x =>
  match x with
  | Cryptix.CertiAkita.V7.Physical.Key.absorb 1 previous bs => Cryptix.CertiAkita.V7.DrawLabel.read? sys vk bs
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.readKey?

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.readPayload? : Cryptix.CertiAkita.V7.Physical.Sys →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiFRI.P3.Digest64 → ByteArray → Option Cryptix.CertiAkita.V7.DrawLabel.Pre :=
fun sys vk previous bs =>
  have fixed := Cryptix.CertiFRI.P3.V7.pushDigest64 (Cryptix.CertiFRI.P3.V7.pushU64LE ByteArray.empty 1) previous;
  if (bs.extract 0 fixed.size != fixed) = true then none
  else Cryptix.CertiAkita.V7.DrawLabel.read? sys vk (bs.extract fixed.size bs.size)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.readPayload?

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.scope : Cryptix.CertiAkita.V7.DrawLabel.Pre → ByteArray :=
fun p => Cryptix.CertiFRI.P3.Wire.encodeClaims (Array.foldl (fun acc h => acc ++ h.claims) #[] p.headers)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.scope

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.shape : Cryptix.CertiAkita.V7.Physical.Sys →
  Cryptix.CertiFRI.Stark.BatchBounds → Cryptix.CertiAkita.V7.DrawLabel.Pre → Bool :=
fun sys b p =>
  Cryptix.CertiFRI.Stark.Admissible.preambleCoveredOk b p &&
    p.headers.all fun h =>
      h.active.size == sys.circuits.size &&
          h.logDegrees.size == (Cryptix.CertiFRI.Stark.activeIndices h.active).length &&
        h.logDegrees.all fun n => decide (n ≤ sys.maxLogDegree)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.shape

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.allowed : Cryptix.CertiAkita.V7.Physical.Sys →
  Cryptix.CertiFRI.Stark.BatchBounds → ByteArray → Cryptix.CertiAkita.V7.DrawLabel.Pre → Bool :=
fun sys b expected p =>
  p.headers.size == 1 && Cryptix.CertiAkita.V7.DrawLabel.shape sys b p &&
        Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sys p &&
      Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk sys b p &&
    Cryptix.CertiAkita.V7.DrawLabel.scope p == expected
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.allowed

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.policy? : Cryptix.CertiAkita.V7.Physical.Sys →
  Cryptix.CertiFRI.Stark.BatchBounds →
    Cryptix.CertiFRI.P3.Digest64 →
      ByteArray → Cryptix.CertiAkita.V7.Physical.Key → Option Cryptix.CertiAkita.V7.DrawLabel.Pre :=
fun sys b vk expected k =>
  if (Cryptix.CertiAkita.V7.Physical.payload k).size ≤ Cryptix.CertiAkita.V7.Physical.firstCap sys b then
    Option.filter (Cryptix.CertiAkita.V7.DrawLabel.allowed sys b expected)
      (Cryptix.CertiAkita.V7.DrawLabel.readKey? sys vk k)
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.policy?

/--
info: def Cryptix.CertiAkita.V7.DrawLabel.fixedSize : Cryptix.CertiAkita.V7.Physical.Sys → ℕ :=
fun sys => if sys.preprocessedCommit.isSome = true then 64 else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawLabel.fixedSize

/--
info: Cryptix.CertiAkita.V7.DrawLabel.bytes_append : ∀ (xs ys : List Cryptix.CertiAkita.V7.Physical.Obs),
  Cryptix.CertiAkita.V7.Physical.bytes (xs ++ ys) =
    Cryptix.CertiAkita.V7.Physical.bytes xs ++ Cryptix.CertiAkita.V7.Physical.bytes ys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.bytes_append

/--
info: Cryptix.CertiAkita.V7.DrawLabel.integer : ∀ (a : UInt64),
  Cryptix.CertiFRI.P3.V7.u64LEBytes a = Cryptix.CertiFRI.P3.Wire.encU64 a.toNat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.integer

/--
info: Cryptix.CertiAkita.V7.DrawLabel.digest : ∀ (d : Cryptix.CertiFRI.P3.Digest64),
  (Cryptix.CertiAkita.V7.Physical.observed (Cryptix.CertiFRI.Observation.digest d)).data.toList =
    Cryptix.CertiAkita.V7.Prefix.words d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.digest

/--
info: Cryptix.CertiAkita.V7.DrawLabel.base : ∀ (a : Cryptix.CertiFRI.P3.Goldilocks),
  (Cryptix.CertiAkita.V7.Physical.observed (Cryptix.CertiFRI.Observation.base a)).data.toList =
    Cryptix.CertiFRI.P3.Wire.encFelt a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.base

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.natural : ∀ {n : ℕ},
  n < Cryptix.CertiFRI.P3.Goldilocks.order →
    (Cryptix.CertiAkita.V7.Physical.observed (Cryptix.CertiFRI.Stark.observeNat n)).data.toList =
      Cryptix.CertiFRI.P3.Wire.encU64 n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.natural

/--
info: Cryptix.CertiAkita.V7.DrawLabel.active : ∀ (xs : Array Bool),
  (Cryptix.CertiAkita.V7.Physical.bytes (Cryptix.CertiFRI.Stark.activeMessage xs)).data.toList =
    Cryptix.CertiFRI.P3.Wire.encMany Cryptix.CertiAkita.V7.DrawLabel.activeWord xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.active

/--
info: Cryptix.CertiAkita.V7.DrawLabel.logs : ∀ (xs : Array ℕ),
  (∀ x ∈ xs, x < Cryptix.CertiFRI.P3.Goldilocks.order) →
    (Cryptix.CertiAkita.V7.Physical.bytes (List.map Cryptix.CertiFRI.Stark.observeNat xs.toList)).data.toList =
      Cryptix.CertiFRI.P3.Wire.encMany Cryptix.CertiFRI.P3.Wire.encU64 xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.logs

/--
info: Cryptix.CertiAkita.V7.DrawLabel.claims : ∀ (cs : Array (Array Cryptix.CertiFRI.P3.Goldilocks)),
  cs.size < Cryptix.CertiFRI.P3.Goldilocks.order →
    (∀ r ∈ cs, r.size < Cryptix.CertiFRI.P3.Goldilocks.order) →
      (Cryptix.CertiAkita.V7.Physical.bytes (Cryptix.CertiFRI.Stark.claimsMessage cs)).data.toList =
        Cryptix.CertiFRI.P3.Wire.encClaims cs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.claims

/--
info: Cryptix.CertiAkita.V7.DrawLabel.message_bytes : ∀ (ms : Cryptix.CertiAkita.V7.DrawLabel.BatchMessages),
  Array.size ms < Cryptix.CertiFRI.P3.Goldilocks.order →
    (∀ m ∈ ms, m.args.size < Cryptix.CertiFRI.P3.Goldilocks.order) →
      (Cryptix.CertiAkita.V7.Physical.bytes (Cryptix.CertiAkita.V7.DrawLabel.messages ms)).data.toList =
        Cryptix.CertiFRI.P3.Wire.encMessages ms
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.message_bytes

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.of_pre : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiAkita.V7.DrawLabel.Pre},
  Cryptix.CertiFRI.Stark.Admissible.boundsMax sys b < Cryptix.CertiFRI.P3.Goldilocks.order →
    Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds pre →
      pre.headers.size = 1 → Cryptix.CertiAkita.V7.DrawLabel.Ready sys pre
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.of_pre

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.layout : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {h : Cryptix.CertiAkita.V7.DrawLabel.Header} {ms : Cryptix.CertiAkita.V7.DrawLabel.BatchMessages}
  (vk : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.DrawLabel.Fits sys h ms →
    Cryptix.CertiAkita.V7.DrawLabel.pending sys vk { headers := #[h], messages := ms } =
      Cryptix.CertiAkita.V7.DrawLabel.front sys vk ++ { data := (Cryptix.CertiAkita.V7.DrawLabel.suffix h ms).toArray }
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.layout

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.decoder_suffix : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {h : Cryptix.CertiAkita.V7.DrawLabel.Header} {ms : Cryptix.CertiAkita.V7.DrawLabel.BatchMessages},
  Cryptix.CertiAkita.V7.DrawLabel.Fits sys h ms →
    ∀ (tail : List UInt8),
      Cryptix.CertiAkita.V7.DrawLabel.decoder sys.circuits.size (Cryptix.CertiAkita.V7.DrawLabel.suffix h ms ++ tail) =
        some ({ headers := #[h], messages := ms }, tail)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.decoder_suffix

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.canonical : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {vk : Cryptix.CertiFRI.P3.Digest64} {p : Cryptix.CertiAkita.V7.DrawLabel.Pre} {bs : ByteArray},
  Cryptix.CertiAkita.V7.DrawLabel.read? sys vk bs = some p → Cryptix.CertiAkita.V7.DrawLabel.pending sys vk p = bs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.canonical

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.read_pending : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {p : Cryptix.CertiAkita.V7.DrawLabel.Pre} (vk : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.DrawLabel.Ready sys p →
    Cryptix.CertiAkita.V7.DrawLabel.read? sys vk (Cryptix.CertiAkita.V7.DrawLabel.pending sys vk p) = some p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.read_pending

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.read_iff : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {vk : Cryptix.CertiFRI.P3.Digest64} {p : Cryptix.CertiAkita.V7.DrawLabel.Pre} {bs : ByteArray},
  Cryptix.CertiAkita.V7.DrawLabel.Ready sys p →
    (Cryptix.CertiAkita.V7.DrawLabel.read? sys vk bs = some p ↔ Cryptix.CertiAkita.V7.DrawLabel.pending sys vk p = bs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.read_iff

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.pending_inj : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {vk : Cryptix.CertiFRI.P3.Digest64} {p q : Cryptix.CertiAkita.V7.DrawLabel.Pre},
  Cryptix.CertiAkita.V7.DrawLabel.Ready sys p →
    Cryptix.CertiAkita.V7.DrawLabel.Ready sys q →
      Cryptix.CertiAkita.V7.DrawLabel.pending sys vk p = Cryptix.CertiAkita.V7.DrawLabel.pending sys vk q → p = q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.pending_inj

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.key_canonical : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {vk : Cryptix.CertiFRI.P3.Digest64} {p : Cryptix.CertiAkita.V7.DrawLabel.Pre}
  {k : Cryptix.CertiAkita.V7.Physical.Key},
  Cryptix.CertiAkita.V7.DrawLabel.readKey? sys vk k = some p →
    ∃ d, k = Cryptix.CertiAkita.V7.Physical.Key.absorb 1 d (Cryptix.CertiAkita.V7.DrawLabel.pending sys vk p)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.key_canonical

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.read_payload : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {p : Cryptix.CertiAkita.V7.DrawLabel.Pre} (vk previous : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.DrawLabel.Ready sys p →
    Cryptix.CertiAkita.V7.DrawLabel.readPayload? sys vk previous
        (Cryptix.CertiFRI.P3.V7.absorbMsg 1 previous (Cryptix.CertiAkita.V7.DrawLabel.pending sys vk p)) =
      some p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.read_payload

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.payload_canonical : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {vk : Cryptix.CertiFRI.P3.Digest64} {p : Cryptix.CertiAkita.V7.DrawLabel.Pre} {bs : ByteArray}
  {previous : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.DrawLabel.readPayload? sys vk previous bs = some p →
    Cryptix.CertiFRI.P3.V7.absorbMsg 1 previous (Cryptix.CertiAkita.V7.DrawLabel.pending sys vk p) = bs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.payload_canonical

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.from_small : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} (H : Cryptix.CertiAkita.V7.Physical.Hash) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Cryptix.CertiFRI.Stark.Admissible.boundsMax sys b < Cryptix.CertiFRI.P3.Goldilocks.order →
    Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds a.batch.preamble →
      a.batch.preamble.headers.size = 1 →
        Cryptix.CertiAkita.V7.DrawLabel.readKey? sys vk (Cryptix.CertiAkita.V7.Physical.nextKey H sys vk a) =
          some a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.from_small

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.from_pre_ok : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} (H : Cryptix.CertiAkita.V7.Physical.Hash) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Cryptix.CertiAkita.V7.FixedKey.check sys b = true →
    Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds a.batch.preamble →
      a.batch.preamble.headers.size = 1 →
        Cryptix.CertiAkita.V7.DrawLabel.readKey? sys vk (Cryptix.CertiAkita.V7.Physical.nextKey H sys vk a) =
          some a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.from_pre_ok

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.from_payload : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} (H : Cryptix.CertiAkita.V7.Physical.Hash) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Cryptix.CertiAkita.V7.FixedKey.check sys b = true →
    Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds a.batch.preamble →
      a.batch.preamble.headers.size = 1 →
        Cryptix.CertiAkita.V7.DrawLabel.readPayload? sys vk
            (H (Cryptix.CertiAkita.V7.Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri)))
            (Cryptix.CertiAkita.V7.Physical.payload (Cryptix.CertiAkita.V7.Physical.nextKey H sys vk a)) =
          some a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.from_payload

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.key_iff : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {a a' : Cryptix.CertiAkita.V7Duplex.Attempt}
  (H : Cryptix.CertiAkita.V7.Physical.Hash) (vk : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.FixedKey.check sys b = true →
    Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds a.batch.preamble →
      a.batch.preamble.headers.size = 1 →
        Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds a'.batch.preamble →
          a'.batch.preamble.headers.size = 1 →
            (Cryptix.CertiAkita.V7.Physical.nextKey H sys vk a = Cryptix.CertiAkita.V7.Physical.nextKey H sys vk a' ↔
              a.batch.preamble = a'.batch.preamble)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.key_iff

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.initialized_iff : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {a a' : Cryptix.CertiAkita.V7Duplex.Attempt}
  (H : Cryptix.CertiAkita.V7.Physical.Hash) (vk : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.FixedKey.check sys b = true →
    Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds a.batch.preamble →
      a.batch.preamble.headers.size = 1 →
        Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds a'.batch.preamble →
          a'.batch.preamble.headers.size = 1 →
            (Cryptix.CertiAkita.V7.Physical.initialized (Cryptix.CertiAkita.V7.Physical.nextKey H sys vk a) =
                Cryptix.CertiAkita.V7.Physical.initialized (Cryptix.CertiAkita.V7.Physical.nextKey H sys vk a') ↔
              a.batch.preamble = a'.batch.preamble)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.initialized_iff

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.pre_ok : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {cs : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {a : Cryptix.CertiAkita.V7Duplex.Attempt},
  Cryptix.CertiAkita.V7.Profile.Receipt sys b vk cs a →
    Cryptix.CertiFRI.Exec.Stark.PreOk (Cryptix.CertiAkita.V7.Profile.capped sys) b.toBounds a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.pre_ok

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.ready : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {cs : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {a : Cryptix.CertiAkita.V7Duplex.Attempt},
  Cryptix.CertiAkita.V7.Profile.Receipt sys b vk cs a →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiAkita.V7.DrawLabel.Ready (Cryptix.CertiAkita.V7.Profile.capped sys) a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.ready

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.recover_pending : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {cs : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {a : Cryptix.CertiAkita.V7Duplex.Attempt},
  Cryptix.CertiAkita.V7.Profile.Receipt sys b vk cs a →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiAkita.V7.DrawLabel.read? (Cryptix.CertiAkita.V7.Profile.capped sys) vk
          (Cryptix.CertiAkita.V7.Physical.firstPending (Cryptix.CertiAkita.V7.Profile.capped sys) vk a) =
        some a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.recover_pending

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.recover_key : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {cs : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {a : Cryptix.CertiAkita.V7Duplex.Attempt}
  (H : Cryptix.CertiAkita.V7.Physical.Hash),
  Cryptix.CertiAkita.V7.Profile.Receipt sys b vk cs a →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiAkita.V7.DrawLabel.readKey? (Cryptix.CertiAkita.V7.Profile.capped sys) vk
          (Cryptix.CertiAkita.V7.Physical.nextKey H (Cryptix.CertiAkita.V7.Profile.capped sys) vk a) =
        some a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.recover_key

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.recover_payload : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {cs : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {a : Cryptix.CertiAkita.V7Duplex.Attempt}
  (H : Cryptix.CertiAkita.V7.Physical.Hash),
  Cryptix.CertiAkita.V7.Profile.Receipt sys b vk cs a →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiAkita.V7.DrawLabel.readPayload? (Cryptix.CertiAkita.V7.Profile.capped sys) vk
          (H (Cryptix.CertiAkita.V7.Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri)))
          (Cryptix.CertiAkita.V7.Physical.payload
            (Cryptix.CertiAkita.V7.Physical.nextKey H (Cryptix.CertiAkita.V7.Profile.capped sys) vk a)) =
        some a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.recover_payload

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.pending_iff : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {cs cs' : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {a a' : Cryptix.CertiAkita.V7Duplex.Attempt},
  Cryptix.CertiAkita.V7.Profile.Receipt sys b vk cs a →
    Cryptix.CertiAkita.V7.Profile.Receipt sys b vk cs' a' →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
        (Cryptix.CertiAkita.V7.Physical.firstPending (Cryptix.CertiAkita.V7.Profile.capped sys) vk a =
            Cryptix.CertiAkita.V7.Physical.firstPending (Cryptix.CertiAkita.V7.Profile.capped sys) vk a' ↔
          a.batch.preamble = a'.batch.preamble)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.pending_iff

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.nextKey_iff : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {cs cs' : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {a a' : Cryptix.CertiAkita.V7Duplex.Attempt}
  (H : Cryptix.CertiAkita.V7.Physical.Hash),
  Cryptix.CertiAkita.V7.Profile.Receipt sys b vk cs a →
    Cryptix.CertiAkita.V7.Profile.Receipt sys b vk cs' a' →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
        (Cryptix.CertiAkita.V7.Physical.nextKey H (Cryptix.CertiAkita.V7.Profile.capped sys) vk a =
            Cryptix.CertiAkita.V7.Physical.nextKey H (Cryptix.CertiAkita.V7.Profile.capped sys) vk a' ↔
          a.batch.preamble = a'.batch.preamble)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.nextKey_iff

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.payload_iff : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {cs cs' : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {a a' : Cryptix.CertiAkita.V7Duplex.Attempt}
  (H : Cryptix.CertiAkita.V7.Physical.Hash),
  Cryptix.CertiAkita.V7.Profile.Receipt sys b vk cs a →
    Cryptix.CertiAkita.V7.Profile.Receipt sys b vk cs' a' →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
        (Cryptix.CertiAkita.V7.Physical.payload
              (Cryptix.CertiAkita.V7.Physical.nextKey H (Cryptix.CertiAkita.V7.Profile.capped sys) vk a) =
            Cryptix.CertiAkita.V7.Physical.payload
              (Cryptix.CertiAkita.V7.Physical.nextKey H (Cryptix.CertiAkita.V7.Profile.capped sys) vk a') ↔
          a.batch.preamble = a'.batch.preamble)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.payload_iff

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.obs_bound : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {p : Cryptix.CertiAkita.V7.DrawLabel.Pre},
  Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds p →
    (Cryptix.CertiFRI.Stark.batchFirstMessage sys p).length ≤ Cryptix.CertiFRI.Qrom.pinnedFirstMsgMax sys b.toBounds
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.obs_bound

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.pending_bound : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {p : Cryptix.CertiAkita.V7.DrawLabel.Pre}
  (vk : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds p →
    72 + (Cryptix.CertiAkita.V7.DrawLabel.pending sys vk p).size ≤ Cryptix.CertiAkita.V7.Physical.firstCap sys b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.pending_bound

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.first_pending_fits : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {n : ℕ} (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds a.batch.preamble →
    Cryptix.CertiAkita.V7.Physical.firstCap sys b ≤ n →
      (Cryptix.CertiAkita.V7.Physical.firstPending sys vk a).size ≤ n - 72
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.first_pending_fits

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.shape_iff : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {p : Cryptix.CertiAkita.V7.DrawLabel.Pre},
  Cryptix.CertiAkita.V7.DrawLabel.shape sys b p = true ↔ Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.shape_iff

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.allowed_iff : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {p : Cryptix.CertiAkita.V7.DrawLabel.Pre} {expected : ByteArray},
  Cryptix.CertiAkita.V7.DrawLabel.allowed sys b expected p = true ↔
    p.headers.size = 1 ∧
      Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds p ∧
        Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sys p = true ∧
          Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk sys b p = true ∧
            Cryptix.CertiAkita.V7.DrawLabel.scope p = expected
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.allowed_iff

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.policy_iff : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64} {p : Cryptix.CertiAkita.V7.DrawLabel.Pre}
  {k : Cryptix.CertiAkita.V7.Physical.Key} {expected : ByteArray},
  Cryptix.CertiFRI.Stark.Admissible.boundsMax sys b < Cryptix.CertiFRI.P3.Goldilocks.order →
    (Cryptix.CertiAkita.V7.DrawLabel.policy? sys b vk expected k = some p ↔
      (∃ previous,
          k = Cryptix.CertiAkita.V7.Physical.Key.absorb 1 previous (Cryptix.CertiAkita.V7.DrawLabel.pending sys vk p)) ∧
        p.headers.size = 1 ∧
          Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds p ∧
            Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sys p = true ∧
              Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk sys b p = true ∧
                Cryptix.CertiAkita.V7.DrawLabel.scope p = expected)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.policy_iff

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.recover_policy : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {expected : ByteArray} (H : Cryptix.CertiAkita.V7.Physical.Hash)
  (vk : Cryptix.CertiFRI.P3.Digest64) (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Cryptix.CertiAkita.V7.FixedKey.check sys b = true →
    Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds a.batch.preamble →
      a.batch.preamble.headers.size = 1 →
        Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sys a.batch.preamble = true →
          Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk sys b a.batch.preamble = true →
            Cryptix.CertiFRI.P3.Wire.encodeClaims (Cryptix.CertiWHIR.Hop3Air.v7BatchClaims a) = expected →
              Cryptix.CertiAkita.V7.DrawLabel.policy? sys b vk expected
                  (Cryptix.CertiAkita.V7.Physical.nextKey H sys vk a) =
                some a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.recover_policy

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.policy_receipt : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64} (H : Cryptix.CertiAkita.V7.Physical.Hash)
  {cs : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {a : Cryptix.CertiAkita.V7Duplex.Attempt},
  Cryptix.CertiAkita.V7.Profile.Receipt sys b vk cs a →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiAkita.V7.DrawLabel.policy? (Cryptix.CertiAkita.V7.Profile.capped sys) b vk
          (Cryptix.CertiFRI.P3.Wire.encodeClaims cs)
          (Cryptix.CertiAkita.V7.Physical.nextKey H (Cryptix.CertiAkita.V7.Profile.capped sys) vk a) =
        some a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.policy_receipt

/--
info: Cryptix.CertiAkita.V7.DrawLabel.front_size : ∀ (sys : Cryptix.CertiAkita.V7.Physical.Sys)
  (vk : Cryptix.CertiFRI.P3.Digest64),
  (Cryptix.CertiAkita.V7.DrawLabel.front sys vk).size =
    104 + 56 * sys.circuits.size + Cryptix.CertiAkita.V7.DrawLabel.fixedSize sys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.front_size

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.exact_size : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {h : Cryptix.CertiAkita.V7.DrawLabel.Header} (vk previous : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.DrawLabel.Fits sys h #[] →
    ∀ {row : Array Cryptix.CertiFRI.P3.Goldilocks},
      h.claims = #[row] →
        row.size = 18 →
          (Cryptix.CertiAkita.V7.Physical.payload
                (Cryptix.CertiAkita.V7.Physical.Key.absorb 1 previous
                  (Cryptix.CertiAkita.V7.DrawLabel.pending sys vk { headers := #[h], messages := #[] }))).size =
            416 + 64 * sys.circuits.size + 8 * h.logDegrees.size + Cryptix.CertiAkita.V7.DrawLabel.fixedSize sys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.exact_size

/--
info: @Cryptix.CertiAkita.V7.DrawLabel.dynamic_size : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {h : Cryptix.CertiAkita.V7.DrawLabel.Header} (vk previous : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.DrawLabel.Fits sys h #[] →
    ∀ {row : Array Cryptix.CertiFRI.P3.Goldilocks},
      h.claims = #[row] →
        row.size = 18 →
          sys.circuits.size = 62 →
            sys.preprocessedCommit.isSome = true →
              (Cryptix.CertiAkita.V7.Physical.payload
                    (Cryptix.CertiAkita.V7.Physical.Key.absorb 1 previous
                      (Cryptix.CertiAkita.V7.DrawLabel.pending sys vk { headers := #[h], messages := #[] }))).size =
                4448 + 8 * h.logDegrees.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawLabel.dynamic_size

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.bytes_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.bytes_append

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.integer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.integer

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.digest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.digest

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.base

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.natural' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.natural

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.active

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.logs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.logs

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.claims' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.claims

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.message_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.message_bytes

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.of_pre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.of_pre

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.layout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.layout

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.decoder_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.decoder_suffix

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.canonical

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.read_pending' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.read_pending

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.read_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.read_iff

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.pending_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.pending_inj

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.key_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.key_canonical

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.read_payload' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.read_payload

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.payload_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.payload_canonical

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.from_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.from_small

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.from_pre_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.from_pre_ok

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.from_payload' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.from_payload

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.key_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.key_iff

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.initialized_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.initialized_iff

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.pre_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.pre_ok

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.ready' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.ready

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.recover_pending' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.recover_pending

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.recover_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.recover_key

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.recover_payload' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.recover_payload

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.pending_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.pending_iff

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.nextKey_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.nextKey_iff

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.payload_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.payload_iff

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.obs_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.obs_bound

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.pending_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.pending_bound

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.first_pending_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.first_pending_fits

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.shape_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.shape_iff

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.allowed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.allowed_iff

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.policy_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.policy_iff

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.recover_policy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.recover_policy

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.policy_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.policy_receipt

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.front_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.front_size

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.exact_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.exact_size

/--
info: 'Cryptix.CertiAkita.V7.DrawLabel.dynamic_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawLabel.dynamic_size
