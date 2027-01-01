import CryptixProofs.CertiAkita.QuadFoldHonest

/-! Compressed root, descriptor and joint p275 request oracle. -/

set_option pp.proofs true
set_option pp.proofs.threshold 4096

/--
info: inductive Cryptix.CertiAkita.QuadRoot.Profile : Type
number of parameters: 0
constructors:
Cryptix.CertiAkita.QuadRoot.Profile.nv30 : Cryptix.CertiAkita.QuadRoot.Profile
Cryptix.CertiAkita.QuadRoot.Profile.nv32 : Cryptix.CertiAkita.QuadRoot.Profile
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Profile

/--
info: def Cryptix.CertiAkita.QuadRoot.Profile.nv : Cryptix.CertiAkita.QuadRoot.Profile → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.QuadRoot.Profile.nv30 => 30
  | Cryptix.CertiAkita.QuadRoot.Profile.nv32 => 32
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Profile.nv

/--
info: def Cryptix.CertiAkita.QuadRoot.Profile.logN : Cryptix.CertiAkita.QuadRoot.Profile → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.QuadRoot.Profile.nv30 => 24
  | Cryptix.CertiAkita.QuadRoot.Profile.nv32 => 27
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Profile.logN

/--
info: def Cryptix.CertiAkita.QuadRoot.Profile.width : Cryptix.CertiAkita.QuadRoot.Profile → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.QuadRoot.Profile.nv30 => 1024
  | Cryptix.CertiAkita.QuadRoot.Profile.nv32 => 2048
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Profile.width

/--
info: def Cryptix.CertiAkita.QuadRoot.Profile.live : Cryptix.CertiAkita.QuadRoot.Profile → ℕ :=
fun a => 20 * 2 ^ a.logN
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Profile.live

/--
info: def Cryptix.CertiAkita.QuadRoot.Profile.capacity : Cryptix.CertiAkita.QuadRoot.Profile → ℕ :=
fun a => 8192 * a.width
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Profile.capacity

/--
info: def Cryptix.CertiAkita.QuadRoot.select? : ℕ → Option Cryptix.CertiAkita.QuadRoot.Profile :=
fun tailSize =>
  if tailSize = 19984 then some Cryptix.CertiAkita.QuadRoot.Profile.nv30
  else if tailSize = 20120 then some Cryptix.CertiAkita.QuadRoot.Profile.nv32 else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.select?

/--
info: def Cryptix.CertiAkita.QuadRoot.tag : String :=
"IX.Akita.QRoot01"
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.tag

/--
info: def Cryptix.CertiAkita.QuadRoot.descriptor : Cryptix.CertiAkita.QuadRoot.Profile → ByteArray :=
fun a =>
  have start :=
    "IX.Akita.QMat002".toUTF8 ++ Cryptix.CertiAkita.Fp128.le 16 Cryptix.CertiAkita.QuadField.p ++
      Cryptix.CertiAkita.Fp128.seed;
  List.foldl (fun bs x => bs ++ Cryptix.CertiAkita.Fp128.le 8 x) start
    [2, a.nv, a.live, a.width, a.width, 1024, 1, 256, 1, 65536, 65536, 8, 8, 1, 2, 256, 1, 256, 2, 128, 32, 1, 16, 1,
      64, 267, 24, 1]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.descriptor

/--
info: @[reducible] def Cryptix.CertiAkita.QuadRoot.Row : Type :=
Vector Cryptix.CertiAkita.QuadField.F 16
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Row

/--
info: def Cryptix.CertiAkita.QuadRoot.parse? : ByteArray → Option Cryptix.CertiAkita.QuadRoot.Row :=
fun cm => do
  guard (cm.size = 256)
  have row : Vector (Fin Cryptix.CertiAkita.QuadField.p) 16 :=
    Vector.ofFn fun i => (Cryptix.CertiAkita.Fp128.readBounded? Cryptix.CertiAkita.QuadField.p cm (16 * ↑i)).getD 0
  guard (Cryptix.CertiAkita.QuadProduct.encodeRow row = cm)
  pure row
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.parse?

/--
info: structure Cryptix.CertiAkita.QuadRoot.Key : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadRoot.Key.profile : Cryptix.CertiAkita.QuadRoot.Profile
  Cryptix.CertiAkita.QuadRoot.Key.ctx : ByteArray
  Cryptix.CertiAkita.QuadRoot.Key.row : Cryptix.CertiAkita.QuadRoot.Row
  Cryptix.CertiAkita.QuadRoot.Key.size : self.ctx.size = 280
constructor:
  Cryptix.CertiAkita.QuadRoot.Key.mk (profile : Cryptix.CertiAkita.QuadRoot.Profile) (ctx : ByteArray)
    (row : Cryptix.CertiAkita.QuadRoot.Row) (size : ctx.size = 280) : Cryptix.CertiAkita.QuadRoot.Key
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Key

/--
info: def Cryptix.CertiAkita.QuadRoot.parts : Cryptix.CertiAkita.QuadRoot.Key → List ByteArray :=
fun key =>
  [key.ctx, Cryptix.CertiAkita.QuadRoot.descriptor key.profile, Cryptix.CertiAkita.QuadProduct.encodeRow key.row]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.parts

/--
info: def Cryptix.CertiAkita.QuadRoot.hash : Cryptix.CertiAkita.QuadRoot.Key → Cryptix.CertiFRI.P3.Digest64 :=
fun key => Cryptix.CertiAkita.WideAir.hashParts Cryptix.CertiAkita.QuadRoot.tag (Cryptix.CertiAkita.QuadRoot.parts key)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.hash

/--
info: structure Cryptix.CertiAkita.QuadRoot.Packet : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadRoot.Packet.ctx : ByteArray
  Cryptix.CertiAkita.QuadRoot.Packet.cm : ByteArray
  Cryptix.CertiAkita.QuadRoot.Packet.air : ByteArray
  Cryptix.CertiAkita.QuadRoot.Packet.tail : ByteArray
constructor:
  Cryptix.CertiAkita.QuadRoot.Packet.mk (ctx cm air tail : ByteArray) : Cryptix.CertiAkita.QuadRoot.Packet
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Packet

/--
info: def Cryptix.CertiAkita.QuadRoot.Packet.size : Cryptix.CertiAkita.QuadRoot.Packet → ℕ :=
fun b => b.ctx.size + b.cm.size + b.air.size + b.tail.size
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Packet.size

/--
info: def Cryptix.CertiAkita.QuadRoot.Packet.link : Cryptix.CertiAkita.QuadRoot.Packet →
  Cryptix.CertiAkita.QuadCheck.Packet :=
fun b =>
  have stop := b.tail.size - 32;
  { ctx := b.ctx, air := b.air, quad := b.tail.extract 0 stop, value := b.tail.extract stop b.tail.size }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Packet.link

/--
info: def Cryptix.CertiAkita.QuadRoot.Packet.key? : Cryptix.CertiAkita.QuadRoot.Packet →
  Option Cryptix.CertiAkita.QuadRoot.Key :=
fun b => do
  guard (b.size < 100000)
  if len : b.ctx.size = 280 then do
      let a ← Cryptix.CertiAkita.QuadRoot.select? b.tail.size
      let row ← Cryptix.CertiAkita.QuadRoot.parse? b.cm
      pure { profile := a, ctx := b.ctx, row := row, size := len }
    else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Packet.key?

/--
info: def Cryptix.CertiAkita.QuadRoot.reduceWith : Cryptix.CertiWHIR.WhirHashOracle →
  (Cryptix.CertiAkita.QuadRoot.Key → Cryptix.CertiFRI.P3.Digest64) →
    Cryptix.CertiAkita.QuadWire.Channel →
      Cryptix.CertiAkita.WideAir.Public →
        Cryptix.CertiAkita.QuadRoot.Packet →
          Option (Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult × Cryptix.CertiAkita.QuadKernel.Checked) :=
fun A R H x b => do
  let key ← b.key?
  guard (Cryptix.CertiFRI.P3.Digest64.ofBytes? (b.air.extract 4 68) = some (R key))
  Cryptix.CertiAkita.QuadCheck.reduceWith A H x b.link
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.reduceWith

/--
info: def Cryptix.CertiAkita.QuadRoot.address : Cryptix.CertiAkita.QuadRoot.Key → Cryptix.CertiAkita.LinkDigest.Space :=
fun k =>
  { personal := Cryptix.CertiAkita.QuadRoot.tag.toUTF8,
    message := Cryptix.CertiAkita.LinkDigest.payload (Cryptix.CertiAkita.QuadRoot.parts k),
    personalSize := Cryptix.CertiAkita.QuadRoot.address._proof_1,
    messageBound := Cryptix.CertiAkita.QuadRoot.address._proof_2 k }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.address

/--
info: def Cryptix.CertiAkita.QuadRoot.oracle : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiAkita.QuadRoot.Key → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun H k => Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H (Cryptix.CertiAkita.QuadRoot.address k))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.oracle

/--
info: structure Cryptix.CertiAkita.QuadRoot.Run (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (b : Cryptix.CertiAkita.QuadRoot.Packet) (H : Cryptix.CertiAkita.LinkPath.Hash)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) (c : Cryptix.CertiAkita.QuadKernel.Checked)
  (k : Cryptix.CertiAkita.QuadRoot.Key) (a : Cryptix.CertiAkita.LinkAxis.Axes) : Prop
number of parameters: 8
fields:
  Cryptix.CertiAkita.QuadRoot.Run.key : b.key? = some k
  Cryptix.CertiAkita.QuadRoot.Run.root : o.root0 = Cryptix.CertiAkita.QuadRoot.oracle H k
  Cryptix.CertiAkita.QuadRoot.Run.dimension : c.header.nv = k.profile.nv
  Cryptix.CertiAkita.QuadRoot.Run.log : o.zWhir.size = k.profile.logN
  Cryptix.CertiAkita.QuadRoot.Run.link : Cryptix.CertiAkita.QuadGame.Run A x b.link H o c a
constructor:
  Cryptix.CertiAkita.QuadRoot.Run.mk {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
    {b : Cryptix.CertiAkita.QuadRoot.Packet} {H : Cryptix.CertiAkita.LinkPath.Hash}
    {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {c : Cryptix.CertiAkita.QuadKernel.Checked}
    {k : Cryptix.CertiAkita.QuadRoot.Key} {a : Cryptix.CertiAkita.LinkAxis.Axes} (key : b.key? = some k)
    (root : o.root0 = Cryptix.CertiAkita.QuadRoot.oracle H k) (dimension : c.header.nv = k.profile.nv)
    (log : o.zWhir.size = k.profile.logN) (link : Cryptix.CertiAkita.QuadGame.Run A x b.link H o c a) :
    Cryptix.CertiAkita.QuadRoot.Run A x b H o c k a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Run

/--
info: def Cryptix.CertiAkita.QuadRootSplit.roots : Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.LinkPath.Hash :=
fun H z => if Cryptix.CertiAkita.LinkCoin.tagCode z = 275 then H z else Cryptix.CertiBlake2b.Digest64.zero
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRootSplit.roots

/--
info: def Cryptix.CertiAkita.QuadRootSplit.merge : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.LinkPath.Hash :=
fun F G z => if Cryptix.CertiAkita.LinkCoin.tagCode z = 275 then G z else F z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRootSplit.merge

/--
info: def Cryptix.CertiAkita.QuadRoot.Supported : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.QuadRoot.Packet →
        Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → Cryptix.CertiAkita.QuadKernel.Checked → Prop :=
fun H A x b o c =>
  ∃ s,
    s.card ≤ 262295 ∧
      ∑ z ∈ s, Cryptix.CertiAkita.LinkCoin.Calls.blocks z ≤ 270668 ∧
        (c.header.nv = 30 → s.card ≤ 131219 ∧ ∑ z ∈ s, Cryptix.CertiAkita.LinkCoin.Calls.blocks z ≤ 139590) ∧
          ∀ (G : Cryptix.CertiAkita.LinkPath.Hash),
            (∀ q ∈ s, G q = H q) →
              Cryptix.CertiAkita.QuadRoot.reduceWith A (Cryptix.CertiAkita.QuadRoot.oracle G)
                  (Cryptix.CertiAkita.QuadPath.channel G) x b =
                some (o, c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRoot.Supported

/--
info: Cryptix.CertiAkita.QuadRoot.reduce_iff : ∀ (A : Cryptix.CertiWHIR.WhirHashOracle)
  (R : Cryptix.CertiAkita.QuadRoot.Key → Cryptix.CertiFRI.P3.Digest64) (H : Cryptix.CertiAkita.QuadWire.Channel)
  (x : Cryptix.CertiAkita.WideAir.Public) (b : Cryptix.CertiAkita.QuadRoot.Packet)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) (c : Cryptix.CertiAkita.QuadKernel.Checked),
  Cryptix.CertiAkita.QuadRoot.reduceWith A R H x b = some (o, c) ↔
    (∃ k, b.key? = some k ∧ Cryptix.CertiFRI.P3.Digest64.ofBytes? (b.air.extract 4 68) = some (R k)) ∧
      Cryptix.CertiAkita.QuadCheck.reduceWith A H x b.link = some (o, c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.reduce_iff

/--
info: Cryptix.CertiAkita.QuadRoot.descriptor_size : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile),
  (Cryptix.CertiAkita.QuadRoot.descriptor a).size = 288
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.descriptor_size

/--
info: Cryptix.CertiAkita.QuadRoot.descriptor_injective : Function.Injective Cryptix.CertiAkita.QuadRoot.descriptor
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.descriptor_injective

/--
info: Cryptix.CertiAkita.QuadRoot.payload_size : ∀ (k : Cryptix.CertiAkita.QuadRoot.Key),
  (Cryptix.CertiAkita.LinkDigest.payload (Cryptix.CertiAkita.QuadRoot.parts k)).size = 848
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.payload_size

/--
info: Cryptix.CertiAkita.QuadRoot.root_tag : ∀ (k : Cryptix.CertiAkita.QuadRoot.Key),
  (Cryptix.CertiAkita.QuadRoot.address k).personal = Cryptix.CertiAkita.QuadRoot.tag.toUTF8
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.root_tag

/--
info: Cryptix.CertiAkita.QuadRoot.root_blocks : ∀ (k : Cryptix.CertiAkita.QuadRoot.Key),
  Cryptix.CertiAkita.LinkCoin.Calls.blocks (Cryptix.CertiAkita.QuadRoot.address k) = 7
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.root_blocks

/--
info: Cryptix.CertiAkita.QuadRoot.address_injective : Function.Injective Cryptix.CertiAkita.QuadRoot.address
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.address_injective

/--
info: Cryptix.CertiAkita.QuadRoot.oracle_blake : Cryptix.CertiAkita.QuadRoot.oracle Cryptix.CertiAkita.LinkDigest.blake =
  Cryptix.CertiAkita.QuadRoot.hash
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.oracle_blake

/--
info: Cryptix.CertiAkita.QuadRoot.select_iff : ∀ (l : ℕ) (a : Cryptix.CertiAkita.QuadRoot.Profile),
  Cryptix.CertiAkita.QuadRoot.select? l = some a ↔ l = Cryptix.CertiAkita.QuadWire.size a.nv + 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.select_iff

/--
info: Cryptix.CertiAkita.QuadRoot.parse_iff : ∀ (cm : ByteArray) (row : Cryptix.CertiAkita.QuadRoot.Row),
  Cryptix.CertiAkita.QuadRoot.parse? cm = some row ↔ cm = Cryptix.CertiAkita.QuadProduct.encodeRow row
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.parse_iff

/--
info: Cryptix.CertiAkita.QuadRoot.key_iff : ∀ (b : Cryptix.CertiAkita.QuadRoot.Packet) (k : Cryptix.CertiAkita.QuadRoot.Key),
  b.key? = some k ↔
    b.size < 100000 ∧
      b.ctx = k.ctx ∧
        b.cm = Cryptix.CertiAkita.QuadProduct.encodeRow k.row ∧
          b.tail.size = Cryptix.CertiAkita.QuadWire.size k.profile.nv + 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.key_iff

/--
info: @Cryptix.CertiAkita.QuadRoot.key_unique : ∀ {b : Cryptix.CertiAkita.QuadRoot.Packet}
  {k l : Cryptix.CertiAkita.QuadRoot.Key}, b.key? = some k → b.key? = some l → k = l
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.key_unique

/--
info: @Cryptix.CertiAkita.QuadRoot.linked_root : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.QuadRoot.Packet} {k : Cryptix.CertiAkita.QuadRoot.Key}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {c : Cryptix.CertiAkita.QuadKernel.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.QuadGame.Run A x b.link H o c a →
    Cryptix.CertiFRI.P3.Digest64.ofBytes? (b.air.extract 4 68) = some (Cryptix.CertiAkita.QuadRoot.oracle H k) →
      o.root0 = Cryptix.CertiAkita.QuadRoot.oracle H k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.linked_root

/--
info: @Cryptix.CertiAkita.QuadRoot.linked_nv : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.QuadRoot.Packet} {k : Cryptix.CertiAkita.QuadRoot.Key}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {c : Cryptix.CertiAkita.QuadKernel.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.QuadGame.Run A x b.link H o c a → b.key? = some k → c.header.nv = k.profile.nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.linked_nv

/--
info: @Cryptix.CertiAkita.QuadRoot.linked_log : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.QuadRoot.Packet} {k : Cryptix.CertiAkita.QuadRoot.Key}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {c : Cryptix.CertiAkita.QuadKernel.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.QuadGame.Run A x b.link H o c a → b.key? = some k → o.zWhir.size = k.profile.logN
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.linked_log

/--
info: @Cryptix.CertiAkita.QuadRoot.run : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.QuadRoot.Packet}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {c : Cryptix.CertiAkita.QuadKernel.Checked},
  Cryptix.CertiAkita.QuadRoot.reduceWith A (Cryptix.CertiAkita.QuadRoot.oracle H)
        (Cryptix.CertiAkita.QuadPath.channel H) x b =
      some (o, c) →
    ∃ k a, Cryptix.CertiAkita.QuadRoot.Run A x b H o c k a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.run

/--
info: @Cryptix.CertiAkita.QuadRootSplit.joint : ∀ {W : Type} [inst : Fintype W]
  (X : Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.QuadColumn.Source) (A : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (bytes : W → Cryptix.CertiAkita.QuadCheck.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.QuadGame.Failure (X (Cryptix.CertiAkita.QuadRootSplit.roots H)) A x (bytes w) H ∧
        ¬Cryptix.CertiAkita.QuadGame.OpeningError (X (Cryptix.CertiAkita.QuadRootSplit.roots H)) A x (bytes w) H) ≤
    Cryptix.CertiAkita.QuadDraw.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRootSplit.joint

/--
info: @Cryptix.CertiAkita.QuadRootSplit.root_tag : ∀ {z : Cryptix.CertiAkita.LinkDigest.Space},
  z.personal = "IX.Akita.QRoot01".toUTF8 → Cryptix.CertiAkita.LinkCoin.tagCode z = 275
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRootSplit.root_tag

/--
info: Cryptix.CertiAkita.QuadRootSplit.roots_at : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash)
  {z : Cryptix.CertiAkita.LinkDigest.Space},
  z.personal = "IX.Akita.QRoot01".toUTF8 → Cryptix.CertiAkita.QuadRootSplit.roots H z = H z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRootSplit.roots_at

/--
info: Cryptix.CertiAkita.QuadRootSplit.roots_merge : ∀ (F G : Cryptix.CertiAkita.LinkPath.Hash),
  Cryptix.CertiAkita.QuadRootSplit.roots (Cryptix.CertiAkita.QuadRootSplit.merge F G) =
    Cryptix.CertiAkita.QuadRootSplit.roots G
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRootSplit.roots_merge

/--
info: Cryptix.CertiAkita.QuadRootSplit.merge_parent : ∀ (F G : Cryptix.CertiAkita.LinkPath.Hash)
  (k : Cryptix.CertiAkita.QuadPath.Key),
  Cryptix.CertiAkita.QuadRootSplit.merge F G (Cryptix.CertiAkita.QuadPath.parent k) =
    F (Cryptix.CertiAkita.QuadPath.parent k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRootSplit.merge_parent

/--
info: Cryptix.CertiAkita.QuadRootSplit.merge_draw : ∀ (F G : Cryptix.CertiAkita.LinkPath.Hash)
  (d : Cryptix.CertiBlake2b.Digest64) (i : ℕ),
  Cryptix.CertiAkita.QuadRootSplit.merge F G (Cryptix.CertiAkita.QuadPath.drawPlace d i) =
    F (Cryptix.CertiAkita.QuadPath.drawPlace d i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRootSplit.merge_draw

/--
info: Cryptix.CertiAkita.QuadRootSplit.merge_session : ∀ (F G : Cryptix.CertiAkita.LinkPath.Hash)
  (r d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.QuadRootSplit.merge F G (Cryptix.CertiAkita.QuadPath.sessionPlace r d) =
    F (Cryptix.CertiAkita.QuadPath.sessionPlace r d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRootSplit.merge_session

/--
info: Cryptix.CertiAkita.QuadRootSplit.merge_sign : ∀ (F G : Cryptix.CertiAkita.LinkPath.Hash)
  (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 262144),
  Cryptix.CertiAkita.QuadRootSplit.merge F G (Cryptix.CertiAkita.LinkCoin.signPlace d i) =
    F (Cryptix.CertiAkita.LinkCoin.signPlace d i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRootSplit.merge_sign

/--
info: Cryptix.CertiAkita.QuadRootSplit.merge_gold : ∀ (F G : Cryptix.CertiAkita.LinkPath.Hash)
  (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 80),
  Cryptix.CertiAkita.QuadRootSplit.merge F G (Cryptix.CertiAkita.LinkCoin.goldPlace d i) =
    F (Cryptix.CertiAkita.LinkCoin.goldPlace d i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRootSplit.merge_gold

/--
info: Cryptix.CertiAkita.QuadRootSplit.channel_merge : ∀ (F G : Cryptix.CertiAkita.LinkPath.Hash),
  Cryptix.CertiAkita.QuadPath.channel (Cryptix.CertiAkita.QuadRootSplit.merge F G) =
    Cryptix.CertiAkita.QuadPath.channel F
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRootSplit.channel_merge

/--
info: @Cryptix.CertiAkita.QuadRootSplit.fixed : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.QuadColumn.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (bytes : W → Cryptix.CertiAkita.QuadCheck.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.QuadGame.Failure X A x (bytes w) H ∧
        ¬Cryptix.CertiAkita.QuadGame.OpeningError X A x (bytes w) H) ≤
    Cryptix.CertiAkita.QuadDraw.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRootSplit.fixed

/--
info: @Cryptix.CertiAkita.QuadRoot.supported_with_root : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.QuadRoot.Packet} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {c : Cryptix.CertiAkita.QuadKernel.Checked},
  Cryptix.CertiAkita.QuadRoot.reduceWith A (Cryptix.CertiAkita.QuadRoot.oracle H)
        (Cryptix.CertiAkita.QuadPath.channel H) x b =
      some (o, c) →
    ∃ k s,
      b.key? = some k ∧
        Cryptix.CertiAkita.QuadRoot.address k ∈ s ∧
          s.card ≤ 262295 ∧
            ∑ z ∈ s, Cryptix.CertiAkita.LinkCoin.Calls.blocks z ≤ 270668 ∧
              (c.header.nv = 30 → s.card ≤ 131219 ∧ ∑ z ∈ s, Cryptix.CertiAkita.LinkCoin.Calls.blocks z ≤ 139590) ∧
                ∀ (G : Cryptix.CertiAkita.LinkPath.Hash),
                  (∀ q ∈ s, G q = H q) →
                    Cryptix.CertiAkita.QuadRoot.reduceWith A (Cryptix.CertiAkita.QuadRoot.oracle G)
                        (Cryptix.CertiAkita.QuadPath.channel G) x b =
                      some (o, c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.supported_with_root

/--
info: @Cryptix.CertiAkita.QuadRoot.supported : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.QuadRoot.Packet}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {c : Cryptix.CertiAkita.QuadKernel.Checked},
  Cryptix.CertiAkita.QuadRoot.reduceWith A (Cryptix.CertiAkita.QuadRoot.oracle H)
        (Cryptix.CertiAkita.QuadPath.channel H) x b =
      some (o, c) →
    Cryptix.CertiAkita.QuadRoot.Supported H A x b o c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRoot.supported

/--
info: 'Cryptix.CertiAkita.QuadRoot.reduce_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.reduce_iff

/--
info: 'Cryptix.CertiAkita.QuadRoot.descriptor_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.descriptor_size

/--
info: 'Cryptix.CertiAkita.QuadRoot.descriptor_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.descriptor_injective

/--
info: 'Cryptix.CertiAkita.QuadRoot.payload_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.payload_size

/--
info: 'Cryptix.CertiAkita.QuadRoot.root_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.root_tag

/--
info: 'Cryptix.CertiAkita.QuadRoot.root_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.root_blocks

/--
info: 'Cryptix.CertiAkita.QuadRoot.address_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.address_injective

/--
info: 'Cryptix.CertiAkita.QuadRoot.oracle_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.oracle_blake

/--
info: 'Cryptix.CertiAkita.QuadRoot.select_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.select_iff

/--
info: 'Cryptix.CertiAkita.QuadRoot.parse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.parse_iff

/--
info: 'Cryptix.CertiAkita.QuadRoot.key_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.key_iff

/--
info: 'Cryptix.CertiAkita.QuadRoot.key_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.key_unique

/--
info: 'Cryptix.CertiAkita.QuadRoot.linked_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.linked_root

/--
info: 'Cryptix.CertiAkita.QuadRoot.linked_nv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.linked_nv

/--
info: 'Cryptix.CertiAkita.QuadRoot.linked_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.linked_log

/--
info: 'Cryptix.CertiAkita.QuadRoot.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.run

/--
info: 'Cryptix.CertiAkita.QuadRootSplit.joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRootSplit.joint

/--
info: 'Cryptix.CertiAkita.QuadRootSplit.root_tag' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRootSplit.root_tag

/--
info: 'Cryptix.CertiAkita.QuadRootSplit.roots_at' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRootSplit.roots_at

/--
info: 'Cryptix.CertiAkita.QuadRootSplit.roots_merge' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRootSplit.roots_merge

/--
info: 'Cryptix.CertiAkita.QuadRootSplit.merge_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRootSplit.merge_parent

/--
info: 'Cryptix.CertiAkita.QuadRootSplit.merge_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRootSplit.merge_draw

/--
info: 'Cryptix.CertiAkita.QuadRootSplit.merge_session' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRootSplit.merge_session

/--
info: 'Cryptix.CertiAkita.QuadRootSplit.merge_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRootSplit.merge_sign

/--
info: 'Cryptix.CertiAkita.QuadRootSplit.merge_gold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRootSplit.merge_gold

/--
info: 'Cryptix.CertiAkita.QuadRootSplit.channel_merge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRootSplit.channel_merge

/--
info: 'Cryptix.CertiAkita.QuadRootSplit.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRootSplit.fixed

/--
info: 'Cryptix.CertiAkita.QuadRoot.supported_with_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.supported_with_root

/--
info: 'Cryptix.CertiAkita.QuadRoot.supported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRoot.supported
