import CryptixProofs.CertiAkita.V7DrawPinsTest

/-! Canonical quintic coordinates, recovered pin layout, and sampled-execution guards. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.DrawPins.pending : Cryptix.CertiAkita.V7.DrawPins.Pins → ByteArray :=
fun p => Cryptix.CertiAkita.V7.Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage p)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.pending

/--
info: def Cryptix.CertiAkita.V7.DrawPins.flat : Cryptix.CertiAkita.V7.DrawPins.Pins →
  List Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun p => List.flatMap (fun shard => List.flatMap Array.toList shard.toList) p.toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.flat

/--
info: def Cryptix.CertiAkita.V7.DrawPins.scalar : Cryptix.CertiFRI.P3.GoldilocksExt5 → List UInt8 :=
fun x =>
  Cryptix.CertiFRI.P3.Wire.encFelt x.c0 ++ Cryptix.CertiFRI.P3.Wire.encFelt x.c1 ++
        Cryptix.CertiFRI.P3.Wire.encFelt x.c2 ++
      Cryptix.CertiFRI.P3.Wire.encFelt x.c3 ++
    Cryptix.CertiFRI.P3.Wire.encFelt x.c4
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.scalar

/--
info: def Cryptix.CertiAkita.V7.DrawPins.quintic : Cryptix.CertiFRI.P3.Wire.Decoder Cryptix.CertiFRI.P3.GoldilocksExt5 :=
do
  let a ← Cryptix.CertiFRI.P3.Wire.felt
  let b ← Cryptix.CertiFRI.P3.Wire.felt
  let c ← Cryptix.CertiFRI.P3.Wire.felt
  let d ← Cryptix.CertiFRI.P3.Wire.felt
  let e ← Cryptix.CertiFRI.P3.Wire.felt
  pure { c0 := a, c1 := b, c2 := c, c3 := d, c4 := e }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.quintic

/--
info: def Cryptix.CertiAkita.V7.DrawPins.readFlat? : ByteArray → Option (List Cryptix.CertiAkita.V7.Physical.Obs) :=
fun bs =>
  Option.map (fun xs => List.map Cryptix.CertiFRI.Observation.ext xs.toList)
    ((Cryptix.CertiFRI.P3.Wire.many Cryptix.CertiAkita.V7.DrawPins.quintic (bs.size / 40)).run bs)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.readFlat?

/--
info: def Cryptix.CertiAkita.V7.DrawPins.decoder : Cryptix.CertiAkita.V7.Physical.Sys →
  Cryptix.CertiAkita.V7.DrawLabel.Pre → Cryptix.CertiFRI.P3.Wire.Decoder Cryptix.CertiAkita.V7.DrawPins.Pins :=
fun sys pre =>
  Cryptix.CertiAkita.V7.DrawPins.collect✝
    (Cryptix.CertiAkita.V7.DrawPins.collect✝ (Cryptix.CertiFRI.P3.Wire.many Cryptix.CertiAkita.V7.DrawPins.quintic))
    (Cryptix.CertiFRI.Exec.Stark.pinLayout sys pre)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.decoder

/--
info: def Cryptix.CertiAkita.V7.DrawPins.read? : Cryptix.CertiAkita.V7.Physical.Sys →
  Cryptix.CertiAkita.V7.DrawLabel.Pre → ByteArray → Option Cryptix.CertiAkita.V7.DrawPins.Pins :=
fun sys pre bs => do
  let p ← (Cryptix.CertiAkita.V7.DrawPins.decoder sys pre).run bs
  if (Cryptix.CertiFRI.Stark.pinsOk sys pre p && Cryptix.CertiAkita.V7.DrawPins.pending p == bs) = true then pure p
    else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.read?

/--
info: Cryptix.CertiAkita.V7.DrawPins.message : ∀ (p : Cryptix.CertiAkita.V7.DrawPins.Pins),
  Cryptix.CertiFRI.Stark.pinnedMessage p =
    List.map Cryptix.CertiFRI.Observation.ext (Cryptix.CertiAkita.V7.DrawPins.flat p)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.message

/--
info: Cryptix.CertiAkita.V7.DrawPins.read_scalar : Cryptix.CertiFRI.P3.Wire.Inverts Cryptix.CertiAkita.V7.DrawPins.quintic
  Cryptix.CertiAkita.V7.DrawPins.scalar fun x => True
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.read_scalar

/--
info: Cryptix.CertiAkita.V7.DrawPins.scalar_bytes : ∀ (x : Cryptix.CertiFRI.P3.GoldilocksExt5),
  (Cryptix.CertiAkita.V7.Physical.observed (Cryptix.CertiFRI.Observation.ext x)).data.toList =
    Cryptix.CertiAkita.V7.DrawPins.scalar x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.scalar_bytes

/--
info: Cryptix.CertiAkita.V7.DrawPins.bytes_eq : ∀ (p : Cryptix.CertiAkita.V7.DrawPins.Pins),
  (Cryptix.CertiAkita.V7.DrawPins.pending p).data.toList =
    List.flatMap Cryptix.CertiAkita.V7.DrawPins.scalar (Cryptix.CertiAkita.V7.DrawPins.flat p)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.bytes_eq

/--
info: Cryptix.CertiAkita.V7.DrawPins.size : ∀ (p : Cryptix.CertiAkita.V7.DrawPins.Pins),
  (Cryptix.CertiAkita.V7.DrawPins.pending p).size = 40 * (Cryptix.CertiAkita.V7.DrawPins.flat p).length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.size

/--
info: Cryptix.CertiAkita.V7.DrawPins.exact_size : ∀ (p : Cryptix.CertiAkita.V7.DrawPins.Pins),
  (Cryptix.CertiAkita.V7.DrawPins.pending p).size = 40 * (Cryptix.CertiFRI.Stark.pinnedMessage p).length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.exact_size

/--
info: Cryptix.CertiAkita.V7.DrawPins.read_flat : ∀ (p : Cryptix.CertiAkita.V7.DrawPins.Pins),
  Cryptix.CertiAkita.V7.DrawPins.readFlat? (Cryptix.CertiAkita.V7.DrawPins.pending p) =
    some (Cryptix.CertiFRI.Stark.pinnedMessage p)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.read_flat

/--
info: @Cryptix.CertiAkita.V7.DrawPins.recover_layout : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {pre : Cryptix.CertiAkita.V7.DrawLabel.Pre} {p : Cryptix.CertiAkita.V7.DrawPins.Pins},
  Cryptix.CertiFRI.Stark.pinsOk sys pre p = true →
    Option.map (Cryptix.CertiFRI.Exec.Stark.pinsOf sys pre)
        (Cryptix.CertiAkita.V7.DrawPins.readFlat? (Cryptix.CertiAkita.V7.DrawPins.pending p)) =
      some p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.recover_layout

/--
info: @Cryptix.CertiAkita.V7.DrawPins.pending_inj : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {pre : Cryptix.CertiAkita.V7.DrawLabel.Pre} {p q : Cryptix.CertiAkita.V7.DrawPins.Pins},
  Cryptix.CertiFRI.Stark.pinsOk sys pre p = true →
    Cryptix.CertiFRI.Stark.pinsOk sys pre q = true →
      Cryptix.CertiAkita.V7.DrawPins.pending p = Cryptix.CertiAkita.V7.DrawPins.pending q → p = q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.pending_inj

/--
info: @Cryptix.CertiAkita.V7.DrawPins.decoder_exact : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {pre : Cryptix.CertiAkita.V7.DrawLabel.Pre} {p : Cryptix.CertiAkita.V7.DrawPins.Pins},
  Cryptix.CertiFRI.Stark.pinsOk sys pre p = true →
    ∀ (tail : List UInt8),
      Cryptix.CertiAkita.V7.DrawPins.decoder sys pre ((Cryptix.CertiAkita.V7.DrawPins.pending p).data.toList ++ tail) =
        some (p, tail)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.decoder_exact

/--
info: @Cryptix.CertiAkita.V7.DrawPins.recover : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {pre : Cryptix.CertiAkita.V7.DrawLabel.Pre} {p : Cryptix.CertiAkita.V7.DrawPins.Pins},
  Cryptix.CertiFRI.Stark.pinsOk sys pre p = true →
    Cryptix.CertiAkita.V7.DrawPins.read? sys pre (Cryptix.CertiAkita.V7.DrawPins.pending p) = some p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.recover

/--
info: @Cryptix.CertiAkita.V7.DrawPins.read_iff : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {pre : Cryptix.CertiAkita.V7.DrawLabel.Pre} {p : Cryptix.CertiAkita.V7.DrawPins.Pins} (bs : ByteArray),
  Cryptix.CertiAkita.V7.DrawPins.read? sys pre bs = some p ↔
    Cryptix.CertiFRI.Stark.pinsOk sys pre p = true ∧ Cryptix.CertiAkita.V7.DrawPins.pending p = bs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.read_iff

/--
info: @Cryptix.CertiAkita.V7.DrawPins.nonempty : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiAkita.V7.DrawLabel.Pre}
  {p : Cryptix.CertiAkita.V7.DrawPins.Pins},
  Cryptix.CertiFRI.Stark.pinsOk sys pre p = true →
    ∀ {h : Cryptix.CertiAkita.V7.DrawLabel.Header},
      h ∈ pre.headers →
        h.active.size = sys.circuits.size →
          Cryptix.CertiFRI.Stark.activeIndices h.active ≠ [] →
            Cryptix.CertiAkita.V7.FixedKey.check sys b = true → (Cryptix.CertiAkita.V7.DrawPins.pending p).size ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.nonempty

/--
info: @Cryptix.CertiAkita.V7.DrawPins.bound : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiAkita.V7.DrawLabel.Pre}
  {p : Cryptix.CertiAkita.V7.DrawPins.Pins},
  Cryptix.CertiFRI.Stark.pinsOk sys pre p = true →
    Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds pre →
      72 + (Cryptix.CertiAkita.V7.DrawPins.pending p).size ≤
        72 + 40 * Cryptix.CertiFRI.Qrom.pinnedMsgMax sys b.toBounds 5
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.bound

/--
info: @Cryptix.CertiAkita.V7.DrawPins.pinned : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {vk : Cryptix.CertiFRI.P3.Digest64} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {H : Cryptix.CertiAkita.V7.WireHash.Table},
  Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
    Cryptix.CertiFRI.Stark.pinsOk sys a.batch.preamble a.pinned = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.pinned

/--
info: @Cryptix.CertiAkita.V7.DrawPins.active_shard : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {vk : Cryptix.CertiFRI.P3.Digest64} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {H : Cryptix.CertiAkita.V7.WireHash.Table},
  Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
    ∃ h ∈ a.batch.preamble.headers,
      h.active.size = sys.circuits.size ∧ Cryptix.CertiFRI.Stark.activeIndices h.active ≠ []
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.active_shard

/--
info: @Cryptix.CertiAkita.V7.DrawPins.sampled_nonempty : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table},
  Cryptix.CertiAkita.V7.FixedKey.check sys b = true →
    Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
      (Cryptix.CertiAkita.V7.DrawPins.pending a.pinned).size ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.sampled_nonempty

/--
info: @Cryptix.CertiAkita.V7.DrawPins.sampled : ∀ {sys : Cryptix.CertiAkita.V7.Physical.Sys}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table},
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.covered sys b a = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
        Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
          (Cryptix.CertiAkita.V7.DrawPins.pending a.pinned).size ≠ 0 ∧
            72 + (Cryptix.CertiAkita.V7.DrawPins.pending a.pinned).size ≤
                72 + 40 * Cryptix.CertiFRI.Qrom.pinnedMsgMax (Cryptix.CertiAkita.V7.Profile.capped sys) b.toBounds 5 ∧
              Cryptix.CertiAkita.V7.DrawPins.read? (Cryptix.CertiAkita.V7.Profile.capped sys) a.batch.preamble
                  (Cryptix.CertiAkita.V7.DrawPins.pending a.pinned) =
                some a.pinned
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.sampled

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.message' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.message

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.read_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.read_scalar

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.scalar_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.scalar_bytes

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.bytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.bytes_eq

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.size

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.exact_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.exact_size

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.read_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.read_flat

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.recover_layout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.recover_layout

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.pending_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.pending_inj

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.decoder_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.decoder_exact

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.recover

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.read_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.read_iff

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.nonempty

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.bound

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.pinned

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.active_shard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.active_shard

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.sampled_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.sampled_nonempty

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.sampled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.sampled
