import CryptixProofs.CertiAkita.V7RecoverLayoutValues

/-! Guards on layout recovery, the absorbed value vector and the full byte cap. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.RecoverLayout.shape : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.DrawPins.Header → Cryptix.CertiFRI.Fri.ClaimShape :=
fun s h => Cryptix.CertiFRI.Exec.Stark.starkShapePinned s 5 h.active h.logDegrees
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverLayout.shape

/--
info: def Cryptix.CertiAkita.V7.RecoverLayout.roots : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.DrawPins.Header →
    Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.Digest64 → Array Cryptix.CertiFRI.P3.Digest64 :=
fun s h second quotient =>
  #[h.stage1Commit, second, quotient] ++
    match s.preprocessedCommit with
    | some d => #[d]
    | none => #[]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverLayout.roots

/--
info: def Cryptix.CertiAkita.V7.RecoverLayout.points : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.DrawPins.Header →
    Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Cryptix.CertiFRI.P3.GoldilocksExt5 → Array Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun s h z ζ => Cryptix.CertiFRI.Exec.Stark.shapePointsP (Cryptix.CertiAkita.V7.RecoverLayout.shape s h) ζ z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverLayout.points

/--
info: def Cryptix.CertiAkita.V7.RecoverLayout.count : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.DrawPins.Header → ℕ :=
fun s h => (Cryptix.CertiFRI.Fri.claimRefs s.fri.logBlowup (Cryptix.CertiAkita.V7.RecoverLayout.shape s h)).length
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverLayout.count

/--
info: def Cryptix.CertiAkita.V7.RecoverLayout.countCap : Cryptix.CertiAkita.V7.System5 → ℕ :=
fun s => 9 * s.circuits.size * Cryptix.CertiFRI.Exec.Stark.maxWidthBound s 5
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverLayout.countCap

/--
info: def Cryptix.CertiAkita.V7.RecoverLayout.cap : Cryptix.CertiAkita.V7.System5 → ℕ :=
fun s => 72 + 40 * Cryptix.CertiAkita.V7.RecoverLayout.countCap s
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverLayout.cap

/--
info: def Cryptix.CertiAkita.V7.RecoverLayout.valueBytes : Cryptix.CertiAkita.V7.PcsStep.Frame → ByteArray :=
fun f => Cryptix.CertiAkita.V7.Physical.bytes (List.map Cryptix.CertiFRI.Observation.ext f.values.toList)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RecoverLayout.valueBytes

/--
info: @Cryptix.CertiAkita.V7.RecoverLayout.Layout.mk : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {s : Cryptix.CertiAkita.V7.System5} {h : Cryptix.CertiAkita.V7.DrawPins.Header}
  {second quotient : Cryptix.CertiFRI.P3.Digest64} {z ζ : Cryptix.CertiFRI.P3.GoldilocksExt5},
  f.shape = Cryptix.CertiAkita.V7.RecoverLayout.shape s h →
    f.arities = Cryptix.CertiFRI.Fri.scheduleOfShape s.fri (Cryptix.CertiAkita.V7.RecoverLayout.shape s h) →
      f.points = Cryptix.CertiAkita.V7.RecoverLayout.points s h z ζ →
        f.roots = Cryptix.CertiAkita.V7.RecoverLayout.roots s h second quotient →
          f.values.size = Cryptix.CertiAkita.V7.RecoverLayout.count s h →
            Cryptix.CertiAkita.V7.RecoverLayout.Layout f s h second quotient z ζ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.Layout.mk

/--
info: @Cryptix.CertiAkita.V7.RecoverLayout.Bounds.mk : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {s : Cryptix.CertiAkita.V7.System5},
  0 < f.values.size →
    0 <
        Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxWidth f.shape) +
          Cryptix.CertiFRI.Fri.tensorNumChallenges
            (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight f.params.logBlowup f.shape) →
      Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxWidth f.shape) +
            Cryptix.CertiFRI.Fri.tensorNumChallenges
              (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight f.params.logBlowup f.shape) ≤
          32 →
        f.arities.length ≤ 32 →
          f.values.size ≤ Cryptix.CertiAkita.V7.RecoverLayout.countCap s →
            72 + (Cryptix.CertiAkita.V7.RecoverLayout.valueBytes f).size ≤ Cryptix.CertiAkita.V7.RecoverLayout.cap s →
              Cryptix.CertiAkita.V7.RecoverLayout.Bounds f s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.Bounds.mk

/--
info: @Cryptix.CertiAkita.V7.RecoverLayout.exact_count : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame},
  f.Shape → f.values.size = (Cryptix.CertiFRI.Fri.claimRefs f.params.logBlowup f.shape).length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.exact_count

/--
info: @Cryptix.CertiAkita.V7.RecoverLayout.recover : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {vk : Cryptix.CertiFRI.P3.Digest64} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {H : Cryptix.CertiAkita.V7.WireHash.Table} {hdr : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiFRI.Stark.System.FixedOk sys →
    Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
      a.batch.preamble.headers[0]? = some hdr →
        a.batch.proofs[0]? = some π →
          Cryptix.CertiAkita.V7.RecoverLayout.Layout (Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H 0 π) sys hdr
            π.stage2Commit π.quotientCommit (Cryptix.CertiAkita.V7.DrawPins.first sys vk a H)
            (Cryptix.CertiAkita.V7.DrawPins.main sys vk a H 0 π).zeta
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.recover

/--
info: @Cryptix.CertiAkita.V7.RecoverLayout.layout : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk vk' : Cryptix.CertiFRI.P3.Digest64}
  {a a' : Cryptix.CertiAkita.V7.Sponge.Attempt} {H H' : Cryptix.CertiAkita.V7.WireHash.Table}
  {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} {π π' : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
    Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
      a.batch.preamble.headers[0]? = some hdr →
        a.batch.proofs[0]? = some π →
          Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk' a' H' = true →
            a'.batch.preamble.headers[0]? = some hdr →
              a'.batch.proofs[0]? = some π' →
                π.stage2Commit = π'.stage2Commit →
                  π.quotientCommit = π'.quotientCommit →
                    Cryptix.CertiAkita.V7.DrawPins.first (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H =
                        Cryptix.CertiAkita.V7.DrawPins.first (Cryptix.CertiAkita.V7.Profile.capped sys) vk' a' H' →
                      (Cryptix.CertiAkita.V7.DrawPins.main (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H 0 π).zeta =
                          (Cryptix.CertiAkita.V7.DrawPins.main (Cryptix.CertiAkita.V7.Profile.capped sys) vk' a' H' 0
                              π').zeta →
                        have f :=
                          Cryptix.CertiAkita.V7.PcsStep.frame (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H 0 π;
                        have g :=
                          Cryptix.CertiAkita.V7.PcsStep.frame (Cryptix.CertiAkita.V7.Profile.capped sys) vk' a' H' 0 π';
                        f.shape = g.shape ∧
                          f.arities = g.arities ∧
                            f.points = g.points ∧ f.roots = g.roots ∧ f.values.size = g.values.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.layout

/--
info: Cryptix.CertiAkita.V7.RecoverLayout.bytes_size : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame),
  (Cryptix.CertiAkita.V7.RecoverLayout.valueBytes f).size = 40 * f.values.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.bytes_size

/--
info: Cryptix.CertiAkita.V7.RecoverLayout.payload_size : ∀ (f : Cryptix.CertiAkita.V7.PcsStep.Frame) (r : UInt64)
  (d : Cryptix.CertiFRI.P3.Digest64),
  (Cryptix.CertiAkita.V7.Physical.payload
        (Cryptix.CertiAkita.V7.Physical.Key.absorb r d (Cryptix.CertiAkita.V7.RecoverLayout.valueBytes f))).size =
    72 + 40 * f.values.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.payload_size

/--
info: Cryptix.CertiAkita.V7.RecoverLayout.claims_size : ∀ (lb : ℕ) (s : Cryptix.CertiFRI.Fri.ClaimShape),
  (Cryptix.CertiFRI.Fri.claimRefs lb s).length ≤
    (Cryptix.CertiFRI.Fri.pointRefs lb s).length * Cryptix.CertiFRI.Fri.maxWidth s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.claims_size

/--
info: Cryptix.CertiAkita.V7.RecoverLayout.point_bound : ∀ (s : Cryptix.CertiAkita.V7.System5)
  (h : Cryptix.CertiAkita.V7.DrawPins.Header),
  h.active.size ≤ s.circuits.size →
    (Cryptix.CertiFRI.Fri.pointRefs s.fri.logBlowup (Cryptix.CertiAkita.V7.RecoverLayout.shape s h)).length ≤
      9 * s.circuits.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.point_bound

/--
info: Cryptix.CertiAkita.V7.RecoverLayout.count_le : ∀ (s : Cryptix.CertiAkita.V7.System5)
  (h : Cryptix.CertiAkita.V7.DrawPins.Header),
  h.active.size ≤ s.circuits.size →
    Cryptix.CertiAkita.V7.RecoverLayout.count s h ≤ Cryptix.CertiAkita.V7.RecoverLayout.countCap s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.count_le

/--
info: Cryptix.CertiAkita.V7.RecoverLayout.capped : ∀ (s : Cryptix.CertiAkita.V7.System5),
  Cryptix.CertiAkita.V7.RecoverLayout.cap (Cryptix.CertiAkita.V7.Profile.capped s) =
    Cryptix.CertiAkita.V7.RecoverLayout.cap s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.capped

/--
info: Cryptix.CertiAkita.V7.RecoverLayout.chunk : ∀ (s : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds),
  Cryptix.CertiAkita.V7.RecoverLayout.countCap s ≤ Cryptix.CertiFRI.Qrom.pinnedSpongeChunkMax s b.toBounds 5 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.chunk

/--
info: @Cryptix.CertiAkita.V7.RecoverLayout.Bounds.nonempty : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {s : Cryptix.CertiAkita.V7.System5},
  Cryptix.CertiAkita.V7.RecoverLayout.Bounds f s → (Cryptix.CertiAkita.V7.RecoverLayout.valueBytes f).size ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.Bounds.nonempty

/--
info: @Cryptix.CertiAkita.V7.RecoverLayout.Bounds.address : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame}
  {s : Cryptix.CertiAkita.V7.System5},
  Cryptix.CertiAkita.V7.RecoverLayout.Bounds f s →
    ∀ (r : UInt64) (d : Cryptix.CertiFRI.P3.Digest64),
      (Cryptix.CertiAkita.V7.Physical.initialized
              (Cryptix.CertiAkita.V7.Physical.Key.absorb r d
                (Cryptix.CertiAkita.V7.RecoverLayout.valueBytes f))).2.size ≤
        Cryptix.CertiAkita.V7.RecoverLayout.cap s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.Bounds.address

/--
info: @Cryptix.CertiAkita.V7.RecoverLayout.tensor_cap : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {vk : Cryptix.CertiFRI.P3.Digest64} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {H : Cryptix.CertiAkita.V7.WireHash.Table} {hdr : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
    a.batch.preamble.headers[0]? = some hdr →
      a.batch.proofs[0]? = some π →
        have f := Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H 0 π;
        Cryptix.CertiFRI.Fri.tensorNumChallenges (Cryptix.CertiFRI.Fri.maxWidth f.shape) +
            Cryptix.CertiFRI.Fri.tensorNumChallenges
              (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight f.params.logBlowup f.shape) ≤
          32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.tensor_cap

/--
info: @Cryptix.CertiAkita.V7.RecoverLayout.rounds : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame},
  f.Shape → f.arities.length ≤ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.rounds

/--
info: @Cryptix.CertiAkita.V7.RecoverLayout.sizes : ∀ {sys : Cryptix.CertiAkita.V7.System5} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiFRI.Stark.System.FixedOk sys →
    Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
      a.batch.preamble.headers[0]? = some hdr →
        a.batch.proofs[0]? = some π →
          Cryptix.CertiAkita.V7.RecoverLayout.Bounds (Cryptix.CertiAkita.V7.PcsStep.frame sys vk a H 0 π) sys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.sizes

/--
info: @Cryptix.CertiAkita.V7.RecoverLayout.bounds : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
    Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
      a.batch.preamble.headers[0]? = some hdr →
        a.batch.proofs[0]? = some π →
          Cryptix.CertiAkita.V7.RecoverLayout.Bounds
            (Cryptix.CertiAkita.V7.PcsStep.frame (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H 0 π)
            (Cryptix.CertiAkita.V7.Profile.capped sys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.bounds

/--
info: Cryptix.CertiAkita.V7.RecoverLayout.matrix_values : ∀ (k : ℕ) (xs : List Cryptix.CertiFRI.P3.GoldilocksExt5)
  (rows : Array (Array Cryptix.CertiFRI.P3.GoldilocksExt5)),
  List.flatMap (fun x => x.values.toList) (Cryptix.CertiFRI.Stark.matrixOpening k xs rows).points.toList =
    List.flatMap Array.toList (List.take xs.length rows.toList)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.matrix_values

/--
info: Cryptix.CertiAkita.V7.RecoverLayout.values_congr : ∀ (s : Cryptix.CertiAkita.V7.System5)
  (π : Cryptix.CertiAkita.V7.DrawPins.Shard) (z ζ z' ζ' : Cryptix.CertiFRI.P3.GoldilocksExt5)
  (pins : Array (Array Cryptix.CertiFRI.P3.GoldilocksExt5)),
  Cryptix.CertiFRI.Fri.claimValues (Cryptix.CertiFRI.Stark.openingClaimsPinned s π ζ z pins) =
    Cryptix.CertiFRI.Fri.claimValues (Cryptix.CertiFRI.Stark.openingClaimsPinned s π ζ' z' pins)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.values_congr

/--
info: Cryptix.CertiAkita.V7.RecoverLayout.value_eq : ∀ (s : Cryptix.CertiAkita.V7.System5)
  (π : Cryptix.CertiAkita.V7.DrawPins.Shard) (z ζ : Cryptix.CertiFRI.P3.GoldilocksExt5)
  (pins : Array (Array Cryptix.CertiFRI.P3.GoldilocksExt5)),
  Cryptix.CertiFRI.Fri.claimValues (Cryptix.CertiFRI.Stark.openingClaimsPinned s π ζ z pins) =
    Cryptix.CertiFRI.Fri.claimValues (Cryptix.CertiFRI.Stark.openingClaimsPinned s π 0 0 pins)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.value_eq

/--
info: Cryptix.CertiAkita.V7.RecoverLayout.frame_values : ∀ (s : Cryptix.CertiAkita.V7.System5)
  (vk : Cryptix.CertiFRI.P3.Digest64) (a : Cryptix.CertiAkita.V7.Sponge.Attempt)
  (H : Cryptix.CertiAkita.V7.WireHash.Table) (i : ℕ) (π : Cryptix.CertiAkita.V7.DrawPins.Shard),
  (Cryptix.CertiAkita.V7.PcsStep.frame s vk a H i π).values =
    Cryptix.CertiFRI.Fri.claimValues (Cryptix.CertiFRI.Stark.openingClaimsPinned s π 0 0 (a.pinned.getD i #[]))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.frame_values

/--
info: Cryptix.CertiAkita.V7.RecoverLayout.frame_bytes : ∀ (s : Cryptix.CertiAkita.V7.System5)
  (vk : Cryptix.CertiFRI.P3.Digest64) (a : Cryptix.CertiAkita.V7.Sponge.Attempt)
  (H : Cryptix.CertiAkita.V7.WireHash.Table) (i : ℕ) (π : Cryptix.CertiAkita.V7.DrawPins.Shard),
  Cryptix.CertiAkita.V7.RecoverLayout.valueBytes (Cryptix.CertiAkita.V7.PcsStep.frame s vk a H i π) =
    Cryptix.CertiAkita.V7.Physical.bytes
      (List.map Cryptix.CertiFRI.Observation.ext
        (Cryptix.CertiFRI.Fri.claimValues
            (Cryptix.CertiFRI.Stark.openingClaimsPinned s π 0 0 (a.pinned.getD i #[]))).toList)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RecoverLayout.frame_bytes

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.exact_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.exact_count

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.recover

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.layout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.layout

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.bytes_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.bytes_size

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.payload_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.payload_size

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.claims_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.claims_size

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.point_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.point_bound

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.count_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.count_le

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.capped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.capped

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.chunk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.chunk

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.Bounds.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.Bounds.nonempty

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.Bounds.address' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.Bounds.address

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.tensor_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.tensor_cap

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.rounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.rounds

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.sizes

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.bounds

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.matrix_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.matrix_values

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.values_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.values_congr

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.value_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.value_eq

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.frame_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.frame_values

/--
info: 'Cryptix.CertiAkita.V7.RecoverLayout.frame_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RecoverLayout.frame_bytes
