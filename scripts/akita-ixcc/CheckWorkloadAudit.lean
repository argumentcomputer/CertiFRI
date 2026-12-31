import CheckWorkloadCertificate

/-! Full charge, realistic key shapes and infeasible declared allowance. -/

open Ix.Cert.Akita.Binding.Direct.Workload

/--
info: def Ix.Cert.Akita.V7Key.fixtureBounds : Cryptix.CertiFRI.Stark.BatchBounds :=
{ shards := 1, claims := 1, messages := 0, len := 18, rows := 2 ^ 30, lookupRows := 2 ^ 29 }
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.V7Key.fixtureBounds

/--
info: def Ix.Cert.Akita.Binding.Direct.Workload.available : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.Stark.BatchBounds → ℕ :=
fun sys b => 2 ^ 64 - (Cryptix.CertiAkita.V7.Checked.usage sys b + 101)
-/
#guard_msgs (whitespace := lax) in
#print available

/--
info: def Ix.Cert.Akita.Binding.Direct.Workload.preamble : ByteArray :=
{
  data :=
    (Cryptix.CertiFRI.P3.Wire.encU64 1 ++ Cryptix.CertiFRI.P3.Wire.encU64 2 ++ [1, 1] ++
                      Cryptix.CertiFRI.P3.Wire.encU64 1 ++
                    List.replicate 64 0 ++
                  Cryptix.CertiFRI.P3.Wire.encU64 2 ++
                [5, 2] ++
              Cryptix.CertiFRI.P3.Wire.encU64 1 ++
            Cryptix.CertiFRI.P3.Wire.encU64 18 ++
          List.replicate 144 0 ++
        Cryptix.CertiFRI.P3.Wire.encU64 0).toArray }
-/
#guard_msgs (whitespace := lax) in
#print preamble

/--
info: def Ix.Cert.Akita.Binding.Direct.Workload.wideKey : ByteArray :=
(Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk.set! 70 4).set! 78 142
-/
#guard_msgs (whitespace := lax) in
#print wideKey

/--
info: def Ix.Cert.Akita.Binding.Direct.Workload.epKey : ByteArray :=
(wideKey.set! 76 3).set! 78 136
-/
#guard_msgs (whitespace := lax) in
#print epKey

/--
info: def Ix.Cert.Akita.Binding.Direct.Workload.fixture : ByteArray → Cryptix.CertiFRI.Stark.BatchBounds → ℕ → Bool :=
fun vk b queries =>
  Option.any
    (fun k =>
      k.sys.fri.numQueries == queries &&
          Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b &&
        Cryptix.CertiAkita.V7.Prefix.check k.sys b preamble)
    (Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk)
-/
#guard_msgs (whitespace := lax) in
#print fixture

/--
info: def Ix.Cert.Akita.Binding.Direct.Workload.loose : Cryptix.CertiFRI.Stark.BatchBounds :=
have __src := Ix.Cert.Akita.V7Key.fixtureBounds;
{ shards := 2 ^ 32, claims := __src.claims, messages := __src.messages, len := __src.len, rows := __src.rows,
  lookupRows := __src.lookupRows }
-/
#guard_msgs (whitespace := lax) in
#print loose

/--
info: def Ix.Cert.Akita.Binding.Direct.Workload.Certified : ByteArray → ℕ → ℕ → ℕ → Prop :=
fun vk queries calls room =>
  ∃ k,
    Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k ∧
      k.sys.fri.numQueries = queries ∧
        Cryptix.CertiAkita.V7.Profile.prepared k.sys Ix.Cert.Akita.V7Key.fixtureBounds = true ∧
          Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys)
                Ix.Cert.Akita.V7Key.fixtureBounds =
              true ∧
            (∀ (r : Ix.Cert.Akita.Binding.Root),
                Ix.Cert.Akita.Binding.Admission.permits (Ix.Cert.Akita.Binding.Route.raw r)
                    Ix.Cert.Akita.V7Key.fixtureBounds vk preamble =
                  true) ∧
              0 < Cryptix.CertiAkita.V7.Checked.usage k.sys Ix.Cert.Akita.V7Key.fixtureBounds ∧
                Cryptix.CertiAkita.V7.Checked.usage k.sys Ix.Cert.Akita.V7Key.fixtureBounds = calls ∧
                  2 ^ 63 ≤ room ∧
                    Cryptix.CertiAkita.V7.Combined.total k.sys Ix.Cert.Akita.V7Key.fixtureBounds room = 2 ^ 64 ∧
                      Cryptix.CertiAkita.V7.Combined.total k.sys Ix.Cert.Akita.V7Key.fixtureBounds (room + 1) =
                        2 ^ 64 + 1
-/
#guard_msgs (whitespace := lax) in
#print Certified

/--
info: steps : ∀ (b : Cryptix.CertiFRI.Stark.BatchBounds),
  Cryptix.CertiFRI.Exec.Stark.pinnedSpongeMaxSteps b.toBounds 32 = b.shards + 75
-/
#guard_msgs (whitespace := lax) in
#check @steps

/--
info: usage : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds),
  Cryptix.CertiAkita.V7.Checked.usage sys b = b.shards * (b.shards + 75 + 6984 * sys.fri.numQueries)
-/
#guard_msgs (whitespace := lax) in
#check @usage

/--
info: total : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (Q : ℕ),
  Cryptix.CertiAkita.V7.Combined.total sys b Q = Q + b.shards * (b.shards + 75 + 6984 * sys.fri.numQueries) + 101
-/
#guard_msgs (whitespace := lax) in
#check @total

/--
info: one : ∀ (sys : Cryptix.CertiAkita.V7.System5) {b : Cryptix.CertiFRI.Stark.BatchBounds},
  b.shards = 1 → ∀ (Q : ℕ), Cryptix.CertiAkita.V7.Combined.total sys b Q = Q + (177 + 6984 * sys.fri.numQueries)
-/
#guard_msgs (whitespace := lax) in
#check @one

/--
info: @one_limit : ∀ {vk : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key}
  {b : Cryptix.CertiFRI.Stark.BatchBounds},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    b.shards = 1 →
      0 < Cryptix.CertiAkita.V7.Checked.usage k.sys b ∧ Cryptix.CertiAkita.V7.Checked.usage k.sys b ≤ 457696516
-/
#guard_msgs (whitespace := lax) in
#check @one_limit

/--
info: @shard_limit : ∀ {vk : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key}
  {b : Cryptix.CertiFRI.Stark.BatchBounds},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    b.shards ≤ 4096 → Cryptix.CertiAkita.V7.Checked.usage k.sys b ≤ 1874741702656
-/
#guard_msgs (whitespace := lax) in
#check @shard_limit

/--
info: @reserve : ∀ {vk : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key}
  {b : Cryptix.CertiFRI.Stark.BatchBounds},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    b.shards ≤ 4096 → ∀ {Q : ℕ}, Q ≤ 2 ^ 63 → Cryptix.CertiAkita.V7.Combined.total k.sys b Q ≤ 2 ^ 64
-/
#guard_msgs (whitespace := lax) in
#check @reserve

/--
info: limit_iff : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (Q : ℕ),
  Cryptix.CertiAkita.V7.Combined.total sys b Q ≤ 2 ^ 64 ↔
    Cryptix.CertiAkita.V7.Checked.usage sys b + 101 ≤ 2 ^ 64 ∧ Q ≤ available sys b
-/
#guard_msgs (whitespace := lax) in
#check @limit_iff

/--
info: @sharp : ∀ {vk : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key}
  {b : Cryptix.CertiFRI.Stark.BatchBounds},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    b.shards = 1 →
      Cryptix.CertiAkita.V7.Combined.total k.sys b (available k.sys b) = 2 ^ 64 ∧
        Cryptix.CertiAkita.V7.Combined.total k.sys b (available k.sys b + 1) = 2 ^ 64 + 1
-/
#guard_msgs (whitespace := lax) in
#check @sharp

/--
info: full_prover : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds),
  2 ^ 64 < Cryptix.CertiAkita.V7.Combined.total sys b (2 ^ 64)
-/
#guard_msgs (whitespace := lax) in
#check @full_prover

/--
info: oversized : ∀ (sys : Cryptix.CertiAkita.V7.System5) {b : Cryptix.CertiFRI.Stark.BatchBounds},
  2 ^ 32 ≤ b.shards → ∀ (Q : ℕ), 2 ^ 64 < Cryptix.CertiAkita.V7.Combined.total sys b Q
-/
#guard_msgs (whitespace := lax) in
#check @oversized

/--
info: assigned_iff : ∀ (p : Ix.Cert.Akita.Binding.Policy) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver),
  Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned (Ix.Cert.Akita.Binding.Direct.allow p) s table ↔
    p.cm = Cryptix.CertiAkita.Fp128.commit s (table (Ix.Cert.Akita.Binding.Direct.scope p))
-/
#guard_msgs (whitespace := lax) in
#check @assigned_iff

/--
info: assigned_exists : ∀ (p : Ix.Cert.Akita.Binding.Policy) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup),
  (∃ table, Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned (Ix.Cert.Akita.Binding.Direct.allow p) s table) ↔
    ∃ g, p.cm = Cryptix.CertiAkita.Fp128.commit s g
-/
#guard_msgs (whitespace := lax) in
#check @assigned_exists

/--
info: @metered_limit : ∀ {p : Ix.Cert.Akita.Binding.Policy} {vk : ByteArray}
  {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} {n : ℕ} {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver}
  {port : Ix.Cert.Akita.Binding.Direct.Game.portGame k b n}
  {issue : Cryptix.CertiAkita.Meter.Word n → Ix.Cert.Akita.Binding.QromBridge.Issue}
  (M :
    Cryptix.CertiAkita.Meter.Realization port (fun w => (issue w).packet)
      (Cryptix.CertiAkita.V7.Combined.extractor k.sys b s p.context table) 100)
  (A :
    Cryptix.CertiAkita.Meter.Circuit (Ix.Cert.Akita.Binding.Direct.Game.Domain k b) Cryptix.CertiBlake2b.Digest64
      (Cryptix.CertiAkita.Meter.Word n)),
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    b.shards = 1 →
      ((M.cost A).calls + Cryptix.CertiAkita.V7.Checked.usage k.sys b + 1 ≤ 2 ^ 64 ↔ A.calls ≤ available k.sys b)
-/
#guard_msgs (whitespace := lax) in
#check @metered_limit

/--
info: @fits_iff : ∀ {p : Ix.Cert.Akita.Binding.Policy} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} {n : ℕ}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} {port : Ix.Cert.Akita.Binding.Direct.Game.portGame k b n}
  {issue : Cryptix.CertiAkita.Meter.Word n → Ix.Cert.Akita.Binding.QromBridge.Issue}
  (M :
    Cryptix.CertiAkita.Meter.Realization port (fun w => (issue w).packet)
      (Cryptix.CertiAkita.V7.Combined.extractor k.sys b s p.context table) 100)
  (A :
    Cryptix.CertiAkita.Meter.Circuit (Ix.Cert.Akita.Binding.Direct.Game.Domain k b) Cryptix.CertiBlake2b.Digest64
      (Cryptix.CertiAkita.Meter.Word n))
  (cap : Cryptix.CertiAkita.Meter.Cost),
  (M.cost A).Fits cap ↔
    (A.portCost port).time + (M.plan.reserve 100).time ≤ cap.time ∧
      (A.portCost port).width ≤ cap.width ∧ (M.plan.reserve 100).width ≤ cap.width ∧ A.calls + 100 ≤ cap.calls
-/
#guard_msgs (whitespace := lax) in
#check @fits_iff

/--
info: @sufficient : ∀ {p : Ix.Cert.Akita.Binding.Policy} {vk : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} {n : ℕ}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} {port : Ix.Cert.Akita.Binding.Direct.Game.portGame k b n}
  {issue : Cryptix.CertiAkita.Meter.Word n → Ix.Cert.Akita.Binding.QromBridge.Issue}
  (M :
    Cryptix.CertiAkita.Meter.Realization port (fun w => (issue w).packet)
      (Cryptix.CertiAkita.V7.Combined.extractor k.sys b s p.context table) 100)
  (A :
    Cryptix.CertiAkita.Meter.Circuit (Ix.Cert.Akita.Binding.Direct.Game.Domain k b) Cryptix.CertiBlake2b.Digest64
      (Cryptix.CertiAkita.Meter.Word n)),
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    b.shards ≤ 4096 →
      ∀ {cap : Cryptix.CertiAkita.Meter.Cost},
        (M.cost A).Fits cap →
          cap.calls ≤ 2 ^ 63 + 100 → (M.cost A).calls + Cryptix.CertiAkita.V7.Checked.usage k.sys b + 1 ≤ 2 ^ 64
-/
#guard_msgs (whitespace := lax) in
#check @sufficient

/--
info: @conditional : ∀ {p : Ix.Cert.Akita.Binding.Policy} {vk : ByteArray}
  {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} {n : ℕ} {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver}
  {port : Ix.Cert.Akita.Binding.Direct.Game.portGame k b n}
  {issue : Cryptix.CertiAkita.Meter.Word n → Ix.Cert.Akita.Binding.QromBridge.Issue}
  (M :
    Cryptix.CertiAkita.Meter.Realization port (fun w => (issue w).packet)
      (Cryptix.CertiAkita.V7.Combined.extractor k.sys b s p.context table) 100)
  (A :
    Cryptix.CertiAkita.Meter.Circuit (Ix.Cert.Akita.Binding.Direct.Game.Domain k b) Cryptix.CertiBlake2b.Digest64
      (Cryptix.CertiAkita.Meter.Word n))
  (r : Ix.Cert.Akita.Binding.Root) (f : Ix.Cert.Akita.Binding.Direct.Form) (init : Cryptix.CertiFRI.P3.Digest64),
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    b.shards = 1 →
      Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
        Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
          p.cm = Cryptix.CertiAkita.Fp128.commit s (table (Ix.Cert.Akita.Binding.Direct.scope p)) →
            ∀ {cap : Cryptix.CertiAkita.Meter.Cost},
              (M.cost A).Fits cap →
                A.calls ≤ available k.sys b →
                  Cryptix.CertiAkita.Meter.Matrix.Limit port s cap
                      (41 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b A.calls) →
                    A.probability Cryptix.CertiAkita.Qrom.xor
                          (Ix.Cert.Akita.Binding.Direct.Game.failure p r f k b s init issue) ≤
                        Cryptix.CertiAkita.V7.Combined.share k.sys b A.calls ∧
                      Cryptix.CertiAkita.V7.Combined.share k.sys b A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @conditional

/--
info: inner_ready : fixture Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk Ix.Cert.Akita.V7Key.fixtureBounds 187 = true
-/
#guard_msgs (whitespace := lax) in
#check @inner_ready

/--
info: wide_ready : fixture wideKey Ix.Cert.Akita.V7Key.fixtureBounds 142 = true
-/
#guard_msgs (whitespace := lax) in
#check @wide_ready

/--
info: ep_ready : fixture epKey Ix.Cert.Akita.V7Key.fixtureBounds 136 = true
-/
#guard_msgs (whitespace := lax) in
#check @ep_ready

/--
info: loose_ready : fixture Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk loose 187 = true
-/
#guard_msgs (whitespace := lax) in
#check @loose_ready

/--
info: inner_positive : Certified Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk 187 1306084 18446744073708245431
-/
#guard_msgs (whitespace := lax) in
#check @inner_positive

/--
info: wide_positive : Certified wideKey 142 991804 18446744073708559711
-/
#guard_msgs (whitespace := lax) in
#check @wide_positive

/--
info: ep_positive : Certified epKey 136 949900 18446744073708601615
-/
#guard_msgs (whitespace := lax) in
#check @ep_positive

/--
info: loose_impossible : ∃ k,
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk = some k ∧
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) loose = true ∧
      (∀ (r : Ix.Cert.Akita.Binding.Root),
          Ix.Cert.Akita.Binding.Admission.permits (Ix.Cert.Akita.Binding.Route.raw r) loose
              Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk preamble =
            true) ∧
        ∀ (Q : ℕ), 2 ^ 64 < Cryptix.CertiAkita.V7.Combined.total k.sys loose Q
-/
#guard_msgs (whitespace := lax) in
#check @loose_impossible

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms steps

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.usage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms usage

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms total

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.one_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_limit

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.shard_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shard_limit

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reserve

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.limit_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limit_iff

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sharp

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.full_prover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms full_prover

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.oversized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oversized

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.assigned_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms assigned_iff

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.assigned_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms assigned_exists

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.metered_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metered_limit

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fits_iff

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sufficient

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms conditional

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.inner_ready' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_ready

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.wide_ready' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wide_ready

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.ep_ready' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ep_ready

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.loose_ready' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms loose_ready

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.inner_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_positive

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.wide_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wide_positive

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.ep_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ep_positive

/--
info: 'Ix.Cert.Akita.Binding.Direct.Workload.loose_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms loose_impossible
