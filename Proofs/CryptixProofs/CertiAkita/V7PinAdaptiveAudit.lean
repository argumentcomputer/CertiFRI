import CryptixProofs.CertiAkita.V7PinSample
import CryptixProofs.CertiAkita.V7PinAdaptive

/-!
# Preamble recovery and the first field estimate

The sampled proof supplies the header and coverage checks. The marked event
reads the reconstructed preamble.
-/

open Cryptix.CertiAkita.V7

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PinDraw.Pre : Type :=
Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.Pre

/--
info: structure Cryptix.CertiAkita.V7.PinDraw.Valid (sys : System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (pre : PinDraw.Pre) : Prop
number of parameters: 3
fields:
  Cryptix.CertiAkita.V7.PinDraw.Valid.one : pre.headers.size = 1
  Cryptix.CertiAkita.V7.PinDraw.Valid.sizes : Cryptix.CertiFRI.Exec.Stark.PreOk (Profile.capped sys) b.toBounds pre
  Cryptix.CertiAkita.V7.PinDraw.Valid.rows : Cryptix.CertiFRI.Exec.Stark.RowBudgetOk (Profile.capped sys) b.toBounds pre
constructor:
  Cryptix.CertiAkita.V7.PinDraw.Valid.mk {sys : System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {pre : PinDraw.Pre}
    (one : pre.headers.size = 1) (sizes : Cryptix.CertiFRI.Exec.Stark.PreOk (Profile.capped sys) b.toBounds pre)
    (rows : Cryptix.CertiFRI.Exec.Stark.RowBudgetOk (Profile.capped sys) b.toBounds pre) : PinDraw.Valid sys b pre
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.Valid

/--
info: def Cryptix.CertiAkita.V7.PinDraw.parsed : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        (PinDraw.Side sys extra → PinDraw.Pre → Cryptix.CertiFRI.P3.Fp5Model → Prop) →
          PinDraw.Side sys extra → PinDraw.Parent sys extra → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun sys extra b vk P G m x =>
  ∃ pre,
    DrawLabel.readKey? (Profile.capped sys) vk (PinDraw.absorption sys extra m) = some pre ∧
      PinDraw.Valid sys b pre ∧ P G pre x
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.parsed

/--
info: def Cryptix.CertiAkita.V7.PinDraw.test : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        (PinDraw.Side sys extra → PinDraw.Pre → Cryptix.CertiFRI.P3.Fp5Model → Prop) →
          PinDraw.Side sys extra → PinDraw.Parent sys extra → Cryptix.CertiAkita.Qrom.Linked.Stream 40 → Prop :=
fun sys extra b vk P G m v =>
  ∃ x,
    OpeningDraw.read41 (Cryptix.CertiBlake2b.P3Bridge.toP3Digest ∘ v) = some x ∧ PinDraw.parsed sys extra b vk P G m x
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.test

/--
info: def Cryptix.CertiAkita.V7.PinDraw.select : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      {W : Type} → (W → Option Sponge.Attempt) → PinDraw.Side sys extra → W → Option (PinDraw.Parent sys extra) :=
fun sys extra vk {W} attempt G w => (attempt w).bind (PinDraw.choose sys extra G vk)
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.select

/--
info: def Cryptix.CertiAkita.V7.PinDraw.incident : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        WireHash.Table →
          (PinDraw.Side sys extra → PinDraw.Pre → Cryptix.CertiFRI.P3.Fp5Model → Prop) →
            {W : Type} → (W → Option Sponge.Attempt) → W → PinDraw.World sys extra → Prop :=
fun sys extra b vk outside P {W} attempt w T =>
  ∃ a,
    attempt w = some a ∧
      PinDraw.Valid sys b a.batch.preamble ∧
        PinDraw.live sys extra outside vk a T ∧
          P (Cryptix.CertiAkita.Qrom.Restriction.outside (PinDraw.embed sys extra) T) a.batch.preamble
            (PinDraw.z sys extra outside vk a T)
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.incident

/--
info: PinDraw.preamble : ∀ (sys : System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Sponge.Attempt),
  b.shards = 1 →
    Profile.covered sys b a = true →
      ∀ {H : WireHash.Table}, WireHash.execute (Profile.capped sys) vk a H = true → PinDraw.Valid sys b a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.preamble

/--
info: @PinDraw.Valid.fits : ∀ {sys : System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} (vk : Cryptix.CertiFRI.P3.Digest64)
  {a : Sponge.Attempt} (extra : ℕ),
  PinDraw.Valid sys b a.batch.preamble →
    Physical.firstCap (Profile.capped sys) b ≤ WireHash.span sys extra →
      (Physical.firstPending (Profile.capped sys) vk a).size ≤ WireHash.span sys extra - 72
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.Valid.fits

/--
info: @PinDraw.Valid.parse : ∀ {sys : System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} (vk : Cryptix.CertiFRI.P3.Digest64)
  {a : Sponge.Attempt},
  PinDraw.Valid sys b a.batch.preamble →
    FixedKey.check (Profile.capped sys) b = true →
      ∀ (H : Physical.Hash),
        DrawLabel.readKey? (Profile.capped sys) vk (Physical.nextKey H (Profile.capped sys) vk a) =
          some a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.Valid.parse

/--
info: @PinDraw.Valid.heights : ∀ {sys : System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {pre : PinDraw.Pre},
  PinDraw.Valid sys b pre →
    Profile.prepared sys b = true →
      ∀ q ∈ Cryptix.CertiFRI.Exec.Stark.shardPairs pre,
        q.2.1.logDegrees.getD q.2.2.2 0 + (Profile.capped sys).fri.logBlowup ≤
          Cryptix.CertiFRI.TwoAdicOps.twoAdicity Cryptix.CertiFRI.P3.Goldilocks
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.Valid.heights

/--
info: @PinDraw.live_of_safe : ∀ {sys : System5} (vk : Cryptix.CertiFRI.P3.Digest64) {a : Sponge.Attempt} (extra : ℕ)
  {T : PinDraw.World sys extra} {outside : WireHash.Table},
  ¬Physical.Aborted (WireHash.feed sys extra outside T) → PinDraw.live sys extra outside vk a T
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.live_of_safe

/--
info: PinDraw.parse_rate : ∀ (sys : System5) (extra : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (P : PinDraw.Side sys extra → PinDraw.Pre → Cryptix.CertiFRI.P3.Fp5Model → Prop)
  {ε : ℝ},
  0 ≤ ε →
    (∀ (G : PinDraw.Side sys extra) (pre : PinDraw.Pre),
        PinDraw.Valid sys b pre → Cryptix.CertiFRI.Oracle.FractionLE (P G pre) ε) →
      ∀ (G : PinDraw.Side sys extra) (m : PinDraw.Parent sys extra),
        Cryptix.CertiFRI.Oracle.FractionLE (PinDraw.parsed sys extra b vk P G m) ε
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.parse_rate

/--
info: PinDraw.test_rate : ∀ (sys : System5) (extra : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (P : PinDraw.Side sys extra → PinDraw.Pre → Cryptix.CertiFRI.P3.Fp5Model → Prop)
  {ε : ℝ},
  0 ≤ ε →
    (∀ (G : PinDraw.Side sys extra) (pre : PinDraw.Pre),
        PinDraw.Valid sys b pre → Cryptix.CertiFRI.Oracle.FractionLE (P G pre) ε) →
      ∀ (G : PinDraw.Side sys extra) (m : PinDraw.Parent sys extra),
        Cryptix.CertiFRI.Oracle.FractionLE (PinDraw.test sys extra b vk P G m) ε
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.test_rate

/--
info: PinDraw.linked : ∀ (sys : System5) (extra : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table)
  (P : PinDraw.Side sys extra → PinDraw.Pre → Cryptix.CertiFRI.P3.Fp5Model → Prop) {W : Type}
  (attempt : W → Option Sponge.Attempt),
  FixedKey.check (Profile.capped sys) b = true →
    Physical.firstCap (Profile.capped sys) b ≤ WireHash.span sys extra →
      ∀ (G : PinDraw.Side sys extra) (F : PinDraw.Active sys extra) (w : W),
        PinDraw.incident sys extra b vk outside P attempt w (PinDraw.combine sys extra G F) →
          Cryptix.CertiAkita.Qrom.Linked.hit (fun x => ()) (PinDraw.test sys extra b vk P G)
            (PinDraw.select sys extra vk attempt G) w F
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.linked

/--
info: PinDraw.bound : ∀ (sys : System5) (extra : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table)
  (P : PinDraw.Side sys extra → PinDraw.Pre → Cryptix.CertiFRI.P3.Fp5Model → Prop) {ε : ℝ},
  0 ≤ ε →
    (∀ (G : PinDraw.Side sys extra) (pre : PinDraw.Pre),
        PinDraw.Valid sys b pre → Cryptix.CertiFRI.Oracle.FractionLE (P G pre) ε) →
      ∀ {W : Type} (attempt : W → Option Sponge.Attempt),
        FixedKey.check (Profile.capped sys) b = true →
          Physical.firstCap (Profile.capped sys) b ≤ WireHash.span sys extra →
            ∀ [inst : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover (WireHash.Right sys extra) WireHash.Reply W)
              (Q : ℕ),
              Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                  (PinDraw.incident sys extra b vk outside P attempt) ≤
                Cryptix.CertiAkita.Qrom.Linked.price Q ε
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.bound

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.preamble' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.preamble

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.Valid.fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.Valid.fits

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.Valid.parse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.Valid.parse

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.Valid.heights' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.Valid.heights

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.live_of_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.live_of_safe

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.parse_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.parse_rate

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.test_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.test_rate

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.linked

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.bound
