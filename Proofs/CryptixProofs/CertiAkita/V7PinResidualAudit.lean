import CryptixProofs.CertiAkita.V7PinLoss
import CryptixProofs.CertiAkita.V7PinResidual

/-!
# Physical prefix loss and remaining shard events

The estimate charges the shared draws and leaves the unresolved shard event
explicit in the same experiment.
-/

open Cryptix.CertiAkita.V7

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.rows : (sys : System5) →
  (extra : ℕ) → WireHash.Table → PrefixPrice.Interpret → Sponge.Attempt → PinDraw.World sys extra → DrawPins.Rows :=
fun sys extra outside policy a T => policy (PrefixPrice.tree sys extra outside T) a.batch.preamble
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.rows

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.safe : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table → PrefixPrice.Interpret → Sponge.Attempt → PinDraw.World sys extra → Prop :=
fun sys extra vk outside policy a T =>
  DrawPins.ActualSafe (Profile.capped sys) vk a (PrefixPrice.physical sys extra outside T)
    (PrefixPrice.rows sys extra outside policy a T) (Profile.schedule sys).physicalTheta
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.safe

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.escapes : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        WireHash.Table →
          PrefixPrice.Interpret → {W : Type} → (W → Option Sponge.Attempt) → W → PinDraw.World sys extra → Prop :=
fun sys extra b vk outside policy {W} attempt w T =>
  ∃ a,
    attempt w = some a ∧
      PrefixChain.Ready sys extra b vk outside a T ∧ ¬PrefixPrice.safe sys extra vk outside policy a T
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.escapes

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.shard : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table → PrefixPrice.Interpret → Sponge.Attempt → PinDraw.World sys extra → Prop :=
fun sys extra vk outside policy a T =>
  have S := Profile.capped sys;
  have H := PrefixPrice.physical sys extra outside T;
  have com := PrefixPrice.rows sys extra outside policy a T;
  have θ := (Profile.schedule sys).physicalTheta;
  DrawPins.AlphaBad S vk a H com θ ∨ DrawPins.ZetaBad S vk a H com θ ∨ DrawPins.PcsBad S vk a H com θ
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.shard

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.accepted : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 → WireHash.Table → Sponge.Attempt → PinDraw.World sys extra → Prop :=
fun sys extra b vk outside a T =>
  Profile.covered sys b a = true ∧
    WireHash.execute (Profile.capped sys) vk a (PrefixPrice.physical sys extra outside T) = true ∧
      ¬Physical.Aborted (WireHash.feed sys extra outside T)
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.accepted

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.unresolved : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        WireHash.Table →
          PrefixPrice.Interpret → {W : Type} → (W → Option Sponge.Attempt) → W → PinDraw.World sys extra → Prop :=
fun sys extra b vk outside policy {W} attempt w T =>
  ∃ a,
    attempt w = some a ∧
      PrefixPrice.accepted sys extra b vk outside a T ∧
        PrefixPrice.safe sys extra vk outside policy a T ∧ PrefixPrice.shard sys extra vk outside policy a T
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.unresolved

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.ShardLimit : System5 →
  ℕ →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 → WireHash.Table → PrefixPrice.Interpret → ℕ → ℝ → Prop :=
fun sys extra b vk outside policy Q ε =>
  ∀ (U : Type) [inst : Fintype U] (read : U → Option Sponge.Attempt)
    (A : Cryptix.CertiAkita.Qrom.Prover (WireHash.Right sys extra) WireHash.Reply U),
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
        (PrefixPrice.unresolved sys extra b vk outside policy read) ≤
      ε
-/
#guard_msgs (whitespace := lax) in
#print PrefixPrice.ShardLimit

/--
info: PrefixPrice.cases : ∀ (sys : System5) (extra : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table) (policy : PrefixPrice.Interpret) {W : Type}
  (attempt : W → Option Sponge.Attempt) (w : W) (T : PinDraw.World sys extra),
  PrefixPrice.escapes sys extra b vk outside policy attempt w T →
    (PrefixPrice.zMiss sys extra b vk outside policy attempt w T ∨
        PrefixPrice.betaMiss sys extra b vk outside policy attempt w T) ∨
      PrefixPrice.gammaMiss sys extra b vk outside policy attempt w T
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.cases

/--
info: PrefixPrice.charge : ∀ (sys : System5) (extra : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table) (policy : PrefixPrice.Interpret) {W : Type}
  (attempt : W → Option Sponge.Attempt) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (WireHash.Right sys extra) WireHash.Reply W) (Q : ℕ),
  Profile.prepared sys b = true →
    FixedKey.check (Profile.capped sys) b = true →
      PrefixChain.cap sys b ≤ WireHash.span sys extra →
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
            (PrefixPrice.escapes sys extra b vk outside policy attempt) ≤
          PinPrice.total sys b Q
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.charge

/--
info: PrefixPrice.split : ∀ (sys : System5) (extra : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table) (policy : PrefixPrice.Interpret) {W : Type}
  (attempt : W → Option Sponge.Attempt),
  b.shards = 1 →
    Profile.prepared sys b = true →
      FixedKey.check (Profile.capped sys) b = true →
        PrefixChain.cap sys b ≤ WireHash.span sys extra →
          ∀ (w : W) (T : PinDraw.World sys extra),
            WireHash.live_missing sys extra outside b vk attempt w T →
              PrefixPrice.escapes sys extra b vk outside policy attempt w T ∨
                PrefixPrice.unresolved sys extra b vk outside policy attempt w T
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.split

/--
info: PrefixPrice.physical_bound : ∀ (sys : System5) (extra : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table) (policy : PrefixPrice.Interpret) {W : Type}
  (attempt : W → Option Sponge.Attempt),
  b.shards = 1 →
    Profile.prepared sys b = true →
      FixedKey.check (Profile.capped sys) b = true →
        PrefixChain.cap sys b ≤ WireHash.span sys extra →
          ∀ [inst : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover (WireHash.Right sys extra) WireHash.Reply W) (Q : ℕ),
            Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                (WireHash.live_missing sys extra outside b vk attempt) ≤
              PinPrice.total sys b Q +
                Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                  (PrefixPrice.unresolved sys extra b vk outside policy attempt)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.physical_bound

/--
info: PrefixPrice.live : ∀ (sys : System5) (extra : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table) (policy : PrefixPrice.Interpret),
  b.shards = 1 →
    Profile.prepared sys b = true →
      FixedKey.check (Profile.capped sys) b = true →
        PrefixChain.cap sys b ≤ WireHash.span sys extra →
          ∀ (Q N : ℕ),
            PrefixPrice.ShardLimit sys extra b vk outside policy Q (PinPrice.remaining sys b Q N) →
              WireHash.LiveLimit sys extra b vk outside Q (193 / 256 * WireHash.share N)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixPrice.live

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.cases

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.charge

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.split

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.physical_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.physical_bound

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixPrice.live
