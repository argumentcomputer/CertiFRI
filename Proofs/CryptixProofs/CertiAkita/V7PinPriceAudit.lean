import CryptixProofs.CertiAkita.V7PinPriceLive

/-!
# Pinned v7 prefix price audit

Lock the three rates, dynamic length gate, sum of path prices and
physical residual with their precise hypotheses and axiom sets.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark

/--
info: def Cryptix.CertiAkita.V7.PinPrice.zRate : BatchBounds → ℝ :=
fun b => ↑(Nat.choose 10 2 * b.rows) / ↑(Fintype.card Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#print PinPrice.zRate

/--
info: def Cryptix.CertiAkita.V7.PinPrice.betaRate : BatchBounds → ℝ :=
fun b => ↑(2 * rowItemBound b.toBounds) / ↑(Fintype.card Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#print PinPrice.betaRate

/--
info: def Cryptix.CertiAkita.V7.PinPrice.gammaRate : System5 → BatchBounds → ℝ :=
fun sys b => ↑(2 * rowItemBound b.toBounds * lenBound (Profile.capped sys) b.toBounds) / ↑(Fintype.card Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#print PinPrice.gammaRate

/--
info: def Cryptix.CertiAkita.V7.PinPrice.total : System5 → BatchBounds → ℕ → ℝ :=
fun sys b Q =>
  Qrom.Linked.price Q (PinPrice.zRate b) + Qrom.Chain.price Q 3 (PinPrice.betaRate b) +
    Qrom.Chain.price Q 4 (PinPrice.gammaRate sys b)
-/
#guard_msgs (whitespace := lax) in
#print PinPrice.total

/--
info: def Cryptix.CertiAkita.V7.PinPrice.lengthCheck : System5 → ℕ → Bool :=
fun sys n => decide (18 ≤ n) && sys.circuits.all fun c => c.graph.lookups.all fun l => decide (l.args.size ≤ n)
-/
#guard_msgs (whitespace := lax) in
#print PinPrice.lengthCheck

/--
info: def Cryptix.CertiAkita.V7.PinPrice.remaining : System5 → BatchBounds → ℕ → ℕ → ℝ :=
fun sys b Q N => 193 / 256 * WireHash.share N - PinPrice.total sys b Q
-/
#guard_msgs (whitespace := lax) in
#print PinPrice.remaining

/--
info: PinPrice.pinned : ∀ (sys : System5) (b : BatchBounds),
  have e := pinPrefixErr (Profile.capped sys) b.toBounds 10;
  PinPrice.zRate b = e 0 ∧ PinPrice.betaRate b = e 1 ∧ PinPrice.gammaRate sys b = e 2
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.pinned

/--
info: PinPrice.z_nonneg : ∀ (b : BatchBounds), 0 ≤ PinPrice.zRate b
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.z_nonneg

/--
info: PinPrice.beta_nonneg : ∀ (b : BatchBounds), 0 ≤ PinPrice.betaRate b
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.beta_nonneg

/--
info: PinPrice.gamma_nonneg : ∀ (sys : System5) (b : BatchBounds), 0 ≤ PinPrice.gammaRate sys b
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.gamma_nonneg

/--
info: @PinPrice.rates : ∀ {sys : System5} {b : BatchBounds},
  Profile.prepared sys b = true →
    have c := 3 / 4 / 2 ^ 261;
    PinPrice.zRate b ≤ c ∧ PinPrice.betaRate b ≤ c ∧ PinPrice.gammaRate sys b ≤ c
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.rates

/--
info: @PinPrice.estimate : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ},
  Q + 101 ≤ N →
    N ≤ 2 ^ 64 →
      PinPrice.total sys b Q ≤
        (8 * 2 ^ 256 * (PinPrice.zRate b + PinPrice.betaRate b + PinPrice.gammaRate sys b) + 1 / 2 ^ 186) *
          WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.estimate

/--
info: @PinPrice.bounded : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ},
  Profile.prepared sys b = true → Q + 101 ≤ N → N ≤ 2 ^ 64 → PinPrice.total sys b Q ≤ 145 / 256 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.bounded

/--
info: PinPrice.length_eq : ∀ (sys : System5) (b : BatchBounds),
  lenBound (Profile.capped sys) b.toBounds = Admissible.lenBound sys b
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.length_eq

/--
info: PinPrice.length_iff : ∀ (sys : System5) (n : ℕ),
  Admissible.lenBound sys Index.dynamicBounds ≤ n ↔ 18 ≤ n ∧ ∀ c ∈ sys.circuits, ∀ l ∈ c.graph.lookups, l.args.size ≤ n
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.length_iff

/--
info: PinPrice.length_check_iff : ∀ (sys : System5) (n : ℕ),
  PinPrice.lengthCheck sys n = true ↔ Admissible.lenBound sys Index.dynamicBounds ≤ n
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.length_check_iff

/--
info: PinPrice.dynamic_rates : ∀ (sys : System5),
  PinPrice.zRate Index.dynamicBounds + PinPrice.betaRate Index.dynamicBounds +
      PinPrice.gammaRate sys Index.dynamicBounds =
    (45 * 2 ^ 30 + (2 ^ 30 + 2) * (↑(Admissible.lenBound sys Index.dynamicBounds) + 1)) / ↑Goldilocks.order ^ 5
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.dynamic_rates

/--
info: @PinPrice.dynamic_linear : ∀ {sys : System5} {Q N : ℕ},
  Admissible.lenBound sys Index.dynamicBounds ≤ 65535 →
    Q + 101 ≤ N →
      N ≤ 2 ^ 64 →
        PinPrice.total sys Index.dynamicBounds Q ≤
          (↑(Admissible.lenBound sys Index.dynamicBounds) + 47) / 2 ^ 31 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.dynamic_linear

/--
info: @PinPrice.dynamic : ∀ {sys : System5} {Q N : ℕ},
  Admissible.lenBound sys Index.dynamicBounds ≤ 65535 →
    Q + 101 ≤ N → N ≤ 2 ^ 64 → PinPrice.total sys Index.dynamicBounds Q ≤ 1 / 2 ^ 14 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.dynamic

/--
info: @PinPrice.dynamic18 : ∀ {sys : System5} {Q N : ℕ},
  Admissible.lenBound sys Index.dynamicBounds ≤ 18 →
    Q + 101 ≤ N → N ≤ 2 ^ 64 → PinPrice.total sys Index.dynamicBounds Q ≤ 1 / 2 ^ 24 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.dynamic18

/--
info: @PinPrice.dynamic219 : ∀ {sys : System5} {Q N : ℕ},
  Admissible.lenBound sys Index.dynamicBounds ≤ 219 →
    Q + 101 ≤ N → N ≤ 2 ^ 64 → PinPrice.total sys Index.dynamicBounds Q ≤ 266 / 2 ^ 31 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.dynamic219

/--
info: @PinPrice.dynamic219_checked : ∀ {sys : System5} {Q N : ℕ},
  PinPrice.lengthCheck sys 219 = true →
    Q + 101 ≤ N → N ≤ 2 ^ 64 → PinPrice.total sys Index.dynamicBounds Q ≤ 266 / 2 ^ 31 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.dynamic219_checked

/--
info: @PinPrice.allocation_iff : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ} {r : ℝ},
  PinPrice.total sys b Q + r ≤ 193 / 256 * WireHash.share N ↔ r ≤ PinPrice.remaining sys b Q N
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.allocation_iff

/--
info: @PinPrice.allocate : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ} {r : ℝ},
  r ≤ PinPrice.remaining sys b Q N → PinPrice.total sys b Q + r ≤ 193 / 256 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.allocate

/--
info: @PinPrice.generic_room : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ},
  Profile.prepared sys b = true → Q + 101 ≤ N → N ≤ 2 ^ 64 → 48 / 256 * WireHash.share N ≤ PinPrice.remaining sys b Q N
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.generic_room

/--
info: @PinPrice.dynamic_room : ∀ {sys : System5} {Q N : ℕ},
  PinPrice.lengthCheck sys 219 = true →
    Q + 101 ≤ N →
      N ≤ 2 ^ 64 → (193 / 256 - 266 / 2 ^ 31) * WireHash.share N ≤ PinPrice.remaining sys Index.dynamicBounds Q N
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.dynamic_room

/--
info: @PinPrice.nonnegative : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ},
  Profile.prepared sys b = true → Q + 101 ≤ N → N ≤ 2 ^ 64 → 0 ≤ PinPrice.remaining sys b Q N
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.nonnegative

/--
info: @PinPrice.live : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ} {r : ℝ} {extra : ℕ} {vk : Digest64}
  {outside : WireHash.Table},
  r ≤ PinPrice.remaining sys b Q N →
    WireHash.LiveLimit sys extra b vk outside Q (PinPrice.total sys b Q + r) →
      WireHash.LiveLimit sys extra b vk outside Q (193 / 256 * WireHash.share N)
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.live

/--
info: @PinPrice.with_abort : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ} {r : ℝ} {extra : ℕ} {vk : Digest64}
  {outside : WireHash.Table},
  Q + 101 ≤ N →
    r ≤ PinPrice.remaining sys b Q N →
      WireHash.LiveLimit sys extra b vk outside Q (PinPrice.total sys b Q + r) →
        WireHash.InnerLimit sys b vk extra outside Q (194 / 256 * WireHash.share N)
-/
#guard_msgs (whitespace := lax) in
#check @PinPrice.with_abort

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.pinned

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.z_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.z_nonneg

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.beta_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.beta_nonneg

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.gamma_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.gamma_nonneg

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.rates

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.estimate

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.bounded

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.length_eq' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.length_eq

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.length_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.length_iff

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.length_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.length_check_iff

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.dynamic_rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.dynamic_rates

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.dynamic_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.dynamic_linear

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.dynamic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.dynamic

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.dynamic18' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.dynamic18

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.dynamic219' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.dynamic219

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.dynamic219_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.dynamic219_checked

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.allocation_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.allocation_iff

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.allocate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.allocate

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.generic_room' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.generic_room

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.dynamic_room' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.dynamic_room

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.nonnegative

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.live

/--
info: 'Cryptix.CertiAkita.V7.PinPrice.with_abort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinPrice.with_abort
