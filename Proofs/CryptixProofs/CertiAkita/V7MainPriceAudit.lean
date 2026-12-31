import CryptixProofs.CertiAkita.V7MainPriceLive

/-!
# V7 five-turn price audit

Lock the two shard rates, all five round errors, budget gate and
physical residual with their precise hypotheses and axiom sets.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark

/--
info: def Cryptix.CertiAkita.V7.MainPrice.alphaRate : System5 → ℝ :=
fun sys => ↑(10 * (constraintBound (Profile.capped sys) 5 - 1)) / ↑(Fintype.card Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#print MainPrice.alphaRate

/--
info: def Cryptix.CertiAkita.V7.MainPrice.zetaRate : System5 → ℝ :=
fun sys => ↑(10 * zetaBound (Profile.capped sys) + cosetBound (Profile.capped sys)) / ↑(Fintype.card Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#print MainPrice.zetaRate

/--
info: def Cryptix.CertiAkita.V7.MainPrice.total : System5 → BatchBounds → ℕ → ℝ :=
fun sys b Q =>
  PinPrice.total sys b Q + Qrom.Chain.price Q 5 (MainPrice.alphaRate sys) +
    Qrom.Chain.price Q 6 (MainPrice.zetaRate sys)
-/
#guard_msgs (whitespace := lax) in
#print MainPrice.total

/--
info: def Cryptix.CertiAkita.V7.MainPrice.tally : System5 → BatchBounds → ℕ :=
fun sys b =>
  have s := Profile.capped sys;
  45 * b.rows + 2 * Admissible.rowItemBound b + 2 * Admissible.rowItemBound b * Admissible.lenBound s b +
      10 * (Admissible.constraintBound s 5 - 1) +
    (10 * Admissible.zetaBound s + Admissible.cosetBound s)
-/
#guard_msgs (whitespace := lax) in
#print MainPrice.tally

/--
info: def Cryptix.CertiAkita.V7.MainPrice.coefficient : ℕ → ℝ :=
fun n => 8 * 2 ^ 256 * (↑n / ↑Goldilocks.order ^ 5) + 1 / 2 ^ 185
-/
#guard_msgs (whitespace := lax) in
#print MainPrice.coefficient

/--
info: def Cryptix.CertiAkita.V7.MainPrice.check : System5 → Bool :=
fun sys =>
  Profile.prepared sys Index.dynamicBounds && decide (sys.circuits.size ≤ 62) && PinPrice.lengthCheck sys 219 &&
      decide (Admissible.constraintBound (Profile.capped sys) 5 ≤ 2904) &&
    decide (Admissible.zetaBound (Profile.capped sys) ≤ 14495514624)
-/
#guard_msgs (whitespace := lax) in
#print MainPrice.check

/--
info: structure Cryptix.CertiAkita.V7.MainPrice.Receipt (sys : System5) : Prop
number of parameters: 1
fields:
  Cryptix.CertiAkita.V7.MainPrice.Receipt.prepared : Profile.prepared sys Index.dynamicBounds = true
  Cryptix.CertiAkita.V7.MainPrice.Receipt.circuits : sys.circuits.size ≤ 62
  Cryptix.CertiAkita.V7.MainPrice.Receipt.length : Admissible.lenBound sys Index.dynamicBounds ≤ 219
  Cryptix.CertiAkita.V7.MainPrice.Receipt.constraint : constraintBound (Profile.capped sys) 5 ≤ 2904
  Cryptix.CertiAkita.V7.MainPrice.Receipt.point : zetaBound (Profile.capped sys) ≤ 14495514624
constructor:
  Cryptix.CertiAkita.V7.MainPrice.Receipt.mk {sys : System5}
    (prepared : Profile.prepared sys Index.dynamicBounds = true) (circuits : sys.circuits.size ≤ 62)
    (length : Admissible.lenBound sys Index.dynamicBounds ≤ 219)
    (constraint : constraintBound (Profile.capped sys) 5 ≤ 2904)
    (point : zetaBound (Profile.capped sys) ≤ 14495514624) : MainPrice.Receipt sys
-/
#guard_msgs (whitespace := lax) in
#print MainPrice.Receipt

/--
info: def Cryptix.CertiAkita.V7.MainPrice.limit : ℕ :=
2559800537886
-/
#guard_msgs (whitespace := lax) in
#print MainPrice.limit

/--
info: def Cryptix.CertiAkita.V7.MainPrice.allowance : ℝ :=
1220609 / 2 ^ 40
-/
#guard_msgs (whitespace := lax) in
#print MainPrice.allowance

/--
info: def Cryptix.CertiAkita.V7.MainPrice.remaining : System5 → BatchBounds → ℕ → ℕ → ℝ :=
fun sys b Q N => 193 / 256 * WireHash.share N - MainPrice.total sys b Q
-/
#guard_msgs (whitespace := lax) in
#print MainPrice.remaining

/--
info: MainPrice.alpha_nonneg : ∀ (sys : System5), 0 ≤ MainPrice.alphaRate sys
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.alpha_nonneg

/--
info: MainPrice.zeta_nonneg : ∀ (sys : System5), 0 ≤ MainPrice.zetaRate sys
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.zeta_nonneg

/--
info: MainPrice.alpha_eq : ∀ (sys : System5),
  MainPrice.alphaRate sys = 10 * (↑(constraintBound (Profile.capped sys) 5 - 1) / ↑(Fintype.card Fp5Model))
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.alpha_eq

/--
info: MainPrice.zeta_eq : ∀ (sys : System5),
  MainPrice.zetaRate sys =
    10 * (↑(zetaBound (Profile.capped sys)) / ↑(Fintype.card Fp5Model)) +
      ↑(cosetBound (Profile.capped sys)) / ↑(Fintype.card Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.zeta_eq

/--
info: MainPrice.round_errors : ∀ (sys : System5) (b : BatchBounds) (pcs : ℝ),
  have e := roundErrP GoldilocksExt5.starkModel (Profile.capped sys) b.toBounds 10 pcs;
  PinPrice.zRate b = e 0 ∧
    PinPrice.betaRate b = e 1 ∧
      PinPrice.gammaRate sys b = e 2 ∧ MainPrice.alphaRate sys = e 3 ∧ MainPrice.zetaRate sys = e 4
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.round_errors

/--
info: MainPrice.rates : ∀ (sys : System5) (b : BatchBounds),
  PinPrice.zRate b + PinPrice.betaRate b + PinPrice.gammaRate sys b + MainPrice.alphaRate sys + MainPrice.zetaRate sys =
    ↑(MainPrice.tally sys b) / ↑Goldilocks.order ^ 5
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.rates

/--
info: @MainPrice.estimate : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ},
  Q + 101 ≤ N → N ≤ 2 ^ 64 → MainPrice.total sys b Q ≤ MainPrice.coefficient (MainPrice.tally sys b) * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.estimate

/--
info: MainPrice.check_iff : ∀ (sys : System5), MainPrice.check sys = true ↔ MainPrice.Receipt sys
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.check_iff

/--
info: @MainPrice.Receipt.coset : ∀ {sys : System5}, MainPrice.Receipt sys → cosetBound (Profile.capped sys) ≤ 2130303778816
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.Receipt.coset

/--
info: @MainPrice.Receipt.numerator : ∀ {sys : System5},
  MainPrice.Receipt sys → MainPrice.tally sys Index.dynamicBounds ≤ MainPrice.limit
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.Receipt.numerator

/--
info: @MainPrice.tight : ∀ {n : ℕ}, n ≤ MainPrice.limit → MainPrice.coefficient n ≤ MainPrice.allowance
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.tight

/--
info: @MainPrice.priced : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ},
  MainPrice.tally sys b ≤ MainPrice.limit →
    Q + 101 ≤ N → N ≤ 2 ^ 64 → MainPrice.total sys b Q ≤ MainPrice.allowance * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.priced

/--
info: @MainPrice.bounded : ∀ {sys : System5} {Q N : ℕ},
  MainPrice.check sys = true →
    Q + 101 ≤ N → N ≤ 2 ^ 64 → MainPrice.total sys Index.dynamicBounds Q ≤ 1220609 / 2 ^ 40 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.bounded

/--
info: @MainPrice.remaining_eq : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ},
  MainPrice.remaining sys b Q N =
    PinPrice.remaining sys b Q N - Qrom.Chain.price Q 5 (MainPrice.alphaRate sys) -
      Qrom.Chain.price Q 6 (MainPrice.zetaRate sys)
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.remaining_eq

/--
info: @MainPrice.allocation_iff : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ} {r : ℝ},
  MainPrice.total sys b Q + r ≤ 193 / 256 * WireHash.share N ↔ r ≤ MainPrice.remaining sys b Q N
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.allocation_iff

/--
info: @MainPrice.allocate : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ} {r : ℝ},
  r ≤ MainPrice.remaining sys b Q N → MainPrice.total sys b Q + r ≤ 193 / 256 * WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.allocate

/--
info: @MainPrice.room : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ},
  Q + 101 ≤ N →
    N ≤ 2 ^ 64 →
      (193 / 256 - MainPrice.coefficient (MainPrice.tally sys b)) * WireHash.share N ≤ MainPrice.remaining sys b Q N
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.room

/--
info: @MainPrice.dynamic_room : ∀ {sys : System5} {Q N : ℕ},
  MainPrice.check sys = true →
    Q + 101 ≤ N →
      N ≤ 2 ^ 64 → (193 / 256 - 1220609 / 2 ^ 40) * WireHash.share N ≤ MainPrice.remaining sys Index.dynamicBounds Q N
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.dynamic_room

/--
info: @MainPrice.three_quarters : ∀ {sys : System5} {Q N : ℕ},
  MainPrice.check sys = true →
    Q + 101 ≤ N → N ≤ 2 ^ 64 → 3 / 4 * WireHash.share N ≤ MainPrice.remaining sys Index.dynamicBounds Q N
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.three_quarters

/--
info: @MainPrice.live : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ} {r : ℝ} {extra : ℕ} {vk : Digest64}
  {outside : WireHash.Table},
  r ≤ MainPrice.remaining sys b Q N →
    WireHash.LiveLimit sys extra b vk outside Q (MainPrice.total sys b Q + r) →
      WireHash.LiveLimit sys extra b vk outside Q (193 / 256 * WireHash.share N)
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.live

/--
info: @MainPrice.with_abort : ∀ {sys : System5} {b : BatchBounds} {Q N : ℕ} {r : ℝ} {extra : ℕ} {vk : Digest64}
  {outside : WireHash.Table},
  Q + 101 ≤ N →
    r ≤ MainPrice.remaining sys b Q N →
      WireHash.LiveLimit sys extra b vk outside Q (MainPrice.total sys b Q + r) →
        WireHash.InnerLimit sys b vk extra outside Q (194 / 256 * WireHash.share N)
-/
#guard_msgs (whitespace := lax) in
#check @MainPrice.with_abort

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.alpha_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.alpha_nonneg

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.zeta_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.zeta_nonneg

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.alpha_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.alpha_eq

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.zeta_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.zeta_eq

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.round_errors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.round_errors

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.rates

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.estimate

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.check_iff

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.Receipt.coset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.Receipt.coset

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.Receipt.numerator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.Receipt.numerator

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.tight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.tight

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.priced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.priced

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.bounded

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.remaining_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.remaining_eq

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.allocation_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.allocation_iff

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.allocate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.allocate

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.room' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.room

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.dynamic_room' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.dynamic_room

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.three_quarters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.three_quarters

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.live

/--
info: 'Cryptix.CertiAkita.V7.MainPrice.with_abort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainPrice.with_abort
