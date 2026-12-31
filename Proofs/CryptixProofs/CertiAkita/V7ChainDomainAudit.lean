import CryptixProofs.CertiAkita.V7ChainDomain

/-!
# Address space of the lookup chain

These checks fix the selected physical addresses, the seed and the
complementary streams held fixed during the analysis.
-/

open Cryptix.CertiAkita.V7

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PrefixChain.Phase : Type :=
Fin 18446744073709551615
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.Phase

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PrefixChain.Parent : System5 → ℕ → Type :=
fun sys extra => PrefixChain.Phase × PinDraw.Parent sys extra
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.Parent

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PrefixChain.Keys : System5 → ℕ → Type :=
fun sys extra => Cryptix.CertiAkita.Qrom.Chain.Address (PrefixChain.Parent sys extra) 40
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.Keys

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PrefixChain.Active : System5 → ℕ → Type :=
fun sys extra => Cryptix.CertiAkita.Qrom.Chain.Oracle (PrefixChain.Parent sys extra) 40
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.Active

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PrefixChain.Rows : System5 → ℕ → Type :=
fun sys extra => Cryptix.CertiAkita.Qrom.Chain.Key (PrefixChain.Parent sys extra) → Cryptix.CertiAkita.Qrom.Chain.Row 40
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.Rows

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.epoch : PrefixChain.Phase → UInt64 :=
fun j => (↑j + 1).toUInt64
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.epoch

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.prev : (sys : System5) →
  (extra : ℕ) → PrefixChain.Parent sys extra → Cryptix.CertiBlake2b.Digest64 :=
fun sys extra m => Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (↑m.2).1
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.prev

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.parent : (sys : System5) →
  (extra : ℕ) → PrefixChain.Parent sys extra → Physical.Key :=
fun sys extra m => Physical.Key.absorb (PrefixChain.epoch m.1) (↑m.2).1 (↑m.2).2
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.parent

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.label : (sys : System5) →
  (extra : ℕ) → UInt64 → PrefixChain.Keys sys extra → Physical.Key :=
fun sys extra r x =>
  match x with
  | Sum.inl m => PrefixChain.parent sys extra m
  | Sum.inr ((fst, d), i) => Physical.Key.squeeze r (Cryptix.CertiBlake2b.P3Bridge.toP3Digest d) (↑i).toUInt64
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.label

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.embed : (sys : System5) →
  (extra : ℕ) → UInt64 → PrefixChain.Keys sys extra ↪ WireHash.Right sys extra :=
fun sys extra r =>
  { toFun := fun x => WireHash.rest (Profile.capped sys) extra (Sum.inr (PrefixChain.label sys extra r x)) ⋯,
    inj' := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.embed

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PrefixChain.Side : System5 → ℕ → UInt64 → Type :=
fun sys extra r => Cryptix.CertiAkita.Qrom.Restriction.Extra (PrefixChain.embed sys extra r) → WireHash.Reply
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.Side

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.seed : (sys : System5) →
  (extra : ℕ) → (r : UInt64) → Cryptix.CertiAkita.Qrom.Restriction.Extra (PrefixChain.embed sys extra r) :=
fun sys extra r =>
  let b := Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri;
  have ok := ⋯;
  ⟨WireHash.rest (Profile.capped sys) extra (Sum.inr (Physical.initKey b)) ok, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.seed

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.world : (sys : System5) →
  (extra : ℕ) →
    (r : UInt64) →
      PrefixChain.Side sys extra r → PrefixChain.Active sys extra → WireHash.Right sys extra → WireHash.Reply :=
fun sys extra r G F => Cryptix.CertiAkita.Qrom.Restriction.merge (PrefixChain.embed sys extra r) G F
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.world

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.transcript : (sys : System5) →
  (extra : ℕ) →
    (r : UInt64) →
      WireHash.Table →
        PrefixChain.Side sys extra r →
          PrefixChain.Active sys extra → Physical.Key → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun sys extra r outside G F => WireHash.feed sys extra outside (PrefixChain.world sys extra r G F)
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.transcript

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.frozen : (sys : System5) →
  (extra : ℕ) →
    (r : UInt64) →
      WireHash.Table → PrefixChain.Side sys extra r → Physical.Key → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun sys extra r outside G => PrefixChain.transcript sys extra r outside G fun x => Cryptix.CertiBlake2b.Digest64.zero
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.frozen

/--
info: PrefixChain.epoch_inj : Function.Injective PrefixChain.epoch
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.epoch_inj

/--
info: PrefixChain.epoch_pos : ∀ (j : PrefixChain.Phase), PrefixChain.epoch j ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.epoch_pos

/--
info: PrefixChain.capacity : ∀ (sys : System5) (extra : ℕ) (r : UInt64) (x : PrefixChain.Keys sys extra),
  (Physical.initialized (PrefixChain.label sys extra r x)).2.size ≤ WireHash.span sys extra
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.capacity

/--
info: PrefixChain.label_inj : ∀ (sys : System5) (extra : ℕ) (r : UInt64), Function.Injective (PrefixChain.label sys extra r)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.label_inj

/--
info: PrefixChain.on_image : ∀ (sys : System5) (extra : ℕ) (r : UInt64) (outside : WireHash.Table)
  (G : PrefixChain.Side sys extra r) (F : PrefixChain.Active sys extra) (x : PrefixChain.Keys sys extra),
  PrefixChain.transcript sys extra r outside G F (PrefixChain.label sys extra r x) =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest (F x)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.on_image

/--
info: PrefixChain.initial : ∀ (sys : System5) (extra : ℕ) (r : UInt64) (outside : WireHash.Table)
  (G : PrefixChain.Side sys extra r) (F : PrefixChain.Active sys extra),
  PrefixChain.transcript sys extra r outside G F
      (Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri)) =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest (G (PrefixChain.seed sys extra r))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.initial

/--
info: PrefixChain.other : ∀ (sys : System5) (extra : ℕ) (r : UInt64) (outside : WireHash.Table)
  (G : PrefixChain.Side sys extra r) (F : PrefixChain.Active sys extra) {t : UInt64},
  t ≠ r →
    ∀ (d : Cryptix.CertiFRI.P3.Digest64) (i : UInt64),
      PrefixChain.frozen sys extra r outside G (Physical.Key.squeeze t d i) =
        PrefixChain.transcript sys extra r outside G F (Physical.Key.squeeze t d i)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.other

/--
info: PrefixChain.short : ∀ (sys : System5) (extra : ℕ) (r : UInt64) (outside : WireHash.Table)
  (G : PrefixChain.Side sys extra r) (F : PrefixChain.Active sys extra) (d : WireHash.Reply),
  OpeningDraw.short
      (LookupDraw.streamAt (PrefixChain.transcript sys extra r outside G F) r
        (Cryptix.CertiBlake2b.P3Bridge.toP3Digest d)) =
    fun i => Cryptix.CertiBlake2b.P3Bridge.toP3Digest (F (Sum.inr (((), d), i)))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.short

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.epoch_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.epoch_inj

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.epoch_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.epoch_pos

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.capacity

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.label_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.label_inj

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.on_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.on_image

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.initial

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.other

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.short' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.short
