import CryptixProofs.CertiAkita.V7PinDomain
import CryptixProofs.CertiAkita.V7PinAccess

/-!
# Physical inputs of the first v7 challenge

The initial digest, bounded absorption payload and selected squeeze counters
refer to one table.
-/

open Cryptix.CertiAkita.V7

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PinDraw.Parent : System5 → ℕ → Type :=
fun sys extra => WireHash.Box (WireHash.span sys extra - 72)
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.Parent

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PinDraw.Keys : System5 → ℕ → Type :=
fun sys extra => Cryptix.CertiAkita.Qrom.Linked.Address (PinDraw.Parent sys extra) Unit 40
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.Keys

/--
info: def Cryptix.CertiAkita.V7.PinDraw.absorption : (sys : System5) →
  (extra : ℕ) → PinDraw.Parent sys extra → Physical.Key :=
fun sys extra m => Physical.Key.absorb 1 (↑m).1 (↑m).2
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.absorption

/--
info: def Cryptix.CertiAkita.V7.PinDraw.squeeze : WireHash.Reply → Fin 41 → Physical.Key :=
fun d i => Physical.Key.squeeze 1 (Cryptix.CertiBlake2b.P3Bridge.toP3Digest d) (↑i).toUInt64
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.squeeze

/--
info: def Cryptix.CertiAkita.V7.PinDraw.physical : (sys : System5) → (extra : ℕ) → PinDraw.Keys sys extra → Physical.Key :=
fun sys extra x =>
  match x with
  | Sum.inl m => PinDraw.absorption sys extra m
  | Sum.inr ((fst, d), i) => PinDraw.squeeze d i
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.physical

/--
info: def Cryptix.CertiAkita.V7.PinDraw.embed : (sys : System5) →
  (extra : ℕ) → PinDraw.Keys sys extra ↪ WireHash.Right sys extra :=
fun sys extra =>
  { toFun := fun x => WireHash.rest (Profile.capped sys) extra (Sum.inr (PinDraw.physical sys extra x)) ⋯, inj' := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.embed

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PinDraw.Complement : System5 → ℕ → Type :=
fun sys extra => Cryptix.CertiAkita.Qrom.Restriction.Extra (PinDraw.embed sys extra)
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.Complement

/--
info: def Cryptix.CertiAkita.V7.PinDraw.seed : (sys : System5) → (extra : ℕ) → PinDraw.Complement sys extra :=
fun sys extra =>
  let b := Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri;
  have ok := ⋯;
  ⟨WireHash.rest (Profile.capped sys) extra (Sum.inr (Physical.initKey b)) ok, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.seed

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PinDraw.Side : System5 → ℕ → Type :=
fun sys extra => PinDraw.Complement sys extra → WireHash.Reply
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.Side

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PinDraw.Active : System5 → ℕ → Type :=
fun sys extra => PinDraw.Keys sys extra → WireHash.Reply
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.Active

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PinDraw.World : System5 → ℕ → Type :=
fun sys extra => WireHash.Right sys extra → WireHash.Reply
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.World

/--
info: def Cryptix.CertiAkita.V7.PinDraw.combine : (sys : System5) →
  (extra : ℕ) → PinDraw.Side sys extra → PinDraw.Active sys extra → PinDraw.World sys extra :=
fun sys extra G F => Cryptix.CertiAkita.Qrom.Restriction.merge (PinDraw.embed sys extra) G F
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.combine

/--
info: def Cryptix.CertiAkita.V7.PinDraw.transcript : (sys : System5) →
  (extra : ℕ) →
    WireHash.Table →
      PinDraw.Side sys extra → PinDraw.Active sys extra → Physical.Key → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun sys extra outside G F => WireHash.feed sys extra outside (PinDraw.combine sys extra G F)
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.transcript

/--
info: def Cryptix.CertiAkita.V7.PinDraw.choose : (sys : System5) →
  (extra : ℕ) →
    PinDraw.Side sys extra → Cryptix.CertiFRI.P3.Digest64 → Sponge.Attempt → Option (PinDraw.Parent sys extra) :=
fun sys extra G vk a =>
  let p := Physical.firstPending (Profile.capped sys) vk a;
  if h : p.size ≤ WireHash.span sys extra - 72 then
    some ⟨(Cryptix.CertiBlake2b.P3Bridge.toP3Digest (G (PinDraw.seed sys extra)), p), h⟩
  else none
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.choose

/--
info: def Cryptix.CertiAkita.V7.PinDraw.z : (sys : System5) →
  (extra : ℕ) →
    WireHash.Table →
      Cryptix.CertiFRI.P3.Digest64 → Sponge.Attempt → PinDraw.World sys extra → Cryptix.CertiFRI.P3.Fp5Model :=
fun sys extra outside vk a T =>
  (Cryptix.CertiFRI.Oracle.OracleComp.run (WireHash.feed sys extra outside T)
        (Physical.firstProgram (Profile.capped sys) vk a)).1.toModel
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.z

/--
info: def Cryptix.CertiAkita.V7.PinDraw.live : (sys : System5) →
  (extra : ℕ) → WireHash.Table → Cryptix.CertiFRI.P3.Digest64 → Sponge.Attempt → PinDraw.World sys extra → Prop :=
fun sys extra outside vk a T =>
  (Cryptix.CertiFRI.Oracle.OracleComp.run (WireHash.feed sys extra outside T)
          (Physical.firstProgram (Profile.capped sys) vk a)).2.ok =
    true
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.live

/--
info: def Cryptix.CertiAkita.V7.PinDraw.draw : (sys : System5) →
  (extra : ℕ) → PinDraw.Active sys extra → PinDraw.Parent sys extra → Option Cryptix.CertiFRI.P3.Fp5Model :=
fun sys extra F m =>
  OpeningDraw.read41 fun i => Cryptix.CertiBlake2b.P3Bridge.toP3Digest (F (Sum.inr (((), F (Sum.inl m)), i)))
-/
#guard_msgs (whitespace := lax) in
#print PinDraw.draw

/--
info: PinDraw.fits : ∀ (sys : System5) (extra : ℕ) (x : PinDraw.Keys sys extra),
  (Physical.initialized (PinDraw.physical sys extra x)).2.size ≤ WireHash.span sys extra
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.fits

/--
info: PinDraw.physical_inj : ∀ (sys : System5) (extra : ℕ), Function.Injective (PinDraw.physical sys extra)
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.physical_inj

/--
info: PinDraw.distinct : ∀ (sys : System5) (extra : ℕ) (d : Cryptix.CertiFRI.P3.Digest64) (seed : ByteArray)
  (x : PinDraw.Keys sys extra), PinDraw.physical sys extra x ≠ Physical.Key.absorb 0 d seed
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.distinct

/--
info: PinDraw.outside_seed : ∀ (sys : System5) (extra : ℕ) (seed : ByteArray)
  (fit : (Physical.initialized (Physical.initKey seed)).2.size ≤ WireHash.span sys extra),
  WireHash.rest (Profile.capped sys) extra (Sum.inr (Physical.initKey seed)) fit ∉ Set.range ⇑(PinDraw.embed sys extra)
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.outside_seed

/--
info: PinDraw.outside_tree : ∀ (sys : System5) (extra : ℕ) (q : Merkle.Query)
  (fit : (WireHash.label (Sum.inr (Sum.inl q))).2.size ≤ WireHash.limit (Profile.capped sys) extra),
  WireHash.rest (Profile.capped sys) extra (Sum.inl q) fit ∉ Set.range ⇑(PinDraw.embed sys extra)
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.outside_tree

/--
info: PinDraw.eval_label : ∀ (sys : System5) (extra : ℕ) (outside : WireHash.Table) (T : PinDraw.World sys extra)
  (k : Physical.Key) (fits : (Physical.initialized k).2.size ≤ WireHash.span sys extra),
  WireHash.feed sys extra outside T k =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest (T (WireHash.rest (Profile.capped sys) extra (Sum.inr k) fits))
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.eval_label

/--
info: PinDraw.active : ∀ (sys : System5) (extra : ℕ) (outside : WireHash.Table) (G : PinDraw.Side sys extra)
  (F : PinDraw.Active sys extra) (x : PinDraw.Keys sys extra),
  PinDraw.transcript sys extra outside G F (PinDraw.physical sys extra x) =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest (F x)
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.active

/--
info: PinDraw.seed_fixed : ∀ (sys : System5) (extra : ℕ) (outside : WireHash.Table) (G : PinDraw.Side sys extra)
  (F : PinDraw.Active sys extra),
  PinDraw.transcript sys extra outside G F (Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri)) =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest (G (PinDraw.seed sys extra))
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.seed_fixed

/--
info: PinDraw.chosen : ∀ (sys : System5) (extra : ℕ) (G : PinDraw.Side sys extra) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Sponge.Attempt),
  (Physical.firstPending (Profile.capped sys) vk a).size ≤ WireHash.span sys extra - 72 →
    ∃ m, PinDraw.choose sys extra G vk a = some m
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.chosen

/--
info: PinDraw.selected : ∀ (sys : System5) (extra : ℕ) (outside : WireHash.Table) (G : PinDraw.Side sys extra)
  (F : PinDraw.Active sys extra) (vk : Cryptix.CertiFRI.P3.Digest64) (a : Sponge.Attempt)
  {m : PinDraw.Parent sys extra},
  PinDraw.choose sys extra G vk a = some m →
    Physical.nextKey (PinDraw.transcript sys extra outside G F) (Profile.capped sys) vk a =
      PinDraw.absorption sys extra m
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.selected

/--
info: PinDraw.vector : ∀ (sys : System5) (extra : ℕ) (outside : WireHash.Table) (G : PinDraw.Side sys extra)
  (F : PinDraw.Active sys extra) (d : WireHash.Reply),
  OpeningDraw.short
      (OpeningDraw.stream (PinDraw.transcript sys extra outside G F) (Cryptix.CertiBlake2b.P3Bridge.toP3Digest d)) =
    fun i => Cryptix.CertiBlake2b.P3Bridge.toP3Digest (F (Sum.inr (((), d), i)))
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.vector

/--
info: PinDraw.draw_iff : ∀ (sys : System5) (extra : ℕ) (outside : WireHash.Table) (G : PinDraw.Side sys extra)
  (F : PinDraw.Active sys extra) (vk : Cryptix.CertiFRI.P3.Digest64) (a : Sponge.Attempt)
  {m : PinDraw.Parent sys extra},
  PinDraw.choose sys extra G vk a = some m →
    ∀ (x : Cryptix.CertiFRI.P3.Fp5Model),
      PinDraw.draw sys extra F m = some x ↔
        PinDraw.live sys extra outside vk a (PinDraw.combine sys extra G F) ∧
          PinDraw.z sys extra outside vk a (PinDraw.combine sys extra G F) = x
-/
#guard_msgs (whitespace := lax) in
#check @PinDraw.draw_iff

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.fits

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.physical_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.physical_inj

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.distinct

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.outside_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.outside_seed

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.outside_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.outside_tree

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.eval_label' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.eval_label

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.active

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.seed_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.seed_fixed

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.chosen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.chosen

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.selected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.selected

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.vector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.vector

/--
info: 'Cryptix.CertiAkita.V7.PinDraw.draw_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PinDraw.draw_iff
