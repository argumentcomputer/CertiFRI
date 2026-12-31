import CryptixProofs.CertiAkita.V7ChainReplay
import CryptixProofs.CertiAkita.V7ChainRead

/-!
# Reading the recorded preamble and pinned values

The first two labels fix the preamble, pin arrays and previous challenge
used to select the later stream.
-/

open Cryptix.CertiAkita.V7

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.cap : System5 → Cryptix.CertiFRI.Stark.BatchBounds → ℕ :=
fun sys b =>
  max (Physical.firstCap (Profile.capped sys) b)
    (72 + 40 * Cryptix.CertiFRI.Qrom.pinnedMsgMax (Profile.capped sys) b.toBounds 5)
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.cap

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.put : (sys : System5) →
  (extra : ℕ) → PrefixChain.Phase → ByteArray → WireHash.Reply → PrefixChain.Parent sys extra :=
fun sys extra i m d =>
  have p :=
    if h : m.size ≤ WireHash.span sys extra - 72 then ⟨(Cryptix.CertiBlake2b.P3Bridge.toP3Digest d, m), h⟩
    else ⟨(Cryptix.CertiBlake2b.P3Bridge.toP3Digest d, ByteArray.empty), ⋯⟩;
  (i, p)
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.put

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.first : (sys : System5) →
  (extra : ℕ) → Cryptix.CertiFRI.P3.Digest64 → Sponge.Attempt → WireHash.Reply → PrefixChain.Parent sys extra :=
fun sys extra vk a => PrefixChain.put sys extra 0 (Physical.firstPending (Profile.capped sys) vk a)
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.first

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.second : (sys : System5) →
  (extra : ℕ) → Sponge.Attempt → WireHash.Reply → PrefixChain.Parent sys extra :=
fun sys extra a => PrefixChain.put sys extra 1 (DrawPins.pending a.pinned)
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.second

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.prior : (sys : System5) →
  (extra : ℕ) →
    WireHash.Table →
      (r : UInt64) → PrefixChain.Side sys extra r → UInt64 → WireHash.Reply → Option Cryptix.CertiFRI.P3.Fp5Model :=
fun sys extra outside r G t d =>
  OpeningDraw.read
    (LookupDraw.streamAt (PrefixChain.frozen sys extra r outside G) t (Cryptix.CertiBlake2b.P3Bridge.toP3Digest d))
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.prior

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.third : (sys : System5) →
  (extra : ℕ) →
    WireHash.Table → (r : UInt64) → PrefixChain.Side sys extra r → WireHash.Reply → PrefixChain.Parent sys extra :=
fun sys extra outside r G d =>
  have x := (Option.map (⇑Cryptix.CertiAkita.V7Sample.model.symm) (PrefixChain.prior sys extra outside r G 2 d)).getD 0;
  PrefixChain.put sys extra 2 (Physical.bytes [Cryptix.CertiFRI.Observation.ext x]) d
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.third

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.steps₂ : (sys : System5) →
  (extra : ℕ) → Cryptix.CertiFRI.P3.Digest64 → Sponge.Attempt → List (WireHash.Reply → PrefixChain.Parent sys extra) :=
fun sys extra vk a => [PrefixChain.first sys extra vk a, PrefixChain.second sys extra a]
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.steps₂

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.steps₃ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table →
        Sponge.Attempt → PrefixChain.Side sys extra 3 → List (WireHash.Reply → PrefixChain.Parent sys extra) :=
fun sys extra vk outside a G =>
  [PrefixChain.first sys extra vk a, PrefixChain.second sys extra a, PrefixChain.third sys extra outside 3 G]
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.steps₃

/--
info: structure Cryptix.CertiAkita.V7.PrefixChain.Ready (sys : System5) (extra : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table) (a : Sponge.Attempt) (T : PinDraw.World sys extra) :
  Prop
number of parameters: 7
fields:
  Cryptix.CertiAkita.V7.PrefixChain.Ready.valid : PinDraw.Valid sys b a.batch.preamble
  Cryptix.CertiAkita.V7.PrefixChain.Ready.live : ¬Physical.Aborted (WireHash.feed sys extra outside T)
  Cryptix.CertiAkita.V7.PrefixChain.Ready.firstFit : (Physical.firstPending (Profile.capped sys) vk a).size ≤
      WireHash.span sys extra - 72
  Cryptix.CertiAkita.V7.PrefixChain.Ready.secondFit : (DrawPins.pending a.pinned).size ≤ WireHash.span sys extra - 72
  Cryptix.CertiAkita.V7.PrefixChain.Ready.nonempty : (DrawPins.pending a.pinned).size ≠ 0
  Cryptix.CertiAkita.V7.PrefixChain.Ready.recover : DrawPins.read? (Profile.capped sys) a.batch.preamble
        (DrawPins.pending a.pinned) =
      some a.pinned
constructor:
  Cryptix.CertiAkita.V7.PrefixChain.Ready.mk {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
    {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {T : PinDraw.World sys extra}
    (valid : PinDraw.Valid sys b a.batch.preamble) (live : ¬Physical.Aborted (WireHash.feed sys extra outside T))
    (firstFit : (Physical.firstPending (Profile.capped sys) vk a).size ≤ WireHash.span sys extra - 72)
    (secondFit : (DrawPins.pending a.pinned).size ≤ WireHash.span sys extra - 72)
    (nonempty : (DrawPins.pending a.pinned).size ≠ 0)
    (recover : DrawPins.read? (Profile.capped sys) a.batch.preamble (DrawPins.pending a.pinned) = some a.pinned) :
    PrefixChain.Ready sys extra b vk outside a T
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.Ready

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PrefixChain.Context : Type :=
PinDraw.Pre × DrawPins.Pins × Cryptix.CertiFRI.P3.Fp5Model
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.Context

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.x₁ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      Sponge.Attempt → (r : UInt64) → PrefixChain.Side sys extra r → PrefixChain.Parent sys extra :=
fun sys extra vk a r G => PrefixChain.first sys extra vk a (G (PrefixChain.seed sys extra r))
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.x₁

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.x₂ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      Sponge.Attempt →
        (r : UInt64) → PrefixChain.Side sys extra r → PrefixChain.Active sys extra → PrefixChain.Parent sys extra :=
fun sys extra vk a r G F => PrefixChain.second sys extra a (F (Sum.inl (PrefixChain.x₁ sys extra vk a r G)))
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.x₂

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.parse : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table →
        (r : UInt64) →
          PrefixChain.Side sys extra r →
            PrefixChain.Parent sys extra → PrefixChain.Parent sys extra → Option PrefixChain.Context :=
fun sys extra vk outside r G m₁ m₂ => do
  let pre ← DrawLabel.readKey? (Profile.capped sys) vk (PrefixChain.parent sys extra m₁)
  let p ← DrawPins.read? (Profile.capped sys) pre (↑m₂.2).2
  let z ← PrefixChain.prior sys extra outside r G 1 (PrefixChain.prev sys extra m₂)
  pure (pre, p, z)
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.parse

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.beta : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table → Sponge.Attempt → PinDraw.World sys extra → Cryptix.CertiFRI.P3.Fp5Model :=
fun sys extra vk outside a T =>
  (LookupDraw.shared (WireHash.feed sys extra outside T) (Profile.capped sys) vk a).1.toModel
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.beta

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.gamma : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table → Sponge.Attempt → PinDraw.World sys extra → Cryptix.CertiFRI.P3.Fp5Model :=
fun sys extra vk outside a T =>
  (LookupDraw.shared (WireHash.feed sys extra outside T) (Profile.capped sys) vk a).2.1.toModel
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.gamma

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.data : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 → WireHash.Table → Sponge.Attempt → PinDraw.World sys extra → PrefixChain.Context :=
fun sys extra vk outside a T => (a.batch.preamble, a.pinned, PinDraw.z sys extra outside vk a T)
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.data

/--
info: PrefixChain.put_prev : ∀ (sys : System5) (extra : ℕ) (i : PrefixChain.Phase) (m : ByteArray) (d : WireHash.Reply),
  PrefixChain.prev sys extra (PrefixChain.put sys extra i m d) = d
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.put_prev

/--
info: PrefixChain.put_parent : ∀ (sys : System5) (extra : ℕ) (i : PrefixChain.Phase) {m : ByteArray},
  m.size ≤ WireHash.span sys extra - 72 →
    ∀ (d : WireHash.Reply),
      PrefixChain.parent sys extra (PrefixChain.put sys extra i m d) =
        Physical.Key.absorb (PrefixChain.epoch i) (Cryptix.CertiBlake2b.P3Bridge.toP3Digest d) m
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.put_parent

/--
info: PrefixChain.prior_eq : ∀ (sys : System5) (extra : ℕ) (outside : WireHash.Table) (r : UInt64)
  (G : PrefixChain.Side sys extra r) (F : PrefixChain.Active sys extra) {t : UInt64},
  t ≠ r →
    ∀ (d : WireHash.Reply),
      PrefixChain.prior sys extra outside r G t d =
        OpeningDraw.read
          (LookupDraw.streamAt (PrefixChain.transcript sys extra r outside G F) t
            (Cryptix.CertiBlake2b.P3Bridge.toP3Digest d))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.prior_eq

/--
info: PrefixChain.copied₂ : ∀ (sys : System5) (extra : ℕ) (vk : Cryptix.CertiFRI.P3.Digest64) (a : Sponge.Attempt),
  Cryptix.CertiAkita.Qrom.Chain.copied (PrefixChain.prev sys extra) (PrefixChain.steps₂ sys extra vk a)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.copied₂

/--
info: PrefixChain.copied₃ : ∀ (sys : System5) (extra : ℕ) (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table)
  (a : Sponge.Attempt) (G : PrefixChain.Side sys extra 3),
  Cryptix.CertiAkita.Qrom.Chain.copied (PrefixChain.prev sys extra) (PrefixChain.steps₃ sys extra vk outside a G)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.copied₃

/--
info: PrefixChain.ready : ∀ (sys : System5) (extra : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table) (a : Sponge.Attempt),
  b.shards = 1 →
    Profile.covered sys b a = true →
      FixedKey.check (Profile.capped sys) b = true →
        PrefixChain.cap sys b ≤ WireHash.span sys extra →
          ∀ {T : PinDraw.World sys extra},
            ¬Physical.Aborted (WireHash.feed sys extra outside T) →
              WireHash.execute (Profile.capped sys) vk a (WireHash.only (Profile.capped sys) extra outside T) = true →
                PrefixChain.Ready sys extra b vk outside a T
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.ready

/--
info: @PrefixChain.Ready.first : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {r : UInt64}
  {G : PrefixChain.Side sys extra r} {F : PrefixChain.Active sys extra},
  PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra r G F) →
    PrefixChain.parent sys extra (PrefixChain.x₁ sys extra vk a r G) =
      Physical.nextKey (PrefixChain.transcript sys extra r outside G F) (Profile.capped sys) vk a
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Ready.first

/--
info: @PrefixChain.Ready.first_digest : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {r : UInt64}
  {G : PrefixChain.Side sys extra r} {F : PrefixChain.Active sys extra},
  PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra r G F) →
    PrefixChain.transcript sys extra r outside G F
        (Physical.nextKey (PrefixChain.transcript sys extra r outside G F) (Profile.capped sys) vk a) =
      Cryptix.CertiBlake2b.P3Bridge.toP3Digest (F (Sum.inl (PrefixChain.x₁ sys extra vk a r G)))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Ready.first_digest

/--
info: @PrefixChain.Ready.second : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {r : UInt64}
  {G : PrefixChain.Side sys extra r} {F : PrefixChain.Active sys extra},
  PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra r G F) →
    PrefixChain.parent sys extra (PrefixChain.x₂ sys extra vk a r G F) =
      LookupDraw.betaKey (PrefixChain.transcript sys extra r outside G F) (Profile.capped sys) vk a
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Ready.second

/--
info: @PrefixChain.Ready.second_digest : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {r : UInt64}
  {G : PrefixChain.Side sys extra r} {F : PrefixChain.Active sys extra},
  PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra r G F) →
    PrefixChain.transcript sys extra r outside G F
        (LookupDraw.betaKey (PrefixChain.transcript sys extra r outside G F) (Profile.capped sys) vk a) =
      Cryptix.CertiBlake2b.P3Bridge.toP3Digest (F (Sum.inl (PrefixChain.x₂ sys extra vk a r G F)))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Ready.second_digest

/--
info: @PrefixChain.Ready.first_field : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {r : UInt64}
  {G : PrefixChain.Side sys extra r} {F : PrefixChain.Active sys extra},
  PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra r G F) →
    1 ≠ r →
      PrefixChain.prior sys extra outside r G 1 (PrefixChain.prev sys extra (PrefixChain.x₂ sys extra vk a r G F)) =
        some (PinDraw.z sys extra outside vk a (PrefixChain.world sys extra r G F))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Ready.first_field

/--
info: @PrefixChain.Ready.parse : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {r : UInt64}
  {G : PrefixChain.Side sys extra r} {F : PrefixChain.Active sys extra},
  PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra r G F) →
    1 ≠ r →
      FixedKey.check (Profile.capped sys) b = true →
        PrefixChain.parse sys extra vk outside r G (PrefixChain.x₁ sys extra vk a r G)
            (PrefixChain.x₂ sys extra vk a r G F) =
          some (PrefixChain.data sys extra vk outside a (PrefixChain.world sys extra r G F))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Ready.parse

/--
info: @PrefixChain.Ready.beta_field : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {r : UInt64}
  {G : PrefixChain.Side sys extra r} {F : PrefixChain.Active sys extra},
  PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra r G F) →
    2 ≠ r →
      PrefixChain.prior sys extra outside r G 2 (F (Sum.inl (PrefixChain.x₂ sys extra vk a r G F))) =
        some (PrefixChain.beta sys extra vk outside a (PrefixChain.world sys extra r G F))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Ready.beta_field

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.put_prev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.put_prev

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.put_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.put_parent

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.prior_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.prior_eq

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.copied₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.copied₂

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.copied₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.copied₃

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.ready' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.ready

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Ready.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Ready.first

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Ready.first_digest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Ready.first_digest

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Ready.second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Ready.second

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Ready.second_digest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Ready.second_digest

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Ready.first_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Ready.first_field

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Ready.parse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Ready.parse

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Ready.beta_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Ready.beta_field
