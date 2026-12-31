import CryptixProofs.CertiAkita.V7MainChain
import CryptixProofs.CertiAkita.V7MainTrace

/-!
# Recorded shard paths for α and ζ

The two paths bind the stage-two message and quotient root to the actual
draws and the prior chaining states.
-/

open Cryptix.CertiAkita.V7

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.priorExt : (sys : System5) →
  (extra : ℕ) →
    WireHash.Table →
      (r : UInt64) → PrefixChain.Side sys extra r → UInt64 → WireHash.Reply → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun sys extra outside r G t d =>
  (Option.map (⇑Cryptix.CertiAkita.V7Sample.model.symm) (PrefixChain.prior sys extra outside r G t d)).getD 0
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.priorExt

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.fourth : (sys : System5) →
  (extra : ℕ) →
    WireHash.Table →
      Sponge.Attempt → (r : UInt64) → PrefixChain.Side sys extra r → WireHash.Reply → PrefixChain.Parent sys extra :=
fun sys extra outside a r G d =>
  have y := PrefixChain.priorExt sys extra outside r G 3 d;
  have msg := Option.map (MainDraw.alphaBytes y 0) a.batch.proofs[0]?;
  PrefixChain.put sys extra 3 (msg.getD ByteArray.empty) d
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.fourth

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.fifth : (sys : System5) →
  (extra : ℕ) → Sponge.Attempt → WireHash.Reply → PrefixChain.Parent sys extra :=
fun sys extra a d =>
  PrefixChain.put sys extra 4 ((Option.map MainDraw.zetaBytes a.batch.proofs[0]?).getD ByteArray.empty) d
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.fifth

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.x₄ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table →
        Sponge.Attempt →
          (r : UInt64) → PrefixChain.Side sys extra r → PrefixChain.Active sys extra → PrefixChain.Parent sys extra :=
fun sys extra vk outside a r G F =>
  PrefixChain.fourth sys extra outside a r G (F (Sum.inl (PrefixChain.x₃ sys extra vk outside a r G F)))
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.x₄

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.x₅ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table →
        Sponge.Attempt → PrefixChain.Side sys extra 5 → PrefixChain.Active sys extra → PrefixChain.Parent sys extra :=
fun sys extra vk outside a G F =>
  PrefixChain.fifth sys extra a (F (Sum.inl (PrefixChain.x₄ sys extra vk outside a 5 G F)))
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.x₅

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.steps₄ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table →
        Sponge.Attempt → PrefixChain.Side sys extra 4 → List (WireHash.Reply → PrefixChain.Parent sys extra) :=
fun sys extra vk outside a G =>
  [PrefixChain.first sys extra vk a, PrefixChain.second sys extra a, PrefixChain.third sys extra outside 4 G,
    PrefixChain.fourth sys extra outside a 4 G]
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.steps₄

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.steps₅ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table →
        Sponge.Attempt → PrefixChain.Side sys extra 5 → List (WireHash.Reply → PrefixChain.Parent sys extra) :=
fun sys extra vk outside a G =>
  [PrefixChain.first sys extra vk a, PrefixChain.second sys extra a, PrefixChain.third sys extra outside 5 G,
    PrefixChain.fourth sys extra outside a 5 G, PrefixChain.fifth sys extra a]
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.steps₅

/--
info: structure Cryptix.CertiAkita.V7.PrefixChain.Loaded (sys : System5) (extra : ℕ) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : WireHash.Table) (a : Sponge.Attempt) (b : Cryptix.CertiFRI.Stark.BatchBounds) (T : PinDraw.World sys extra)
  (hdr : DrawPins.Header) (π : DrawPins.Shard) : Prop
number of parameters: 9
parents:
  Cryptix.CertiAkita.V7.PrefixChain.Loaded.toReady : PrefixChain.Ready sys extra b vk outside a T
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
  Cryptix.CertiAkita.V7.PrefixChain.Loaded.head : a.batch.preamble.headers[0]? = some hdr
  Cryptix.CertiAkita.V7.PrefixChain.Loaded.proof : a.batch.proofs[0]? = some π
  Cryptix.CertiAkita.V7.PrefixChain.Loaded.shape : Cryptix.CertiFRI.Stark.shapeOk (Profile.capped sys) π = true
constructor:
  Cryptix.CertiAkita.V7.PrefixChain.Loaded.mk {sys : System5} {extra : ℕ} {vk : Cryptix.CertiFRI.P3.Digest64}
    {outside : WireHash.Table} {a : Sponge.Attempt} {b : Cryptix.CertiFRI.Stark.BatchBounds}
    {T : PinDraw.World sys extra} {hdr : DrawPins.Header} {π : DrawPins.Shard}
    (toReady : PrefixChain.Ready sys extra b vk outside a T) (head : a.batch.preamble.headers[0]? = some hdr)
    (proof : a.batch.proofs[0]? = some π) (shape : Cryptix.CertiFRI.Stark.shapeOk (Profile.capped sys) π = true) :
    PrefixChain.Loaded sys extra vk outside a b T hdr π
field notation resolution order:
  Cryptix.CertiAkita.V7.PrefixChain.Loaded, Cryptix.CertiAkita.V7.PrefixChain.Ready
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.Loaded

/--
info: PrefixChain.copied₄ : ∀ (sys : System5) (extra : ℕ) (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table)
  (a : Sponge.Attempt) (G : PrefixChain.Side sys extra 4),
  Cryptix.CertiAkita.Qrom.Chain.copied (PrefixChain.prev sys extra) (PrefixChain.steps₄ sys extra vk outside a G)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.copied₄

/--
info: PrefixChain.copied₅ : ∀ (sys : System5) (extra : ℕ) (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table)
  (a : Sponge.Attempt) (G : PrefixChain.Side sys extra 5),
  Cryptix.CertiAkita.Qrom.Chain.copied (PrefixChain.prev sys extra) (PrefixChain.steps₅ sys extra vk outside a G)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.copied₅

/--
info: @PrefixChain.Loaded.header : ∀ {sys : System5} {extra : ℕ} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : WireHash.Table} {a : Sponge.Attempt} {b : Cryptix.CertiFRI.Stark.BatchBounds} {hdr : DrawPins.Header}
  {π : DrawPins.Shard} {T : PinDraw.World sys extra},
  PrefixChain.Loaded sys extra vk outside a b T hdr π →
    Cryptix.CertiFRI.Exec.Stark.HeaderOk (Profile.capped sys) b.toBounds hdr
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Loaded.header

/--
info: @PrefixChain.Loaded.fourth_fits : ∀ {sys : System5} {extra : ℕ} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : WireHash.Table} {a : Sponge.Attempt} {b : Cryptix.CertiFRI.Stark.BatchBounds} {hdr : DrawPins.Header}
  {π : DrawPins.Shard} {T : PinDraw.World sys extra},
  PrefixChain.Loaded sys extra vk outside a b T hdr π →
    ∀ (γ : Cryptix.CertiFRI.P3.GoldilocksExt5), (MainDraw.alphaBytes γ 0 π).size ≤ WireHash.span sys extra - 72
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Loaded.fourth_fits

/--
info: PrefixChain.fifth_fits : ∀ (sys : System5) (extra : ℕ) (π : DrawPins.Shard),
  (MainDraw.zetaBytes π).size ≤ WireHash.span sys extra - 72
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.fifth_fits

/--
info: @PrefixChain.Loaded.prior_gamma : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {r : UInt64}
  {G : PrefixChain.Side sys extra r} {F : PrefixChain.Active sys extra} {hdr : DrawPins.Header} {π : DrawPins.Shard},
  PrefixChain.Loaded sys extra vk outside a b (PrefixChain.world sys extra r G F) hdr π →
    2 ≠ r →
      3 ≠ r →
        PrefixChain.priorExt sys extra outside r G 3 (F (Sum.inl (PrefixChain.x₃ sys extra vk outside a r G F))) =
          DrawPins.third (Profile.capped sys) vk a
            (PrefixPrice.physical sys extra outside (PrefixChain.world sys extra r G F))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Loaded.prior_gamma

/--
info: @PrefixChain.Loaded.fourth_key : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {r : UInt64}
  {G : PrefixChain.Side sys extra r} {F : PrefixChain.Active sys extra} {hdr : DrawPins.Header} {π : DrawPins.Shard},
  PrefixChain.Loaded sys extra vk outside a b (PrefixChain.world sys extra r G F) hdr π →
    2 ≠ r →
      3 ≠ r →
        PrefixChain.parent sys extra (PrefixChain.x₄ sys extra vk outside a r G F) =
          MainDraw.alphaKey (PrefixChain.transcript sys extra r outside G F) (Profile.capped sys) vk a 0 π
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Loaded.fourth_key

/--
info: @PrefixChain.Loaded.fourth_digest : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {r : UInt64}
  {G : PrefixChain.Side sys extra r} {F : PrefixChain.Active sys extra} {hdr : DrawPins.Header} {π : DrawPins.Shard},
  PrefixChain.Loaded sys extra vk outside a b (PrefixChain.world sys extra r G F) hdr π →
    2 ≠ r →
      3 ≠ r →
        PrefixChain.transcript sys extra r outside G F
            (MainDraw.alphaKey (PrefixChain.transcript sys extra r outside G F) (Profile.capped sys) vk a 0 π) =
          Cryptix.CertiBlake2b.P3Bridge.toP3Digest (F (Sum.inl (PrefixChain.x₄ sys extra vk outside a r G F)))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Loaded.fourth_digest

/--
info: @PrefixChain.Loaded.fourth_bytes : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {r : UInt64}
  {G : PrefixChain.Side sys extra r} {F : PrefixChain.Active sys extra} {hdr : DrawPins.Header} {π : DrawPins.Shard},
  PrefixChain.Loaded sys extra vk outside a b (PrefixChain.world sys extra r G F) hdr π →
    2 ≠ r →
      3 ≠ r →
        (↑(PrefixChain.x₄ sys extra vk outside a r G F).2).2 =
          MainDraw.alphaBytes
            (DrawPins.third (Profile.capped sys) vk a
              (PrefixPrice.physical sys extra outside (PrefixChain.world sys extra r G F)))
            0 π
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Loaded.fourth_bytes

/--
info: @PrefixChain.Loaded.alpha_read : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {F : PrefixChain.Active sys extra}
  {hdr : DrawPins.Header} {π : DrawPins.Shard} {G : PrefixChain.Side sys extra 4},
  PrefixChain.Loaded sys extra vk outside a b (PrefixChain.world sys extra 4 G F) hdr π →
    PrefixChain.field (PrefixChain.reply sys extra F (PrefixChain.x₄ sys extra vk outside a 4 G F)) =
      some
        (DrawPins.main (Profile.capped sys) vk a
              (PrefixPrice.physical sys extra outside (PrefixChain.world sys extra 4 G F)) 0 π).alpha.toModel
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Loaded.alpha_read

/--
info: @PrefixChain.Loaded.fifth_key : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {F : PrefixChain.Active sys extra}
  {hdr : DrawPins.Header} {π : DrawPins.Shard} {G : PrefixChain.Side sys extra 5},
  PrefixChain.Loaded sys extra vk outside a b (PrefixChain.world sys extra 5 G F) hdr π →
    PrefixChain.parent sys extra (PrefixChain.x₅ sys extra vk outside a G F) =
      MainDraw.zetaKey (PrefixChain.transcript sys extra 5 outside G F) (Profile.capped sys) vk a 0 π
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Loaded.fifth_key

/--
info: @PrefixChain.Loaded.prior_alpha : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {F : PrefixChain.Active sys extra}
  {hdr : DrawPins.Header} {π : DrawPins.Shard} {G : PrefixChain.Side sys extra 5},
  PrefixChain.Loaded sys extra vk outside a b (PrefixChain.world sys extra 5 G F) hdr π →
    PrefixChain.prior sys extra outside 5 G 4 (PrefixChain.prev sys extra (PrefixChain.x₅ sys extra vk outside a G F)) =
      some
        (DrawPins.main (Profile.capped sys) vk a
              (PrefixPrice.physical sys extra outside (PrefixChain.world sys extra 5 G F)) 0 π).alpha.toModel
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Loaded.prior_alpha

/--
info: @PrefixChain.Loaded.zeta_read : ∀ {sys : System5} {extra : ℕ} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {outside : WireHash.Table} {a : Sponge.Attempt} {F : PrefixChain.Active sys extra}
  {hdr : DrawPins.Header} {π : DrawPins.Shard} {G : PrefixChain.Side sys extra 5},
  PrefixChain.Loaded sys extra vk outside a b (PrefixChain.world sys extra 5 G F) hdr π →
    PrefixChain.field (PrefixChain.reply sys extra F (PrefixChain.x₅ sys extra vk outside a G F)) =
      some
        (DrawPins.main (Profile.capped sys) vk a
              (PrefixPrice.physical sys extra outside (PrefixChain.world sys extra 5 G F)) 0 π).zeta.toModel
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Loaded.zeta_read

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.copied₄' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.copied₄

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.copied₅' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.copied₅

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Loaded.header' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Loaded.header

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Loaded.fourth_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Loaded.fourth_fits

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.fifth_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.fifth_fits

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Loaded.prior_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Loaded.prior_gamma

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Loaded.fourth_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Loaded.fourth_key

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Loaded.fourth_digest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Loaded.fourth_digest

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Loaded.fourth_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Loaded.fourth_bytes

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Loaded.alpha_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Loaded.alpha_read

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Loaded.fifth_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Loaded.fifth_key

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Loaded.prior_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Loaded.prior_alpha

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Loaded.zeta_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Loaded.zeta_read
