import CryptixProofs.CertiAkita.V7ChainTerminal
import CryptixProofs.CertiAkita.V7ChainMark

/-!
# Recorded tests for the two lookup draws

The test uses the parsed history and a successful draw from the last counter
stream.
-/

open Cryptix.CertiAkita.V7

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.x₃ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table →
        Sponge.Attempt →
          (r : UInt64) → PrefixChain.Side sys extra r → PrefixChain.Active sys extra → PrefixChain.Parent sys extra :=
fun sys extra vk outside a r G F =>
  PrefixChain.third sys extra outside r G (F (Sum.inl (PrefixChain.x₂ sys extra vk a r G F)))
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.x₃

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.field : Cryptix.CertiAkita.Qrom.Chain.Row 40 →
  Option Cryptix.CertiFRI.P3.Fp5Model :=
fun v => OpeningDraw.read41 (Cryptix.CertiBlake2b.P3Bridge.toP3Digest ∘ v)
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.field

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.reply : (sys : System5) →
  (extra : ℕ) → PrefixChain.Active sys extra → PrefixChain.Parent sys extra → Cryptix.CertiAkita.Qrom.Chain.Row 40 :=
fun sys extra F m i => F (Sum.inr (((), F (Sum.inl m)), i))
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.reply

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.marked : {U : Type} →
  (U → Cryptix.CertiFRI.P3.Fp5Model → Prop) → Option U → Cryptix.CertiAkita.Qrom.Chain.Row 40 → Prop :=
fun {U} P input v => ∃ a z, input = some a ∧ PrefixChain.field v = some z ∧ P a z
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.marked

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.parse₂ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table →
        PrefixChain.Side sys extra 2 → List (PrefixChain.Parent sys extra) → Option PrefixChain.Context :=
fun sys extra vk outside G x =>
  match x with
  | [two, one] => PrefixChain.parse sys extra vk outside 2 G one two
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.parse₂

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.parse₃ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table →
        PrefixChain.Side sys extra 3 →
          List (PrefixChain.Parent sys extra) → Option (PrefixChain.Context × Cryptix.CertiFRI.P3.Fp5Model) :=
fun sys extra vk outside G x =>
  match x with
  | [three, two, one] => do
    let c ← PrefixChain.parse sys extra vk outside 3 G one two
    let beta ← PrefixChain.prior sys extra outside 3 G 2 (PrefixChain.prev sys extra three)
    pure (c, beta)
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.parse₃

/--
info: @PrefixChain.Ready.beta_read : ∀ {sys : System5} {extra : ℕ} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : WireHash.Table} {a : Sponge.Attempt} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {F : PrefixChain.Active sys extra} {G : PrefixChain.Side sys extra 2},
  PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra 2 G F) →
    PrefixChain.field (PrefixChain.reply sys extra F (PrefixChain.x₂ sys extra vk a 2 G F)) =
      some (PrefixChain.beta sys extra vk outside a (PrefixChain.world sys extra 2 G F))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Ready.beta_read

/--
info: @PrefixChain.Ready.prior_beta : ∀ {sys : System5} {extra : ℕ} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : WireHash.Table} {a : Sponge.Attempt} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {F : PrefixChain.Active sys extra} {r : UInt64} {G : PrefixChain.Side sys extra r},
  PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra r G F) →
    2 ≠ r →
      PrefixChain.prior sys extra outside r G 2
          (PrefixChain.prev sys extra (PrefixChain.x₃ sys extra vk outside a r G F)) =
        some (PrefixChain.beta sys extra vk outside a (PrefixChain.world sys extra r G F))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Ready.prior_beta

/--
info: @PrefixChain.Ready.third_key : ∀ {sys : System5} {extra : ℕ} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : WireHash.Table} {a : Sponge.Attempt} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {F : PrefixChain.Active sys extra} {r : UInt64} {G : PrefixChain.Side sys extra r},
  PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra r G F) →
    2 ≠ r →
      PrefixChain.parent sys extra (PrefixChain.x₃ sys extra vk outside a r G F) =
        LookupDraw.gammaKey (PrefixChain.transcript sys extra r outside G F) (Profile.capped sys) vk a
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Ready.third_key

/--
info: @PrefixChain.Ready.third_digest : ∀ {sys : System5} {extra : ℕ} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : WireHash.Table} {a : Sponge.Attempt} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {F : PrefixChain.Active sys extra} {r : UInt64} {G : PrefixChain.Side sys extra r},
  PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra r G F) →
    2 ≠ r →
      PrefixChain.transcript sys extra r outside G F
          (LookupDraw.gammaKey (PrefixChain.transcript sys extra r outside G F) (Profile.capped sys) vk a) =
        Cryptix.CertiBlake2b.P3Bridge.toP3Digest (F (Sum.inl (PrefixChain.x₃ sys extra vk outside a r G F)))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Ready.third_digest

/--
info: @PrefixChain.Ready.gamma_read : ∀ {sys : System5} {extra : ℕ} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : WireHash.Table} {a : Sponge.Attempt} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {F : PrefixChain.Active sys extra} {G : PrefixChain.Side sys extra 3},
  PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra 3 G F) →
    PrefixChain.field (PrefixChain.reply sys extra F (PrefixChain.x₃ sys extra vk outside a 3 G F)) =
      some (PrefixChain.gamma sys extra vk outside a (PrefixChain.world sys extra 3 G F))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Ready.gamma_read

/--
info: @PrefixChain.rate : ∀ {U : Type} (P : U → Cryptix.CertiFRI.P3.Fp5Model → Prop) (input : Option U) {ε : ℝ},
  0 ≤ ε →
    (∀ (a : U), Cryptix.CertiFRI.Oracle.FractionLE (P a) ε) →
      Cryptix.CertiFRI.Oracle.FractionLE (PrefixChain.marked P input) ε
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.rate

/--
info: PrefixChain.second_hit : ∀ (sys : System5) (extra : ℕ) (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (F : PrefixChain.Active sys extra) (a : Sponge.Attempt),
  FixedKey.check (Profile.capped sys) b = true →
    ∀ (G : PrefixChain.Side sys extra 2) (P : PrefixChain.Context → Cryptix.CertiFRI.P3.Fp5Model → Prop),
      PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra 2 G F) →
        P (PrefixChain.data sys extra vk outside a (PrefixChain.world sys extra 2 G F))
            (PrefixChain.beta sys extra vk outside a (PrefixChain.world sys extra 2 G F)) →
          have t :=
            Cryptix.CertiAkita.Qrom.Chain.book F (PrefixChain.steps₂ sys extra vk a) []
              (G (PrefixChain.seed sys extra 2));
          PrefixChain.marked P (PrefixChain.parse₂ sys extra vk outside G t.1) fun i => F (Sum.inr (((), t.2), i))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.second_hit

/--
info: PrefixChain.third_hit : ∀ (sys : System5) (extra : ℕ) (vk : Cryptix.CertiFRI.P3.Digest64) (outside : WireHash.Table)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (F : PrefixChain.Active sys extra) (a : Sponge.Attempt),
  FixedKey.check (Profile.capped sys) b = true →
    ∀ (G : PrefixChain.Side sys extra 3)
      (P : PrefixChain.Context × Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop),
      PrefixChain.Ready sys extra b vk outside a (PrefixChain.world sys extra 3 G F) →
        P
            (PrefixChain.data sys extra vk outside a (PrefixChain.world sys extra 3 G F),
              PrefixChain.beta sys extra vk outside a (PrefixChain.world sys extra 3 G F))
            (PrefixChain.gamma sys extra vk outside a (PrefixChain.world sys extra 3 G F)) →
          have t :=
            Cryptix.CertiAkita.Qrom.Chain.book F (PrefixChain.steps₃ sys extra vk outside a G) []
              (G (PrefixChain.seed sys extra 3));
          PrefixChain.marked P (PrefixChain.parse₃ sys extra vk outside G t.1) fun i => F (Sum.inr (((), t.2), i))
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.third_hit

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Ready.beta_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Ready.beta_read

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Ready.prior_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Ready.prior_beta

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Ready.third_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Ready.third_key

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Ready.third_digest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Ready.third_digest

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Ready.gamma_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Ready.gamma_read

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.rate

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.second_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.second_hit

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.third_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.third_hit
