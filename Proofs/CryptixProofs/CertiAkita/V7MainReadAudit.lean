import CryptixProofs.CertiAkita.V7MainRead

/-!
# Decoding the shard context before each main challenge

Recovery includes the header, pins and accumulators. The final context also
contains the quotient digest and preceding α.
-/

open Cryptix.CertiAkita.V7

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PrefixChain.BeforeAlpha : Type :=
PinDraw.Pre × MainRate.Context
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.BeforeAlpha

/--
info: @[reducible] def Cryptix.CertiAkita.V7.PrefixChain.BeforeZeta : Type :=
PrefixChain.BeforeAlpha × Cryptix.CertiFRI.P3.Digest64 × Cryptix.CertiFRI.P3.Fp5Model
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.BeforeZeta

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.decode : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table →
        (r : UInt64) →
          PrefixChain.Side sys extra r →
            PrefixChain.Parent sys extra →
              PrefixChain.Parent sys extra →
                PrefixChain.Parent sys extra → PrefixChain.Parent sys extra → Option PrefixChain.BeforeAlpha :=
fun sys extra vk outside r G one two three four => do
  let __x ← PrefixChain.parse sys extra vk outside r G one two
  match __x with
    | (pre, pins, z) => do
      let hdr ← pre.headers[0]?
      let β ← PrefixChain.prior sys extra outside r G 2 (PrefixChain.prev sys extra three)
      let __x ← MainDraw.readAlpha? (↑four.2).2
      match __x with
        | (γ, c, accs) =>
          pure
            (pre,
              { hdr := hdr, z := Cryptix.CertiAkita.V7Sample.model.symm z,
                beta := Cryptix.CertiAkita.V7Sample.model.symm β, gamma := γ, pins := Array.getD pins 0 #[],
                stage2 := c, accs := accs })
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.decode

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.parse₄ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table →
        PrefixChain.Side sys extra 4 → List (PrefixChain.Parent sys extra) → Option PrefixChain.BeforeAlpha :=
fun sys extra vk outside G x =>
  match x with
  | [four, three, two, one] => PrefixChain.decode sys extra vk outside 4 G one two three four
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.parse₄

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.parse₅ : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table →
        PrefixChain.Side sys extra 5 → List (PrefixChain.Parent sys extra) → Option PrefixChain.BeforeZeta :=
fun sys extra vk outside G x =>
  match x with
  | [five, four, three, two, one] => do
    let c ← PrefixChain.decode sys extra vk outside 5 G one two three four
    let q ← MainDraw.readZeta? (↑five.2).2
    let α ← PrefixChain.prior sys extra outside 5 G 4 (PrefixChain.prev sys extra five)
    pure (c, q, α)
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.parse₅

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.info : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table →
        Sponge.Attempt → PinDraw.World sys extra → DrawPins.Header → DrawPins.Shard → PrefixChain.BeforeAlpha :=
fun sys extra vk outside a T hdr π =>
  (a.batch.preamble, MainRate.ofShard (Profile.capped sys) vk a (PrefixPrice.physical sys extra outside T) 0 hdr π)
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.info

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.alpha : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table → Sponge.Attempt → PinDraw.World sys extra → DrawPins.Shard → Cryptix.CertiFRI.P3.Fp5Model :=
fun sys extra vk outside a T π =>
  (DrawPins.main (Profile.capped sys) vk a (PrefixPrice.physical sys extra outside T) 0 π).alpha.toModel
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.alpha

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.zeta : (sys : System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      WireHash.Table → Sponge.Attempt → PinDraw.World sys extra → DrawPins.Shard → Cryptix.CertiFRI.P3.Fp5Model :=
fun sys extra vk outside a T π =>
  (DrawPins.main (Profile.capped sys) vk a (PrefixPrice.physical sys extra outside T) 0 π).zeta.toModel
-/
#guard_msgs (whitespace := lax) in
#print PrefixChain.zeta

/--
info: @PrefixChain.Loaded.decode : ∀ {sys : System5} {extra : ℕ} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : WireHash.Table} {a : Sponge.Attempt} {r : UInt64} {G : PrefixChain.Side sys extra r}
  {F : PrefixChain.Active sys extra} {b : Cryptix.CertiFRI.Stark.BatchBounds} {hdr : DrawPins.Header}
  {π : DrawPins.Shard},
  PrefixChain.Loaded sys extra vk outside a b (PrefixChain.world sys extra r G F) hdr π →
    FixedKey.check (Profile.capped sys) b = true →
      1 ≠ r →
        2 ≠ r →
          3 ≠ r →
            PrefixChain.decode sys extra vk outside r G (PrefixChain.x₁ sys extra vk a r G)
                (PrefixChain.x₂ sys extra vk a r G F) (PrefixChain.x₃ sys extra vk outside a r G F)
                (PrefixChain.x₄ sys extra vk outside a r G F) =
              some (PrefixChain.info sys extra vk outside a (PrefixChain.world sys extra r G F) hdr π)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Loaded.decode

/--
info: @PrefixChain.Loaded.decode₅ : ∀ {sys : System5} {extra : ℕ} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : WireHash.Table} {a : Sponge.Attempt} {F : PrefixChain.Active sys extra}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {hdr : DrawPins.Header} {π : DrawPins.Shard}
  {G : PrefixChain.Side sys extra 5},
  PrefixChain.Loaded sys extra vk outside a b (PrefixChain.world sys extra 5 G F) hdr π →
    FixedKey.check (Profile.capped sys) b = true →
      PrefixChain.parse₅ sys extra vk outside G
          [PrefixChain.x₅ sys extra vk outside a G F, PrefixChain.x₄ sys extra vk outside a 5 G F,
            PrefixChain.x₃ sys extra vk outside a 5 G F, PrefixChain.x₂ sys extra vk a 5 G F,
            PrefixChain.x₁ sys extra vk a 5 G] =
        some
          (PrefixChain.info sys extra vk outside a (PrefixChain.world sys extra 5 G F) hdr π, π.quotientCommit,
            PrefixChain.alpha sys extra vk outside a (PrefixChain.world sys extra 5 G F) π)
-/
#guard_msgs (whitespace := lax) in
#check @PrefixChain.Loaded.decode₅

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Loaded.decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Loaded.decode

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.Loaded.decode₅' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PrefixChain.Loaded.decode₅
