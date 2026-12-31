import CryptixProofs.CertiAkita.V7MainResidual

/-! Physical α and ζ costs and the isolated opening claim. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.incident₄ : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          {W : Type} →
            (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
              (Cryptix.CertiAkita.V7.PrefixChain.Side sys extra 4 →
                  Cryptix.CertiAkita.V7.PrefixChain.BeforeAlpha → Cryptix.CertiFRI.P3.Fp5Model → Prop) →
                W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra b vk outside {W} attempt P w T =>
  ∃ a hdr π,
    attempt w = some a ∧
      Cryptix.CertiAkita.V7.PrefixChain.Loaded sys extra vk outside a b T hdr π ∧
        P (Cryptix.CertiAkita.Qrom.Restriction.outside (Cryptix.CertiAkita.V7.PrefixChain.embed sys extra 4) T)
          (Cryptix.CertiAkita.V7.PrefixChain.info sys extra vk outside a T hdr π)
          (Cryptix.CertiAkita.V7.PrefixChain.alpha sys extra vk outside a T π)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PrefixChain.incident₄

/--
info: def Cryptix.CertiAkita.V7.PrefixChain.incident₅ : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          {W : Type} →
            (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
              (Cryptix.CertiAkita.V7.PrefixChain.Side sys extra 5 →
                  Cryptix.CertiAkita.V7.PrefixChain.BeforeZeta → Cryptix.CertiFRI.P3.Fp5Model → Prop) →
                W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra b vk outside {W} attempt P w T =>
  ∃ a hdr π,
    attempt w = some a ∧
      Cryptix.CertiAkita.V7.PrefixChain.Loaded sys extra vk outside a b T hdr π ∧
        P (Cryptix.CertiAkita.Qrom.Restriction.outside (Cryptix.CertiAkita.V7.PrefixChain.embed sys extra 5) T)
          (Cryptix.CertiAkita.V7.PrefixChain.info sys extra vk outside a T hdr π, π.quotientCommit,
            Cryptix.CertiAkita.V7.PrefixChain.alpha sys extra vk outside a T π)
          (Cryptix.CertiAkita.V7.PrefixChain.zeta sys extra vk outside a T π)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PrefixChain.incident₅

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.fourth : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.Stark.BatchBounds →
    Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
      Cryptix.CertiAkita.V7.PrefixPrice.Tree →
        Cryptix.CertiAkita.V7.PrefixChain.BeforeAlpha → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun sys b policy tree c x =>
  Cryptix.CertiFRI.Exec.Stark.HeaderOk (Cryptix.CertiAkita.V7.Profile.capped sys) b.toBounds c.2.hdr ∧
    Cryptix.CertiAkita.V7.MainRate.alphaMiss (Cryptix.CertiAkita.V7.Profile.capped sys) (policy tree c.1)
      (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta c.2 x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PrefixPrice.fourth

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.fifth : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.Stark.BatchBounds →
    Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
      Cryptix.CertiAkita.V7.PrefixPrice.Tree →
        Cryptix.CertiAkita.V7.PrefixChain.BeforeZeta → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun sys b policy tree c x =>
  Cryptix.CertiFRI.Exec.Stark.HeaderOk (Cryptix.CertiAkita.V7.Profile.capped sys) b.toBounds c.1.2.hdr ∧
    Cryptix.CertiAkita.V7.MainRate.zetaMiss (Cryptix.CertiAkita.V7.Profile.capped sys) (policy tree c.1.1)
      (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta c.1.2 c.2.1 c.2.2 x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PrefixPrice.fifth

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.alphaMiss : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
            {W : Type} →
              (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra b vk outside policy {W} attempt =>
  Cryptix.CertiAkita.V7.PrefixChain.incident₄ sys extra b vk outside attempt fun G =>
    Cryptix.CertiAkita.V7.PrefixPrice.fourth sys b policy
      (Cryptix.CertiAkita.V7.PrefixPrice.frozen sys extra outside (Cryptix.CertiAkita.V7.PrefixChain.embed sys extra 4)
        G)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PrefixPrice.alphaMiss

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.zetaMiss : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
            {W : Type} →
              (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra b vk outside policy {W} attempt =>
  Cryptix.CertiAkita.V7.PrefixChain.incident₅ sys extra b vk outside attempt fun G =>
    Cryptix.CertiAkita.V7.PrefixPrice.fifth sys b policy
      (Cryptix.CertiAkita.V7.PrefixPrice.frozen sys extra outside (Cryptix.CertiAkita.V7.PrefixChain.embed sys extra 5)
        G)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PrefixPrice.zetaMiss

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.mainMiss : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiAkita.V7.WireHash.Table →
        Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
          Cryptix.CertiAkita.V7.Sponge.Attempt → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra vk outside policy a T =>
  have S := Cryptix.CertiAkita.V7.Profile.capped sys;
  have H := Cryptix.CertiAkita.V7.PrefixPrice.physical sys extra outside T;
  have com := Cryptix.CertiAkita.V7.PrefixPrice.rows sys extra outside policy a T;
  have θ := (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta;
  Cryptix.CertiAkita.V7.DrawPins.AlphaBad S vk a H com θ ∨ Cryptix.CertiAkita.V7.DrawPins.ZetaBad S vk a H com θ
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PrefixPrice.mainMiss

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.pcsOnly : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
            {W : Type} →
              (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra b vk outside policy {W} attempt w T =>
  ∃ a,
    attempt w = some a ∧
      Cryptix.CertiAkita.V7.PrefixPrice.accepted sys extra b vk outside a T ∧
        Cryptix.CertiAkita.V7.PrefixPrice.safe sys extra vk outside policy a T ∧
          ¬Cryptix.CertiAkita.V7.PrefixPrice.mainMiss sys extra vk outside policy a T ∧
            Cryptix.CertiAkita.V7.DrawPins.PcsBad (Cryptix.CertiAkita.V7.Profile.capped sys) vk a
              (Cryptix.CertiAkita.V7.PrefixPrice.physical sys extra outside T)
              (Cryptix.CertiAkita.V7.PrefixPrice.rows sys extra outside policy a T)
              (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PrefixPrice.pcsOnly

/--
info: def Cryptix.CertiAkita.V7.PrefixPrice.PcsLimit : Cryptix.CertiAkita.V7.System5 →
  ℕ →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.PrefixPrice.Interpret → ℕ → ℝ → Prop :=
fun sys extra b vk outside policy Q ε =>
  ∀ (U : Type) [inst : Fintype U] (read : U → Option Cryptix.CertiAkita.V7.Sponge.Attempt)
    (A :
      Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
        Cryptix.CertiAkita.V7.WireHash.Reply U),
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
        (Cryptix.CertiAkita.V7.PrefixPrice.pcsOnly sys extra b vk outside policy read) ≤
      ε
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PrefixPrice.PcsLimit

/--
info: Cryptix.CertiAkita.V7.PrefixChain.fourth_hit : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (F : Cryptix.CertiAkita.V7.PrefixChain.Active sys extra)
  (a : Cryptix.CertiAkita.V7.Sponge.Attempt) {hdr : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
    ∀ (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra 4)
      (P : Cryptix.CertiAkita.V7.PrefixChain.BeforeAlpha → Cryptix.CertiFRI.P3.Fp5Model → Prop),
      Cryptix.CertiAkita.V7.PrefixChain.Loaded sys extra vk outside a b
          (Cryptix.CertiAkita.V7.PrefixChain.world sys extra 4 G F) hdr π →
        P
            (Cryptix.CertiAkita.V7.PrefixChain.info sys extra vk outside a
              (Cryptix.CertiAkita.V7.PrefixChain.world sys extra 4 G F) hdr π)
            (Cryptix.CertiAkita.V7.PrefixChain.alpha sys extra vk outside a
              (Cryptix.CertiAkita.V7.PrefixChain.world sys extra 4 G F) π) →
          have t :=
            Cryptix.CertiAkita.Qrom.Chain.book F (Cryptix.CertiAkita.V7.PrefixChain.steps₄ sys extra vk outside a G) []
              (G (Cryptix.CertiAkita.V7.PrefixChain.seed sys extra 4));
          Cryptix.CertiAkita.V7.PrefixChain.marked P
            (Cryptix.CertiAkita.V7.PrefixChain.parse₄ sys extra vk outside G t.1) fun j => F (Sum.inr (((), t.2), j))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PrefixChain.fourth_hit

/--
info: Cryptix.CertiAkita.V7.PrefixChain.fifth_hit : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (vk : Cryptix.CertiFRI.P3.Digest64) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (F : Cryptix.CertiAkita.V7.PrefixChain.Active sys extra)
  (a : Cryptix.CertiAkita.V7.Sponge.Attempt) {hdr : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
    ∀ (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra 5)
      (P : Cryptix.CertiAkita.V7.PrefixChain.BeforeZeta → Cryptix.CertiFRI.P3.Fp5Model → Prop),
      Cryptix.CertiAkita.V7.PrefixChain.Loaded sys extra vk outside a b
          (Cryptix.CertiAkita.V7.PrefixChain.world sys extra 5 G F) hdr π →
        P
            (Cryptix.CertiAkita.V7.PrefixChain.info sys extra vk outside a
                (Cryptix.CertiAkita.V7.PrefixChain.world sys extra 5 G F) hdr π,
              π.quotientCommit,
              Cryptix.CertiAkita.V7.PrefixChain.alpha sys extra vk outside a
                (Cryptix.CertiAkita.V7.PrefixChain.world sys extra 5 G F) π)
            (Cryptix.CertiAkita.V7.PrefixChain.zeta sys extra vk outside a
              (Cryptix.CertiAkita.V7.PrefixChain.world sys extra 5 G F) π) →
          have t :=
            Cryptix.CertiAkita.Qrom.Chain.book F (Cryptix.CertiAkita.V7.PrefixChain.steps₅ sys extra vk outside a G) []
              (G (Cryptix.CertiAkita.V7.PrefixChain.seed sys extra 5));
          Cryptix.CertiAkita.V7.PrefixChain.marked P
            (Cryptix.CertiAkita.V7.PrefixChain.parse₅ sys extra vk outside G t.1) fun j => F (Sum.inr (((), t.2), j))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PrefixChain.fifth_hit

/--
info: Cryptix.CertiAkita.V7.PrefixChain.fourth_bound : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) {W : Type}
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) [inst : Fintype W]
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra) Cryptix.CertiAkita.V7.WireHash.Reply
      W)
  (Q : ℕ),
  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
    ∀ {ε : ℝ},
      0 ≤ ε →
        ∀
          (P :
            Cryptix.CertiAkita.V7.PrefixChain.Side sys extra 4 →
              Cryptix.CertiAkita.V7.PrefixChain.BeforeAlpha → Cryptix.CertiFRI.P3.Fp5Model → Prop),
          (∀ (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra 4)
              (c : Cryptix.CertiAkita.V7.PrefixChain.BeforeAlpha), Cryptix.CertiFRI.Oracle.FractionLE (P G c) ε) →
            Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                (Cryptix.CertiAkita.V7.PrefixChain.incident₄ sys extra b vk outside attempt P) ≤
              Cryptix.CertiAkita.Qrom.Chain.price Q 5 ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PrefixChain.fourth_bound

/--
info: Cryptix.CertiAkita.V7.PrefixChain.fifth_bound : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) {W : Type}
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) [inst : Fintype W]
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra) Cryptix.CertiAkita.V7.WireHash.Reply
      W)
  (Q : ℕ),
  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
    ∀ {ε : ℝ},
      0 ≤ ε →
        ∀
          (P :
            Cryptix.CertiAkita.V7.PrefixChain.Side sys extra 5 →
              Cryptix.CertiAkita.V7.PrefixChain.BeforeZeta → Cryptix.CertiFRI.P3.Fp5Model → Prop),
          (∀ (G : Cryptix.CertiAkita.V7.PrefixChain.Side sys extra 5)
              (c : Cryptix.CertiAkita.V7.PrefixChain.BeforeZeta), Cryptix.CertiFRI.Oracle.FractionLE (P G c) ε) →
            Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                (Cryptix.CertiAkita.V7.PrefixChain.incident₅ sys extra b vk outside attempt P) ≤
              Cryptix.CertiAkita.Qrom.Chain.price Q 6 ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PrefixChain.fifth_bound

/--
info: Cryptix.CertiAkita.V7.PrefixPrice.fourth_rate : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      ∀ (T : Cryptix.CertiAkita.V7.PrefixPrice.Tree) (c : Cryptix.CertiAkita.V7.PrefixChain.BeforeAlpha),
        Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.PrefixPrice.fourth sys b policy T c)
          (Cryptix.CertiAkita.V7.MainPrice.alphaRate sys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PrefixPrice.fourth_rate

/--
info: Cryptix.CertiAkita.V7.PrefixPrice.fifth_rate : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      ∀ (T : Cryptix.CertiAkita.V7.PrefixPrice.Tree) (c : Cryptix.CertiAkita.V7.PrefixChain.BeforeZeta),
        Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.PrefixPrice.fifth sys b policy T c)
          (Cryptix.CertiAkita.V7.MainPrice.zetaRate sys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PrefixPrice.fifth_rate

/--
info: Cryptix.CertiAkita.V7.PrefixPrice.charge_main : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      ∀ [inst : Fintype W]
        (A :
          Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
            Cryptix.CertiAkita.V7.WireHash.Reply W)
        (Q : ℕ),
        (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w T =>
            Cryptix.CertiAkita.V7.PrefixPrice.alphaMiss sys extra b vk outside policy attempt w T ∨
              Cryptix.CertiAkita.V7.PrefixPrice.zetaMiss sys extra b vk outside policy attempt w T) ≤
          Cryptix.CertiAkita.Qrom.Chain.price Q 5 (Cryptix.CertiAkita.V7.MainPrice.alphaRate sys) +
            Cryptix.CertiAkita.Qrom.Chain.price Q 6 (Cryptix.CertiAkita.V7.MainPrice.zetaRate sys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PrefixPrice.charge_main

/--
info: Cryptix.CertiAkita.V7.PrefixPrice.split_main : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  b.shards = 1 →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiAkita.V7.PrefixChain.cap sys b ≤ Cryptix.CertiAkita.V7.WireHash.span sys extra →
        ∀ (w : W) (T : Cryptix.CertiAkita.V7.PinDraw.World sys extra),
          Cryptix.CertiAkita.V7.PrefixPrice.unresolved sys extra b vk outside policy attempt w T →
            (Cryptix.CertiAkita.V7.PrefixPrice.alphaMiss sys extra b vk outside policy attempt w T ∨
                Cryptix.CertiAkita.V7.PrefixPrice.zetaMiss sys extra b vk outside policy attempt w T) ∨
              Cryptix.CertiAkita.V7.PrefixPrice.pcsOnly sys extra b vk outside policy attempt w T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PrefixPrice.split_main

/--
info: Cryptix.CertiAkita.V7.PrefixPrice.through_zeta : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
        Cryptix.CertiAkita.V7.PrefixChain.cap sys b ≤ Cryptix.CertiAkita.V7.WireHash.span sys extra →
          ∀ [inst : Fintype W]
            (A :
              Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
                Cryptix.CertiAkita.V7.WireHash.Reply W)
            (Q : ℕ),
            Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                (Cryptix.CertiAkita.V7.WireHash.live_missing sys extra outside b vk attempt) ≤
              Cryptix.CertiAkita.V7.MainPrice.total sys b Q +
                Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                  (Cryptix.CertiAkita.V7.PrefixPrice.pcsOnly sys extra b vk outside policy attempt)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PrefixPrice.through_zeta

/--
info: Cryptix.CertiAkita.V7.PrefixPrice.live_of_pcs : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
        Cryptix.CertiAkita.V7.PrefixChain.cap sys b ≤ Cryptix.CertiAkita.V7.WireHash.span sys extra →
          ∀ (Q N : ℕ) {r : ℝ},
            r ≤ Cryptix.CertiAkita.V7.MainPrice.remaining sys b Q N →
              Cryptix.CertiAkita.V7.PrefixPrice.PcsLimit sys extra b vk outside policy Q r →
                Cryptix.CertiAkita.V7.WireHash.LiveLimit sys extra b vk outside Q
                  (193 / 256 * Cryptix.CertiAkita.V7.WireHash.share N)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PrefixPrice.live_of_pcs

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.fourth_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PrefixChain.fourth_hit

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.fifth_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PrefixChain.fifth_hit

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.fourth_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PrefixChain.fourth_bound

/--
info: 'Cryptix.CertiAkita.V7.PrefixChain.fifth_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PrefixChain.fifth_bound

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.fourth_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PrefixPrice.fourth_rate

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.fifth_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PrefixPrice.fifth_rate

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.charge_main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PrefixPrice.charge_main

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.split_main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PrefixPrice.split_main

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.through_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PrefixPrice.through_zeta

/--
info: 'Cryptix.CertiAkita.V7.PrefixPrice.live_of_pcs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PrefixPrice.live_of_pcs
