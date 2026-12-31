import CryptixProofs.CertiAkita.V7PcsPartPrice

/-! Exact disjoint physical opening charges for the measured output. -/

set_option pp.proofs true

/--
info: inductive Cryptix.CertiAkita.V7.PcsPart.Site : Type
number of parameters: 0
constructors:
Cryptix.CertiAkita.V7.PcsPart.Site.input : Cryptix.CertiAkita.V7.PcsPart.Site
Cryptix.CertiAkita.V7.PcsPart.Site.fri : Cryptix.CertiAkita.V7.PcsPart.Site
Cryptix.CertiAkita.V7.PcsPart.Site.tensor : Cryptix.CertiAkita.V7.PcsPart.Site
Cryptix.CertiAkita.V7.PcsPart.Site.fold : Cryptix.CertiAkita.V7.PcsPart.Site
Cryptix.CertiAkita.V7.PcsPart.Site.queries : Cryptix.CertiAkita.V7.PcsPart.Site
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsPart.Site

/--
info: def Cryptix.CertiAkita.V7.PcsPart.cause : Cryptix.CertiAkita.V7.PcsStep.Run →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Cryptix.CertiAkita.V7.PcsPart.Site :=
fun u com θ =>
  if u.InputFault com then Cryptix.CertiAkita.V7.PcsPart.Site.input
  else
    if u.FriFault com then Cryptix.CertiAkita.V7.PcsPart.Site.fri
    else
      if u.TensorMiss com θ then Cryptix.CertiAkita.V7.PcsPart.Site.tensor
      else
        if u.FoldMiss com θ then Cryptix.CertiAkita.V7.PcsPart.Site.fold else Cryptix.CertiAkita.V7.PcsPart.Site.queries
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsPart.cause

/--
info: def Cryptix.CertiAkita.V7.PcsPart.evidence : Cryptix.CertiAkita.V7.PcsStep.Run →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Cryptix.CertiAkita.V7.PcsPart.Site → Prop :=
fun u com θ x =>
  match x with
  | Cryptix.CertiAkita.V7.PcsPart.Site.input => u.InputFault com
  | Cryptix.CertiAkita.V7.PcsPart.Site.fri => ¬u.InputFault com ∧ u.FriFault com
  | Cryptix.CertiAkita.V7.PcsPart.Site.tensor => ¬u.InputFault com ∧ ¬u.FriFault com ∧ u.TensorMiss com θ
  | Cryptix.CertiAkita.V7.PcsPart.Site.fold =>
    ¬u.InputFault com ∧ ¬u.FriFault com ∧ ¬u.TensorMiss com θ ∧ u.FoldMiss com θ
  | Cryptix.CertiAkita.V7.PcsPart.Site.queries =>
    ¬u.InputFault com ∧ ¬u.FriFault com ∧ ¬u.TensorMiss com θ ∧ ¬u.FoldMiss com θ ∧ u.QueryMiss com θ
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsPart.evidence

/--
info: def Cryptix.CertiAkita.V7.PcsPart.located : Cryptix.CertiAkita.V7.PcsStep.Frame →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Cryptix.CertiAkita.V7.PcsPart.Site → Prop :=
fun f com θ c =>
  ∃ (shape : f.Shape),
    f.Restored shape ∧
      (f.actual shape).BadClaims com θ ∧
        Cryptix.CertiAkita.V7.PcsPart.cause (f.actual shape) com θ = c ∧
          Cryptix.CertiAkita.V7.PcsPart.evidence (f.actual shape) com θ c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsPart.located

/--
info: def Cryptix.CertiAkita.V7.PcsPart.part : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
            {W : Type} →
              (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                Cryptix.CertiAkita.V7.PcsPart.Site → W → Cryptix.CertiAkita.V7.PinDraw.World sys extra → Prop :=
fun sys extra b vk outside policy {W} read c w T =>
  ∃ a hdr π,
    read w = some a ∧
      Cryptix.CertiAkita.V7.PrefixPrice.accepted sys extra b vk outside a T ∧
        Cryptix.CertiAkita.V7.PrefixPrice.safe sys extra vk outside policy a T ∧
          ¬Cryptix.CertiAkita.V7.PrefixPrice.mainMiss sys extra vk outside policy a T ∧
            a.batch.preamble.headers[0]? = some hdr ∧
              a.batch.proofs[0]? = some π ∧
                Cryptix.CertiAkita.V7.PcsPart.located
                  (Cryptix.CertiAkita.V7.PcsStep.frame (Cryptix.CertiAkita.V7.Profile.capped sys) vk a
                    (Cryptix.CertiAkita.V7.PrefixPrice.physical sys extra outside T) 0 π)
                  (Cryptix.CertiAkita.V7.PrefixPrice.rows sys extra outside policy a T)
                  (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsPart.part

/--
info: def Cryptix.CertiAkita.V7.PcsPart.charge : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
            {W : Type} →
              (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                [inst : Fintype W] →
                  ℕ →
                    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
                        Cryptix.CertiAkita.V7.WireHash.Reply W →
                      Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → Cryptix.CertiAkita.V7.PcsPart.Site → ℝ :=
fun sys extra b vk outside policy {W} read [Fintype W] Q A h c =>
  Cryptix.CertiAkita.Qrom.probability (Cryptix.CertiAkita.V7.WireHash.pureInner sys extra Q A h)
    Cryptix.CertiAkita.Qrom.xor Q
    (Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy (read ∘ Cryptix.CertiAkita.Qrom.Local.output) c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsPart.charge

/--
info: def Cryptix.CertiAkita.V7.PcsPart.Limit : Cryptix.CertiAkita.V7.System5 →
  ℕ →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.PrefixPrice.Interpret → ℕ → Cryptix.CertiAkita.V7.PcsPart.Site → ℝ → Prop :=
fun sys extra b vk outside policy Q c rate =>
  ∀ (U : Type) [inst : Fintype U] (attempt : U → Option Cryptix.CertiAkita.V7.Sponge.Attempt)
    (M :
      Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
        Cryptix.CertiAkita.V7.WireHash.Reply U),
    Cryptix.CertiAkita.Qrom.probability M Cryptix.CertiAkita.Qrom.xor Q
        (Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy attempt c) ≤
      rate
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PcsPart.Limit

/--
info: @Cryptix.CertiAkita.Qrom.partition : ∀ {X Y W C : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] [inst_4 : Fintype C] (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (P : W → (X → Y) → Prop) (hit : C → W → (X → Y) → Prop),
  (∀ (w : W) (H : X → Y), P w H ↔ ∃ c, hit c w H) →
    (∀ (w : W) (H : X → Y) (c d : C), hit c w H → hit d w H → c = d) →
      Cryptix.CertiAkita.Qrom.probability A op Q P = ∑ c, Cryptix.CertiAkita.Qrom.probability A op Q (hit c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.partition

/--
info: Cryptix.CertiAkita.V7.PcsPart.classify : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (com : Cryptix.CertiAkita.V7.DrawPins.Rows) (θ : ℝ),
  u.Residual com θ → Cryptix.CertiAkita.V7.PcsPart.evidence u com θ (Cryptix.CertiAkita.V7.PcsPart.cause u com θ)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsPart.classify

/--
info: Cryptix.CertiAkita.V7.PcsPart.unique : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) (w : W) (T : Cryptix.CertiAkita.V7.PinDraw.World sys extra)
  (c d : Cryptix.CertiAkita.V7.PcsPart.Site),
  Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read c w T →
    Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read d w T → c = d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsPart.unique

/--
info: Cryptix.CertiAkita.V7.PcsPart.complete : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
    b.shards = 1 →
      ∀ (w : W) (T : Cryptix.CertiAkita.V7.PinDraw.World sys extra),
        Cryptix.CertiAkita.V7.PrefixPrice.pcsOnly sys extra b vk outside policy read w T ↔
          ∃ c, Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read c w T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsPart.complete

/--
info: Cryptix.CertiAkita.V7.PcsPart.price : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
    b.shards = 1 →
      ∀ [inst : Fintype W]
        (A :
          Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
            Cryptix.CertiAkita.V7.WireHash.Reply W)
        (Q : ℕ),
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
            (Cryptix.CertiAkita.V7.PrefixPrice.pcsOnly sys extra b vk outside policy read) =
          ∑ c,
            Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
              (Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsPart.price

/--
info: Cryptix.CertiAkita.V7.PcsPart.score : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) [inst : Fintype W] (Q : ℕ)
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
      Cryptix.CertiAkita.V7.WireHash.Reply W)
  (h : Cryptix.CertiAkita.OuterAir.Paired.Public.Hash),
  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
    b.shards = 1 →
      Cryptix.CertiAkita.V7.WireHash.pcsScore sys b vk read extra outside Q A policy h =
        ∑ c, Cryptix.CertiAkita.V7.PcsPart.charge sys extra b vk outside policy read Q A h c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsPart.score

/--
info: Cryptix.CertiAkita.V7.PcsPart.aggregate : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) (Q : ℕ),
  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
    b.shards = 1 →
      ∀ {r : ℝ} (rates : Cryptix.CertiAkita.V7.PcsPart.Site → ℝ),
        ∑ c, rates c ≤ r →
          (∀ (c : Cryptix.CertiAkita.V7.PcsPart.Site),
              Cryptix.CertiAkita.V7.PcsPart.Limit sys extra b vk outside policy Q c (rates c)) →
            Cryptix.CertiAkita.V7.PrefixPrice.PcsLimit sys extra b vk outside policy Q r
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PcsPart.aggregate

/--
info: 'Cryptix.CertiAkita.Qrom.partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.partition

/--
info: 'Cryptix.CertiAkita.V7.PcsPart.classify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsPart.classify

/--
info: 'Cryptix.CertiAkita.V7.PcsPart.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsPart.unique

/--
info: 'Cryptix.CertiAkita.V7.PcsPart.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsPart.complete

/--
info: 'Cryptix.CertiAkita.V7.PcsPart.price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsPart.price

/--
info: 'Cryptix.CertiAkita.V7.PcsPart.score' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsPart.score

/--
info: 'Cryptix.CertiAkita.V7.PcsPart.aggregate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PcsPart.aggregate
