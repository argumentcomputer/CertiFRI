import CryptixProofs.CertiAkita.V7MainRateSampled

/-! Guards for pre-draw contexts, row locality, the two exact rates and sampled transitions. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.MainRate.ofShard : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.WireHash.Table →
        ℕ →
          Cryptix.CertiAkita.V7.DrawPins.Header →
            Cryptix.CertiAkita.V7.DrawPins.Shard → Cryptix.CertiAkita.V7.MainRate.Context :=
fun sys vk a H i hdr π =>
  { hdr := hdr, z := Cryptix.CertiAkita.V7.DrawPins.first sys vk a H,
    beta := Cryptix.CertiAkita.V7.DrawPins.second sys vk a H, gamma := Cryptix.CertiAkita.V7.DrawPins.third sys vk a H,
    pins := a.pinned.getD i #[], stage2 := π.stage2Commit, accs := π.intermediateAccumulators }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.MainRate.ofShard

/--
info: def Cryptix.CertiAkita.V7.MainRate.failure : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.DrawPins.Rows →
    ℝ → Cryptix.CertiAkita.V7.MainRate.Context → Cryptix.CertiFRI.P3.Digest64 → Prop :=
fun sys com θ c quot =>
  Cryptix.CertiFRI.Exec.Stark.ConstraintFailJW Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys
    (Cryptix.CertiFRI.Exec.Stark.PinOk sys c.z.toModel
      (Cryptix.CertiFRI.Exec.Stark.pinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel c.pins))
    θ com c.hdr.active c.hdr.logDegrees c.hdr.stage1Commit c.stage2 quot c.beta.toModel c.gamma.toModel
    (Cryptix.CertiFRI.Stark.claimsAccumulator c.beta c.gamma c.hdr.claims).2.toModel
    (Array.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel c.accs)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.MainRate.failure

/--
info: def Cryptix.CertiAkita.V7.MainRate.folded : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.DrawPins.Rows →
    ℝ → Cryptix.CertiAkita.V7.MainRate.Context → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun sys com θ c quot α =>
  Cryptix.CertiFRI.Exec.Stark.AlphaFailJW Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys
    (Cryptix.CertiFRI.Exec.Stark.PinOk sys c.z.toModel
      (Cryptix.CertiFRI.Exec.Stark.pinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel c.pins))
    θ com c.hdr.active c.hdr.logDegrees c.hdr.stage1Commit c.stage2 quot c.beta.toModel c.gamma.toModel
    (Cryptix.CertiFRI.Stark.claimsAccumulator c.beta c.gamma c.hdr.claims).2.toModel
    (Array.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel c.accs) α
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.MainRate.folded

/--
info: def Cryptix.CertiAkita.V7.MainRate.checked : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.DrawPins.Rows →
    ℝ →
      Cryptix.CertiAkita.V7.MainRate.Context →
        Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun sys com θ c quot α ζ =>
  Cryptix.CertiFRI.Exec.Stark.ZetaFailJW Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys
      (Cryptix.CertiFRI.Exec.Stark.PinOk sys c.z.toModel
        (Cryptix.CertiFRI.Exec.Stark.pinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel c.pins))
      θ com c.hdr.active c.hdr.logDegrees c.hdr.stage1Commit c.stage2 quot c.beta.toModel c.gamma.toModel
      (Cryptix.CertiFRI.Stark.claimsAccumulator c.beta c.gamma c.hdr.claims).2.toModel
      (Array.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel c.accs) α ζ ∧
    Cryptix.CertiFRI.Exec.Stark.OffCosets Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys c.hdr.active
      c.hdr.logDegrees ζ
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.MainRate.checked

/--
info: def Cryptix.CertiAkita.V7.MainRate.alphaMiss : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.DrawPins.Rows →
    ℝ → Cryptix.CertiAkita.V7.MainRate.Context → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun sys com θ c α =>
  Cryptix.CertiAkita.V7.MainRate.failure sys com θ c c.stage2 ∧
    ¬Cryptix.CertiAkita.V7.MainRate.folded sys com θ c c.stage2 α
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.MainRate.alphaMiss

/--
info: def Cryptix.CertiAkita.V7.MainRate.zetaMiss : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.DrawPins.Rows →
    ℝ →
      Cryptix.CertiAkita.V7.MainRate.Context →
        Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun sys com θ c quot α ζ =>
  Cryptix.CertiAkita.V7.MainRate.folded sys com θ c quot α ∧
    ¬Cryptix.CertiAkita.V7.MainRate.checked sys com θ c quot α ζ
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.MainRate.zetaMiss

/--
info: def Cryptix.CertiAkita.V7.MainRate.alphaRate : Cryptix.CertiAkita.V7.System5 → ℝ :=
fun sys =>
  ↑(10 * (Cryptix.CertiFRI.Exec.Stark.constraintBound (Cryptix.CertiAkita.V7.Profile.capped sys) 5 - 1)) /
    ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.MainRate.alphaRate

/--
info: def Cryptix.CertiAkita.V7.MainRate.zetaRate : Cryptix.CertiAkita.V7.System5 → ℝ :=
fun sys =>
  ↑(10 * Cryptix.CertiFRI.Exec.Stark.zetaBound (Cryptix.CertiAkita.V7.Profile.capped sys) +
        Cryptix.CertiFRI.Exec.Stark.cosetBound (Cryptix.CertiAkita.V7.Profile.capped sys)) /
    ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.MainRate.zetaRate

/--
info: @Cryptix.CertiAkita.V7.MainRate.failure_congr : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com com' : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {c : Cryptix.CertiAkita.V7.MainRate.Context}
  {q q' : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.MainRate.SameRows sys c com com' →
    (Cryptix.CertiAkita.V7.MainRate.failure sys com θ c q ↔ Cryptix.CertiAkita.V7.MainRate.failure sys com' θ c q')
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.failure_congr

/--
info: @Cryptix.CertiAkita.V7.MainRate.folded_congr : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com com' : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {c : Cryptix.CertiAkita.V7.MainRate.Context}
  {q q' : Cryptix.CertiFRI.P3.Digest64} {α : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.V7.MainRate.SameRows sys c com com' →
    (Cryptix.CertiAkita.V7.MainRate.folded sys com θ c q α ↔ Cryptix.CertiAkita.V7.MainRate.folded sys com' θ c q' α)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.folded_congr

/--
info: @Cryptix.CertiAkita.V7.MainRate.alpha_at : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {c : Cryptix.CertiAkita.V7.MainRate.Context}
  {α : Cryptix.CertiFRI.P3.Fp5Model} (q : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.MainRate.alphaMiss sys com θ c α ↔
    Cryptix.CertiAkita.V7.MainRate.failure sys com θ c q ∧ ¬Cryptix.CertiAkita.V7.MainRate.folded sys com θ c q α
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.alpha_at

/--
info: @Cryptix.CertiAkita.V7.MainRate.alpha_congr : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com com' : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {c : Cryptix.CertiAkita.V7.MainRate.Context}
  {α : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.V7.MainRate.SameRows sys c com com' →
    (Cryptix.CertiAkita.V7.MainRate.alphaMiss sys com θ c α ↔ Cryptix.CertiAkita.V7.MainRate.alphaMiss sys com' θ c α)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.alpha_congr

/--
info: @Cryptix.CertiAkita.V7.MainRate.checked_congr : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com com' : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {c : Cryptix.CertiAkita.V7.MainRate.Context}
  {q : Cryptix.CertiFRI.P3.Digest64} {α ζ : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.V7.MainRate.SameRows sys c com com' →
    com q = com' q →
      (Cryptix.CertiAkita.V7.MainRate.checked sys com θ c q α ζ ↔
        Cryptix.CertiAkita.V7.MainRate.checked sys com' θ c q α ζ)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.checked_congr

/--
info: @Cryptix.CertiAkita.V7.MainRate.zeta_congr : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com com' : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {c : Cryptix.CertiAkita.V7.MainRate.Context}
  {q : Cryptix.CertiFRI.P3.Digest64} {α ζ : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.V7.MainRate.SameRows sys c com com' →
    com q = com' q →
      (Cryptix.CertiAkita.V7.MainRate.zetaMiss sys com θ c q α ζ ↔
        Cryptix.CertiAkita.V7.MainRate.zetaMiss sys com' θ c q α ζ)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.zeta_congr

/--
info: @Cryptix.CertiAkita.V7.MainRate.alpha_iff : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {α : Cryptix.CertiFRI.P3.Fp5Model}
  {vk : Cryptix.CertiFRI.P3.Digest64} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {H : Cryptix.CertiAkita.V7.WireHash.Table} {i : ℕ} {hdr : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  hdr.active = π.active →
    hdr.stage1Commit = π.stage1Commit →
      hdr.logDegrees = π.logDegrees →
        (Cryptix.CertiAkita.V7.MainRate.alphaMiss sys com θ (Cryptix.CertiAkita.V7.MainRate.ofShard sys vk a H i hdr π)
            α ↔
          Cryptix.CertiAkita.V7.DrawPins.Failure sys com θ a i hdr π (Cryptix.CertiAkita.V7.DrawPins.first sys vk a H)
              (Cryptix.CertiAkita.V7.DrawPins.second sys vk a H) (Cryptix.CertiAkita.V7.DrawPins.third sys vk a H) ∧
            ¬Cryptix.CertiAkita.V7.DrawPins.Alpha sys vk a H com θ i hdr π α)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.alpha_iff

/--
info: @Cryptix.CertiAkita.V7.MainRate.zeta_iff : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {α ζ : Cryptix.CertiFRI.P3.Fp5Model}
  {vk : Cryptix.CertiFRI.P3.Digest64} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {H : Cryptix.CertiAkita.V7.WireHash.Table} {i : ℕ} {hdr : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  hdr.active = π.active →
    hdr.stage1Commit = π.stage1Commit →
      hdr.logDegrees = π.logDegrees →
        (Cryptix.CertiAkita.V7.MainRate.zetaMiss sys com θ (Cryptix.CertiAkita.V7.MainRate.ofShard sys vk a H i hdr π)
            π.quotientCommit α ζ ↔
          Cryptix.CertiAkita.V7.DrawPins.Alpha sys vk a H com θ i hdr π α ∧
            ¬Cryptix.CertiAkita.V7.DrawPins.Zeta sys vk a H com θ i hdr π α ζ)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.zeta_iff

/--
info: Cryptix.CertiAkita.V7.MainRate.alpha_nonneg : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  0 ≤ Cryptix.CertiAkita.V7.MainRate.alphaRate sys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.alpha_nonneg

/--
info: Cryptix.CertiAkita.V7.MainRate.zeta_nonneg : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  0 ≤ Cryptix.CertiAkita.V7.MainRate.zetaRate sys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.zeta_nonneg

/--
info: Cryptix.CertiAkita.V7.MainRate.pinned : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (ε : ℝ),
  have e :=
    Cryptix.CertiFRI.Exec.Stark.roundErrP Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
      (Cryptix.CertiAkita.V7.Profile.capped sys) b.toBounds 10 ε;
  Cryptix.CertiAkita.V7.MainRate.alphaRate sys = e 3 ∧ Cryptix.CertiAkita.V7.MainRate.zetaRate sys = e 4
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.pinned

/--
info: @Cryptix.CertiAkita.V7.MainRate.rates : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds},
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.MainRate.alphaRate sys ≤ Cryptix.CertiAkita.V7.allowance ∧
      Cryptix.CertiAkita.V7.MainRate.zetaRate sys ≤ Cryptix.CertiAkita.V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.rates

/--
info: @Cryptix.CertiAkita.V7.MainRate.alpha_rate : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {com : Cryptix.CertiAkita.V7.DrawPins.Rows}
  {c : Cryptix.CertiAkita.V7.MainRate.Context},
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiFRI.Exec.Stark.HeaderOk (Cryptix.CertiAkita.V7.Profile.capped sys) b.toBounds c.hdr →
        Cryptix.CertiFRI.Oracle.FractionLE
          (Cryptix.CertiAkita.V7.MainRate.alphaMiss (Cryptix.CertiAkita.V7.Profile.capped sys) com
            (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta c)
          (Cryptix.CertiAkita.V7.MainRate.alphaRate sys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.alpha_rate

/--
info: @Cryptix.CertiAkita.V7.MainRate.zeta_rate : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {com : Cryptix.CertiAkita.V7.DrawPins.Rows}
  {c : Cryptix.CertiAkita.V7.MainRate.Context} {q : Cryptix.CertiFRI.P3.Digest64} {α : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiFRI.Exec.Stark.HeaderOk (Cryptix.CertiAkita.V7.Profile.capped sys) b.toBounds c.hdr →
        Cryptix.CertiFRI.Oracle.FractionLE
          (Cryptix.CertiAkita.V7.MainRate.zetaMiss (Cryptix.CertiAkita.V7.Profile.capped sys) com
            (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta c q α)
          (Cryptix.CertiAkita.V7.MainRate.zetaRate sys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.zeta_rate

/--
info: @Cryptix.CertiAkita.V7.MainRate.header : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table} {i : ℕ}
  {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.Profile.covered sys b a = true →
    Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
      a.batch.preamble.headers[i]? = some hdr →
        a.batch.proofs[i]? = some π →
          Cryptix.CertiFRI.Exec.Stark.HeaderOk (Cryptix.CertiAkita.V7.Profile.capped sys) b.toBounds hdr
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.header

/--
info: @Cryptix.CertiAkita.V7.MainRate.sampled_alpha : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {i : ℕ} {hdr : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiAkita.V7.Profile.covered sys b a = true →
        Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
          a.batch.preamble.headers[i]? = some hdr →
            a.batch.proofs[i]? = some π →
              have s := Cryptix.CertiAkita.V7.Profile.capped sys;
              have θ := (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta;
              Cryptix.CertiFRI.Oracle.FractionLE
                (fun α =>
                  Cryptix.CertiAkita.V7.DrawPins.Failure s com θ a i hdr π
                      (Cryptix.CertiAkita.V7.DrawPins.first s vk a H) (Cryptix.CertiAkita.V7.DrawPins.second s vk a H)
                      (Cryptix.CertiAkita.V7.DrawPins.third s vk a H) ∧
                    ¬Cryptix.CertiAkita.V7.DrawPins.Alpha s vk a H com θ i hdr π α)
                (Cryptix.CertiAkita.V7.MainRate.alphaRate sys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.sampled_alpha

/--
info: @Cryptix.CertiAkita.V7.MainRate.sampled_zeta : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {i : ℕ} {hdr : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiAkita.V7.Profile.covered sys b a = true →
        Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
          a.batch.preamble.headers[i]? = some hdr →
            a.batch.proofs[i]? = some π →
              ∀ (α : Cryptix.CertiFRI.P3.Fp5Model),
                have s := Cryptix.CertiAkita.V7.Profile.capped sys;
                have θ := (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta;
                Cryptix.CertiFRI.Oracle.FractionLE
                  (fun ζ =>
                    Cryptix.CertiAkita.V7.DrawPins.Alpha s vk a H com θ i hdr π α ∧
                      ¬Cryptix.CertiAkita.V7.DrawPins.Zeta s vk a H com θ i hdr π α ζ)
                  (Cryptix.CertiAkita.V7.MainRate.zetaRate sys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.sampled_zeta

/--
info: @Cryptix.CertiAkita.V7.MainRate.at_zero : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {hdr : Cryptix.CertiAkita.V7.DrawPins.Header} {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.covered sys b a = true →
      Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
        a.batch.preamble.headers[0]? = some hdr →
          a.batch.proofs[0]? = some π →
            ∀ {P : ℕ → Cryptix.CertiAkita.V7.DrawPins.Header → Cryptix.CertiAkita.V7.DrawPins.Shard → Prop},
              Cryptix.CertiAkita.V7.DrawPins.AtShard (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H P ↔ P 0 hdr π
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.at_zero

/--
info: @Cryptix.CertiAkita.V7.MainRate.alpha_bad_iff : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {hdr : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.covered sys b a = true →
      Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
        a.batch.preamble.headers[0]? = some hdr →
          a.batch.proofs[0]? = some π →
            ∀ {θ : ℝ},
              have s := Cryptix.CertiAkita.V7.Profile.capped sys;
              Cryptix.CertiAkita.V7.DrawPins.AlphaBad s vk a H com θ ↔
                Cryptix.CertiAkita.V7.MainRate.alphaMiss s com θ
                  (Cryptix.CertiAkita.V7.MainRate.ofShard s vk a H 0 hdr π)
                  (Cryptix.CertiAkita.V7.DrawPins.main s vk a H 0 π).alpha.toModel
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.alpha_bad_iff

/--
info: @Cryptix.CertiAkita.V7.MainRate.zeta_bad_iff : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {hdr : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.covered sys b a = true →
      Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
        a.batch.preamble.headers[0]? = some hdr →
          a.batch.proofs[0]? = some π →
            ∀ {θ : ℝ},
              have s := Cryptix.CertiAkita.V7.Profile.capped sys;
              have draws := Cryptix.CertiAkita.V7.DrawPins.main s vk a H 0 π;
              Cryptix.CertiAkita.V7.DrawPins.ZetaBad s vk a H com θ ↔
                Cryptix.CertiAkita.V7.MainRate.zetaMiss s com θ
                  (Cryptix.CertiAkita.V7.MainRate.ofShard s vk a H 0 hdr π) π.quotientCommit draws.alpha.toModel
                  draws.zeta.toModel
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.MainRate.zeta_bad_iff

/--
info: 'Cryptix.CertiAkita.V7.MainRate.failure_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.failure_congr

/--
info: 'Cryptix.CertiAkita.V7.MainRate.folded_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.folded_congr

/--
info: 'Cryptix.CertiAkita.V7.MainRate.alpha_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.alpha_at

/--
info: 'Cryptix.CertiAkita.V7.MainRate.alpha_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.alpha_congr

/--
info: 'Cryptix.CertiAkita.V7.MainRate.checked_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.checked_congr

/--
info: 'Cryptix.CertiAkita.V7.MainRate.zeta_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.zeta_congr

/--
info: 'Cryptix.CertiAkita.V7.MainRate.alpha_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.alpha_iff

/--
info: 'Cryptix.CertiAkita.V7.MainRate.zeta_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.zeta_iff

/--
info: 'Cryptix.CertiAkita.V7.MainRate.alpha_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.alpha_nonneg

/--
info: 'Cryptix.CertiAkita.V7.MainRate.zeta_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.zeta_nonneg

/--
info: 'Cryptix.CertiAkita.V7.MainRate.pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.pinned

/--
info: 'Cryptix.CertiAkita.V7.MainRate.rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.rates

/--
info: 'Cryptix.CertiAkita.V7.MainRate.alpha_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.alpha_rate

/--
info: 'Cryptix.CertiAkita.V7.MainRate.zeta_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.zeta_rate

/--
info: 'Cryptix.CertiAkita.V7.MainRate.header' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.header

/--
info: 'Cryptix.CertiAkita.V7.MainRate.sampled_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.sampled_alpha

/--
info: 'Cryptix.CertiAkita.V7.MainRate.sampled_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.sampled_zeta

/--
info: 'Cryptix.CertiAkita.V7.MainRate.at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.at_zero

/--
info: 'Cryptix.CertiAkita.V7.MainRate.alpha_bad_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.alpha_bad_iff

/--
info: 'Cryptix.CertiAkita.V7.MainRate.zeta_bad_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.MainRate.zeta_bad_iff
