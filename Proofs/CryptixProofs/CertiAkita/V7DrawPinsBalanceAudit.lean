import CryptixProofs.CertiAkita.V7DrawPinsBalanceRounds
import CryptixProofs.CertiAkita.V7DrawPinsBalanceRates
import CryptixProofs.CertiAkita.V7DrawPinsBalanceResidual

/-! Pinning, lookup uniqueness and the physical batch’s remaining challenge obligations. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.V7.DrawPins.values : Cryptix.CertiAkita.V7.Sponge.Attempt →
  ℕ → ℕ × ℕ → ℕ → Cryptix.CertiFRI.P3.Fp5Model :=
fun a => Cryptix.CertiFRI.Exec.Stark.batchPinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel a.pinned
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.values

/--
info: def Cryptix.CertiAkita.V7.DrawPins.Safe : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.DrawPins.Rows →
    ℝ →
      Cryptix.CertiAkita.V7.Sponge.Attempt →
        Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun sys com θ a z β γ =>
  Cryptix.CertiFRI.Exec.Stark.PinnedDoomed Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys com θ a.batch.preamble
    (Cryptix.CertiAkita.V7.DrawPins.values a) [z, β, γ]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.Safe

/--
info: def Cryptix.CertiAkita.V7.DrawPins.Selected : (sys : Cryptix.CertiAkita.V7.System5) →
  Cryptix.CertiAkita.V7.DrawPins.Rows →
    ℝ →
      Cryptix.CertiAkita.V7.Sponge.Attempt →
        Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiAkita.V7.DrawPins.Choice sys → Prop :=
fun sys com θ a z w =>
  Cryptix.CertiFRI.Exec.Stark.SelInBall1 Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys com θ a.batch.preamble w ∧
    Cryptix.CertiFRI.Exec.Stark.SelPinned sys a.batch.preamble z (Cryptix.CertiAkita.V7.DrawPins.values a) w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.Selected

/--
info: @[reducible] def Cryptix.CertiAkita.V7.DrawPins.items : (sys : Cryptix.CertiAkita.V7.System5) →
  Cryptix.CertiAkita.V7.Sponge.Attempt →
    Cryptix.CertiAkita.V7.DrawPins.Choice sys →
      List (Cryptix.CertiFRI.P3.Fp5Model × List Cryptix.CertiFRI.P3.Fp5Model) :=
fun sys a w =>
  Cryptix.CertiFRI.Exec.Stark.batchItemsJ Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys a.batch.preamble w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.items

/--
info: def Cryptix.CertiAkita.V7.DrawPins.first : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt → Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun sys vk a H =>
  have f := Cryptix.CertiAkita.V7.WireHash.transcriptPart H;
  (Cryptix.CertiAkita.V7Duplex.zDraw (Cryptix.CertiAkita.V7.Physical.challenger f)
      (Cryptix.CertiAkita.V7.Physical.start f sys vk) sys a).1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.first

/--
info: def Cryptix.CertiAkita.V7.DrawPins.second : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt → Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun sys vk a H =>
  have f := Cryptix.CertiAkita.V7.WireHash.transcriptPart H;
  (Cryptix.CertiAkita.V7Duplex.shared (Cryptix.CertiAkita.V7.Physical.challenger f)
      (Cryptix.CertiAkita.V7.Physical.start f sys vk) sys a).1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.second

/--
info: def Cryptix.CertiAkita.V7.DrawPins.third : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt → Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun sys vk a H =>
  have f := Cryptix.CertiAkita.V7.WireHash.transcriptPart H;
  (Cryptix.CertiAkita.V7Duplex.shared (Cryptix.CertiAkita.V7.Physical.challenger f)
        (Cryptix.CertiAkita.V7.Physical.start f sys vk) sys a).2.1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.third

/--
info: def Cryptix.CertiAkita.V7.DrawPins.ActualSafe : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun sys vk a H com θ =>
  Cryptix.CertiAkita.V7.DrawPins.Safe sys com θ a (Cryptix.CertiAkita.V7.DrawPins.first sys vk a H).toModel
    (Cryptix.CertiAkita.V7.DrawPins.second sys vk a H).toModel (Cryptix.CertiAkita.V7.DrawPins.third sys vk a H).toModel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.ActualSafe

/--
info: def Cryptix.CertiAkita.V7.DrawPins.Checks : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.Sponge.Attempt →
    Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.GoldilocksExt5 → Prop :=
fun sys a β γ =>
  have acc :=
    Cryptix.CertiFRI.Stark.messagesAccumulator β γ
      (List.map (fun m => (m.args, m.multiplicity)) a.batch.preamble.messages.toList);
  a.batch.preamble.headers.size = a.batch.proofs.size ∧
    Cryptix.CertiFRI.Stark.pinsOk sys a.batch.preamble a.pinned = true ∧
      (∀ (i : ℕ) (hdr : Cryptix.CertiAkita.V7.DrawPins.Header) (π : Cryptix.CertiAkita.V7.DrawPins.Shard),
          a.batch.preamble.headers[i]? = some hdr →
            a.batch.proofs[i]? = some π →
              Cryptix.CertiFRI.Stark.shapeOk sys π = true ∧
                hdr.active = π.active ∧
                  hdr.stage1Commit = π.stage1Commit ∧
                    hdr.logDegrees = π.logDegrees ∧
                      (Cryptix.CertiFRI.Stark.claimsAccumulator β γ hdr.claims).1 = true) ∧
        acc.1 = true ∧
          (Array.foldl (fun total proof => total + Cryptix.CertiFRI.Stark.residual proof) acc.2 a.batch.proofs == 0) =
            true
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.Checks

/--
info: @[reducible] def Cryptix.CertiAkita.V7.DrawPins.Tuple : Cryptix.CertiAkita.V7.System5 → ℕ × ℕ → Type :=
fun sys p =>
  Fin (Cryptix.CertiFRI.Exec.Stark.w12 (sys.circuits.getD p.1 default)) → Polynomial Cryptix.CertiFRI.P3.Fp5Model
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.Tuple

/--
info: def Cryptix.CertiAkita.V7.DrawPins.FitsPair : (sys : Cryptix.CertiAkita.V7.System5) →
  Cryptix.CertiAkita.V7.DrawPins.Rows →
    ℝ →
      Cryptix.CertiAkita.V7.Sponge.Attempt →
        ℕ →
          Cryptix.CertiAkita.V7.DrawPins.Header →
            Cryptix.CertiAkita.V7.DrawPins.Shard →
              Cryptix.CertiFRI.P3.GoldilocksExt5 →
                Cryptix.CertiFRI.P3.GoldilocksExt5 →
                  Cryptix.CertiFRI.P3.GoldilocksExt5 →
                    (p : ℕ × ℕ) → Cryptix.CertiAkita.V7.DrawPins.Tuple sys p → Prop :=
fun sys com θ a i hdr π z β γ p v =>
  Cryptix.CertiFRI.Exec.Stark.InBall Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys com π.active π.logDegrees
      hdr.stage1Commit π.stage2Commit π.quotientCommit θ p v ∧
    Cryptix.CertiFRI.Exec.Stark.PinOk sys z.toModel
        (Cryptix.CertiFRI.Exec.Stark.pinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel (a.pinned.getD i #[])) p
        (Cryptix.CertiFRI.Exec.Stark.tupleAt v) ∧
      ¬Cryptix.CertiFRI.Exec.Stark.CircCFail Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys π.logDegrees β.toModel
          γ.toModel (Cryptix.CertiFRI.Stark.claimsAccumulator β γ hdr.claims).2.toModel
          (Array.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel π.intermediateAccumulators) p
          (Cryptix.CertiFRI.Exec.Stark.colsOfTuple (sys.circuits.getD p.1 default)
            (Cryptix.CertiFRI.Exec.Stark.qwOf Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
              (sys.circuits.getD p.1 default))
            v)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.FitsPair

/--
info: def Cryptix.CertiAkita.V7.DrawPins.Failure : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiAkita.V7.DrawPins.Rows →
    ℝ →
      Cryptix.CertiAkita.V7.Sponge.Attempt →
        ℕ →
          Cryptix.CertiAkita.V7.DrawPins.Header →
            Cryptix.CertiAkita.V7.DrawPins.Shard →
              Cryptix.CertiFRI.P3.GoldilocksExt5 →
                Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.GoldilocksExt5 → Prop :=
fun sys com θ a i hdr π z β γ =>
  Cryptix.CertiFRI.Exec.Stark.ConstraintFailJW Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys
    (Cryptix.CertiFRI.Exec.Stark.PinOk sys z.toModel
      (Cryptix.CertiFRI.Exec.Stark.pinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel (a.pinned.getD i #[])))
    θ com π.active π.logDegrees π.stage1Commit π.stage2Commit π.quotientCommit β.toModel γ.toModel
    (Cryptix.CertiFRI.Stark.claimsAccumulator β γ hdr.claims).2.toModel
    (Array.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel π.intermediateAccumulators)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.Failure

/--
info: def Cryptix.CertiAkita.V7.DrawPins.LocalTuples : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun sys vk a H com θ =>
  ∀ (i : ℕ) (hdr : Cryptix.CertiAkita.V7.DrawPins.Header) (π : Cryptix.CertiAkita.V7.DrawPins.Shard),
    a.batch.preamble.headers[i]? = some hdr →
      a.batch.proofs[i]? = some π →
        ∀ p ∈ (Cryptix.CertiFRI.Stark.activeIndices π.active).zipIdx,
          ∃ v,
            Cryptix.CertiAkita.V7.DrawPins.FitsPair sys com θ a i hdr π
              (Cryptix.CertiAkita.V7.DrawPins.first sys vk a H) (Cryptix.CertiAkita.V7.DrawPins.second sys vk a H)
              (Cryptix.CertiAkita.V7.DrawPins.third sys vk a H) p v
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.LocalTuples

/--
info: def Cryptix.CertiAkita.V7.DrawPins.main : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.WireHash.Table →
        ℕ →
          Cryptix.CertiAkita.V7.DrawPins.Shard →
            Cryptix.CertiFRI.Stark.Challenges Cryptix.CertiAkita.V7.Physical.State Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun sys vk a H i π =>
  have T := Cryptix.CertiAkita.V7.WireHash.transcriptPart H;
  have ch := Cryptix.CertiAkita.V7.Physical.challenger T;
  have shared := Cryptix.CertiAkita.V7Duplex.shared ch (Cryptix.CertiAkita.V7.Physical.start T sys vk) sys a;
  Cryptix.CertiFRI.Stark.mainChallenges ch (ch.observe shared.2.2 (Cryptix.CertiFRI.Stark.observeNat i)) π
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.main

/--
info: def Cryptix.CertiAkita.V7.DrawPins.AtShard : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.WireHash.Table →
        (ℕ → Cryptix.CertiAkita.V7.DrawPins.Header → Cryptix.CertiAkita.V7.DrawPins.Shard → Prop) → Prop :=
fun sys vk a H P =>
  ∃ i hdr π,
    a.batch.preamble.headers[i]? = some hdr ∧
      a.batch.proofs[i]? = some π ∧
        Cryptix.CertiFRI.Stark.shapeOk sys π = true ∧
          hdr.active = π.active ∧
            hdr.stage1Commit = π.stage1Commit ∧
              hdr.logDegrees = π.logDegrees ∧
                (Cryptix.CertiFRI.Stark.claimsAccumulator (Cryptix.CertiAkita.V7.DrawPins.second sys vk a H)
                        (Cryptix.CertiAkita.V7.DrawPins.third sys vk a H) hdr.claims).1 =
                    true ∧
                  P i hdr π
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.AtShard

/--
info: def Cryptix.CertiAkita.V7.DrawPins.Alpha : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.WireHash.Table →
        Cryptix.CertiAkita.V7.DrawPins.Rows →
          ℝ →
            ℕ →
              Cryptix.CertiAkita.V7.DrawPins.Header →
                Cryptix.CertiAkita.V7.DrawPins.Shard → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun sys vk a H com θ i hdr π α =>
  have z := Cryptix.CertiAkita.V7.DrawPins.first sys vk a H;
  have β := Cryptix.CertiAkita.V7.DrawPins.second sys vk a H;
  have γ := Cryptix.CertiAkita.V7.DrawPins.third sys vk a H;
  Cryptix.CertiFRI.Exec.Stark.AlphaFailJW Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys
    (Cryptix.CertiFRI.Exec.Stark.PinOk sys z.toModel
      (Cryptix.CertiFRI.Exec.Stark.pinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel (a.pinned.getD i #[])))
    θ com π.active π.logDegrees π.stage1Commit π.stage2Commit π.quotientCommit β.toModel γ.toModel
    (Cryptix.CertiFRI.Stark.claimsAccumulator β γ hdr.claims).2.toModel
    (Array.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel π.intermediateAccumulators) α
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.Alpha

/--
info: def Cryptix.CertiAkita.V7.DrawPins.Zeta : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.WireHash.Table →
        Cryptix.CertiAkita.V7.DrawPins.Rows →
          ℝ →
            ℕ →
              Cryptix.CertiAkita.V7.DrawPins.Header →
                Cryptix.CertiAkita.V7.DrawPins.Shard →
                  Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun sys vk a H com θ i hdr π α ζ =>
  have z := Cryptix.CertiAkita.V7.DrawPins.first sys vk a H;
  have β := Cryptix.CertiAkita.V7.DrawPins.second sys vk a H;
  have γ := Cryptix.CertiAkita.V7.DrawPins.third sys vk a H;
  Cryptix.CertiFRI.Exec.Stark.ZetaFailJW Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys
      (Cryptix.CertiFRI.Exec.Stark.PinOk sys z.toModel
        (Cryptix.CertiFRI.Exec.Stark.pinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel (a.pinned.getD i #[])))
      θ com π.active π.logDegrees π.stage1Commit π.stage2Commit π.quotientCommit β.toModel γ.toModel
      (Cryptix.CertiFRI.Stark.claimsAccumulator β γ hdr.claims).2.toModel
      (Array.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel π.intermediateAccumulators) α ζ ∧
    Cryptix.CertiFRI.Exec.Stark.OffCosets Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys π.active π.logDegrees ζ
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.Zeta

/--
info: def Cryptix.CertiAkita.V7.DrawPins.AlphaBad : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun sys vk a H com θ =>
  Cryptix.CertiAkita.V7.DrawPins.AtShard sys vk a H fun i hdr π =>
    Cryptix.CertiAkita.V7.DrawPins.Failure sys com θ a i hdr π (Cryptix.CertiAkita.V7.DrawPins.first sys vk a H)
        (Cryptix.CertiAkita.V7.DrawPins.second sys vk a H) (Cryptix.CertiAkita.V7.DrawPins.third sys vk a H) ∧
      ¬Cryptix.CertiAkita.V7.DrawPins.Alpha sys vk a H com θ i hdr π
          (Cryptix.CertiAkita.V7.DrawPins.main sys vk a H i π).alpha.toModel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.AlphaBad

/--
info: def Cryptix.CertiAkita.V7.DrawPins.ZetaBad : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun sys vk a H com θ =>
  Cryptix.CertiAkita.V7.DrawPins.AtShard sys vk a H fun i hdr π =>
    have ch := Cryptix.CertiAkita.V7.DrawPins.main sys vk a H i π;
    Cryptix.CertiAkita.V7.DrawPins.Alpha sys vk a H com θ i hdr π ch.alpha.toModel ∧
      ¬Cryptix.CertiAkita.V7.DrawPins.Zeta sys vk a H com θ i hdr π ch.alpha.toModel ch.zeta.toModel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.ZetaBad

/--
info: def Cryptix.CertiAkita.V7.DrawPins.PcsBad : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7.Sponge.Attempt →
      Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → Prop :=
fun sys vk a H com θ =>
  Cryptix.CertiAkita.V7.DrawPins.AtShard sys vk a H fun i x π =>
    Cryptix.CertiFRI.Exec.Stark.PinnedClaimsFail Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys θ com π
      (Cryptix.CertiAkita.V7.DrawPins.main sys vk a H i π).zeta (Cryptix.CertiAkita.V7.DrawPins.first sys vk a H)
      (a.pinned.getD i #[])
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.DrawPins.PcsBad

/--
info: @Cryptix.CertiAkita.V7.DrawPins.safe_iff : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {z β γ : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.V7.DrawPins.Safe sys com θ a z β γ ↔
    ¬Cryptix.CertiFRI.Exec.Stark.PinFailBatch Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys com θ a.batch.preamble
          z ∧
      ¬Cryptix.CertiFRI.Exec.Stark.PinBetaFail Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys com θ a.batch.preamble
            z (Cryptix.CertiAkita.V7.DrawPins.values a) β ∧
        ¬Cryptix.CertiFRI.Exec.Stark.PinGammaFail Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys com θ
            a.batch.preamble z (Cryptix.CertiAkita.V7.DrawPins.values a) β γ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.safe_iff

/--
info: @Cryptix.CertiAkita.V7.DrawPins.unique_at : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {z : Cryptix.CertiFRI.P3.Fp5Model} {u v : Cryptix.CertiAkita.V7.DrawPins.Choice sys},
  ¬Cryptix.CertiFRI.Exec.Stark.PinFailBatch Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys com θ a.batch.preamble z →
    Cryptix.CertiAkita.V7.DrawPins.Selected sys com θ a z u →
      Cryptix.CertiAkita.V7.DrawPins.Selected sys com θ a z v →
        (∀ q ∈ Cryptix.CertiFRI.Exec.Stark.shardPairs a.batch.preamble, u q.1 q.2.2 = v q.1 q.2.2) ∧
          Cryptix.CertiAkita.V7.DrawPins.items sys a u = Cryptix.CertiAkita.V7.DrawPins.items sys a v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.unique_at

/--
info: @Cryptix.CertiAkita.V7.DrawPins.Safe.unique : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {z β γ : Cryptix.CertiFRI.P3.Fp5Model} {u v : Cryptix.CertiAkita.V7.DrawPins.Choice sys},
  Cryptix.CertiAkita.V7.DrawPins.Safe sys com θ a z β γ →
    Cryptix.CertiAkita.V7.DrawPins.Selected sys com θ a z u →
      Cryptix.CertiAkita.V7.DrawPins.Selected sys com θ a z v →
        (∀ q ∈ Cryptix.CertiFRI.Exec.Stark.shardPairs a.batch.preamble, u q.1 q.2.2 = v q.1 q.2.2) ∧
          Cryptix.CertiAkita.V7.DrawPins.items sys a u = Cryptix.CertiAkita.V7.DrawPins.items sys a v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.Safe.unique

/--
info: @Cryptix.CertiAkita.V7.DrawPins.Safe.detect : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {z β γ : Cryptix.CertiFRI.P3.Fp5Model} {u : Cryptix.CertiAkita.V7.DrawPins.Choice sys},
  Cryptix.CertiAkita.V7.DrawPins.Safe sys com θ a z β γ →
    Cryptix.CertiAkita.V7.DrawPins.Selected sys com θ a z u →
      ¬Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.V7.DrawPins.items sys a u) →
        (∀ it ∈ Cryptix.CertiAkita.V7.DrawPins.items sys a u,
            β + Polynomial.eval γ (Cryptix.CertiFRI.Stark.Model.fpPoly it.2) ≠ 0) ∧
          Cryptix.CertiFRI.Stark.Model.lookupSum β γ (Cryptix.CertiAkita.V7.DrawPins.items sys a u) ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.Safe.detect

/--
info: @Cryptix.CertiAkita.V7.DrawPins.Safe.balanced : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {z β γ : Cryptix.CertiFRI.P3.Fp5Model} {u : Cryptix.CertiAkita.V7.DrawPins.Choice sys},
  Cryptix.CertiAkita.V7.DrawPins.Safe sys com θ a z β γ →
    Cryptix.CertiAkita.V7.DrawPins.Selected sys com θ a z u →
      ((∀ it ∈ Cryptix.CertiAkita.V7.DrawPins.items sys a u,
            β + Polynomial.eval γ (Cryptix.CertiFRI.Stark.Model.fpPoly it.2) ≠ 0) →
          Cryptix.CertiFRI.Stark.Model.lookupSum β γ (Cryptix.CertiAkita.V7.DrawPins.items sys a u) = 0) →
        Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.V7.DrawPins.items sys a u)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.Safe.balanced

/--
info: @Cryptix.CertiAkita.V7.DrawPins.Safe.of_zero : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {z β γ : Cryptix.CertiFRI.P3.Fp5Model} {u : Cryptix.CertiAkita.V7.DrawPins.Choice sys},
  Cryptix.CertiAkita.V7.DrawPins.Safe sys com θ a z β γ →
    Cryptix.CertiAkita.V7.DrawPins.Selected sys com θ a z u →
      Cryptix.CertiFRI.Stark.Model.lookupSum β γ (Cryptix.CertiAkita.V7.DrawPins.items sys a u) = 0 →
        Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.V7.DrawPins.items sys a u)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.Safe.of_zero

/--
info: @Cryptix.CertiAkita.V7.DrawPins.Safe.all_balanced : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {z β γ : Cryptix.CertiFRI.P3.Fp5Model} {u : Cryptix.CertiAkita.V7.DrawPins.Choice sys},
  Cryptix.CertiAkita.V7.DrawPins.Safe sys com θ a z β γ →
    Cryptix.CertiAkita.V7.DrawPins.Selected sys com θ a z u →
      ((∀ it ∈ Cryptix.CertiAkita.V7.DrawPins.items sys a u,
            β + Polynomial.eval γ (Cryptix.CertiFRI.Stark.Model.fpPoly it.2) ≠ 0) →
          Cryptix.CertiFRI.Stark.Model.lookupSum β γ (Cryptix.CertiAkita.V7.DrawPins.items sys a u) = 0) →
        ∀ (v : Cryptix.CertiAkita.V7.DrawPins.Choice sys),
          Cryptix.CertiAkita.V7.DrawPins.Selected sys com θ a z v →
            (∀ q ∈ Cryptix.CertiFRI.Exec.Stark.shardPairs a.batch.preamble, u q.1 q.2.2 = v q.1 q.2.2) ∧
              Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.V7.DrawPins.items sys a v)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.Safe.all_balanced

/--
info: @Cryptix.CertiAkita.V7.DrawPins.beta_rate : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiAkita.V7.DrawLabel.Pre}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {z : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.V7.PinDraw.Valid sys b pre →
    ¬Cryptix.CertiFRI.Exec.Stark.PinFailBatch Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
          (Cryptix.CertiAkita.V7.Profile.capped sys) com θ pre z →
      ∀ (p : Cryptix.CertiAkita.V7.DrawPins.Pins),
        Cryptix.CertiFRI.Oracle.FractionLE
          (Cryptix.CertiFRI.Exec.Stark.PinBetaFail Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
            (Cryptix.CertiAkita.V7.Profile.capped sys) com θ pre z
            (Cryptix.CertiFRI.Exec.Stark.batchPinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel p))
          (Cryptix.CertiAkita.V7.PinPrice.betaRate b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.beta_rate

/--
info: @Cryptix.CertiAkita.V7.DrawPins.gamma_rate : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiAkita.V7.DrawLabel.Pre}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {z : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.V7.PinDraw.Valid sys b pre →
    ¬Cryptix.CertiFRI.Exec.Stark.PinFailBatch Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
          (Cryptix.CertiAkita.V7.Profile.capped sys) com θ pre z →
      ∀ (p : Cryptix.CertiAkita.V7.DrawPins.Pins) (β : Cryptix.CertiFRI.P3.Fp5Model),
        Cryptix.CertiFRI.Oracle.FractionLE
          (Cryptix.CertiFRI.Exec.Stark.PinGammaFail Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
            (Cryptix.CertiAkita.V7.Profile.capped sys) com θ pre z
            (Cryptix.CertiFRI.Exec.Stark.batchPinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel p) β)
          (Cryptix.CertiAkita.V7.PinPrice.gammaRate sys b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.gamma_rate

/--
info: @Cryptix.CertiAkita.V7.DrawPins.rates : ∀ {sys : Cryptix.CertiAkita.V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {pre : Cryptix.CertiAkita.V7.DrawLabel.Pre} {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ}
  {z : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.V7.PinDraw.Valid sys b pre →
    ¬Cryptix.CertiFRI.Exec.Stark.PinFailBatch Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
          (Cryptix.CertiAkita.V7.Profile.capped sys) com θ pre z →
      ∀ (p : Cryptix.CertiAkita.V7.DrawPins.Pins),
        Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
          Cryptix.CertiFRI.Oracle.FractionLE
              (Cryptix.CertiFRI.Exec.Stark.PinBetaFail Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
                (Cryptix.CertiAkita.V7.Profile.capped sys) com θ pre z
                (Cryptix.CertiFRI.Exec.Stark.batchPinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel p))
              Cryptix.CertiAkita.V7.allowance ∧
            ∀ (β : Cryptix.CertiFRI.P3.Fp5Model),
              Cryptix.CertiFRI.Oracle.FractionLE
                (Cryptix.CertiFRI.Exec.Stark.PinGammaFail Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
                  (Cryptix.CertiAkita.V7.Profile.capped sys) com θ pre z
                  (Cryptix.CertiFRI.Exec.Stark.batchPinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel p) β)
                Cryptix.CertiAkita.V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.rates

/--
info: @Cryptix.CertiAkita.V7.DrawPins.doomed_beta : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiAkita.V7.DrawLabel.Pre}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {z : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.V7.PinDraw.Valid sys b pre →
    ¬Cryptix.CertiFRI.Exec.Stark.PinFailBatch Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
          (Cryptix.CertiAkita.V7.Profile.capped sys) com θ pre z →
      ∀ (p : Cryptix.CertiAkita.V7.DrawPins.Pins),
        Cryptix.CertiFRI.Oracle.FractionLE
          (fun β =>
            ¬Cryptix.CertiFRI.Exec.Stark.PinnedDoomed Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
                (Cryptix.CertiAkita.V7.Profile.capped sys) com θ pre
                (Cryptix.CertiFRI.Exec.Stark.batchPinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel p) [z, β])
          (Cryptix.CertiAkita.V7.PinPrice.betaRate b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.doomed_beta

/--
info: @Cryptix.CertiAkita.V7.DrawPins.doomed_gamma : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiAkita.V7.DrawLabel.Pre}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {z : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.V7.PinDraw.Valid sys b pre →
    ¬Cryptix.CertiFRI.Exec.Stark.PinFailBatch Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
          (Cryptix.CertiAkita.V7.Profile.capped sys) com θ pre z →
      ∀ (p : Cryptix.CertiAkita.V7.DrawPins.Pins) {β : Cryptix.CertiFRI.P3.Fp5Model},
        ¬Cryptix.CertiFRI.Exec.Stark.PinBetaFail Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
              (Cryptix.CertiAkita.V7.Profile.capped sys) com θ pre z
              (Cryptix.CertiFRI.Exec.Stark.batchPinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel p) β →
          Cryptix.CertiFRI.Oracle.FractionLE
            (fun γ =>
              ¬Cryptix.CertiFRI.Exec.Stark.PinnedDoomed Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
                  (Cryptix.CertiAkita.V7.Profile.capped sys) com θ pre
                  (Cryptix.CertiFRI.Exec.Stark.batchPinVals Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel p) [z, β, γ])
            (Cryptix.CertiAkita.V7.PinPrice.gammaRate sys b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.doomed_gamma

/--
info: @Cryptix.CertiAkita.V7.DrawPins.sampled_checks : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {vk : Cryptix.CertiFRI.P3.Digest64} {a : Cryptix.CertiAkita.V7.Sponge.Attempt}
  {H : Cryptix.CertiAkita.V7.WireHash.Table},
  Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
    Cryptix.CertiAkita.V7.DrawPins.Checks sys a (Cryptix.CertiAkita.V7.DrawPins.second sys vk a H)
      (Cryptix.CertiAkita.V7.DrawPins.third sys vk a H)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.sampled_checks

/--
info: @Cryptix.CertiAkita.V7.DrawPins.Checks.residual : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {β γ : Cryptix.CertiFRI.P3.GoldilocksExt5},
  Cryptix.CertiAkita.V7.DrawPins.Checks sys a β γ →
    Cryptix.CertiFRI.Stark.Model.lookupSum β.toModel γ.toModel
          (Cryptix.CertiFRI.Exec.Stark.msgItems Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel a.batch.preamble) +
        (List.map (fun π => (Cryptix.CertiFRI.Stark.residual π).toModel) a.batch.proofs.toList).sum =
      0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.Checks.residual

/--
info: @Cryptix.CertiAkita.V7.DrawPins.Checks.aggregate : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {β γ : Cryptix.CertiFRI.P3.GoldilocksExt5},
  Cryptix.CertiAkita.V7.DrawPins.Checks sys a β γ →
    Cryptix.CertiFRI.Stark.Model.lookupSum β.toModel γ.toModel
          (Cryptix.CertiFRI.Exec.Stark.msgItems Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel a.batch.preamble) +
        (List.map
            (fun e =>
              (Cryptix.CertiFRI.Exec.Stark.accsOf Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel a.batch.proofs
                      e.2).back?.getD
                (Cryptix.CertiFRI.Stark.Model.lookupSum β.toModel γ.toModel
                  (Cryptix.CertiFRI.Exec.Stark.claimItems Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel e.1.claims)))
            a.batch.preamble.headers.toList.zipIdx).sum =
      0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.Checks.aggregate

/--
info: @Cryptix.CertiAkita.V7.DrawPins.local_iff : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ}
  {z β γ : Cryptix.CertiFRI.P3.GoldilocksExt5} {i : ℕ} {hdr : Cryptix.CertiAkita.V7.DrawPins.Header}
  {π : Cryptix.CertiAkita.V7.DrawPins.Shard},
  hdr.stage1Commit = π.stage1Commit →
    ((∀ p ∈ (Cryptix.CertiFRI.Stark.activeIndices π.active).zipIdx,
        ∃ v, Cryptix.CertiAkita.V7.DrawPins.FitsPair sys com θ a i hdr π z β γ p v) ↔
      ¬Cryptix.CertiAkita.V7.DrawPins.Failure sys com θ a i hdr π z β γ)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.local_iff

/--
info: @Cryptix.CertiAkita.V7.DrawPins.sampled_witness : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ},
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
        Cryptix.CertiAkita.V7.DrawPins.ActualSafe (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H com θ →
          Cryptix.CertiAkita.V7.DrawPins.LocalTuples (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H com θ →
            Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
              (Cryptix.CertiAkita.V7.Profile.capped sys) a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.sampled_witness

/--
info: @Cryptix.CertiAkita.V7.DrawPins.sampled_remaining : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ},
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
        Cryptix.CertiAkita.V7.DrawPins.ActualSafe (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H com θ →
          ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
                (Cryptix.CertiAkita.V7.Profile.capped sys) a →
            have s := Cryptix.CertiAkita.V7.Profile.capped sys;
            ∃ i hdr π,
              a.batch.preamble.headers[i]? = some hdr ∧
                a.batch.proofs[i]? = some π ∧
                  Cryptix.CertiFRI.Stark.shapeOk s π = true ∧
                    hdr.active = π.active ∧
                      hdr.stage1Commit = π.stage1Commit ∧
                        hdr.logDegrees = π.logDegrees ∧
                          (Cryptix.CertiFRI.Stark.claimsAccumulator (Cryptix.CertiAkita.V7.DrawPins.second s vk a H)
                                  (Cryptix.CertiAkita.V7.DrawPins.third s vk a H) hdr.claims).1 =
                              true ∧
                            Cryptix.CertiAkita.V7.DrawPins.Failure s com θ a i hdr π
                              (Cryptix.CertiAkita.V7.DrawPins.first s vk a H)
                              (Cryptix.CertiAkita.V7.DrawPins.second s vk a H)
                              (Cryptix.CertiAkita.V7.DrawPins.third s vk a H)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.sampled_remaining

/--
info: @Cryptix.CertiAkita.V7.DrawPins.witness_of_rounds : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ},
  Cryptix.CertiAkita.V7.FixedKey.check sys b = true →
    Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
      Cryptix.CertiAkita.V7.DrawPins.ActualSafe sys vk a H com θ →
        (1 / 2) ^ sys.fri.logBlowup < θ →
          θ ≤ 1 →
            ¬Cryptix.CertiAkita.V7.DrawPins.AlphaBad sys vk a H com θ →
              ¬Cryptix.CertiAkita.V7.DrawPins.ZetaBad sys vk a H com θ →
                ¬Cryptix.CertiAkita.V7.DrawPins.PcsBad sys vk a H com θ →
                  Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.witness_of_rounds

/--
info: @Cryptix.CertiAkita.V7.DrawPins.rounds : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ},
  Cryptix.CertiAkita.V7.FixedKey.check sys b = true →
    Cryptix.CertiAkita.V7.WireHash.execute sys vk a H = true →
      Cryptix.CertiAkita.V7.DrawPins.ActualSafe sys vk a H com θ →
        (1 / 2) ^ sys.fri.logBlowup < θ →
          θ ≤ 1 →
            ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys a →
              Cryptix.CertiAkita.V7.DrawPins.AlphaBad sys vk a H com θ ∨
                Cryptix.CertiAkita.V7.DrawPins.ZetaBad sys vk a H com θ ∨
                  Cryptix.CertiAkita.V7.DrawPins.PcsBad sys vk a H com θ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.rounds

/--
info: @Cryptix.CertiAkita.V7.DrawPins.sampled_rounds : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {H : Cryptix.CertiAkita.V7.WireHash.Table}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows},
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true →
        Cryptix.CertiAkita.V7.DrawPins.ActualSafe (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H com
            (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta →
          ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
                (Cryptix.CertiAkita.V7.Profile.capped sys) a →
            have s := Cryptix.CertiAkita.V7.Profile.capped sys;
            have t := (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta;
            Cryptix.CertiAkita.V7.DrawPins.AlphaBad s vk a H com t ∨
              Cryptix.CertiAkita.V7.DrawPins.ZetaBad s vk a H com t ∨
                Cryptix.CertiAkita.V7.DrawPins.PcsBad s vk a H com t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.DrawPins.sampled_rounds

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.safe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.safe_iff

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.unique_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.unique_at

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.Safe.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.Safe.unique

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.Safe.detect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.Safe.detect

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.Safe.balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.Safe.balanced

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.Safe.of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.Safe.of_zero

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.Safe.all_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.Safe.all_balanced

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.beta_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.beta_rate

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.gamma_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.gamma_rate

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.rates

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.doomed_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.doomed_beta

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.doomed_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.doomed_gamma

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.sampled_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.sampled_checks

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.Checks.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.Checks.residual

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.Checks.aggregate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.Checks.aggregate

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.local_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.local_iff

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.sampled_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.sampled_witness

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.sampled_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.sampled_remaining

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.witness_of_rounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.witness_of_rounds

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.rounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.rounds

/--
info: 'Cryptix.CertiAkita.V7.DrawPins.sampled_rounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.DrawPins.sampled_rounds
