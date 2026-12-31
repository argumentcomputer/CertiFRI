import CryptixProofs.CertiAkita.V7MainDrawReceipt
import CryptixProofs.CertiAkita.V7MainDrawReadTest

/-!
# Round-four and round-five v7 challenge locks

These signatures bind the physical keys, shard outputs, message limits
and byte decoders. The shard-zero tests exercise canonical field words,
digest words and malformed inputs.
-/

open Cryptix.CertiAkita.V7

/--
info: def Cryptix.CertiAkita.V7.MainDraw.alphaBytes : Cryptix.CertiFRI.P3.GoldilocksExt5 →
  ℕ → Cryptix.CertiAkita.V7Duplex.Shard → ByteArray :=
fun γ i π =>
  Physical.bytes
    (Cryptix.CertiFRI.Observation.ext γ ::
      Cryptix.CertiFRI.Stark.observeNat i :: Cryptix.CertiFRI.Stark.secondMessage π)
-/
#guard_msgs (whitespace := lax) in
#print MainDraw.alphaBytes

/--
info: def Cryptix.CertiAkita.V7.MainDraw.zetaBytes : Cryptix.CertiAkita.V7Duplex.Shard → ByteArray :=
fun π => Physical.bytes [Cryptix.CertiFRI.Observation.digest π.quotientCommit]
-/
#guard_msgs (whitespace := lax) in
#print MainDraw.zetaBytes

/--
info: def Cryptix.CertiAkita.V7.MainDraw.alphaKey : Physical.Hash →
  Physical.Sys →
    Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiAkita.V7Duplex.Attempt → ℕ → Cryptix.CertiAkita.V7Duplex.Shard → Physical.Key :=
fun T sys vk a i π =>
  Physical.Key.absorb 4 (T (LookupDraw.gammaKey T sys vk a))
    (MainDraw.alphaBytes (LookupDraw.shared T sys vk a).2.1 i π)
-/
#guard_msgs (whitespace := lax) in
#print MainDraw.alphaKey

/--
info: def Cryptix.CertiAkita.V7.MainDraw.zetaKey : Physical.Hash →
  Physical.Sys →
    Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiAkita.V7Duplex.Attempt → ℕ → Cryptix.CertiAkita.V7Duplex.Shard → Physical.Key :=
fun T sys vk a i π => Physical.Key.absorb 5 (T (MainDraw.alphaKey T sys vk a i π)) (MainDraw.zetaBytes π)
-/
#guard_msgs (whitespace := lax) in
#print MainDraw.zetaKey

/--
info: @[reducible] def Cryptix.CertiAkita.V7.MainDraw.shardInput : Physical.Hash →
  Physical.Sys → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7Duplex.Attempt → ℕ → Physical.State :=
fun T sys vk a i =>
  (Physical.challenger T).observe (LookupDraw.shared T sys vk a).2.2 (Cryptix.CertiFRI.Stark.observeNat i)
-/
#guard_msgs (whitespace := lax) in
#print MainDraw.shardInput

/--
info: @[reducible] def Cryptix.CertiAkita.V7.MainDraw.alphaInput : Physical.Hash →
  Physical.Sys →
    Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiAkita.V7Duplex.Attempt → ℕ → Cryptix.CertiAkita.V7Duplex.Shard → Physical.State :=
fun T sys vk a i π =>
  (Physical.challenger T).observeAll (MainDraw.shardInput T sys vk a i) (Cryptix.CertiFRI.Stark.secondMessage π)
-/
#guard_msgs (whitespace := lax) in
#print MainDraw.alphaInput

/--
info: @[reducible] def Cryptix.CertiAkita.V7.MainDraw.zetaInput : Physical.Hash →
  Physical.Sys →
    Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiAkita.V7Duplex.Attempt → ℕ → Cryptix.CertiAkita.V7Duplex.Shard → Physical.State :=
fun T sys vk a i π =>
  (Physical.challenger T).observe ((Physical.challenger T).sampleExt (MainDraw.alphaInput T sys vk a i π)).2
    (Cryptix.CertiFRI.Observation.digest π.quotientCommit)
-/
#guard_msgs (whitespace := lax) in
#print MainDraw.zetaInput

/--
info: @[reducible] def Cryptix.CertiAkita.V7.MainDraw.result : Physical.Hash →
  Physical.Sys →
    Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiAkita.V7Duplex.Attempt →
        ℕ →
          Cryptix.CertiAkita.V7Duplex.Shard →
            Cryptix.CertiFRI.Stark.Challenges Physical.State Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun T sys vk a i π => Cryptix.CertiFRI.Stark.mainChallenges (Physical.challenger T) (MainDraw.shardInput T sys vk a i) π
-/
#guard_msgs (whitespace := lax) in
#print MainDraw.result

/--
info: @[reducible] def Cryptix.CertiAkita.V7.MainDraw.Alpha : Type :=
Cryptix.CertiFRI.P3.GoldilocksExt5 × Cryptix.CertiFRI.P3.Digest64 × Array Cryptix.CertiFRI.P3.GoldilocksExt5
-/
#guard_msgs (whitespace := lax) in
#print MainDraw.Alpha

/--
info: def Cryptix.CertiAkita.V7.MainDraw.alphaDecoder : ℕ → Cryptix.CertiFRI.P3.Wire.Decoder MainDraw.Alpha :=
fun n => do
  let γ ← DrawPins.quintic
  let i ← Cryptix.CertiFRI.P3.Wire.u64
  Cryptix.CertiFRI.P3.Wire.Decoder.ensure (i == 0)
  let d ← Prefix.digest64
  let xs ← Cryptix.CertiFRI.P3.Wire.many DrawPins.quintic n
  pure (γ, d, xs)
-/
#guard_msgs (whitespace := lax) in
#print MainDraw.alphaDecoder

/--
info: def Cryptix.CertiAkita.V7.MainDraw.readAlpha? : ByteArray → Option MainDraw.Alpha :=
fun bs =>
  if 112 ≤ bs.size ∧ (bs.size - 112) % 40 = 0 then (MainDraw.alphaDecoder ((bs.size - 112) / 40)).run bs else none
-/
#guard_msgs (whitespace := lax) in
#print MainDraw.readAlpha?

/--
info: def Cryptix.CertiAkita.V7.MainDraw.readZeta? : ByteArray → Option Cryptix.CertiFRI.P3.Digest64 :=
fun bs => if bs.size = 64 then Prefix.digest64.run bs else none
-/
#guard_msgs (whitespace := lax) in
#print MainDraw.readZeta?

/--
info: structure Cryptix.CertiAkita.V7.MainDraw.Receipt (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (H : WireHash.Table) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard) : Prop
number of parameters: 6
fields:
  Cryptix.CertiAkita.V7.MainDraw.Receipt.alpha : let T := WireHash.transcriptPart H;
    OpeningDraw.read41 (OpeningDraw.short (LookupDraw.streamAt T 4 (T (MainDraw.alphaKey T sys vk a i π)))) =
      some (DrawPins.main sys vk a H i π).alpha.toModel
  Cryptix.CertiAkita.V7.MainDraw.Receipt.zeta : let T := WireHash.transcriptPart H;
    OpeningDraw.read41 (OpeningDraw.short (LookupDraw.streamAt T 5 (T (MainDraw.zetaKey T sys vk a i π)))) =
      some (DrawPins.main sys vk a H i π).zeta.toModel
  Cryptix.CertiAkita.V7.MainDraw.Receipt.final : let T := WireHash.transcriptPart H;
    LookupDraw.Phase T (DrawPins.main sys vk a H i π).state 5 (T (MainDraw.zetaKey T sys vk a i π)) ByteArray.empty
  Cryptix.CertiAkita.V7.MainDraw.Receipt.sizes : ∀ (extra : ℕ),
      let T := WireHash.transcriptPart H;
      (Physical.initialized (MainDraw.alphaKey T sys vk a i π)).2.size ≤ WireHash.limit sys extra ∧
        (Physical.initialized (MainDraw.zetaKey T sys vk a i π)).2.size ≤ WireHash.limit sys extra
constructor:
  Cryptix.CertiAkita.V7.MainDraw.Receipt.mk {sys : Physical.Sys} {vk : Cryptix.CertiFRI.P3.Digest64}
    {a : Cryptix.CertiAkita.V7Duplex.Attempt} {H : WireHash.Table} {i : ℕ} {π : Cryptix.CertiAkita.V7Duplex.Shard}
    (alpha :
      let T := WireHash.transcriptPart H;
      OpeningDraw.read41 (OpeningDraw.short (LookupDraw.streamAt T 4 (T (MainDraw.alphaKey T sys vk a i π)))) =
        some (DrawPins.main sys vk a H i π).alpha.toModel)
    (zeta :
      let T := WireHash.transcriptPart H;
      OpeningDraw.read41 (OpeningDraw.short (LookupDraw.streamAt T 5 (T (MainDraw.zetaKey T sys vk a i π)))) =
        some (DrawPins.main sys vk a H i π).zeta.toModel)
    (final :
      let T := WireHash.transcriptPart H;
      LookupDraw.Phase T (DrawPins.main sys vk a H i π).state 5 (T (MainDraw.zetaKey T sys vk a i π)) ByteArray.empty)
    (sizes :
      ∀ (extra : ℕ),
        let T := WireHash.transcriptPart H;
        (Physical.initialized (MainDraw.alphaKey T sys vk a i π)).2.size ≤ WireHash.limit sys extra ∧
          (Physical.initialized (MainDraw.zetaKey T sys vk a i π)).2.size ≤ WireHash.limit sys extra) :
    MainDraw.Receipt sys vk a H i π
-/
#guard_msgs (whitespace := lax) in
#print MainDraw.Receipt

/--
info: MainDraw.alpha_layout : ∀ (γ : Cryptix.CertiFRI.P3.GoldilocksExt5) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  MainDraw.alphaBytes γ i π =
    Physical.observed (Cryptix.CertiFRI.Observation.ext γ) ++
      (Physical.observed (Cryptix.CertiFRI.Stark.observeNat i) ++
        (Physical.observed (Cryptix.CertiFRI.Observation.digest π.stage2Commit) ++
          Physical.bytes (List.map Cryptix.CertiFRI.Observation.ext π.intermediateAccumulators.toList)))
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.alpha_layout

/--
info: MainDraw.alpha_nonempty : ∀ (γ : Cryptix.CertiFRI.P3.GoldilocksExt5) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  (MainDraw.alphaBytes γ i π).size ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.alpha_nonempty

/--
info: MainDraw.zeta_nonempty : ∀ (π : Cryptix.CertiAkita.V7Duplex.Shard), (MainDraw.zetaBytes π).size ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.zeta_nonempty

/--
info: MainDraw.alpha_phase : ∀ (T : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  ¬Physical.Aborted T →
    (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).size ≠ 0 →
      LookupDraw.Phase T (MainDraw.alphaInput T sys vk a i π) 3 (T (LookupDraw.gammaKey T sys vk a))
        (MainDraw.alphaBytes (LookupDraw.shared T sys vk a).2.1 i π)
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.alpha_phase

/--
info: MainDraw.alpha_key : ∀ (T : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  ¬Physical.Aborted T →
    (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).size ≠ 0 →
      Physical.absorbKey (MainDraw.alphaInput T sys vk a i π).inner = MainDraw.alphaKey T sys vk a i π
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.alpha_key

/--
info: MainDraw.alpha : ∀ (T : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  ¬Physical.Aborted T →
    (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).size ≠ 0 →
      OpeningDraw.read (LookupDraw.streamAt T 4 (T (MainDraw.alphaKey T sys vk a i π))) =
        some (MainDraw.result T sys vk a i π).alpha.toModel
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.alpha

/--
info: MainDraw.after_alpha : ∀ (T : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  ¬Physical.Aborted T →
    (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).size ≠ 0 →
      LookupDraw.Phase T ((Physical.challenger T).sampleExt (MainDraw.alphaInput T sys vk a i π)).2 4
        (T (MainDraw.alphaKey T sys vk a i π)) ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.after_alpha

/--
info: MainDraw.zeta_phase : ∀ (T : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  ¬Physical.Aborted T →
    (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).size ≠ 0 →
      LookupDraw.Phase T (MainDraw.zetaInput T sys vk a i π) 4 (T (MainDraw.alphaKey T sys vk a i π))
        (MainDraw.zetaBytes π)
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.zeta_phase

/--
info: MainDraw.zeta_key : ∀ (T : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  ¬Physical.Aborted T →
    (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).size ≠ 0 →
      Physical.absorbKey (MainDraw.zetaInput T sys vk a i π).inner = MainDraw.zetaKey T sys vk a i π
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.zeta_key

/--
info: MainDraw.zeta : ∀ (T : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  ¬Physical.Aborted T →
    (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).size ≠ 0 →
      OpeningDraw.read (LookupDraw.streamAt T 5 (T (MainDraw.zetaKey T sys vk a i π))) =
        some (MainDraw.result T sys vk a i π).zeta.toModel
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.zeta

/--
info: MainDraw.after_zeta : ∀ (T : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  ¬Physical.Aborted T →
    (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).size ≠ 0 →
      LookupDraw.Phase T (MainDraw.result T sys vk a i π).state 5 (T (MainDraw.zetaKey T sys vk a i π)) ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.after_zeta

/--
info: MainDraw.draws : ∀ (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64) (a : Cryptix.CertiAkita.V7Duplex.Attempt)
  (H : WireHash.Table) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  ¬Physical.Aborted (WireHash.transcriptPart H) →
    (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).size ≠ 0 →
      have T := WireHash.transcriptPart H;
      have m := DrawPins.main sys vk a H i π;
      OpeningDraw.read (LookupDraw.streamAt T 4 (T (MainDraw.alphaKey T sys vk a i π))) = some m.alpha.toModel ∧
        OpeningDraw.read (LookupDraw.streamAt T 5 (T (MainDraw.zetaKey T sys vk a i π))) = some m.zeta.toModel
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.draws

/--
info: MainDraw.draws41 : ∀ (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64) (a : Cryptix.CertiAkita.V7Duplex.Attempt)
  (H : WireHash.Table) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  ¬Physical.Aborted (WireHash.transcriptPart H) →
    (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).size ≠ 0 →
      have T := WireHash.transcriptPart H;
      have m := DrawPins.main sys vk a H i π;
      OpeningDraw.read41 (OpeningDraw.short (LookupDraw.streamAt T 4 (T (MainDraw.alphaKey T sys vk a i π)))) =
          some m.alpha.toModel ∧
        OpeningDraw.read41 (OpeningDraw.short (LookupDraw.streamAt T 5 (T (MainDraw.zetaKey T sys vk a i π)))) =
          some m.zeta.toModel
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.draws41

/--
info: MainDraw.wire_phase : ∀ (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (H : WireHash.Table) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  ¬Physical.Aborted (WireHash.transcriptPart H) →
    (Physical.bytes (Cryptix.CertiFRI.Stark.pinnedMessage a.pinned)).size ≠ 0 →
      have T := WireHash.transcriptPart H;
      LookupDraw.Phase T (DrawPins.main sys vk a H i π).state 5 (T (MainDraw.zetaKey T sys vk a i π)) ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.wire_phase

/--
info: MainDraw.ext_list : ∀ (xs : List Cryptix.CertiFRI.P3.GoldilocksExt5),
  (Physical.bytes (List.map Cryptix.CertiFRI.Observation.ext xs)).size = 40 * xs.length
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.ext_list

/--
info: MainDraw.alpha_length : ∀ (γ : Cryptix.CertiFRI.P3.GoldilocksExt5) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  (MainDraw.alphaBytes γ i π).size = 112 + 40 * π.intermediateAccumulators.size
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.alpha_length

/--
info: MainDraw.zeta_length : ∀ (π : Cryptix.CertiAkita.V7Duplex.Shard), (MainDraw.zetaBytes π).size = 64
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.zeta_length

/--
info: MainDraw.alpha_size : ∀ (T : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  (Physical.payload (MainDraw.alphaKey T sys vk a i π)).size = 184 + 40 * π.intermediateAccumulators.size
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.alpha_size

/--
info: MainDraw.zeta_size : ∀ (T : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  (Physical.payload (MainDraw.zetaKey T sys vk a i π)).size = 136
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.zeta_size

/--
info: @MainDraw.active_count : ∀ {sys : Physical.Sys} {π : Cryptix.CertiAkita.V7Duplex.Shard},
  Cryptix.CertiFRI.Stark.shapeOk sys π = true →
    π.intermediateAccumulators.size = (Cryptix.CertiFRI.Stark.activeIndices π.active).length ∧
      π.intermediateAccumulators.size ≤ sys.circuits.size
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.active_count

/--
info: MainDraw.row_lower : ∀ (sys : Physical.Sys), sys.circuits.size * 5 ≤ Sponge.rows sys
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.row_lower

/--
info: MainDraw.room : ∀ (sys : Physical.Sys) (extra : ℕ), 184 + 40 * sys.circuits.size ≤ WireHash.limit sys extra
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.room

/--
info: MainDraw.fits : ∀ (T : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (i : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard) (extra : ℕ),
  Cryptix.CertiFRI.Stark.shapeOk sys π = true →
    (Physical.initialized (MainDraw.alphaKey T sys vk a i π)).2.size ≤ WireHash.limit sys extra ∧
      (Physical.initialized (MainDraw.zetaKey T sys vk a i π)).2.size ≤ WireHash.limit sys extra
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.fits

/--
info: @MainDraw.receipt : ∀ {sys : Physical.Sys} {vk : Cryptix.CertiFRI.P3.Digest64} {a : Cryptix.CertiAkita.V7Duplex.Attempt}
  {H : WireHash.Table} {b : Cryptix.CertiFRI.Stark.BatchBounds},
  FixedKey.check sys b = true →
    WireHash.execute sys vk a H = true →
      ¬Physical.Aborted (WireHash.transcriptPart H) →
        ∀ (i : ℕ) {π : Cryptix.CertiAkita.V7Duplex.Shard},
          Cryptix.CertiFRI.Stark.shapeOk sys π = true → MainDraw.Receipt sys vk a H i π
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.receipt

/--
info: @MainDraw.sampled : ∀ {sys : Physical.Sys} {vk : Cryptix.CertiFRI.P3.Digest64} {a : Cryptix.CertiAkita.V7Duplex.Attempt}
  {H : WireHash.Table} {b : Cryptix.CertiFRI.Stark.BatchBounds},
  FixedKey.check sys b = true →
    WireHash.execute sys vk a H = true →
      ¬Physical.Aborted (WireHash.transcriptPart H) →
        ∀ {i : ℕ} {hdr : DrawPins.Header} {π : Cryptix.CertiAkita.V7Duplex.Shard},
          a.batch.preamble.headers[i]? = some hdr → a.batch.proofs[i]? = some π → MainDraw.Receipt sys vk a H i π
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.sampled

/--
info: @MainDraw.paired : ∀ {sys : Physical.Sys} {vk : Cryptix.CertiFRI.P3.Digest64} {a : Cryptix.CertiAkita.V7Duplex.Attempt}
  {H : WireHash.Table} {b : Cryptix.CertiFRI.Stark.BatchBounds},
  FixedKey.check sys b = true →
    WireHash.execute sys vk a H = true →
      ¬Physical.Aborted (WireHash.transcriptPart H) →
        ∀ {P : ℕ → DrawPins.Header → Cryptix.CertiAkita.V7Duplex.Shard → Prop},
          DrawPins.AtShard sys vk a H P →
            DrawPins.AtShard sys vk a H fun i hdr π => P i hdr π ∧ MainDraw.Receipt sys vk a H i π
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.paired

/--
info: @MainDraw.singleton : ∀ {sys : Physical.Sys} {vk : Cryptix.CertiFRI.P3.Digest64}
  {a : Cryptix.CertiAkita.V7Duplex.Attempt} {H : WireHash.Table} {b : Cryptix.CertiFRI.Stark.BatchBounds},
  FixedKey.check sys b = true →
    WireHash.execute sys vk a H = true →
      ¬Physical.Aborted (WireHash.transcriptPart H) →
        a.batch.preamble.headers.size = 1 →
          ∃ hdr π, a.batch.preamble.headers = #[hdr] ∧ a.batch.proofs = #[π] ∧ MainDraw.Receipt sys vk a H 0 π
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.singleton

/--
info: MainDraw.alpha_words : ∀ (γ : Cryptix.CertiFRI.P3.GoldilocksExt5) (π : DrawPins.Shard),
  (MainDraw.alphaBytes γ 0 π).data.toList =
    DrawPins.scalar γ ++
      (Cryptix.CertiFRI.P3.Wire.encU64 0 ++
        (Prefix.words π.stage2Commit ++ Cryptix.CertiFRI.P3.Wire.encMany DrawPins.scalar π.intermediateAccumulators))
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.alpha_words

/--
info: MainDraw.read_alpha : ∀ (γ : Cryptix.CertiFRI.P3.GoldilocksExt5) (π : DrawPins.Shard),
  MainDraw.readAlpha? (MainDraw.alphaBytes γ 0 π) = some (γ, π.stage2Commit, π.intermediateAccumulators)
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.read_alpha

/--
info: MainDraw.read_zeta : ∀ (π : DrawPins.Shard), MainDraw.readZeta? (MainDraw.zetaBytes π) = some π.quotientCommit
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.read_zeta

/--
info: @MainDraw.alpha_inj : ∀ {x y : Cryptix.CertiFRI.P3.GoldilocksExt5} {π ρ : DrawPins.Shard},
  MainDraw.alphaBytes x 0 π = MainDraw.alphaBytes y 0 ρ →
    x = y ∧ π.stage2Commit = ρ.stage2Commit ∧ π.intermediateAccumulators = ρ.intermediateAccumulators
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.alpha_inj

/--
info: @MainDraw.zeta_inj : ∀ {π ρ : DrawPins.Shard},
  MainDraw.zetaBytes π = MainDraw.zetaBytes ρ → π.quotientCommit = ρ.quotientCommit
-/
#guard_msgs (whitespace := lax) in
#check @MainDraw.zeta_inj

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.alpha_layout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.alpha_layout

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.alpha_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.alpha_nonempty

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.zeta_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.zeta_nonempty

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.alpha_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.alpha_phase

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.alpha_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.alpha_key

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.alpha

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.after_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.after_alpha

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.zeta_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.zeta_phase

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.zeta_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.zeta_key

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.zeta

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.after_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.after_zeta

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.draws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.draws

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.draws41' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.draws41

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.wire_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.wire_phase

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.ext_list' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.ext_list

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.alpha_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.alpha_length

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.zeta_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.zeta_length

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.alpha_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.alpha_size

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.zeta_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.zeta_size

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.active_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.active_count

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.row_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.row_lower

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.room' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.room

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.fits

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.receipt

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.sampled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.sampled

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.paired' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.paired

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.singleton

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.alpha_words' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.alpha_words

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.read_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.read_alpha

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.read_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.read_zeta

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.alpha_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.alpha_inj

/--
info: 'Cryptix.CertiAkita.V7.MainDraw.zeta_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MainDraw.zeta_inj
