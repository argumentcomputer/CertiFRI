import CryptixProofs.CertiAkita.V7SampleBits

/-! Replay, finite-input distribution, and physical squeeze and bit-extraction locks. -/

/--
info: def Cryptix.CertiAkita.V7Sample.join : Option Cryptix.CertiFRI.P3.Goldilocks →
  Option Cryptix.CertiFRI.P3.Goldilocks →
    Option Cryptix.CertiFRI.P3.Goldilocks →
      Option Cryptix.CertiFRI.P3.Goldilocks →
        Option Cryptix.CertiFRI.P3.Goldilocks → Option Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun a b c d e =>
  match a, b, c, d, e with
  | some x, some y, some z, some u, some v => some { c0 := x, c1 := y, c2 := z, c3 := u, c4 := v }
  | x, x_1, x_2, x_3, x_4 => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Sample.join

/--
info: def Cryptix.CertiAkita.V7Sample.extension : ℕ →
  Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option Cryptix.CertiFRI.P3.GoldilocksExt5) :=
fun n =>
  (Cryptix.CertiFRI.P3.HonestRunOracle.rejRd n).bind fun a =>
    (Cryptix.CertiFRI.P3.HonestRunOracle.rejRd n).bind fun b =>
      (Cryptix.CertiFRI.P3.HonestRunOracle.rejRd n).bind fun c =>
        (Cryptix.CertiFRI.P3.HonestRunOracle.rejRd n).bind fun d =>
          (Cryptix.CertiFRI.P3.HonestRunOracle.rejRd n).bind fun e =>
            Cryptix.CertiFRI.P3.HonestRunOracle.Rd.done (Cryptix.CertiAkita.V7Sample.join a b c d e)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Sample.extension

/--
info: def Cryptix.CertiAkita.V7Sample.sample : {α : Type} →
  {n : ℕ} → Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α) → Cryptix.CertiAkita.V7Sample.Tape n → Option α :=
fun {α} {n} r xs =>
  match Cryptix.CertiFRI.P3.HonestRunOracle.feed (List.ofFn xs) r with
  | Cryptix.CertiFRI.P3.HonestRunOracle.Rd.done a => a
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Sample.sample

/--
info: def Cryptix.CertiAkita.V7Sample.base : (n : ℕ) →
  Cryptix.CertiAkita.V7Sample.Tape n → Option Cryptix.CertiFRI.P3.Goldilocks :=
fun n xs => Cryptix.CertiAkita.V7Sample.sample (Cryptix.CertiFRI.P3.HonestRunOracle.rejRd n) xs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Sample.base

/--
info: def Cryptix.CertiAkita.V7Sample.ext : (n : ℕ) →
  Cryptix.CertiAkita.V7Sample.Tape (5 * n) → Option Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun n xs => Cryptix.CertiAkita.V7Sample.sample (Cryptix.CertiAkita.V7Sample.extension n) xs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Sample.ext

/--
info: def Cryptix.CertiAkita.V7Sample.exhaust64 : ℝ :=
Cryptix.CertiFRI.P3.ChallengerUniform.rejectRate ^ 64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Sample.exhaust64

/--
info: def Cryptix.CertiAkita.V7Sample.words : {m : ℕ} →
  Cryptix.CertiAkita.V7Sample.Blocks m → Cryptix.CertiAkita.V7Sample.Tape (m * 8) :=
fun {m} b i => (Cryptix.CertiFRI.P3.V7.digest64Words (b ⟨↑i / 8, ⋯⟩)).getD (↑i % 8) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Sample.words

/--
info: def Cryptix.CertiAkita.V7Sample.extModel : Cryptix.CertiAkita.V7Sample.Blocks 40 →
  Option Cryptix.CertiFRI.P3.Fp5Model :=
fun b =>
  Option.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel
    (Cryptix.CertiAkita.V7Sample.ext 64 (Cryptix.CertiAkita.V7Sample.words b))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Sample.extModel

/--
info: def Cryptix.CertiAkita.V7Sample.address : Cryptix.CertiFRI.P3.V7.V7Challenger → ℕ → ByteArray :=
fun s n => Cryptix.CertiFRI.P3.V7.squeezeMsg s.round s.state (s.squeezeCtr + n.toUInt64)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Sample.address

/--
info: def Cryptix.CertiAkita.V7Sample.physical : (m : ℕ) →
  Cryptix.CertiFRI.P3.V7.V7Challenger → Cryptix.CertiAkita.V7Sample.Blocks m :=
fun m c i => Cryptix.CertiAkita.V7Sample.block c.flushIfPending ↑i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Sample.physical

/--
info: def Cryptix.CertiAkita.V7Sample.pad32 : UInt64 → Fin (2 ^ 32) :=
fun w => Fin.ofNat (2 ^ 32) w.toNat
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Sample.pad32

/--
info: Cryptix.CertiAkita.V7Sample.drive_base : ∀ (n : ℕ) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Cryptix.CertiAkita.V7Sample.drive (Cryptix.CertiFRI.P3.HonestRunOracle.rejRd n) c =
    some (Cryptix.CertiFRI.P3.V7.V7Challenger.sampleBaseAux n c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.drive_base

/--
info: Cryptix.CertiAkita.V7Sample.drive_extension : ∀ (n : ℕ) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Cryptix.CertiAkita.V7Sample.drive (Cryptix.CertiAkita.V7Sample.extension n) c =
    some (Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux n c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.drive_extension

/--
info: Cryptix.CertiAkita.V7Sample.base_bound : ∀ (n : ℕ),
  Cryptix.CertiAkita.V7Sample.Within n (Cryptix.CertiFRI.P3.HonestRunOracle.rejRd n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.base_bound

/--
info: Cryptix.CertiAkita.V7Sample.extension_bound : ∀ (n : ℕ),
  Cryptix.CertiAkita.V7Sample.Within (5 * n) (Cryptix.CertiAkita.V7Sample.extension n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.extension_bound

/--
info: Cryptix.CertiAkita.V7Sample.base_replay : ∀ (n : ℕ) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Cryptix.CertiAkita.V7Sample.base n (Cryptix.CertiAkita.V7Sample.stream n c) =
    (Cryptix.CertiFRI.P3.V7.V7Challenger.sampleBaseAux n c).2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.base_replay

/--
info: Cryptix.CertiAkita.V7Sample.ext_replay : ∀ (n : ℕ) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Cryptix.CertiAkita.V7Sample.ext n (Cryptix.CertiAkita.V7Sample.stream (5 * n) c) =
    (Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux n c).2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.ext_replay

/--
info: @Cryptix.CertiAkita.V7Sample.average : ∀ {α : Type} {n : ℕ} (f : Option α → ℝ)
  {w : Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α)},
  Cryptix.CertiAkita.V7Sample.Within n w →
    (Cryptix.CertiFRI.Oracle.Program.avg fun xs => f (Cryptix.CertiAkita.V7Sample.sample w xs)) =
      Cryptix.CertiFRI.P3.HonestRunOracle.eW f w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.average

/--
info: Cryptix.CertiAkita.V7Sample.exhaust64_eq : Cryptix.CertiAkita.V7Sample.exhaust64 = ((2 ^ 32 - 1) / 2 ^ 64) ^ 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.exhaust64_eq

/--
info: Cryptix.CertiAkita.V7Sample.exhaust64_lt : Cryptix.CertiAkita.V7Sample.exhaust64 < 1 / 2 ^ 2048
-/
#guard_msgs (whitespace := lax) in
#check Cryptix.CertiAkita.V7Sample.exhaust64_lt

/--
info: Cryptix.CertiAkita.V7Sample.base64 : (Cryptix.CertiFRI.Oracle.Program.avg fun t =>
      if Cryptix.CertiAkita.V7Sample.base 64 t = none then 1 else 0) =
    Cryptix.CertiAkita.V7Sample.exhaust64 ∧
  ∀ (x : Cryptix.CertiFRI.P3.Goldilocks),
    (Cryptix.CertiFRI.Oracle.Program.avg fun t => if Cryptix.CertiAkita.V7Sample.base 64 t = some x then 1 else 0) =
      (1 - Cryptix.CertiAkita.V7Sample.exhaust64) / ↑Cryptix.CertiFRI.P3.Goldilocks.order
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.base64

/--
info: Cryptix.CertiAkita.V7Sample.ext64 : (Cryptix.CertiFRI.Oracle.Program.avg fun t =>
      if Cryptix.CertiAkita.V7Sample.ext 64 t = none then 1 else 0) =
    1 - (1 - Cryptix.CertiAkita.V7Sample.exhaust64) ^ 5 ∧
  ∀ (x : Cryptix.CertiFRI.P3.GoldilocksExt5),
    (Cryptix.CertiFRI.Oracle.Program.avg fun t => if Cryptix.CertiAkita.V7Sample.ext 64 t = some x then 1 else 0) =
      ((1 - Cryptix.CertiAkita.V7Sample.exhaust64) / ↑Cryptix.CertiFRI.P3.Goldilocks.order) ^ 5
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.ext64

/--
info: Cryptix.CertiAkita.V7Sample.ext64_lt :
  (Cryptix.CertiFRI.Oracle.Program.avg fun t => if Cryptix.CertiAkita.V7Sample.ext 64 t = none then 1 else 0) <
    5 / 2 ^ 2048
-/
#guard_msgs (whitespace := lax) in
#check Cryptix.CertiAkita.V7Sample.ext64_lt

/--
info: @Cryptix.CertiAkita.V7Sample.base_conditional : ∀ {n : ℕ},
  n ≠ 0 →
    ∀ (x : Cryptix.CertiFRI.P3.Goldilocks),
      ((Cryptix.CertiFRI.Oracle.Program.avg fun t => if Cryptix.CertiAkita.V7Sample.base n t = some x then 1 else 0) /
          Cryptix.CertiFRI.Oracle.Program.avg fun t =>
            Cryptix.CertiAkita.V7Sample.success (Cryptix.CertiAkita.V7Sample.base n t)) =
        1 / ↑Cryptix.CertiFRI.P3.Goldilocks.order
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.base_conditional

/--
info: @Cryptix.CertiAkita.V7Sample.ext_conditional : ∀ {n : ℕ},
  n ≠ 0 →
    ∀ (x : Cryptix.CertiFRI.P3.GoldilocksExt5),
      ((Cryptix.CertiFRI.Oracle.Program.avg fun t => if Cryptix.CertiAkita.V7Sample.ext n t = some x then 1 else 0) /
          Cryptix.CertiFRI.Oracle.Program.avg fun t =>
            Cryptix.CertiAkita.V7Sample.success (Cryptix.CertiAkita.V7Sample.ext n t)) =
        1 / ↑Cryptix.CertiFRI.P3.Goldilocks.order ^ 5
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.ext_conditional

/--
info: Cryptix.CertiAkita.V7Sample.words_average : ∀ (m : ℕ) (f : Cryptix.CertiAkita.V7Sample.Tape (m * 8) → ℝ),
  (Cryptix.CertiFRI.Oracle.Program.avg fun b => f (Cryptix.CertiAkita.V7Sample.words b)) =
    Cryptix.CertiFRI.Oracle.Program.avg f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.words_average

/--
info: Cryptix.CertiAkita.V7Sample.ext_blocks : (Cryptix.CertiFRI.Oracle.Program.avg fun b =>
      if Cryptix.CertiAkita.V7Sample.ext 64 (Cryptix.CertiAkita.V7Sample.words b) = none then 1 else 0) =
    1 - (1 - Cryptix.CertiAkita.V7Sample.exhaust64) ^ 5 ∧
  ∀ (x : Cryptix.CertiFRI.P3.GoldilocksExt5),
    (Cryptix.CertiFRI.Oracle.Program.avg fun b =>
        if Cryptix.CertiAkita.V7Sample.ext 64 (Cryptix.CertiAkita.V7Sample.words b) = some x then 1 else 0) =
      ((1 - Cryptix.CertiAkita.V7Sample.exhaust64) / ↑Cryptix.CertiFRI.P3.Goldilocks.order) ^ 5
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.ext_blocks

/--
info: Cryptix.CertiAkita.V7Sample.extModel_mass : ∀ (x : Cryptix.CertiFRI.P3.Fp5Model),
  (Cryptix.CertiFRI.Oracle.Program.avg fun b => if Cryptix.CertiAkita.V7Sample.extModel b = some x then 1 else 0) =
    (1 - Cryptix.CertiAkita.V7Sample.exhaust64) ^ 5 / ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.extModel_mass

/--
info: Cryptix.CertiAkita.V7Sample.extModel_le : ∀ (x : Cryptix.CertiFRI.P3.Fp5Model),
  (Cryptix.CertiFRI.Oracle.Program.avg fun b => if Cryptix.CertiAkita.V7Sample.extModel b = some x then 1 else 0) ≤
    1 / ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.extModel_le

/--
info: Cryptix.CertiAkita.V7Sample.extModel_none : (Cryptix.CertiFRI.Oracle.Program.avg fun b =>
    if Cryptix.CertiAkita.V7Sample.extModel b = none then 1 else 0) =
  1 - (1 - Cryptix.CertiAkita.V7Sample.exhaust64) ^ 5
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.extModel_none

/--
info: Cryptix.CertiAkita.V7Sample.extModel_none_lt :
  (Cryptix.CertiFRI.Oracle.Program.avg fun b => if Cryptix.CertiAkita.V7Sample.extModel b = none then 1 else 0) <
    5 / 2 ^ 2048
-/
#guard_msgs (whitespace := lax) in
#check Cryptix.CertiAkita.V7Sample.extModel_none_lt

/--
info: Cryptix.CertiAkita.V7Sample.address_size : ∀ (s : Cryptix.CertiFRI.P3.V7.V7Challenger) (n : ℕ),
  (Cryptix.CertiAkita.V7Sample.address s n).size = 80
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.address_size

/--
info: Cryptix.CertiAkita.V7Sample.address_injective : ∀ (s : Cryptix.CertiFRI.P3.V7.V7Challenger) {m : ℕ},
  m ≤ 2 ^ 64 → Function.Injective fun i => Cryptix.CertiAkita.V7Sample.address s ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.address_injective

/--
info: Cryptix.CertiAkita.V7Sample.boundary_observe : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger) (message : ByteArray),
  Cryptix.CertiAkita.V7Sample.Boundary (c.observeBytes message)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.boundary_observe

/--
info: @Cryptix.CertiAkita.V7Sample.word_at_block : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Cryptix.CertiAkita.V7Sample.Boundary c →
    ∀ (j : ℕ) {i : ℕ},
      i < 8 →
        Cryptix.CertiAkita.V7Sample.wordAt (8 * j + i) c =
          (Cryptix.CertiFRI.P3.V7.digest64Words (Cryptix.CertiAkita.V7Sample.block c.flushIfPending j)).getD i 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.word_at_block

/--
info: @Cryptix.CertiAkita.V7Sample.physical_words : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Cryptix.CertiAkita.V7Sample.Boundary c →
    ∀ (m : ℕ),
      Cryptix.CertiAkita.V7Sample.words (Cryptix.CertiAkita.V7Sample.physical m c) =
        Cryptix.CertiAkita.V7Sample.stream (m * 8) c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.physical_words

/--
info: @Cryptix.CertiAkita.V7Sample.physical_base : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Cryptix.CertiAkita.V7Sample.Boundary c →
    Cryptix.CertiAkita.V7Sample.base 64 (Cryptix.CertiAkita.V7Sample.words (Cryptix.CertiAkita.V7Sample.physical 8 c)) =
      (Cryptix.CertiFRI.P3.V7.V7Challenger.sampleBaseAux 64 c).2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.physical_base

/--
info: @Cryptix.CertiAkita.V7Sample.physical_ext : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Cryptix.CertiAkita.V7Sample.Boundary c →
    Cryptix.CertiAkita.V7Sample.ext 64 (Cryptix.CertiAkita.V7Sample.words (Cryptix.CertiAkita.V7Sample.physical 40 c)) =
      (Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 c).2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.physical_ext

/--
info: @Cryptix.CertiAkita.V7Sample.physical_model : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Cryptix.CertiAkita.V7Sample.Boundary c →
    Cryptix.CertiAkita.V7Sample.extModel (Cryptix.CertiAkita.V7Sample.physical 40 c) =
      Option.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 c).2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.physical_model

/--
info: Cryptix.CertiAkita.V7Sample.sample_bits : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger) {bits : ℕ},
  bits ≤ 32 → (c.sampleBits bits).1 = c.sampleU64.1 ∧ (c.sampleBits bits).2.toNat = c.sampleU64.2.toNat % 2 ^ bits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.sample_bits

/--
info: Cryptix.CertiAkita.V7Sample.sample_at : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger) (i : ℕ) {bits : ℕ},
  bits ≤ 32 →
    ((Cryptix.CertiAkita.V7Sample.after i c).sampleBits bits).1 = Cryptix.CertiAkita.V7Sample.after (i + 1) c ∧
      ((Cryptix.CertiAkita.V7Sample.after i c).sampleBits bits).2.toNat =
        ↑(Cryptix.CertiAkita.V7Sample.pad32 (Cryptix.CertiAkita.V7Sample.wordAt i c)) % 2 ^ bits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.sample_at

/--
info: @Cryptix.CertiAkita.V7Sample.first_bits : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Cryptix.CertiAkita.V7Sample.Boundary c →
    ∀ {bits : ℕ},
      bits ≤ 32 →
        (c.sampleBits bits).2.toNat =
          ↑(Cryptix.CertiAkita.V7Sample.pad32 (Cryptix.CertiAkita.V7Sample.block c.flushIfPending 0).w0) % 2 ^ bits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.first_bits

/--
info: Cryptix.CertiAkita.V7Sample.ordered : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger) (widths : List ℕ),
  (∀ b ∈ widths, b ≤ 32) →
    Cryptix.CertiAkita.V7Sample.sequential c widths =
      (Cryptix.CertiAkita.V7Sample.after widths.length c,
        List.ofFn fun i =>
          ↑(Cryptix.CertiAkita.V7Sample.pad32 (Cryptix.CertiAkita.V7Sample.wordAt (↑i) c)) % 2 ^ widths.get i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.ordered

/--
info: @Cryptix.CertiAkita.V7Sample.lane_bits : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Cryptix.CertiAkita.V7Sample.Boundary c →
    ∀ (j : ℕ) (i : Fin 8) {bits : ℕ},
      bits ≤ 32 →
        ((Cryptix.CertiAkita.V7Sample.after (8 * j + ↑i) c).sampleBits bits).2.toNat =
          ↑(Cryptix.CertiAkita.V7Sample.pad32
                (Cryptix.CertiFRI.P3.digest64EquivFun (Cryptix.CertiAkita.V7Sample.block c.flushIfPending j) i)) %
            2 ^ bits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.lane_bits

/--
info: Cryptix.CertiAkita.V7Sample.zero_bits : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger), c.sampleBits 0 = (c.sampleU64.1, 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.zero_bits

/--
info: Cryptix.CertiAkita.V7Sample.zero_check : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger)
  (a : Cryptix.CertiFRI.P3.Goldilocks), c.checkWitness 0 a = (c.observeBase a, true)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.zero_check

/--
info: Cryptix.CertiAkita.V7Sample.check_positive : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger)
  (a : Cryptix.CertiFRI.P3.Goldilocks) {bits : ℕ},
  0 < bits →
    bits ≤ 32 →
      ((c.checkWitness bits a).2 = true ↔
        ↑(Cryptix.CertiAkita.V7Sample.pad32 (Cryptix.CertiAkita.V7Sample.block (c.observeBase a).flushIfPending 0).w0) %
            2 ^ bits =
          0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.check_positive

/--
info: 'Cryptix.CertiAkita.V7Sample.drive_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.drive_base

/--
info: 'Cryptix.CertiAkita.V7Sample.drive_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.drive_extension

/--
info: 'Cryptix.CertiAkita.V7Sample.base_bound' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.base_bound

/--
info: 'Cryptix.CertiAkita.V7Sample.extension_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.extension_bound

/--
info: 'Cryptix.CertiAkita.V7Sample.base_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.base_replay

/--
info: 'Cryptix.CertiAkita.V7Sample.ext_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.ext_replay

/--
info: 'Cryptix.CertiAkita.V7Sample.average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.average

/--
info: 'Cryptix.CertiAkita.V7Sample.exhaust64_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.exhaust64_eq

/--
info: 'Cryptix.CertiAkita.V7Sample.exhaust64_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.exhaust64_lt

/--
info: 'Cryptix.CertiAkita.V7Sample.base64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.base64

/--
info: 'Cryptix.CertiAkita.V7Sample.ext64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.ext64

/--
info: 'Cryptix.CertiAkita.V7Sample.ext64_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.ext64_lt

/--
info: 'Cryptix.CertiAkita.V7Sample.base_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.base_conditional

/--
info: 'Cryptix.CertiAkita.V7Sample.ext_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.ext_conditional

/--
info: 'Cryptix.CertiAkita.V7Sample.words_average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.words_average

/--
info: 'Cryptix.CertiAkita.V7Sample.ext_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.ext_blocks

/--
info: 'Cryptix.CertiAkita.V7Sample.extModel_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.extModel_mass

/--
info: 'Cryptix.CertiAkita.V7Sample.extModel_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.extModel_le

/--
info: 'Cryptix.CertiAkita.V7Sample.extModel_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.extModel_none

/--
info: 'Cryptix.CertiAkita.V7Sample.extModel_none_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.extModel_none_lt

/--
info: 'Cryptix.CertiAkita.V7Sample.address_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.address_size

/--
info: 'Cryptix.CertiAkita.V7Sample.address_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.address_injective

/--
info: 'Cryptix.CertiAkita.V7Sample.boundary_observe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.boundary_observe

/--
info: 'Cryptix.CertiAkita.V7Sample.word_at_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.word_at_block

/--
info: 'Cryptix.CertiAkita.V7Sample.physical_words' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.physical_words

/--
info: 'Cryptix.CertiAkita.V7Sample.physical_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.physical_base

/--
info: 'Cryptix.CertiAkita.V7Sample.physical_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.physical_ext

/--
info: 'Cryptix.CertiAkita.V7Sample.physical_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.physical_model

/--
info: 'Cryptix.CertiAkita.V7Sample.sample_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.sample_bits

/--
info: 'Cryptix.CertiAkita.V7Sample.sample_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.sample_at

/--
info: 'Cryptix.CertiAkita.V7Sample.first_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.first_bits

/--
info: 'Cryptix.CertiAkita.V7Sample.ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.ordered

/--
info: 'Cryptix.CertiAkita.V7Sample.lane_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.lane_bits

/--
info: 'Cryptix.CertiAkita.V7Sample.zero_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.zero_bits

/--
info: 'Cryptix.CertiAkita.V7Sample.zero_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.zero_check

/--
info: 'Cryptix.CertiAkita.V7Sample.check_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.check_positive
