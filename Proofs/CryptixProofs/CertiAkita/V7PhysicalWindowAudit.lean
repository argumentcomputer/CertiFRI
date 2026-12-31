import CryptixProofs.CertiAkita.V7PhysicalWindowBatch

/-!
# Physical sampler window and no-abort locks

A global failure event ranges over arbitrary starting states and counters.
The deterministic replay only uses the two physical hash roles and the
reachable buffer invariant, including partly consumed blocks.
-/

open Cryptix.CertiAkita.V7

/--
info: def Cryptix.CertiAkita.V7.Physical.position : Fin 8 → Fin 320 → Fin (41 * 8) :=
fun j k => ⟨↑j + ↑k, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Physical.position

/--
info: def Cryptix.CertiAkita.V7.Physical.gather : Fin 8 →
  (Fin 41 → Cryptix.CertiFRI.P3.Digest64) → Cryptix.CertiAkita.V7Sample.Tape 320 :=
fun j v k => Cryptix.CertiAkita.V7Sample.words v (Physical.position j k)
-/
#guard_msgs (whitespace := lax) in
#print Physical.gather

/--
info: def Cryptix.CertiAkita.V7.Physical.window : Physical.Hash →
  UInt64 → Cryptix.CertiFRI.P3.Digest64 → UInt64 → Fin 8 → Cryptix.CertiAkita.V7Sample.Tape 320 :=
fun H r d i j => Physical.gather j fun t => H (Physical.Key.squeeze r d (i + (↑t).toUInt64))
-/
#guard_msgs (whitespace := lax) in
#print Physical.window

/--
info: def Cryptix.CertiAkita.V7.Physical.Exhausted : Physical.Hash → Prop :=
fun H => ∃ r d i j, Cryptix.CertiAkita.V7Sample.ext 64 (Physical.window H r d i j) = none
-/
#guard_msgs (whitespace := lax) in
#print Physical.Exhausted

/--
info: def Cryptix.CertiAkita.V7.Physical.Buffered : Physical.Hash → Cryptix.CertiFRI.P3.V7.V7Challenger → Prop :=
fun H c =>
  c.pending.size = 0 →
    c.outPos < c.outWords.size →
      c.outWords = Cryptix.CertiFRI.P3.V7.digest64Words (H (Physical.Key.squeeze c.round c.state (c.squeezeCtr - 1)))
-/
#guard_msgs (whitespace := lax) in
#print Physical.Buffered

/--
info: def Cryptix.CertiAkita.V7.Physical.chunk : Physical.Hash →
  UInt64 → Cryptix.CertiFRI.P3.Digest64 → UInt64 → ℕ → Array UInt64 :=
fun H r d i n => Cryptix.CertiFRI.P3.V7.digest64Words (H (Physical.Key.squeeze r d (i + (n / 8).toUInt64)))
-/
#guard_msgs (whitespace := lax) in
#print Physical.chunk

/--
info: structure Cryptix.CertiAkita.V7.Physical.Cursor (H : Physical.Hash) (r : UInt64) (d : Cryptix.CertiFRI.P3.Digest64)
  (i : UInt64) (n : ℕ) (c : Cryptix.CertiFRI.P3.V7.V7Challenger) : Prop
number of parameters: 6
fields:
  Cryptix.CertiAkita.V7.Physical.Cursor.pending : c.pending.size = 0
  Cryptix.CertiAkita.V7.Physical.Cursor.round : c.round = r
  Cryptix.CertiAkita.V7.Physical.Cursor.state : c.state = d
  Cryptix.CertiAkita.V7.Physical.Cursor.available : c.outWords.size ≤ c.outPos ∧
        n % 8 = 0 ∧ c.squeezeCtr = i + (n / 8).toUInt64 ∨
      c.outWords = Physical.chunk H r d i n ∧ c.outPos = n % 8 ∧ c.squeezeCtr = i + (n / 8).toUInt64 + 1
constructor:
  Cryptix.CertiAkita.V7.Physical.Cursor.mk {H : Physical.Hash} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64}
    {i : UInt64} {n : ℕ} {c : Cryptix.CertiFRI.P3.V7.V7Challenger} (pending : c.pending.size = 0) (round : c.round = r)
    (state : c.state = d)
    (available :
      c.outWords.size ≤ c.outPos ∧ n % 8 = 0 ∧ c.squeezeCtr = i + (n / 8).toUInt64 ∨
        c.outWords = Physical.chunk H r d i n ∧ c.outPos = n % 8 ∧ c.squeezeCtr = i + (n / 8).toUInt64 + 1) :
    Physical.Cursor H r d i n c
-/
#guard_msgs (whitespace := lax) in
#print Physical.Cursor

/--
info: def Cryptix.CertiAkita.V7.Physical.rawWord : Physical.Hash → ℕ → Cryptix.CertiFRI.P3.V7.V7Challenger → UInt64 :=
fun H x x_1 =>
  Nat.brecOn (motive := fun x => Cryptix.CertiFRI.P3.V7.V7Challenger → UInt64) x (Physical.rawWord._f H) x_1
-/
#guard_msgs (whitespace := lax) in
#print Physical.rawWord

/--
info: def Cryptix.CertiAkita.V7.Physical.input : Physical.Hash →
  (n : ℕ) → Cryptix.CertiFRI.P3.V7.V7Challenger → Cryptix.CertiAkita.V7Sample.Tape n :=
fun H n c i => Physical.rawWord H (↑i) c
-/
#guard_msgs (whitespace := lax) in
#print Physical.input

/--
info: inductive Cryptix.CertiAkita.V7.Physical.Reachable : Physical.Hash → Physical.State → Prop
number of parameters: 1
constructors:
Cryptix.CertiAkita.V7.Physical.Reachable.seed : ∀ {H : Physical.Hash} (seed : ByteArray),
  Physical.Reachable H { inner := Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.seedCall seed) }
Cryptix.CertiAkita.V7.Physical.Reachable.observe : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s → ∀ (o : Physical.Obs), Physical.Reachable H ((Physical.challenger H).observe s o)
Cryptix.CertiAkita.V7.Physical.Reachable.field : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s → Physical.Reachable H ((Physical.challenger H).sampleExt s).2
Cryptix.CertiAkita.V7.Physical.Reachable.bits : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s → ∀ (b : ℕ), Physical.Reachable H ((Physical.challenger H).sampleBits s b).2
-/
#guard_msgs (whitespace := lax) in
#print Physical.Reachable

/--
info: def Cryptix.CertiAkita.V7.Physical.Aborted : Physical.Hash → Prop :=
fun H => ∃ s, Physical.Reachable H s ∧ s.ok = false
-/
#guard_msgs (whitespace := lax) in
#print Physical.Aborted

/--
info: def Cryptix.CertiAkita.V7.Physical.FailedDraw : Physical.Hash → Prop :=
fun H =>
  ∃ s,
    Physical.Reachable H s ∧
      s.ok = true ∧ (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.extensionCall s.inner)).2 = none
-/
#guard_msgs (whitespace := lax) in
#print Physical.FailedDraw

/--
info: def Cryptix.CertiAkita.V7.Physical.beforeIndices : Physical.Hash →
  Physical.Sys →
    Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiAkita.V7Duplex.Attempt → ℕ → Cryptix.CertiAkita.V7Duplex.Shard → Physical.State :=
fun H sys vk a shard π =>
  have ch := Physical.challenger H;
  have init := Physical.start H sys vk;
  have z := (Cryptix.CertiAkita.V7Duplex.zDraw ch init sys a).1;
  have common := (Cryptix.CertiAkita.V7Duplex.shared ch init sys a).2.2;
  have main := Cryptix.CertiFRI.Stark.mainChallenges ch (ch.observe common (Cryptix.CertiFRI.Stark.observeNat shard)) π;
  have claims := Cryptix.CertiFRI.Stark.openingClaimsPinned sys π main.zeta z (a.pinned.getD shard #[]);
  have shape := Cryptix.CertiFRI.Fri.claimShape claims;
  have p := sys.fri;
  have arities := Cryptix.CertiFRI.Fri.scheduleOfShape p shape;
  have t :=
    ch.observeAll main.state
      (List.map Cryptix.CertiFRI.Observation.ext (Cryptix.CertiFRI.Fri.claimValues claims).toList);
  have sched :=
    Cryptix.CertiFRI.Fri.TensorSchedule.sample ch t (Cryptix.CertiFRI.Fri.maxWidth shape)
      (Cryptix.CertiFRI.Fri.maxOpeningsPerHeight p.logBlowup shape);
  have proof := π.openingProof;
  have last :=
    Cryptix.CertiFRI.Fri.commitPhase ch p.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses arities.length
      sched.2;
  have fin := ch.observeAll last.2.2 (Cryptix.CertiFRI.Fri.finalMessageMulti arities proof.finalPoly);
  (ch.checkWitness fin p.queryPowBits proof.queryPowWitness).2
-/
#guard_msgs (whitespace := lax) in
#print Physical.beforeIndices

/--
info: Physical.position_injective : ∀ (j : Fin 8), Function.Injective (Physical.position j)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.position_injective

/--
info: Physical.gather_balanced : ∀ (j : Fin 8), Cryptix.CertiFRI.Oracle.Balanced (Physical.gather j)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.gather_balanced

/--
info: Physical.gather_average : ∀ (j : Fin 8) (test : Cryptix.CertiAkita.V7Sample.Tape 320 → ℝ),
  (Cryptix.CertiFRI.Oracle.Program.avg fun v => test (Physical.gather j v)) = Cryptix.CertiFRI.Oracle.Program.avg test
-/
#guard_msgs (whitespace := lax) in
#check @Physical.gather_average

/--
info: Physical.window_word : ∀ (H : Physical.Hash) (r : UInt64) (d : Cryptix.CertiFRI.P3.Digest64) (i : UInt64) (j : Fin 8)
  (k : Fin 320),
  Physical.window H r d i j k =
    (Cryptix.CertiFRI.P3.V7.digest64Words (H (Physical.Key.squeeze r d (i + ((↑j + ↑k) / 8).toUInt64)))).getD
      ((↑j + ↑k) % 8) 0
-/
#guard_msgs (whitespace := lax) in
#check @Physical.window_word

/--
info: @Physical.clear_flush : ∀ {H : Physical.Hash} {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  c.pending.size = 0 → Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush c) = c
-/
#guard_msgs (whitespace := lax) in
#check @Physical.clear_flush

/--
info: Physical.clear_after_flush : ∀ (H : Physical.Hash) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush c)).pending.size = 0
-/
#guard_msgs (whitespace := lax) in
#check @Physical.clear_after_flush

/--
info: @Physical.Buffered.flush : ∀ {H : Physical.Hash} {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Buffered H c → Physical.Buffered H (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush c))
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Buffered.flush

/--
info: @Physical.Buffered.begin : ∀ {H : Physical.Hash} {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Buffered H c →
    ∃ r d i j, Physical.Cursor H r d i (↑j) (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush c))
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Buffered.begin

/--
info: Physical.read_flushed : ∀ (H : Physical.Hash) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Cryptix.CertiFRI.Oracle.OracleComp.run H
      (Physical.word (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush c))) =
    Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.word c)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.read_flushed

/--
info: @Physical.Cursor.read : ∀ {H : Physical.Hash} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64} {i : UInt64} {n : ℕ}
  {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Cursor H r d i n c →
    have v := Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.word c);
    v.2 = (Physical.chunk H r d i n).getD (n % 8) 0 ∧
      v.1.pending.size = 0 ∧
        v.1.round = r ∧
          v.1.state = d ∧
            v.1.outWords = Physical.chunk H r d i n ∧ v.1.outPos = n % 8 + 1 ∧ v.1.squeezeCtr = i + (n / 8).toUInt64 + 1
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Cursor.read

/--
info: @Physical.Cursor.next : ∀ {H : Physical.Hash} {r : UInt64} {d : Cryptix.CertiFRI.P3.Digest64} {i : UInt64} {n : ℕ}
  {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Cursor H r d i n c →
    Physical.Cursor H r d i (n + 1) (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.word c)).1
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Cursor.next

/--
info: @Physical.Buffered.word : ∀ {H : Physical.Hash} {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Buffered H c → Physical.Buffered H (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.word c)).1
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Buffered.word

/--
info: Physical.raw_flush : ∀ (H : Physical.Hash) (k : ℕ) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Physical.rawWord H k (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush c)) = Physical.rawWord H k c
-/
#guard_msgs (whitespace := lax) in
#check @Physical.raw_flush

/--
info: Physical.scan_input : ∀ (H : Physical.Hash) {α : Type} {n : ℕ} {w : Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α)},
  Cryptix.CertiAkita.V7Sample.Within n w →
    ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
      Cryptix.CertiAkita.V7Sample.sample w (Physical.input H n c) =
        (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.scan w c)).2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.scan_input

/--
info: Physical.extension_input : ∀ (H : Physical.Hash) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.extensionCall c)).2 =
    Cryptix.CertiAkita.V7Sample.ext 64 (Physical.input H 320 c)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.extension_input

/--
info: @Physical.Cursor.word_eq : ∀ {H : Physical.Hash} {r i : UInt64} {d : Cryptix.CertiFRI.P3.Digest64} {n : ℕ}
  {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Cursor H r d i n c →
    ∀ (k : ℕ), Physical.rawWord H k c = (Physical.chunk H r d i (n + k)).getD ((n + k) % 8) 0
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Cursor.word_eq

/--
info: @Physical.Buffered.window_eq : ∀ {H : Physical.Hash} {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Buffered H c → ∃ r d i j, Physical.input H 320 c = Physical.window H r d i j
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Buffered.window_eq

/--
info: @Physical.Buffered.scan : ∀ {H : Physical.Hash} {α : Type} {n : ℕ} {c : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {w : Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α)},
  Physical.Buffered H c →
    Cryptix.CertiAkita.V7Sample.Within n w →
      Physical.Buffered H (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.scan w c)).1
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Buffered.scan

/--
info: @Physical.Buffered.extension : ∀ {H : Physical.Hash} {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Buffered H c → Physical.Buffered H (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.extensionCall c)).1
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Buffered.extension

/--
info: @Physical.extension_failed : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger} (H : Physical.Hash),
  Physical.Buffered H c →
    (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.extensionCall c)).2 = none → Physical.Exhausted H
-/
#guard_msgs (whitespace := lax) in
#check @Physical.extension_failed

/--
info: @Physical.extension_live : ∀ {H : Physical.Hash} {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  ¬Physical.Exhausted H →
    Physical.Buffered H c → ∃ x, (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.extensionCall c)).2 = some x
-/
#guard_msgs (whitespace := lax) in
#check @Physical.extension_live

/--
info: Physical.seed_buffered : ∀ (H : Physical.Hash) (seed : ByteArray),
  Physical.Buffered H (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.seedCall seed))
-/
#guard_msgs (whitespace := lax) in
#check @Physical.seed_buffered

/--
info: @Physical.Buffered.observe : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Buffered H s.inner → ∀ (o : Physical.Obs), Physical.Buffered H ((Physical.challenger H).observe s o).inner
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Buffered.observe

/--
info: @Physical.Buffered.bits : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Buffered H s.inner → ∀ (b : ℕ), Physical.Buffered H ((Physical.challenger H).sampleBits s b).2.inner
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Buffered.bits

/--
info: @Physical.Buffered.field : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Buffered H s.inner → Physical.Buffered H ((Physical.challenger H).sampleExt s).2.inner
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Buffered.field

/--
info: @Physical.Reachable.buffered : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s → Physical.Buffered H s.inner
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Reachable.buffered

/--
info: @Physical.field_ok : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Buffered H s.inner → s.ok = true → ¬Physical.Exhausted H → ((Physical.challenger H).sampleExt s).2.ok = true
-/
#guard_msgs (whitespace := lax) in
#check @Physical.field_ok

/--
info: @Physical.Reachable.ok : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s → ¬Physical.Exhausted H → s.ok = true
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Reachable.ok

/--
info: @Physical.Reachable.failure : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s → s.ok = false → Physical.Exhausted H
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Reachable.failure

/--
info: @Physical.Reachable.extension_live : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s →
    ¬Physical.Exhausted H → ∃ x, (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.extensionCall s.inner)).2 = some x
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Reachable.extension_live

/--
info: @Physical.Reachable.observeAll : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s → ∀ (os : List Physical.Obs), Physical.Reachable H ((Physical.challenger H).observeAll s os)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Reachable.observeAll

/--
info: Physical.reachable_initial : ∀ (H : Physical.Hash) (seed : ByteArray) (vk : Cryptix.CertiFRI.P3.Digest64),
  Physical.Reachable H (Physical.initial H seed vk)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.reachable_initial

/--
info: Physical.reachable_start : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64),
  Physical.Reachable H (Physical.start H sys vk)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.reachable_start

/--
info: @Physical.Reachable.witness : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s →
    ∀ (b : ℕ) (w : Cryptix.CertiFRI.P3.Goldilocks), Physical.Reachable H ((Physical.challenger H).checkWitness s b w).2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Reachable.witness

/--
info: @Physical.Reachable.fields : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s →
    ∀ (n : ℕ), Physical.Reachable H (Cryptix.CertiFRI.Fri.sampleExtMany (Physical.challenger H) n s).2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Reachable.fields

/--
info: @Physical.Reachable.tensor : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s →
    ∀ (W M : ℕ), Physical.Reachable H (Cryptix.CertiFRI.Fri.TensorSchedule.sample (Physical.challenger H) s W M).2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Reachable.tensor

/--
info: @Physical.Reachable.commits : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s →
    ∀ (pow : ℕ) (roots : Array Cryptix.CertiFRI.P3.Digest64) (ws : Array Cryptix.CertiFRI.P3.Goldilocks) (n : ℕ),
      Physical.Reachable H (Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger H) pow roots ws n s).2.2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Reachable.commits

/--
info: @Physical.Reachable.lookup : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s → Physical.Reachable H (Cryptix.CertiFRI.Stark.lookupChallenges (Physical.challenger H) s).2.2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Reachable.lookup

/--
info: @Physical.Reachable.main : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s →
    ∀ {I C : Type}
      (π :
        Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
          Cryptix.CertiFRI.P3.Digest64 I C),
      Physical.Reachable H (Cryptix.CertiFRI.Stark.mainChallenges (Physical.challenger H) s π).state
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Reachable.main

/--
info: @Physical.Reachable.failed_draw : ∀ {H : Physical.Hash} {s : Physical.State},
  Physical.Reachable H s → s.ok = false → Physical.FailedDraw H
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Reachable.failed_draw

/--
info: Physical.aborted_iff : ∀ (H : Physical.Hash), Physical.Aborted H ↔ Physical.FailedDraw H
-/
#guard_msgs (whitespace := lax) in
#check @Physical.aborted_iff

/--
info: @Physical.Aborted.exhausted : ∀ {H : Physical.Hash}, Physical.Aborted H → Physical.Exhausted H
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Aborted.exhausted

/--
info: Physical.reachable_z : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Physical.Reachable H (Cryptix.CertiAkita.V7Duplex.zDraw (Physical.challenger H) (Physical.start H sys vk) sys a).2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.reachable_z

/--
info: Physical.reachable_shared : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Physical.Reachable H (Cryptix.CertiAkita.V7Duplex.shared (Physical.challenger H) (Physical.start H sys vk) sys a).2.2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.reachable_shared

/--
info: Physical.reachable_query : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (shard : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard),
  Physical.Reachable H (Physical.beforeIndices H sys vk a shard π)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.reachable_query

/--
info: @Physical.Reachable.read_bits : ∀ {s : Physical.State} {H : Physical.Hash},
  Physical.Reachable H s →
    ∀ (bits n : ℕ), Physical.Reachable H ((fun u => ((Physical.challenger H).sampleBits u bits).2)^[n] s)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.Reachable.read_bits

/--
info: Physical.live_query : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  ¬Physical.Exhausted H →
    ∀ (shard : ℕ) (π : Cryptix.CertiAkita.V7Duplex.Shard) (bits n : ℕ),
      ((fun u => ((Physical.challenger H).sampleBits u bits).2)^[n] (Physical.beforeIndices H sys vk a shard π)).ok =
        true
-/
#guard_msgs (whitespace := lax) in
#check @Physical.live_query

/--
info: 'Cryptix.CertiAkita.V7.Physical.position_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.position_injective

/--
info: 'Cryptix.CertiAkita.V7.Physical.gather_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.gather_balanced

/--
info: 'Cryptix.CertiAkita.V7.Physical.gather_average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.gather_average

/--
info: 'Cryptix.CertiAkita.V7.Physical.window_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.window_word

/--
info: 'Cryptix.CertiAkita.V7.Physical.clear_flush' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.clear_flush

/--
info: 'Cryptix.CertiAkita.V7.Physical.clear_after_flush' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.clear_after_flush

/--
info: 'Cryptix.CertiAkita.V7.Physical.Buffered.flush' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Buffered.flush

/--
info: 'Cryptix.CertiAkita.V7.Physical.Buffered.begin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Buffered.begin

/--
info: 'Cryptix.CertiAkita.V7.Physical.read_flushed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.read_flushed

/--
info: 'Cryptix.CertiAkita.V7.Physical.Cursor.read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Cursor.read

/--
info: 'Cryptix.CertiAkita.V7.Physical.Cursor.next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Cursor.next

/--
info: 'Cryptix.CertiAkita.V7.Physical.Buffered.word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Buffered.word

/--
info: 'Cryptix.CertiAkita.V7.Physical.raw_flush' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.raw_flush

/--
info: 'Cryptix.CertiAkita.V7.Physical.scan_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.scan_input

/--
info: 'Cryptix.CertiAkita.V7.Physical.extension_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.extension_input

/--
info: 'Cryptix.CertiAkita.V7.Physical.Cursor.word_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Cursor.word_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.Buffered.window_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Buffered.window_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.Buffered.scan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Buffered.scan

/--
info: 'Cryptix.CertiAkita.V7.Physical.Buffered.extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Buffered.extension

/--
info: 'Cryptix.CertiAkita.V7.Physical.extension_failed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.extension_failed

/--
info: 'Cryptix.CertiAkita.V7.Physical.extension_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.extension_live

/--
info: 'Cryptix.CertiAkita.V7.Physical.seed_buffered' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.seed_buffered

/--
info: 'Cryptix.CertiAkita.V7.Physical.Buffered.observe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Buffered.observe

/--
info: 'Cryptix.CertiAkita.V7.Physical.Buffered.bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Buffered.bits

/--
info: 'Cryptix.CertiAkita.V7.Physical.Buffered.field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Buffered.field

/--
info: 'Cryptix.CertiAkita.V7.Physical.Reachable.buffered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Reachable.buffered

/--
info: 'Cryptix.CertiAkita.V7.Physical.field_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.field_ok

/--
info: 'Cryptix.CertiAkita.V7.Physical.Reachable.ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Reachable.ok

/--
info: 'Cryptix.CertiAkita.V7.Physical.Reachable.failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Reachable.failure

/--
info: 'Cryptix.CertiAkita.V7.Physical.Reachable.extension_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Reachable.extension_live

/--
info: 'Cryptix.CertiAkita.V7.Physical.Reachable.observeAll' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Reachable.observeAll

/--
info: 'Cryptix.CertiAkita.V7.Physical.reachable_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.reachable_initial

/--
info: 'Cryptix.CertiAkita.V7.Physical.reachable_start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.reachable_start

/--
info: 'Cryptix.CertiAkita.V7.Physical.Reachable.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Reachable.witness

/--
info: 'Cryptix.CertiAkita.V7.Physical.Reachable.fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Reachable.fields

/--
info: 'Cryptix.CertiAkita.V7.Physical.Reachable.tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Reachable.tensor

/--
info: 'Cryptix.CertiAkita.V7.Physical.Reachable.commits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Reachable.commits

/--
info: 'Cryptix.CertiAkita.V7.Physical.Reachable.lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Reachable.lookup

/--
info: 'Cryptix.CertiAkita.V7.Physical.Reachable.main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Reachable.main

/--
info: 'Cryptix.CertiAkita.V7.Physical.Reachable.failed_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Reachable.failed_draw

/--
info: 'Cryptix.CertiAkita.V7.Physical.aborted_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.aborted_iff

/--
info: 'Cryptix.CertiAkita.V7.Physical.Aborted.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Aborted.exhausted

/--
info: 'Cryptix.CertiAkita.V7.Physical.reachable_z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.reachable_z

/--
info: 'Cryptix.CertiAkita.V7.Physical.reachable_shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.reachable_shared

/--
info: 'Cryptix.CertiAkita.V7.Physical.reachable_query' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.reachable_query

/--
info: 'Cryptix.CertiAkita.V7.Physical.Reachable.read_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.Reachable.read_bits

/--
info: 'Cryptix.CertiAkita.V7.Physical.live_query' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.live_query
