import CryptixProofs.CertiAkita.V7PhysicalReceipt

/-!
# Physical v7 transcript audit

The locks cover the physical address codec, ordered query program,
exact pinned verifier substitution, typed lane links, counter checks
and first-stage byte caps. Probability claims about a shared address
space are outside this deterministic certificate.
-/

open Cryptix.CertiAkita.V7

/--
info: inductive Cryptix.CertiAkita.V7.Physical.Key : Type
number of parameters: 0
constructors:
Cryptix.CertiAkita.V7.Physical.Key.absorb : UInt64 → Cryptix.CertiFRI.P3.Digest64 → ByteArray → Physical.Key
Cryptix.CertiAkita.V7.Physical.Key.squeeze : UInt64 → Cryptix.CertiFRI.P3.Digest64 → UInt64 → Physical.Key
-/
#guard_msgs (whitespace := lax) in
#print Physical.Key

/--
info: def Cryptix.CertiAkita.V7.Physical.domain : Physical.Key → Cryptix.CertiFRI.P3.V7.Blake2bDomain :=
fun x =>
  match x with
  | Physical.Key.absorb round previous pending => Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7TranscriptAbsorbBatch
  | Physical.Key.squeeze round state counter => Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7TranscriptSqueezeBatch
-/
#guard_msgs (whitespace := lax) in
#print Physical.domain

/--
info: def Cryptix.CertiAkita.V7.Physical.payload : Physical.Key → ByteArray :=
fun x =>
  match x with
  | Physical.Key.absorb r d m => Cryptix.CertiFRI.P3.V7.absorbMsg r d m
  | Physical.Key.squeeze r d i => Cryptix.CertiFRI.P3.V7.squeezeMsg r d i
-/
#guard_msgs (whitespace := lax) in
#print Physical.payload

/--
info: def Cryptix.CertiAkita.V7.Physical.preimage : Physical.Key → ByteArray × ByteArray :=
fun k => ((Physical.domain k).personalBytes, Physical.payload k)
-/
#guard_msgs (whitespace := lax) in
#print Physical.preimage

/--
info: def Cryptix.CertiAkita.V7.Physical.initialized : Physical.Key → Cryptix.CertiFRI.P3.Digest64 × ByteArray :=
fun k => ((Physical.domain k).initState, Physical.payload k)
-/
#guard_msgs (whitespace := lax) in
#print Physical.initialized

/--
info: def Cryptix.CertiAkita.V7.Physical.concrete : Physical.Key → Cryptix.CertiFRI.P3.Digest64 :=
fun k => (Physical.domain k).hashBytes (Physical.payload k)
-/
#guard_msgs (whitespace := lax) in
#print Physical.concrete

/--
info: def Cryptix.CertiAkita.V7.Physical.initKey : ByteArray → Physical.Key :=
fun seed => Physical.Key.absorb 0 Cryptix.CertiFRI.P3.V7.V7Challenger.zeroDigest seed
-/
#guard_msgs (whitespace := lax) in
#print Physical.initKey

/--
info: def Cryptix.CertiAkita.V7.Physical.absorbKey : Cryptix.CertiFRI.P3.V7.V7Challenger → Physical.Key :=
fun c => Physical.Key.absorb (c.round + 1) c.state c.pending
-/
#guard_msgs (whitespace := lax) in
#print Physical.absorbKey

/--
info: def Cryptix.CertiAkita.V7.Physical.squeezeKey : Cryptix.CertiFRI.P3.V7.V7Challenger → ℕ → Physical.Key :=
fun c i => Physical.Key.squeeze c.round c.state (c.squeezeCtr + i.toUInt64)
-/
#guard_msgs (whitespace := lax) in
#print Physical.squeezeKey

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Physical.Hash : Type :=
Physical.Key → Cryptix.CertiFRI.P3.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Physical.Hash

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Physical.Comp : Type → Type :=
fun α => Cryptix.CertiFRI.Oracle.OracleComp (fun x => Cryptix.CertiFRI.P3.Digest64) α
-/
#guard_msgs (whitespace := lax) in
#print Physical.Comp

/--
info: def Cryptix.CertiAkita.V7.Physical.Tagged : Cryptix.CertiFRI.P3.V7.V7Challenger → Prop :=
fun c =>
  c.absorbDomain = Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7TranscriptAbsorbBatch ∧
    c.squeezeDomain = Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7TranscriptSqueezeBatch
-/
#guard_msgs (whitespace := lax) in
#print Physical.Tagged

/--
info: def Cryptix.CertiAkita.V7.Physical.seedCall : ByteArray → Physical.Comp Cryptix.CertiFRI.P3.V7.V7Challenger :=
fun seed =>
  Cryptix.CertiFRI.Oracle.OracleComp.queryBind (Physical.initKey seed) fun d =>
    Cryptix.CertiFRI.Oracle.OracleComp.pure
      { absorbDomain := Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7TranscriptAbsorbBatch,
        squeezeDomain := Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7TranscriptSqueezeBatch, state := d, round := 0,
        pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 }
-/
#guard_msgs (whitespace := lax) in
#print Physical.seedCall

/--
info: def Cryptix.CertiAkita.V7.Physical.flush : Cryptix.CertiFRI.P3.V7.V7Challenger →
  Physical.Comp Cryptix.CertiFRI.P3.V7.V7Challenger :=
fun c =>
  if (c.pending.size == 0) = true then Cryptix.CertiFRI.Oracle.OracleComp.pure c
  else
    Cryptix.CertiFRI.Oracle.OracleComp.queryBind (Physical.absorbKey c) fun d =>
      Cryptix.CertiFRI.Oracle.OracleComp.pure
        { absorbDomain := c.absorbDomain, squeezeDomain := c.squeezeDomain, state := d, round := c.round + 1,
          pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 }
-/
#guard_msgs (whitespace := lax) in
#print Physical.flush

/--
info: def Cryptix.CertiAkita.V7.Physical.refill : Cryptix.CertiFRI.P3.V7.V7Challenger →
  Physical.Comp (Cryptix.CertiFRI.P3.V7.V7Challenger × UInt64) :=
fun c =>
  Cryptix.CertiFRI.Oracle.OracleComp.queryBind (Physical.squeezeKey c 0) fun d =>
    have ws := Cryptix.CertiFRI.P3.V7.digest64Words d;
    Cryptix.CertiFRI.Oracle.OracleComp.pure
      ({ absorbDomain := c.absorbDomain, squeezeDomain := c.squeezeDomain, state := c.state, round := c.round,
          pending := c.pending, squeezeCtr := c.squeezeCtr + 1, outWords := ws, outPos := 1 },
        ws.getD 0 0)
-/
#guard_msgs (whitespace := lax) in
#print Physical.refill

/--
info: def Cryptix.CertiAkita.V7.Physical.take : Cryptix.CertiFRI.P3.V7.V7Challenger →
  Physical.Comp (Cryptix.CertiFRI.P3.V7.V7Challenger × UInt64) :=
fun c =>
  if h : c.outPos < c.outWords.size then
    Cryptix.CertiFRI.Oracle.OracleComp.pure
      ({ absorbDomain := c.absorbDomain, squeezeDomain := c.squeezeDomain, state := c.state, round := c.round,
          pending := c.pending, squeezeCtr := c.squeezeCtr, outWords := c.outWords, outPos := c.outPos + 1 },
        c.outWords[c.outPos])
  else Physical.refill c
-/
#guard_msgs (whitespace := lax) in
#print Physical.take

/--
info: def Cryptix.CertiAkita.V7.Physical.word : Cryptix.CertiFRI.P3.V7.V7Challenger →
  Physical.Comp (Cryptix.CertiFRI.P3.V7.V7Challenger × UInt64) :=
fun c => Cryptix.CertiFRI.Oracle.OracleComp.bind (Physical.flush c) Physical.take
-/
#guard_msgs (whitespace := lax) in
#print Physical.word

/--
info: def Cryptix.CertiAkita.V7.Physical.budget : Cryptix.CertiFRI.P3.V7.V7Challenger → ℕ → ℕ :=
fun c n => if (c.pending.size == 0) = true then (n - (c.outWords.size - c.outPos) + 7) / 8 else (n + 7) / 8 + 1
-/
#guard_msgs (whitespace := lax) in
#print Physical.budget

/--
info: def Cryptix.CertiAkita.V7.Physical.scan : {α : Type} →
  Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α) →
    Cryptix.CertiFRI.P3.V7.V7Challenger → Physical.Comp (Cryptix.CertiFRI.P3.V7.V7Challenger × Option α) :=
fun {α} x x_1 =>
  Cryptix.CertiFRI.P3.HonestRunOracle.Rd.brecOn (motive := fun x =>
    Cryptix.CertiFRI.P3.V7.V7Challenger → Physical.Comp (Cryptix.CertiFRI.P3.V7.V7Challenger × Option α)) x
    Physical.scan._f x_1
-/
#guard_msgs (whitespace := lax) in
#print Physical.scan

/--
info: def Cryptix.CertiAkita.V7.Physical.extensionCall : Cryptix.CertiFRI.P3.V7.V7Challenger →
  Physical.Comp (Cryptix.CertiFRI.P3.V7.V7Challenger × Option Cryptix.CertiFRI.P3.GoldilocksExt5) :=
fun c => Physical.scan (Cryptix.CertiAkita.V7Sample.extension 64) c
-/
#guard_msgs (whitespace := lax) in
#print Physical.extensionCall

/--
info: def Cryptix.CertiAkita.V7.Physical.draw : Cryptix.CertiFRI.P3.V7.V7Challenger ×
    Option Cryptix.CertiFRI.P3.GoldilocksExt5 →
  Cryptix.CertiFRI.P3.GoldilocksExt5 × Physical.State :=
fun x =>
  match x with
  | (c, some a) => (a, { inner := c })
  | (c, none) => (0, { inner := c, ok := false })
-/
#guard_msgs (whitespace := lax) in
#print Physical.draw

/--
info: def Cryptix.CertiAkita.V7.Physical.low : Cryptix.CertiFRI.P3.V7.V7Challenger × UInt64 → ℕ → ℕ × Physical.State :=
fun r b =>
  have v := if (b == 0) = true then 0 else r.2 &&& 1 <<< b.toUInt64 - 1;
  (v.toNat, { inner := r.1 })
-/
#guard_msgs (whitespace := lax) in
#print Physical.low

/--
info: def Cryptix.CertiAkita.V7.Physical.challenger : Physical.Hash →
  Cryptix.CertiFRI.Challenger Physical.State Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
    Cryptix.CertiFRI.P3.Digest64 :=
fun H =>
  { observe := Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observe,
    sampleExt := fun s =>
      if (!s.ok) = true then (0, s)
      else Physical.draw (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.extensionCall s.inner)),
    sampleBits := fun s b =>
      if (!s.ok) = true then (0, s)
      else Physical.low (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.word s.inner)) b,
    ok := fun s => s.ok }
-/
#guard_msgs (whitespace := lax) in
#print Physical.challenger

/--
info: def Cryptix.CertiAkita.V7.Physical.header : Cryptix.CertiFRI.P3.Digest64 → List Physical.Obs :=
fun vk =>
  [Cryptix.CertiFRI.Stark.observeNat 5, Cryptix.CertiFRI.Stark.observeNat 1, Cryptix.CertiFRI.Stark.observeNat 3,
    Cryptix.CertiFRI.Observation.digest vk]
-/
#guard_msgs (whitespace := lax) in
#print Physical.header

/--
info: def Cryptix.CertiAkita.V7.Physical.initial : Physical.Hash →
  ByteArray → Cryptix.CertiFRI.P3.Digest64 → Physical.State :=
fun H seed vk =>
  (Physical.challenger H).observeAll { inner := Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.seedCall seed) }
    (Physical.header vk)
-/
#guard_msgs (whitespace := lax) in
#print Physical.initial

/--
info: def Cryptix.CertiAkita.V7.Physical.start : Physical.Hash →
  Physical.Sys → Cryptix.CertiFRI.P3.Digest64 → Physical.State :=
fun H sys vk => Physical.initial H (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri) vk
-/
#guard_msgs (whitespace := lax) in
#print Physical.start

/--
info: def Cryptix.CertiAkita.V7.Physical.Valid : Physical.State → Prop :=
fun s => Physical.Tagged s.inner
-/
#guard_msgs (whitespace := lax) in
#print Physical.Valid

/--
info: def Cryptix.CertiAkita.V7.Physical.observed : Physical.Obs → ByteArray :=
fun x =>
  match x with
  | Cryptix.CertiFRI.Observation.base x => Cryptix.CertiFRI.P3.Goldilocks.pushBytes ByteArray.empty x
  | Cryptix.CertiFRI.Observation.ext x => Cryptix.CertiFRI.P3.GoldilocksExt5.pushBytes ByteArray.empty x
  | Cryptix.CertiFRI.Observation.digest x => Cryptix.CertiFRI.P3.V7.pushDigest64 ByteArray.empty x
-/
#guard_msgs (whitespace := lax) in
#print Physical.observed

/--
info: def Cryptix.CertiAkita.V7.Physical.bytes : List Physical.Obs → ByteArray :=
fun x => List.brecOn x Physical.bytes._f
-/
#guard_msgs (whitespace := lax) in
#print Physical.bytes

/--
info: def Cryptix.CertiAkita.V7.Physical.firstPending : Physical.Sys →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7Duplex.Attempt → ByteArray :=
fun sys vk a =>
  Physical.bytes (Physical.header vk) ++ Physical.bytes (Cryptix.CertiFRI.Stark.batchFirstMessage sys a.batch.preamble)
-/
#guard_msgs (whitespace := lax) in
#print Physical.firstPending

/--
info: def Cryptix.CertiAkita.V7.Physical.firstInput : Physical.Hash →
  Physical.Sys → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7Duplex.Attempt → Physical.State :=
fun H sys vk a => Cryptix.CertiAkita.V7Duplex.zInput (Physical.challenger H) (Physical.start H sys vk) sys a
-/
#guard_msgs (whitespace := lax) in
#print Physical.firstInput

/--
info: def Cryptix.CertiAkita.V7.Physical.nextKey : Physical.Hash →
  Physical.Sys → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7Duplex.Attempt → Physical.Key :=
fun H sys vk a =>
  Physical.Key.absorb 1 (H (Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri)))
    (Physical.firstPending sys vk a)
-/
#guard_msgs (whitespace := lax) in
#print Physical.nextKey

/--
info: def Cryptix.CertiAkita.V7.Physical.firstKey : Physical.Sys →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7Duplex.Attempt → Physical.Key :=
fun sys vk a => Physical.nextKey Physical.concrete sys vk a
-/
#guard_msgs (whitespace := lax) in
#print Physical.firstKey

/--
info: def Cryptix.CertiAkita.V7.Physical.staged : Physical.Sys →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Attempt → Cryptix.CertiFRI.P3.V7.V7Challenger → Physical.State :=
fun sys vk a c =>
  Cryptix.CertiAkita.V7Duplex.zInput Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger
    (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observeAll { inner := c } (Physical.header vk)) sys a
-/
#guard_msgs (whitespace := lax) in
#print Physical.staged

/--
info: def Cryptix.CertiAkita.V7.Physical.firstProgram : Physical.Sys →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.V7Duplex.Attempt → Physical.Comp (Cryptix.CertiFRI.P3.GoldilocksExt5 × Physical.State) :=
fun sys vk a =>
  Cryptix.CertiFRI.Oracle.OracleComp.bind (Physical.seedCall (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri))
    fun c =>
    Cryptix.CertiFRI.Oracle.OracleComp.bind (Physical.extensionCall (Physical.staged sys vk a c).inner) fun p =>
      Cryptix.CertiFRI.Oracle.OracleComp.pure (Physical.draw p)
-/
#guard_msgs (whitespace := lax) in
#print Physical.firstProgram

/--
info: def Cryptix.CertiAkita.V7.Physical.firstSqueeze : Physical.Hash →
  Physical.Sys → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7Duplex.Attempt → Physical.Key :=
fun H sys vk a => Physical.Key.squeeze 1 (H (Physical.nextKey H sys vk a)) 0
-/
#guard_msgs (whitespace := lax) in
#print Physical.firstSqueeze

/--
info: def Cryptix.CertiAkita.V7.Physical.sequence : Physical.Hash →
  Cryptix.CertiFRI.P3.V7.V7Challenger → ℕ → List (Physical.Key × Cryptix.CertiFRI.P3.Digest64) :=
fun H c n => List.ofFn fun i => (Physical.squeezeKey c ↑i, H (Physical.squeezeKey c ↑i))
-/
#guard_msgs (whitespace := lax) in
#print Physical.sequence

/--
info: def Cryptix.CertiAkita.V7.Physical.needed : Cryptix.CertiFRI.P3.V7.V7Challenger → ℕ → ℕ :=
fun c n => (n - (c.outWords.size - c.outPos) + 7) / 8
-/
#guard_msgs (whitespace := lax) in
#print Physical.needed

/--
info: def Cryptix.CertiAkita.V7.Physical.consumed : {α : Type} →
  Physical.Hash → Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α) → Cryptix.CertiFRI.P3.V7.V7Challenger → ℕ :=
fun {α} H x x_1 =>
  Cryptix.CertiFRI.P3.HonestRunOracle.Rd.brecOn (motive := fun x => Cryptix.CertiFRI.P3.V7.V7Challenger → ℕ) x
    (Physical.consumed._f H) x_1
-/
#guard_msgs (whitespace := lax) in
#print Physical.consumed

/--
info: def Cryptix.CertiAkita.V7.Physical.firstCount : Physical.Sys →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7Duplex.Attempt → ℕ :=
fun sys vk a => (Cryptix.CertiAkita.V7Duplex.used (Physical.firstInput Physical.concrete sys vk a).inner + 7) / 8
-/
#guard_msgs (whitespace := lax) in
#print Physical.firstCount

/--
info: def Cryptix.CertiAkita.V7.Physical.lane : (p : Cryptix.CertiFRI.FriParams) →
  Cryptix.CertiFRI.P3.V7.V7Challenger → Fin (Pool.length p) → Physical.Comp Cryptix.CertiFRI.P3.Digest64 :=
fun p c i =>
  Cryptix.CertiFRI.Oracle.OracleComp.bind (Physical.flush c) fun u =>
    Fin.cases (Cryptix.CertiFRI.Oracle.OracleComp.pure u.state)
      (fun j => Cryptix.CertiFRI.Oracle.OracleComp.query (Physical.squeezeKey u ↑j)) i
-/
#guard_msgs (whitespace := lax) in
#print Physical.lane

/--
info: def Cryptix.CertiAkita.V7.Physical.replies : {sys : System5} →
  {b : Cryptix.CertiFRI.Stark.BatchBounds} →
    Physical.Hash →
      (Sponge.X sys b → Cryptix.CertiFRI.P3.V7.V7Challenger) → Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64 :=
fun {sys} {b} H states i => Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.lane sys.fri (states i.1) i.2)
-/
#guard_msgs (whitespace := lax) in
#print Physical.replies

/--
info: def Cryptix.CertiAkita.V7.Physical.firstCap : Physical.Sys → Cryptix.CertiFRI.Stark.BatchBounds → ℕ :=
fun sys b => max 161 (160 + 8 * Cryptix.CertiFRI.Qrom.pinnedFirstMsgMax sys b.toBounds + 56 * (b.toBounds.shards + 1))
-/
#guard_msgs (whitespace := lax) in
#print Physical.firstCap

/--
info: def Cryptix.CertiAkita.V7.Physical.dynamicBounds : Cryptix.CertiFRI.Stark.BatchBounds :=
{ shards := 1, claims := 1, messages := 0, len := 18, rows := 2 ^ 30, lookupRows := 2 ^ 29 }
-/
#guard_msgs (whitespace := lax) in
#print Physical.dynamicBounds

/--
info: Physical.preimage_injective : Function.Injective Physical.preimage
-/
#guard_msgs (whitespace := lax) in
#check @Physical.preimage_injective

/--
info: Physical.initialized_injective : Function.Injective Physical.initialized
-/
#guard_msgs (whitespace := lax) in
#check @Physical.initialized_injective

/--
info: Physical.personal_size : ∀ (k : Physical.Key), (Physical.preimage k).1.size = 15
-/
#guard_msgs (whitespace := lax) in
#check @Physical.personal_size

/--
info: Physical.absorb_size : ∀ (r : UInt64) (d : Cryptix.CertiFRI.P3.Digest64) (m : ByteArray),
  (Physical.payload (Physical.Key.absorb r d m)).size = 72 + m.size
-/
#guard_msgs (whitespace := lax) in
#check @Physical.absorb_size

/--
info: Physical.squeeze_size : ∀ (r : UInt64) (d : Cryptix.CertiFRI.P3.Digest64) (i : UInt64),
  (Physical.payload (Physical.Key.squeeze r d i)).size = 80
-/
#guard_msgs (whitespace := lax) in
#check @Physical.squeeze_size

/--
info: Physical.concrete_certi : ∀ (k : Physical.Key),
  Physical.concrete k =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (Cryptix.CertiBlake2b.hashWithPersonal (Physical.preimage k).1 (Physical.preimage k).2)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.concrete_certi

/--
info: Physical.concrete_initialized : ∀ (k : Physical.Key),
  Physical.concrete k = Cryptix.CertiFRI.P3.Blake2b.hashWithInit (Physical.initialized k).1 (Physical.initialized k).2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.concrete_initialized

/--
info: Physical.squeezes_one_block : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger) (i : ℕ),
  Physical.concrete (Physical.squeezeKey c i) =
    Cryptix.CertiFRI.P3.Blake2b.compress Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7TranscriptSqueezeBatch.initState
      (Cryptix.CertiFRI.P3.Blake2b.bytesBlock (Physical.payload (Physical.squeezeKey c i)) 0) 80 0 true
-/
#guard_msgs (whitespace := lax) in
#check @Physical.squeezes_one_block

/--
info: Physical.seedCall_eq : ∀ (seed : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.run Physical.concrete (Physical.seedCall seed) =
    Cryptix.CertiFRI.P3.V7.V7Challenger.init seed Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7TranscriptAbsorbBatch
      Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7TranscriptSqueezeBatch
-/
#guard_msgs (whitespace := lax) in
#check @Physical.seedCall_eq

/--
info: @Physical.flush_eq : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Tagged c → Cryptix.CertiFRI.Oracle.OracleComp.run Physical.concrete (Physical.flush c) = c.flushIfPending
-/
#guard_msgs (whitespace := lax) in
#check @Physical.flush_eq

/--
info: @Physical.block_eq : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Tagged c → ∀ (i : ℕ), Physical.concrete (Physical.squeezeKey c i) = Cryptix.CertiAkita.V7Sample.block c i
-/
#guard_msgs (whitespace := lax) in
#check @Physical.block_eq

/--
info: @Physical.word_eq : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Tagged c → Cryptix.CertiFRI.Oracle.OracleComp.run Physical.concrete (Physical.word c) = c.sampleU64
-/
#guard_msgs (whitespace := lax) in
#check @Physical.word_eq

/--
info: Physical.word_bound : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Physical.word c) 2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.word_bound

/--
info: Physical.word_trace : ∀ (H : Physical.Hash) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  have u := Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush c);
  have k := Physical.squeezeKey u 0;
  Cryptix.CertiAkita.OracleReplay.trace H (Physical.word c) =
    (if (c.pending.size == 0) = true then [] else [(Physical.absorbKey c, H (Physical.absorbKey c))]) ++
      if u.outPos < u.outWords.size then [] else [(k, H k)]
-/
#guard_msgs (whitespace := lax) in
#check @Physical.word_trace

/--
info: @Physical.scan_bound : ∀ {α : Type} {n : ℕ} {r : Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α)},
  Cryptix.CertiAkita.V7Sample.Within n r →
    ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
      Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Physical.scan r c) (Physical.budget c n)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.scan_bound

/--
info: @Physical.scan_eq : ∀ {α : Type} {n : ℕ} {c : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {r : Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α)},
  Cryptix.CertiAkita.V7Sample.Within n r →
    Physical.Tagged c →
      Cryptix.CertiAkita.V7Sample.drive r c =
          some (Cryptix.CertiFRI.Oracle.OracleComp.run Physical.concrete (Physical.scan r c)) ∧
        Physical.Tagged (Cryptix.CertiFRI.Oracle.OracleComp.run Physical.concrete (Physical.scan r c)).1
-/
#guard_msgs (whitespace := lax) in
#check @Physical.scan_eq

/--
info: Physical.extension_bound : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Physical.extensionCall c) 41
-/
#guard_msgs (whitespace := lax) in
#check @Physical.extension_bound

/--
info: @Physical.extension_eq : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Tagged c →
    Cryptix.CertiFRI.Oracle.OracleComp.run Physical.concrete (Physical.extensionCall c) =
      Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 c
-/
#guard_msgs (whitespace := lax) in
#check @Physical.extension_eq

/--
info: Physical.initial_eq : ∀ (seed : ByteArray) (vk : Cryptix.CertiFRI.P3.Digest64),
  Physical.initial Physical.concrete seed vk = Cryptix.CertiWHIR.Hop3Air.v7BatchInit seed vk
-/
#guard_msgs (whitespace := lax) in
#check @Physical.initial_eq

/--
info: Physical.start_eq : ∀ (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64),
  Physical.start Physical.concrete sys vk = Cryptix.CertiAkita.V7Duplex.start sys vk
-/
#guard_msgs (whitespace := lax) in
#check @Physical.start_eq

/--
info: Physical.observe_eq : ∀ (H : Physical.Hash) (s : Physical.State) (o : Physical.Obs),
  (Physical.challenger H).observe s o = Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observe s o
-/
#guard_msgs (whitespace := lax) in
#check @Physical.observe_eq

/--
info: Physical.observations_eq : ∀ (H : Physical.Hash) (s : Physical.State) (os : List Physical.Obs),
  (Physical.challenger H).observeAll s os = Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observeAll s os
-/
#guard_msgs (whitespace := lax) in
#check @Physical.observations_eq

/--
info: Physical.valid_start : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64),
  Physical.Valid (Physical.start H sys vk)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.valid_start

/--
info: @Physical.extension_sample_eq : ∀ {s : Physical.State},
  Physical.Valid s →
    (Physical.challenger Physical.concrete).sampleExt s = Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleExt s
-/
#guard_msgs (whitespace := lax) in
#check @Physical.extension_sample_eq

/--
info: @Physical.bits_eq : ∀ {s : Physical.State},
  Physical.Valid s →
    ∀ (b : ℕ),
      (Physical.challenger Physical.concrete).sampleBits s b =
        Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleBits s b
-/
#guard_msgs (whitespace := lax) in
#check @Physical.bits_eq

/--
info: @Physical.witness_eq : ∀ {s : Physical.State},
  Physical.Valid s →
    ∀ (pow : ℕ) (w : Cryptix.CertiFRI.P3.Goldilocks),
      (Physical.challenger Physical.concrete).checkWitness s pow w =
        Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.checkWitness s pow w
-/
#guard_msgs (whitespace := lax) in
#check @Physical.witness_eq

/--
info: @Physical.indices_eq : ∀ {s : Physical.State},
  Physical.Valid s →
    ∀ (b n : ℕ),
      (Physical.challenger Physical.concrete).sampleIndices b n s =
        Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleIndices b n s
-/
#guard_msgs (whitespace := lax) in
#check @Physical.indices_eq

/--
info: @Physical.fields : ∀ {s : Physical.State},
  Physical.Valid s →
    ∀ (n : ℕ),
      Cryptix.CertiFRI.Fri.sampleExtMany (Physical.challenger Physical.concrete) n s =
          Cryptix.CertiFRI.Fri.sampleExtMany Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger n s ∧
        Physical.Valid (Cryptix.CertiFRI.Fri.sampleExtMany Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger n s).2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.fields

/--
info: @Physical.tensor : ∀ {s : Physical.State},
  Physical.Valid s →
    ∀ (W M : ℕ),
      Cryptix.CertiFRI.Fri.TensorSchedule.sample (Physical.challenger Physical.concrete) s W M =
          Cryptix.CertiFRI.Fri.TensorSchedule.sample Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger s W M ∧
        Physical.Valid (Cryptix.CertiFRI.Fri.TensorSchedule.sample Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger s W M).2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.tensor

/--
info: @Physical.commits : ∀ {s : Physical.State},
  Physical.Valid s →
    ∀ (pow : ℕ) (roots : Array Cryptix.CertiFRI.P3.Digest64) (ws : Array Cryptix.CertiFRI.P3.Goldilocks) (n : ℕ),
      Cryptix.CertiFRI.Fri.commitPhase (Physical.challenger Physical.concrete) pow roots ws n s =
          Cryptix.CertiFRI.Fri.commitPhase Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger pow roots ws n s ∧
        Physical.Valid
          (Cryptix.CertiFRI.Fri.commitPhase Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger pow roots ws n s).2.2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.commits

/--
info: @Physical.tail : ∀ {s : Physical.State} {IP CP : Type},
  Physical.Valid s →
    ∀ (p : Cryptix.CertiFRI.FriParams) (shape : Cryptix.CertiFRI.Fri.ClaimShape) (arities : List ℕ)
      (π :
        Cryptix.CertiFRI.FriProof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
          Cryptix.CertiFRI.P3.Digest64 IP CP),
      Cryptix.CertiFRI.Fri.transcriptTailTensorMulti (Physical.challenger Physical.concrete) s p shape arities π =
        Cryptix.CertiFRI.Fri.transcriptTailTensorMulti Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger s p shape arities π
-/
#guard_msgs (whitespace := lax) in
#check @Physical.tail

/--
info: @Physical.opening : ∀ {s : Physical.State}
  (input : Cryptix.CertiFRI.Mmcs Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64)
  (fri : Cryptix.CertiFRI.Mmcs Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64),
  Physical.Valid s →
    ∀ (p : Cryptix.CertiFRI.FriParams) (claims : Cryptix.CertiAkita.V7Duplex.Claims)
      (π :
        Cryptix.CertiFRI.FriProof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
          Cryptix.CertiFRI.P3.Digest64 input.MultiProof fri.MultiProof),
      Cryptix.CertiFRI.Fri.verifyClaimsFromTensorMultiArity input fri (Physical.challenger Physical.concrete) s p claims
          π =
        Cryptix.CertiFRI.Fri.verifyClaimsFromTensorMultiArity input fri Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger s p
          claims π
-/
#guard_msgs (whitespace := lax) in
#check @Physical.opening

/--
info: @Physical.main : ∀ {s : Physical.State} {IP CP : Type},
  Physical.Valid s →
    ∀
      (π :
        Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
          Cryptix.CertiFRI.P3.Digest64 IP CP),
      Cryptix.CertiFRI.Stark.mainChallenges (Physical.challenger Physical.concrete) s π =
          Cryptix.CertiFRI.Stark.mainChallenges Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger s π ∧
        Physical.Valid (Cryptix.CertiFRI.Stark.mainChallenges Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger s π).state
-/
#guard_msgs (whitespace := lax) in
#check @Physical.main

/--
info: @Physical.shard : ∀ {s : Physical.State}
  (input : Cryptix.CertiFRI.Mmcs Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64)
  (fri : Cryptix.CertiFRI.Mmcs Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64),
  Physical.Valid s →
    ∀ (sys : Physical.Sys) (β γ z₀ : Cryptix.CertiFRI.P3.GoldilocksExt5) (i : ℕ)
      (hdr : Cryptix.CertiAkita.V7Duplex.Header) (pins : Cryptix.CertiAkita.V7Duplex.Pins)
      (π :
        Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
          Cryptix.CertiFRI.P3.Digest64 input.MultiProof fri.MultiProof),
      Cryptix.CertiFRI.Stark.shardOkPinned true input fri (Physical.challenger Physical.concrete) sys s β γ z₀ i hdr
          pins π =
        Cryptix.CertiFRI.Stark.shardOkPinned true input fri Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger sys s β γ z₀ i
          hdr pins π
-/
#guard_msgs (whitespace := lax) in
#check @Physical.shard

/--
info: @Physical.lookup : ∀ {s : Physical.State},
  Physical.Valid s →
    Cryptix.CertiFRI.Stark.lookupChallenges (Physical.challenger Physical.concrete) s =
        Cryptix.CertiFRI.Stark.lookupChallenges Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger s ∧
      Physical.Valid (Cryptix.CertiFRI.Stark.lookupChallenges Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger s).2.2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.lookup

/--
info: @Physical.batch : ∀ {s : Physical.State}
  (input : Cryptix.CertiFRI.Mmcs Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64)
  (fri : Cryptix.CertiFRI.Mmcs Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64),
  Physical.Valid s →
    ∀ (sys : Physical.Sys)
      (a :
        Cryptix.CertiFRI.Stark.PinnedBatchProof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
          Cryptix.CertiFRI.P3.Digest64 input.MultiProof fri.MultiProof),
      Cryptix.CertiFRI.Stark.verifyBatchPinned true input fri (Physical.challenger Physical.concrete) s sys a =
        Cryptix.CertiFRI.Stark.verifyBatchPinned true input fri Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger s sys a
-/
#guard_msgs (whitespace := lax) in
#check @Physical.batch

/--
info: Physical.verify_eq : ∀ (input : Cryptix.CertiFRI.Mmcs Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64)
  (fri : Cryptix.CertiFRI.Mmcs Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64) (sys : Physical.Sys)
  (vk : Cryptix.CertiFRI.P3.Digest64)
  (a :
    Cryptix.CertiFRI.Stark.PinnedBatchProof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
      Cryptix.CertiFRI.P3.Digest64 input.MultiProof fri.MultiProof),
  Cryptix.CertiFRI.Stark.verifyBatchPinned true input fri (Physical.challenger Physical.concrete)
      (Physical.start Physical.concrete sys vk) sys a =
    Cryptix.CertiFRI.Stark.verifyBatchPinned true input fri Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger
      (Cryptix.CertiAkita.V7Duplex.start sys vk) sys a
-/
#guard_msgs (whitespace := lax) in
#check @Physical.verify_eq

/--
info: Physical.seed_size : ∀ (cap : ℕ) (fri : Cryptix.CertiFRI.FriParams),
  (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes cap fri).size = 89
-/
#guard_msgs (whitespace := lax) in
#check @Physical.seed_size

/--
info: Physical.init_size : ∀ (cap : ℕ) (fri : Cryptix.CertiFRI.FriParams),
  (Physical.payload (Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes cap fri))).size = 161
-/
#guard_msgs (whitespace := lax) in
#check @Physical.init_size

/--
info: Physical.header_size : ∀ (vk : Cryptix.CertiFRI.P3.Digest64), (Physical.bytes (Physical.header vk)).size = 88
-/
#guard_msgs (whitespace := lax) in
#check @Physical.header_size

/--
info: @Physical.accumulated : ∀ {s : Physical.State},
  s.ok = true →
    ∀ (os : List Physical.Obs),
      have u := (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observeAll s os).inner;
      u.pending = s.inner.pending ++ Physical.bytes os ∧
        u.state = s.inner.state ∧ u.round = s.inner.round ∧ u.squeezeCtr = s.inner.squeezeCtr
-/
#guard_msgs (whitespace := lax) in
#check @Physical.accumulated

/--
info: Physical.initial_data : ∀ (H : Physical.Hash) (seed : ByteArray) (vk : Cryptix.CertiFRI.P3.Digest64),
  have c := (Physical.initial H seed vk).inner;
  c.pending = Physical.bytes (Physical.header vk) ∧ c.state = H (Physical.initKey seed) ∧ c.round = 0 ∧ c.squeezeCtr = 0
-/
#guard_msgs (whitespace := lax) in
#check @Physical.initial_data

/--
info: Physical.initial_pending_size : ∀ (seed : ByteArray) (vk : Cryptix.CertiFRI.P3.Digest64),
  (Cryptix.CertiWHIR.Hop3Air.v7BatchInit seed vk).inner.pending.size = 88
-/
#guard_msgs (whitespace := lax) in
#check @Physical.initial_pending_size

/--
info: Physical.firstInput_eq : ∀ (vk : Cryptix.CertiFRI.P3.Digest64) (sys : Physical.Sys)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Physical.firstInput Physical.concrete sys vk a =
    Cryptix.CertiAkita.V7Duplex.zInput Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger
      (Cryptix.CertiAkita.V7Duplex.start sys vk) sys a
-/
#guard_msgs (whitespace := lax) in
#check @Physical.firstInput_eq

/--
info: Physical.first_live : ∀ (H : Physical.Hash) (vk : Cryptix.CertiFRI.P3.Digest64) (sys : Physical.Sys)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt), (Physical.firstInput H sys vk a).ok = true
-/
#guard_msgs (whitespace := lax) in
#check @Physical.first_live

/--
info: Physical.first_valid : ∀ (H : Physical.Hash) (vk : Cryptix.CertiFRI.P3.Digest64) (sys : Physical.Sys)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt), Physical.Valid (Physical.firstInput H sys vk a)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.first_valid

/--
info: Physical.first_data : ∀ (H : Physical.Hash) (vk : Cryptix.CertiFRI.P3.Digest64) (sys : Physical.Sys)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  have c := (Physical.firstInput H sys vk a).inner;
  c.pending = Physical.firstPending sys vk a ∧
    c.state = H (Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri)) ∧
      c.round = 0 ∧ c.squeezeCtr = 0
-/
#guard_msgs (whitespace := lax) in
#check @Physical.first_data

/--
info: Physical.first_nonempty : ∀ (H : Physical.Hash) (vk : Cryptix.CertiFRI.P3.Digest64) (sys : Physical.Sys)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt), (Physical.firstInput H sys vk a).inner.pending.size ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Physical.first_nonempty

/--
info: Physical.firstKey_eq : ∀ (vk : Cryptix.CertiFRI.P3.Digest64) (sys : Physical.Sys)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Physical.absorbKey
      (Cryptix.CertiAkita.V7Duplex.zInput Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger
          (Cryptix.CertiAkita.V7Duplex.start sys vk) sys a).inner =
    Physical.firstKey sys vk a
-/
#guard_msgs (whitespace := lax) in
#check @Physical.firstKey_eq

/--
info: Physical.firstKey_size : ∀ (vk : Cryptix.CertiFRI.P3.Digest64) (sys : Physical.Sys)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  (Physical.payload (Physical.firstKey sys vk a)).size =
    160 + (Physical.bytes (Cryptix.CertiFRI.Stark.batchFirstMessage sys a.batch.preamble)).size
-/
#guard_msgs (whitespace := lax) in
#check @Physical.firstKey_size

/--
info: Physical.first_bound : ∀ (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Physical.firstProgram sys vk a) 42
-/
#guard_msgs (whitespace := lax) in
#check @Physical.first_bound

/--
info: Physical.program_eq : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.firstProgram sys vk a) =
    Cryptix.CertiAkita.V7Duplex.zDraw (Physical.challenger H) (Physical.start H sys vk) sys a
-/
#guard_msgs (whitespace := lax) in
#check @Physical.program_eq

/--
info: Physical.first_draw : ∀ (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Cryptix.CertiFRI.Oracle.OracleComp.run Physical.concrete (Physical.firstProgram sys vk a) =
    Cryptix.CertiAkita.V7Duplex.zDraw Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger
      (Cryptix.CertiAkita.V7Duplex.start sys vk) sys a
-/
#guard_msgs (whitespace := lax) in
#check @Physical.first_draw

/--
info: Physical.program_trace : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  have k := Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri);
  have r := Physical.nextKey H sys vk a;
  have j := Physical.firstSqueeze H sys vk a;
  ∃ rest,
    Cryptix.CertiAkita.OracleReplay.trace H (Physical.firstProgram sys vk a) = (k, H k) :: (r, H r) :: (j, H j) :: rest
-/
#guard_msgs (whitespace := lax) in
#check @Physical.program_trace

/--
info: Physical.first_trace : ∀ (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  have k := Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri);
  have r := Physical.firstKey sys vk a;
  have j := Physical.Key.squeeze 1 (Physical.concrete r) 0;
  ∃ rest,
    Cryptix.CertiAkita.OracleReplay.trace Physical.concrete (Physical.firstProgram sys vk a) =
      (k, Physical.concrete k) :: (r, Physical.concrete r) :: (j, Physical.concrete j) :: rest
-/
#guard_msgs (whitespace := lax) in
#check @Physical.first_trace

/--
info: @Physical.sequence_keys : ∀ {n : ℕ} (H : Physical.Hash) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  n ≤ 2 ^ 64 → (List.map Prod.fst (Physical.sequence H c n)).Nodup
-/
#guard_msgs (whitespace := lax) in
#check @Physical.sequence_keys

/--
info: @Physical.consumed_eq : ∀ {α : Type} {n : ℕ} {c : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {r : Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α)},
  Cryptix.CertiAkita.V7Sample.Within n r →
    Physical.Tagged c → Physical.consumed Physical.concrete r c = Cryptix.CertiAkita.V7Duplex.reads r c
-/
#guard_msgs (whitespace := lax) in
#check @Physical.consumed_eq

/--
info: @Physical.consumed_le : ∀ {α : Type} {n : ℕ} {r : Cryptix.CertiFRI.P3.HonestRunOracle.Rd (Option α)}
  (H : Physical.Hash),
  Cryptix.CertiAkita.V7Sample.Within n r → ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger), Physical.consumed H r c ≤ n
-/
#guard_msgs (whitespace := lax) in
#check @Physical.consumed_le

/--
info: Physical.full_extension : ∀ (H : Physical.Hash) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  have u := Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush c);
  Cryptix.CertiAkita.OracleReplay.trace H (Physical.extensionCall c) =
    Cryptix.CertiAkita.OracleReplay.trace H (Physical.flush c) ++
      Physical.sequence H u (Physical.needed u (Physical.consumed H (Cryptix.CertiAkita.V7Sample.extension 64) c))
-/
#guard_msgs (whitespace := lax) in
#check @Physical.full_extension

/--
info: @Physical.flushed_extension : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Tagged c →
    c.pending.size ≠ 0 →
      Cryptix.CertiAkita.OracleReplay.trace Physical.concrete (Physical.extensionCall c) =
        (Physical.absorbKey c, Physical.concrete (Physical.absorbKey c)) ::
          Physical.sequence Physical.concrete c.flushIfPending ((Cryptix.CertiAkita.V7Duplex.used c + 7) / 8)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.flushed_extension

/--
info: Physical.first_count_bounds : ∀ (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt), 1 ≤ Physical.firstCount sys vk a ∧ Physical.firstCount sys vk a ≤ 40
-/
#guard_msgs (whitespace := lax) in
#check @Physical.first_count_bounds

/--
info: Physical.first_block : ∀ (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (i : ℕ),
  Physical.squeezeKey (Physical.firstInput Physical.concrete sys vk a).inner.flushIfPending i =
    Physical.Key.squeeze 1 (Physical.concrete (Physical.firstKey sys vk a)) i.toUInt64
-/
#guard_msgs (whitespace := lax) in
#check @Physical.first_block

/--
info: Physical.full_first_trace : ∀ (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  have k := Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri);
  have r := Physical.firstKey sys vk a;
  Cryptix.CertiAkita.OracleReplay.trace Physical.concrete (Physical.firstProgram sys vk a) =
    (k, Physical.concrete k) ::
      (r, Physical.concrete r) ::
        List.ofFn fun i =>
          have key := Physical.Key.squeeze 1 (Physical.concrete r) (↑i).toUInt64;
          (key, Physical.concrete key)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.full_first_trace

/--
info: Physical.keys_first : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  have k := Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri);
  have r := Physical.nextKey H sys vk a;
  have v := Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush (Physical.firstInput H sys vk a).inner);
  ∃ n ≤ 40,
    List.map Prod.fst (Cryptix.CertiAkita.OracleReplay.trace H (Physical.firstProgram sys vk a)) =
      k :: r :: List.ofFn fun i => Physical.squeezeKey v ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Physical.keys_first

/--
info: Physical.first_distinct : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  (List.map Prod.fst (Cryptix.CertiAkita.OracleReplay.trace H (Physical.firstProgram sys vk a))).Nodup
-/
#guard_msgs (whitespace := lax) in
#check @Physical.first_distinct

/--
info: Physical.first_fits : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) {cap : ℕ},
  161 ≤ cap →
    ((∀ (k : Physical.Key) (y : Cryptix.CertiFRI.P3.Digest64),
        (k, y) ∈ Cryptix.CertiAkita.OracleReplay.trace H (Physical.firstProgram sys vk a) →
          (Physical.initialized k).2.size ≤ cap) ↔
      160 + (Physical.bytes (Cryptix.CertiFRI.Stark.batchFirstMessage sys a.batch.preamble)).size ≤ cap)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.first_fits

/--
info: @Physical.capacity : ∀ {p : Cryptix.CertiFRI.FriParams},
  p.numQueries < 65536 → Cryptix.CertiAkita.V7Duplex.Pack.tailSize p ≤ 9472 ∧ Pool.length p ≤ 9473
-/
#guard_msgs (whitespace := lax) in
#check @Physical.capacity

/--
info: Physical.squeeze_injective : ∀ (c : Cryptix.CertiFRI.P3.V7.V7Challenger) {n : ℕ},
  n ≤ 2 ^ 64 → Function.Injective fun i => Physical.squeezeKey c ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Physical.squeeze_injective

/--
info: @Physical.bank_injective : ∀ {p : Cryptix.CertiFRI.FriParams} (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  p.numQueries < 65536 → Function.Injective fun i => Physical.preimage (Physical.squeezeKey c ↑i)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.bank_injective

/--
info: @Physical.reset : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  c.pending.size ≠ 0 → c.flushIfPending.squeezeCtr = 0 ∧ c.flushIfPending.round = c.round + 1
-/
#guard_msgs (whitespace := lax) in
#check @Physical.reset

/--
info: @Physical.reset_state : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Tagged c → c.pending.size ≠ 0 → c.flushIfPending.state = Physical.concrete (Physical.absorbKey c)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.reset_state

/--
info: @Physical.counter_exact : ∀ {p : Cryptix.CertiFRI.FriParams} {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  p.numQueries < 65536 →
    c.pending.size ≠ 0 →
      ∀ (i : Fin (Cryptix.CertiAkita.V7Duplex.Pack.tailSize p)),
        (c.flushIfPending.squeezeCtr + (↑i).toUInt64).toNat = ↑i ∧
          (c.flushIfPending.squeezeCtr + (↑i).toUInt64 + 1).toNat = ↑i + 1
-/
#guard_msgs (whitespace := lax) in
#check @Physical.counter_exact

/--
info: @Physical.same_squeeze : ∀ {p : Cryptix.CertiFRI.FriParams} {c d : Cryptix.CertiFRI.P3.V7.V7Challenger},
  p.numQueries < 65536 →
    c.pending.size ≠ 0 →
      d.pending.size ≠ 0 →
        ∀ (i j : Fin (Cryptix.CertiAkita.V7Duplex.Pack.tailSize p)),
          Physical.squeezeKey c.flushIfPending ↑i = Physical.squeezeKey d.flushIfPending ↑j ↔
            c.flushIfPending.round = d.flushIfPending.round ∧ c.flushIfPending.state = d.flushIfPending.state ∧ i = j
-/
#guard_msgs (whitespace := lax) in
#check @Physical.same_squeeze

/--
info: Physical.lane_zero : ∀ (H : Physical.Hash) (p : Cryptix.CertiFRI.FriParams) (c : Cryptix.CertiFRI.P3.V7.V7Challenger),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.lane p c 0) =
    (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush c)).state
-/
#guard_msgs (whitespace := lax) in
#check @Physical.lane_zero

/--
info: Physical.lane_succ : ∀ (H : Physical.Hash) (p : Cryptix.CertiFRI.FriParams) (c : Cryptix.CertiFRI.P3.V7.V7Challenger)
  (j : Fin (Cryptix.CertiAkita.V7Duplex.Pack.tailSize p)),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.lane p c j.succ) =
    H (Physical.squeezeKey (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush c)) ↑j)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.lane_succ

/--
info: Physical.lane_bound : ∀ (p : Cryptix.CertiFRI.FriParams) (c : Cryptix.CertiFRI.P3.V7.V7Challenger)
  (i : Fin (Pool.length p)), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Physical.lane p c i) 2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.lane_bound

/--
info: Physical.lane_trace : ∀ (H : Physical.Hash) (p : Cryptix.CertiFRI.FriParams) (c : Cryptix.CertiFRI.P3.V7.V7Challenger)
  (j : Fin (Cryptix.CertiAkita.V7Duplex.Pack.tailSize p)),
  have key := Physical.squeezeKey (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush c)) ↑j;
  Cryptix.CertiAkita.OracleReplay.trace H (Physical.lane p c j.succ) =
    (if (c.pending.size == 0) = true then [] else [(Physical.absorbKey c, H (Physical.absorbKey c))]) ++ [(key, H key)]
-/
#guard_msgs (whitespace := lax) in
#check @Physical.lane_trace

/--
info: @Physical.lane_words : ∀ {p : Cryptix.CertiFRI.FriParams} {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Physical.Tagged c →
    Cryptix.CertiAkita.V7Sample.Boundary c →
      ∀ (j : Fin (Cryptix.CertiAkita.V7Duplex.Pack.tailSize p)) (i : Fin 8),
        (Cryptix.CertiFRI.P3.V7.digest64Words
                (Cryptix.CertiFRI.Oracle.OracleComp.run Physical.concrete (Physical.lane p c j.succ))).getD
            (↑i) 0 =
          Cryptix.CertiAkita.V7Sample.wordAt (8 * ↑j + ↑i) c
-/
#guard_msgs (whitespace := lax) in
#check @Physical.lane_words

/--
info: @Physical.replies_zero : ∀ {sys : System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} (H : Physical.Hash)
  (states : Sponge.X sys b → Cryptix.CertiFRI.P3.V7.V7Challenger) (x : Sponge.X sys b),
  Physical.replies H states (x, 0) = (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush (states x))).state
-/
#guard_msgs (whitespace := lax) in
#check @Physical.replies_zero

/--
info: @Physical.replies_succ : ∀ {sys : System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} (H : Physical.Hash)
  (states : Sponge.X sys b → Cryptix.CertiFRI.P3.V7.V7Challenger) (x : Sponge.X sys b)
  (i : Fin (Cryptix.CertiAkita.V7Duplex.Pack.tailSize sys.fri)),
  Physical.replies H states (x, i.succ) =
    H (Physical.squeezeKey (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush (states x))) ↑i)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.replies_succ

/--
info: @Physical.replies_eq : ∀ {sys : System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  (states : Sponge.X sys b → Cryptix.CertiFRI.P3.V7.V7Challenger),
  (∀ (x : Sponge.X sys b), Physical.Tagged (states x)) →
    Physical.replies Physical.concrete states =
      Cryptix.CertiAkita.V7Duplex.Pack.concrete (fun x => (states x).flushIfPending) fun x =>
        (states x).flushIfPending.state
-/
#guard_msgs (whitespace := lax) in
#check @Physical.replies_eq

/--
info: @Physical.linked : ∀ {sys : System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {states : Sponge.X sys b → Cryptix.CertiFRI.P3.V7.V7Challenger} {init : Cryptix.CertiFRI.P3.Digest64}
  {counts : Sponge.X sys b → ℕ} {t : Cryptix.CertiAkita.V7Duplex.Typed} {s : Physical.State} {n : ℕ}
  {x : Sponge.X sys b},
  Physical.Valid s →
    states x = s.inner →
      Cryptix.CertiAkita.V7Duplex.Pack.request init counts (Physical.replies Physical.concrete states) t = some x →
        counts x = n →
          Cryptix.CertiAkita.V7Duplex.Pack.Linked init counts (Physical.replies Physical.concrete states) t s n x
-/
#guard_msgs (whitespace := lax) in
#check @Physical.linked

/--
info: @Physical.typed_reply : ∀ {sys : System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {states : Sponge.X sys b → Cryptix.CertiFRI.P3.V7.V7Challenger} {init : Cryptix.CertiFRI.P3.Digest64}
  {counts : Sponge.X sys b → ℕ} {t : Cryptix.CertiAkita.V7Duplex.Typed} {s : Physical.State} {n : ℕ}
  {x : Sponge.X sys b},
  Physical.Valid s →
    states x = s.inner →
      Cryptix.CertiAkita.V7Duplex.Pack.request init counts (Physical.replies Physical.concrete states) t = some x →
        counts x = n →
          Cryptix.CertiAkita.V7Duplex.answer init
              (Cryptix.CertiAkita.V7Duplex.Pack.source counts (Physical.replies Physical.concrete states)) t =
            Cryptix.CertiAkita.V7Duplex.Pack.coins sys.fri n s.inner.flushIfPending.state s
-/
#guard_msgs (whitespace := lax) in
#check @Physical.typed_reply

/--
info: @Physical.tensor_or_reject : ∀ {sys : System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {states : Sponge.X sys b → Cryptix.CertiFRI.P3.V7.V7Challenger} {init : Cryptix.CertiFRI.P3.Digest64}
  {counts : Sponge.X sys b → ℕ} {t : Cryptix.CertiAkita.V7Duplex.Typed} {s : Physical.State} {x : Sponge.X sys b},
  Physical.Valid s →
    states x = s.inner →
      Cryptix.CertiAkita.V7Duplex.Pack.request init counts (Physical.replies Physical.concrete states) t = some x →
        counts x = 32 →
          ∀ (W M : ℕ),
            Cryptix.CertiAkita.V7Sample.Boundary s.inner →
              t.nfields = 0 →
                Cryptix.CertiFRI.Fri.tensorNumChallenges W + Cryptix.CertiFRI.Fri.tensorNumChallenges M ≤ 32 →
                  s.ok = true →
                    Cryptix.CertiAkita.V7Duplex.Pack.rejected counts (Physical.replies Physical.concrete states) x ∨
                      (Cryptix.CertiFRI.Fri.TensorSchedule.sample Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger s W M).1 =
                          (Cryptix.CertiFRI.Fri.TensorSchedule.sample
                              (Cryptix.CertiAkita.V7Duplex.ideal init
                                (Cryptix.CertiAkita.V7Duplex.Pack.source counts
                                  (Physical.replies Physical.concrete states)))
                              t W M).1 ∧
                        (Cryptix.CertiFRI.Fri.TensorSchedule.sample Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger s W
                                M).2.ok =
                          true
-/
#guard_msgs (whitespace := lax) in
#check @Physical.tensor_or_reject

/--
info: @Physical.query_eq : ∀ {sys : System5} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {states : Sponge.X sys b → Cryptix.CertiFRI.P3.V7.V7Challenger} {init : Cryptix.CertiFRI.P3.Digest64}
  {counts : Sponge.X sys b → ℕ} {t : Cryptix.CertiAkita.V7Duplex.Typed} {s : Physical.State} {x : Sponge.X sys b}
  (w : Cryptix.CertiFRI.P3.Goldilocks) {height : ℕ},
  Physical.Valid s →
    states x = (Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.observe s (Cryptix.CertiFRI.Observation.base w)).inner →
      Cryptix.CertiAkita.V7Duplex.Pack.request init counts (Physical.replies Physical.concrete states)
            ((Cryptix.CertiAkita.V7Duplex.ideal init
                  (Cryptix.CertiAkita.V7Duplex.Pack.source counts (Physical.replies Physical.concrete states))).observe
              t (Cryptix.CertiFRI.Observation.base w)) =
          some x →
        counts x = 0 →
          height ≤ 32 →
            s.ok = true →
              sys.fri.queryPowBits = 28 →
                ((Cryptix.CertiAkita.V7Duplex.ideal init
                            (Cryptix.CertiAkita.V7Duplex.Pack.source counts
                              (Physical.replies Physical.concrete states))).observe
                        t (Cryptix.CertiFRI.Observation.base w)).nbits =
                    0 →
                  have host :=
                    Cryptix.CertiAkita.V7Duplex.ideal init
                      (Cryptix.CertiAkita.V7Duplex.Pack.source counts (Physical.replies Physical.concrete states));
                  have a := Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.checkWitness s sys.fri.queryPowBits w;
                  have u := host.checkWitness t sys.fri.queryPowBits w;
                  a.1 = u.1 ∧
                    Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger.sampleIndices height sys.fri.numQueries a.2 =
                      host.sampleIndices height sys.fri.numQueries u.2
-/
#guard_msgs (whitespace := lax) in
#check @Physical.query_eq

/--
info: Physical.no_ext : ∀ (sys : Physical.Sys)
  (pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64),
  ∀ o ∈ Cryptix.CertiFRI.Stark.batchFirstMessage sys pre, Physical.NoExt o
-/
#guard_msgs (whitespace := lax) in
#check @Physical.no_ext

/--
info: Physical.bytes_bound : ∀ (os : List Physical.Obs), (Physical.bytes os).size ≤ 64 * os.length
-/
#guard_msgs (whitespace := lax) in
#check @Physical.bytes_bound

/--
info: Physical.bytes_exact : ∀ (os : List Physical.Obs),
  (∀ o ∈ os, Physical.NoExt o) →
    (Physical.bytes os).size = 8 * os.length + 56 * (Cryptix.CertiFRI.Exec.digestsIn os).length
-/
#guard_msgs (whitespace := lax) in
#check @Physical.bytes_exact

/--
info: @Physical.headers : ∀ {sys : Physical.Sys} {a : Cryptix.CertiAkita.V7Duplex.Attempt} {multi : Bool}
  {chal :
    Cryptix.CertiFRI.Challenger Physical.State Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
      Cryptix.CertiFRI.P3.Digest64}
  {initial : Physical.State},
  Cryptix.CertiFRI.Stark.verifyBatchPinned multi Cryptix.Merkle.Blake2b8Way.v7InputMmcs
        Cryptix.Merkle.Blake2b8Way.v7FriMmcs chal initial sys a =
      true →
    ∀ h ∈ a.batch.preamble.headers, h.active.size = sys.circuits.size ∧ h.logDegrees.size ≤ sys.circuits.size
-/
#guard_msgs (whitespace := lax) in
#check @Physical.headers

/--
info: @Physical.first_length : ∀ {sys : Physical.Sys} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {claims : Array (Array Cryptix.CertiFRI.P3.Goldilocks)}
  {a : Cryptix.CertiAkita.V7Duplex.Attempt},
  Profile.Receipt sys b vk claims a →
    (Cryptix.CertiFRI.Stark.batchFirstMessage sys a.batch.preamble).length ≤
      Cryptix.CertiFRI.Qrom.pinnedFirstMsgMax sys b.toBounds
-/
#guard_msgs (whitespace := lax) in
#check @Physical.first_length

/--
info: @Physical.first_bytes : ∀ {sys : Physical.Sys} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {claims : Array (Array Cryptix.CertiFRI.P3.Goldilocks)}
  {a : Cryptix.CertiAkita.V7Duplex.Attempt},
  Profile.Receipt sys b vk claims a →
    (Physical.bytes (Cryptix.CertiFRI.Stark.batchFirstMessage sys a.batch.preamble)).size ≤
      8 * Cryptix.CertiFRI.Qrom.pinnedFirstMsgMax sys b.toBounds + 56 * (b.toBounds.shards + 1)
-/
#guard_msgs (whitespace := lax) in
#check @Physical.first_bytes

/--
info: @Physical.receipt_fits : ∀ {sys : Physical.Sys} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {cap : ℕ} {claims : Array (Array Cryptix.CertiFRI.P3.Goldilocks)}
  {a : Cryptix.CertiAkita.V7Duplex.Attempt} (H : Physical.Hash),
  Profile.Receipt sys b vk claims a →
    max 161 (160 + 64 * Cryptix.CertiFRI.Qrom.pinnedFirstMsgMax sys b.toBounds) ≤ cap →
      ∀ (k : Physical.Key) (y : Cryptix.CertiFRI.P3.Digest64),
        (k, y) ∈ Cryptix.CertiAkita.OracleReplay.trace H (Physical.firstProgram sys vk a) →
          (Physical.initialized k).2.size ≤ cap
-/
#guard_msgs (whitespace := lax) in
#check @Physical.receipt_fits

/--
info: @Physical.receipt_tight : ∀ {sys : Physical.Sys} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {cap : ℕ} {claims : Array (Array Cryptix.CertiFRI.P3.Goldilocks)}
  {a : Cryptix.CertiAkita.V7Duplex.Attempt} (H : Physical.Hash),
  Profile.Receipt sys b vk claims a →
    Physical.firstCap sys b ≤ cap →
      ∀ (k : Physical.Key) (y : Cryptix.CertiFRI.P3.Digest64),
        (k, y) ∈ Cryptix.CertiAkita.OracleReplay.trace H (Physical.firstProgram sys vk a) →
          (Physical.initialized k).2.size ≤ cap
-/
#guard_msgs (whitespace := lax) in
#check @Physical.receipt_tight

/--
info: Physical.capped_program : ∀ (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Physical.firstProgram (Profile.capped sys) vk a = Physical.firstProgram sys vk a
-/
#guard_msgs (whitespace := lax) in
#check @Physical.capped_program

/--
info: @Physical.capped_fits : ∀ {sys : Physical.Sys} {b : Cryptix.CertiFRI.Stark.BatchBounds}
  {vk : Cryptix.CertiFRI.P3.Digest64} {cap : ℕ} {claims : Array (Array Cryptix.CertiFRI.P3.Goldilocks)}
  {a : Cryptix.CertiAkita.V7Duplex.Attempt} (H : Physical.Hash),
  Profile.Receipt sys b vk claims a →
    Physical.firstCap sys b ≤ cap →
      ∀ (k : Physical.Key) (y : Cryptix.CertiFRI.P3.Digest64),
        (k, y) ∈ Cryptix.CertiAkita.OracleReplay.trace H (Physical.firstProgram (Profile.capped sys) vk a) →
          (Physical.initialized k).2.size ≤ cap
-/
#guard_msgs (whitespace := lax) in
#check @Physical.capped_fits

/--
info: @Physical.dynamic_size : ∀ {sys : Physical.Sys},
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Qrom.pinnedFirstMsgMax sys Physical.dynamicBounds.toBounds = 584 ∧
      max 161 (160 + 64 * Cryptix.CertiFRI.Qrom.pinnedFirstMsgMax sys Physical.dynamicBounds.toBounds) = 37536 ∧
        Physical.firstCap sys Physical.dynamicBounds = 4944
-/
#guard_msgs (whitespace := lax) in
#check @Physical.dynamic_size

/--
info: @Physical.dynamic_fits : ∀ {sys : Physical.Sys} {vk : Cryptix.CertiFRI.P3.Digest64} {cap : ℕ}
  {claims : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {a : Cryptix.CertiAkita.V7Duplex.Attempt} (H : Physical.Hash),
  sys.circuits.size = 62 →
    Profile.Receipt sys Physical.dynamicBounds vk claims a →
      4944 ≤ cap →
        ∀ (k : Physical.Key) (y : Cryptix.CertiFRI.P3.Digest64),
          (k, y) ∈ Cryptix.CertiAkita.OracleReplay.trace H (Physical.firstProgram (Profile.capped sys) vk a) →
            (Physical.initialized k).2.size ≤ cap
-/
#guard_msgs (whitespace := lax) in
#check @Physical.dynamic_fits

/--
info: 'Cryptix.CertiAkita.V7.Physical.preimage_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.preimage_injective

/--
info: 'Cryptix.CertiAkita.V7.Physical.initialized_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.initialized_injective

/--
info: 'Cryptix.CertiAkita.V7.Physical.personal_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.personal_size

/--
info: 'Cryptix.CertiAkita.V7.Physical.absorb_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.absorb_size

/--
info: 'Cryptix.CertiAkita.V7.Physical.squeeze_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.squeeze_size

/--
info: 'Cryptix.CertiAkita.V7.Physical.concrete_certi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.concrete_certi

/--
info: 'Cryptix.CertiAkita.V7.Physical.concrete_initialized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.concrete_initialized

/--
info: 'Cryptix.CertiAkita.V7.Physical.squeezes_one_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.squeezes_one_block

/--
info: 'Cryptix.CertiAkita.V7.Physical.seedCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.seedCall_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.flush_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.flush_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.block_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.block_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.word_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.word_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.word_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.word_bound

/--
info: 'Cryptix.CertiAkita.V7.Physical.word_trace' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.word_trace

/--
info: 'Cryptix.CertiAkita.V7.Physical.scan_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.scan_bound

/--
info: 'Cryptix.CertiAkita.V7.Physical.scan_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.scan_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.extension_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.extension_bound

/--
info: 'Cryptix.CertiAkita.V7.Physical.extension_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.extension_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.initial_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.initial_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.start_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.start_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.observe_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.observe_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.observations_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.observations_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.valid_start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.valid_start

/--
info: 'Cryptix.CertiAkita.V7.Physical.extension_sample_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.extension_sample_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.bits_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.bits_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.witness_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.witness_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.indices_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.indices_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.fields

/--
info: 'Cryptix.CertiAkita.V7.Physical.tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.tensor

/--
info: 'Cryptix.CertiAkita.V7.Physical.commits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.commits

/--
info: 'Cryptix.CertiAkita.V7.Physical.tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.tail

/--
info: 'Cryptix.CertiAkita.V7.Physical.opening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.opening

/--
info: 'Cryptix.CertiAkita.V7.Physical.main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.main

/--
info: 'Cryptix.CertiAkita.V7.Physical.shard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.shard

/--
info: 'Cryptix.CertiAkita.V7.Physical.lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.lookup

/--
info: 'Cryptix.CertiAkita.V7.Physical.batch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.batch

/--
info: 'Cryptix.CertiAkita.V7.Physical.verify_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.verify_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.seed_size' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.seed_size

/--
info: 'Cryptix.CertiAkita.V7.Physical.init_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.init_size

/--
info: 'Cryptix.CertiAkita.V7.Physical.header_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.header_size

/--
info: 'Cryptix.CertiAkita.V7.Physical.accumulated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.accumulated

/--
info: 'Cryptix.CertiAkita.V7.Physical.initial_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.initial_data

/--
info: 'Cryptix.CertiAkita.V7.Physical.initial_pending_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.initial_pending_size

/--
info: 'Cryptix.CertiAkita.V7.Physical.firstInput_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.firstInput_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.first_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.first_live

/--
info: 'Cryptix.CertiAkita.V7.Physical.first_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.first_valid

/--
info: 'Cryptix.CertiAkita.V7.Physical.first_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.first_data

/--
info: 'Cryptix.CertiAkita.V7.Physical.first_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.first_nonempty

/--
info: 'Cryptix.CertiAkita.V7.Physical.firstKey_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.firstKey_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.firstKey_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.firstKey_size

/--
info: 'Cryptix.CertiAkita.V7.Physical.first_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.first_bound

/--
info: 'Cryptix.CertiAkita.V7.Physical.program_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.program_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.first_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.first_draw

/--
info: 'Cryptix.CertiAkita.V7.Physical.program_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.program_trace

/--
info: 'Cryptix.CertiAkita.V7.Physical.first_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.first_trace

/--
info: 'Cryptix.CertiAkita.V7.Physical.sequence_keys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.sequence_keys

/--
info: 'Cryptix.CertiAkita.V7.Physical.consumed_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.consumed_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.consumed_le' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.consumed_le

/--
info: 'Cryptix.CertiAkita.V7.Physical.full_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.full_extension

/--
info: 'Cryptix.CertiAkita.V7.Physical.flushed_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.flushed_extension

/--
info: 'Cryptix.CertiAkita.V7.Physical.first_count_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.first_count_bounds

/--
info: 'Cryptix.CertiAkita.V7.Physical.first_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.first_block

/--
info: 'Cryptix.CertiAkita.V7.Physical.full_first_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.full_first_trace

/--
info: 'Cryptix.CertiAkita.V7.Physical.keys_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.keys_first

/--
info: 'Cryptix.CertiAkita.V7.Physical.first_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.first_distinct

/--
info: 'Cryptix.CertiAkita.V7.Physical.first_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.first_fits

/--
info: 'Cryptix.CertiAkita.V7.Physical.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.capacity

/--
info: 'Cryptix.CertiAkita.V7.Physical.squeeze_injective' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.squeeze_injective

/--
info: 'Cryptix.CertiAkita.V7.Physical.bank_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.bank_injective

/--
info: 'Cryptix.CertiAkita.V7.Physical.reset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.reset

/--
info: 'Cryptix.CertiAkita.V7.Physical.reset_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.reset_state

/--
info: 'Cryptix.CertiAkita.V7.Physical.counter_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.counter_exact

/--
info: 'Cryptix.CertiAkita.V7.Physical.same_squeeze' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.same_squeeze

/--
info: 'Cryptix.CertiAkita.V7.Physical.lane_zero' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.lane_zero

/--
info: 'Cryptix.CertiAkita.V7.Physical.lane_succ' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.lane_succ

/--
info: 'Cryptix.CertiAkita.V7.Physical.lane_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.lane_bound

/--
info: 'Cryptix.CertiAkita.V7.Physical.lane_trace' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.lane_trace

/--
info: 'Cryptix.CertiAkita.V7.Physical.lane_words' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.lane_words

/--
info: 'Cryptix.CertiAkita.V7.Physical.replies_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.replies_zero

/--
info: 'Cryptix.CertiAkita.V7.Physical.replies_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.replies_succ

/--
info: 'Cryptix.CertiAkita.V7.Physical.replies_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.replies_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.linked

/--
info: 'Cryptix.CertiAkita.V7.Physical.typed_reply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.typed_reply

/--
info: 'Cryptix.CertiAkita.V7.Physical.tensor_or_reject' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.tensor_or_reject

/--
info: 'Cryptix.CertiAkita.V7.Physical.query_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.query_eq

/--
info: 'Cryptix.CertiAkita.V7.Physical.no_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.no_ext

/--
info: 'Cryptix.CertiAkita.V7.Physical.bytes_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.bytes_bound

/--
info: 'Cryptix.CertiAkita.V7.Physical.bytes_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.bytes_exact

/--
info: 'Cryptix.CertiAkita.V7.Physical.headers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.headers

/--
info: 'Cryptix.CertiAkita.V7.Physical.first_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.first_length

/--
info: 'Cryptix.CertiAkita.V7.Physical.first_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.first_bytes

/--
info: 'Cryptix.CertiAkita.V7.Physical.receipt_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.receipt_fits

/--
info: 'Cryptix.CertiAkita.V7.Physical.receipt_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.receipt_tight

/--
info: 'Cryptix.CertiAkita.V7.Physical.capped_program' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.capped_program

/--
info: 'Cryptix.CertiAkita.V7.Physical.capped_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.capped_fits

/--
info: 'Cryptix.CertiAkita.V7.Physical.dynamic_size' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.dynamic_size

/--
info: 'Cryptix.CertiAkita.V7.Physical.dynamic_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Physical.dynamic_fits
