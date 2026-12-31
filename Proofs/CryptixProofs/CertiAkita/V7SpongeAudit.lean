import CryptixProofs.CertiAkita.V7Scalar

/-!
# Locks for the single-digest standard quantum experiment
-/

open Cryptix.CertiAkita

set_option pp.proofs true
set_option exponentiation.threshold 2048

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Sponge.X : V7.System5 → Cryptix.CertiFRI.Stark.BatchBounds → Type :=
fun sys b =>
  Cryptix.CertiFRI.Qrom.BoundedSpongeQuery Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
    Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model (V7.Sponge.steps b) (V7.Sponge.chunks sys b)
    (V7.Sponge.rows sys)
-/
#guard_msgs (whitespace := lax) in
#print V7.Sponge.X

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Sponge.Y : V7.System5 → Type :=
fun sys =>
  Cryptix.CertiFRI.Qrom.ConcreteSpongeAns Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model 32
    (sys.fri.numQueries + 1) 32
-/
#guard_msgs (whitespace := lax) in
#print V7.Sponge.Y

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Sponge.oracle : (sys : V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    (V7.Sponge.X sys b → V7.Sponge.Y sys) →
      (q :
          Cryptix.CertiFRI.Oracle.SpongeQuery
            (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
              Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64)
            Cryptix.CertiFRI.P3.Digest64
            (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64)) →
        Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
          Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model 32 (sys.fri.numQueries + 1) 32 q :=
fun sys b H => (V7.Sponge.bridge sys b).oracleOf (V7.Sponge.encode sys b) H
-/
#guard_msgs (whitespace := lax) in
#print V7.Sponge.oracle

/--
info: def Cryptix.CertiAkita.V7.Sponge.calls : V7.System5 → Cryptix.CertiFRI.Stark.BatchBounds → ℕ :=
fun sys b => b.toBounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys b.toBounds 32
-/
#guard_msgs (whitespace := lax) in
#print V7.Sponge.calls

/--
info: def Cryptix.CertiAkita.V7.Sponge.forged : (sys : V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiFRI.P3.Digest64 → V7.Sponge.Attempt → (V7.Sponge.X sys b → V7.Sponge.Y sys) → Prop :=
fun sys b init a H =>
  Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys true
        (V7.Sponge.oracle sys b H) a =
      true ∧
    Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys b.toBounds a ∧
      ¬Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys a
-/
#guard_msgs (whitespace := lax) in
#print V7.Sponge.forged

/--
info: structure Cryptix.CertiAkita.V7.Sponge.Conditions (v : V7.Variant5) (sys : V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) : Prop
number of parameters: 3
fields:
  Cryptix.CertiAkita.V7.Sponge.Conditions.decode : ∀ (a : V7.Sponge.Attempt),
      Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys b.toBounds a →
        True →
          Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds a.batch.preamble →
            v.dec0 (Cryptix.CertiFRI.Stark.batchFirstMessage sys a.batch.preamble) = some a.batch.preamble
  Cryptix.CertiAkita.V7.Sponge.Conditions.index : ∀ (γ : Cryptix.CertiFRI.P3.GoldilocksExt5) (i : ℕ)
      (proof :
        Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
          Cryptix.CertiFRI.P3.Digest64 (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest64)
          (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest64)),
      i < b.toBounds.shards →
        v.shard
            (Cryptix.CertiFRI.Observation.ext γ ::
              ([Cryptix.CertiFRI.Stark.observeNat i] ++ Cryptix.CertiFRI.Stark.secondMessage proof)) =
          i
  Cryptix.CertiAkita.V7.Sponge.Conditions.plain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain
  Cryptix.CertiAkita.V7.Sponge.Conditions.main : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth
  Cryptix.CertiAkita.V7.Sponge.Conditions.fixed : Cryptix.CertiFRI.Stark.System.FixedOk sys
  Cryptix.CertiAkita.V7.Sponge.Conditions.height : Cryptix.CertiFRI.Stark.System.HeightOk sys
constructor:
  Cryptix.CertiAkita.V7.Sponge.Conditions.mk {v : V7.Variant5} {sys : V7.System5}
    {b : Cryptix.CertiFRI.Stark.BatchBounds}
    (decode :
      ∀ (a : V7.Sponge.Attempt),
        Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys b.toBounds a →
          True →
            Cryptix.CertiFRI.Exec.Stark.PreOk sys b.toBounds a.batch.preamble →
              v.dec0 (Cryptix.CertiFRI.Stark.batchFirstMessage sys a.batch.preamble) = some a.batch.preamble)
    (index :
      ∀ (γ : Cryptix.CertiFRI.P3.GoldilocksExt5) (i : ℕ)
        (proof :
          Cryptix.CertiFRI.Stark.Proof Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
            Cryptix.CertiFRI.P3.Digest64 (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest64)
            (Cryptix.CertiFRI.P3.PrunedPaths Cryptix.CertiFRI.P3.Digest64)),
        i < b.toBounds.shards →
          v.shard
              (Cryptix.CertiFRI.Observation.ext γ ::
                ([Cryptix.CertiFRI.Stark.observeNat i] ++ Cryptix.CertiFRI.Stark.secondMessage proof)) =
            i)
    (plain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (main : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (fixed : Cryptix.CertiFRI.Stark.System.FixedOk sys) (height : Cryptix.CertiFRI.Stark.System.HeightOk sys) :
    V7.Sponge.Conditions v sys b
-/
#guard_msgs (whitespace := lax) in
#print V7.Sponge.Conditions

/--
info: def Cryptix.CertiAkita.V7.Sponge.projected : {sys : V7.System5} →
  {Z : Type} →
    (Z → V7.Sponge.Y sys) →
      (b : Cryptix.CertiFRI.Stark.BatchBounds) →
        Cryptix.CertiFRI.Qrom.SpongeDbBridge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
          Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model 32 (sys.fri.numQueries + 1) 32 (V7.Sponge.X sys b)
          Z :=
fun {sys} {Z} output b =>
  { decQuery := (V7.Sponge.bridge sys b).decQuery, decQuery_inj := @V7.Sponge.projected._proof_1 sys b,
    obs := fun x y => some (output y).1, extractChal := fun y => (output y).2 }
-/
#guard_msgs (whitespace := lax) in
#print V7.Sponge.projected

/--
info: def Cryptix.CertiAkita.V7.Tape.answer : (g : ℕ) → V7.Tape.Pool g → Option (V7.Coins 32 (g * 8) 32) :=
fun g pool =>
  V7.Fair.prod (V7.Fair.collect 32 V7Sample.extModel) (V7.Fair.collect (g * 8) V7.Tape.bits) ((V7.Tape.split g) pool)
-/
#guard_msgs (whitespace := lax) in
#print V7.Tape.answer

/--
info: def Cryptix.CertiAkita.V7.Pool.aux : (p : Cryptix.CertiFRI.FriParams) →
  V7.Pool.Bank p → Fin 32 → Cryptix.CertiFRI.P3.Fp5Model :=
fun p a i => (a (Fin.castLE (V7.Pool.aux._proof_2 p) i).succ).2
-/
#guard_msgs (whitespace := lax) in
#print V7.Pool.aux

/--
info: def Cryptix.CertiAkita.V7.Pool.coin : (p : Cryptix.CertiFRI.FriParams) →
  V7.Pool.Bank p → V7.Coins 32 (p.numQueries + 1) 32 :=
fun p a => (fun i => V7Sample.fill (V7.Pool.fields p a i), V7.Pool.bit p (V7.Pool.real p a))
-/
#guard_msgs (whitespace := lax) in
#print V7.Pool.coin

/--
info: def Cryptix.CertiAkita.V7.Pool.lost : (p : Cryptix.CertiFRI.FriParams) → V7.Pool.Blocks p → Prop :=
fun p ds => ∃ i, V7Sample.extModel ((V7.Pool.split p ds).1 i) = none
-/
#guard_msgs (whitespace := lax) in
#print V7.Pool.lost

/--
info: def Cryptix.CertiAkita.V7.Pool.raw : (p : Cryptix.CertiFRI.FriParams) →
  V7.Pool.Blocks p → Cryptix.CertiFRI.P3.Digest64 × V7.Coins 32 (p.numQueries + 1) 32 :=
fun p ds => (ds 0, fun i => (V7Sample.extModel ((V7.Pool.split p ds).1 i)).getD 0, V7.Pool.bit p ds)
-/
#guard_msgs (whitespace := lax) in
#print V7.Pool.raw

/--
info: def Cryptix.CertiAkita.V7.Pool.filled : (p : Cryptix.CertiFRI.FriParams) →
  V7.Pool.Bank p → Cryptix.CertiFRI.P3.Digest64 × V7.Coins 32 (p.numQueries + 1) 32 :=
fun p a => (V7.Pool.digest p a, V7.Pool.coin p a)
-/
#guard_msgs (whitespace := lax) in
#print V7.Pool.filled

/--
info: def Cryptix.CertiAkita.V7.Sponge.rejected : (sys : V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) → V7.Sponge.Trial sys b → V7.Sponge.Padded sys b → Prop :=
fun sys b t H =>
  ∃ x y, (x, y) ∈ OracleReplay.trace H (V7.Sponge.lift sys b t) ∧ V7.Pool.lost sys.fri (V7.Pool.real sys.fri y)
-/
#guard_msgs (whitespace := lax) in
#print V7.Sponge.rejected

/--
info: def Cryptix.CertiAkita.V7.Sponge.blocks : (sys : V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    (V7.Sponge.Scalar sys b → Cryptix.CertiFRI.P3.Digest64) →
      V7.Sponge.X sys b → Cryptix.CertiFRI.P3.Digest64 × V7.Coins 32 (sys.fri.numQueries + 1) 32 :=
fun sys b H x => V7.Pool.raw sys.fri (Function.curry H x)
-/
#guard_msgs (whitespace := lax) in
#print V7.Sponge.blocks

/--
info: @V7.Sponge.price_at : ∀ {N : ℕ},
  2 ^ 512 ≤ N →
    ∀ (Q Nv : ℕ),
      Q + 1 + Nv ≤ 2 ^ 128 →
        32 * ↑(Q + 1 + Nv) ^ 2 * V7.allowance + 96 * ↑(Q + 1 + Nv) ^ 3 / ↑(Fintype.card Cryptix.CertiFRI.P3.Digest64) +
            2 * ↑Nv / ↑N ≤
          193 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @V7.Sponge.price_at

/--
info: @V7.Sponge.projected_eq : ∀ {sys : V7.System5} {Z : Type} (output : Z → V7.Sponge.Y sys)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (H : V7.Sponge.X sys b → Z),
  (V7.Sponge.projected output b).oracleOf (V7.Sponge.encode sys b) H = V7.Sponge.oracle sys b (output ∘ H)
-/
#guard_msgs (whitespace := lax) in
#check @V7.Sponge.projected_eq

/--
info: @V7.Sponge.project : ∀ {sys : V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {s : V7.Schedule} (v : V7.Variant5)
  {Z : Type} [inst : Fintype Z] [DecidableEq Z] [Nonempty Z] (output : Z → V7.Sponge.Y sys),
  (Cryptix.CertiFRI.Oracle.Balanced fun z => (output z).1) →
    (Cryptix.CertiFRI.Oracle.Balanced fun z => (output z).2) →
      ∀ {W : Type} [inst_3 : Fintype W] (init : Cryptix.CertiFRI.P3.Digest64) (attempt : W → V7.Sponge.Attempt)
        (A : Qrom.Prover (V7.Sponge.X sys b) Z W) (op : Z → Equiv.Perm Z) (blank : Z),
        (∀ (u : Z), (op u) blank = u) →
          ∀ (Q Nv : ℕ),
            s.Admits sys.fri →
              sys.maxLogDegree ≤ s.maximum →
                V7.Budget.check sys b = true →
                  V7.Sponge.Conditions v sys b →
                    V7.Sponge.calls sys b ≤ Nv →
                      (Qrom.probability A op Q fun w H => V7.Sponge.forged sys b init (attempt w) (output ∘ H)) ≤
                        32 * ↑(Q + 1 + Nv) ^ 2 * V7.allowance +
                            96 * ↑(Q + 1 + Nv) ^ 3 / ↑(Fintype.card Cryptix.CertiFRI.P3.Digest64) +
                          2 * ↑Nv / ↑(Fintype.card Z)
-/
#guard_msgs (whitespace := lax) in
#check @V7.Sponge.project

/--
info: @V7.Sponge.witness : ∀ {sys : V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {s : V7.Schedule} (v : V7.Variant5)
  {W : Type} [inst : Fintype W] (init : Cryptix.CertiFRI.P3.Digest64) (attempt : W → V7.Sponge.Attempt)
  (A : Qrom.Prover (V7.Sponge.X sys b) (V7.Sponge.Y sys) W) (op : V7.Sponge.Y sys → Equiv.Perm (V7.Sponge.Y sys))
  (blank : V7.Sponge.Y sys),
  (∀ (u : V7.Sponge.Y sys), (op u) blank = u) →
    ∀ (Q Nv : ℕ),
      s.Admits sys.fri →
        sys.maxLogDegree ≤ s.maximum →
          V7.Budget.check sys b = true →
            V7.Sponge.Conditions v sys b →
              V7.Sponge.calls sys b ≤ Nv →
                Q + 1 + Nv ≤ 2 ^ 128 →
                  (Qrom.probability A op Q fun w H => V7.Sponge.forged sys b init (attempt w) H) ≤
                    193 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @V7.Sponge.witness

/--
info: @V7.Tape.fair : ∀ {X : Type} (g : ℕ) (key : X → Option ((i : ℕ) × V7.Recording.T 32 (g * 8) 32 i × V7.Msg)),
  V7.Recording.Fair (V7.Tape.reader g key)
-/
#guard_msgs (whitespace := lax) in
#check @V7.Tape.fair

/--
info: V7.Pool.coin_balanced : ∀ (p : Cryptix.CertiFRI.FriParams), Cryptix.CertiFRI.Oracle.Balanced (V7.Pool.coin p)
-/
#guard_msgs (whitespace := lax) in
#check @V7.Pool.coin_balanced

/--
info: V7.Pool.on_success : ∀ (p : Cryptix.CertiFRI.FriParams) (a : V7.Pool.Bank p) (i : Fin 32)
  {z : Cryptix.CertiFRI.P3.Fp5Model},
  V7Sample.extModel ((V7.Pool.split p (V7.Pool.real p a)).1 i) = some z → (V7.Pool.coin p a).1 i = z
-/
#guard_msgs (whitespace := lax) in
#check @V7.Pool.on_success

/--
info: V7.Pool.bit_value : ∀ (p : Cryptix.CertiFRI.FriParams) (a : V7.Pool.Bank p) (i : Fin (p.numQueries + 1)) {n : ℕ},
  n ≤ 32 →
    ↑((V7.Pool.coin p a).2 i) % 2 ^ n =
      ((V7.Pool.split p (V7.Pool.real p a)).2 (Fin.castLE (V7.Tape.padded p).left i)).toNat % 2 ^ n
-/
#guard_msgs (whitespace := lax) in
#check @V7.Pool.bit_value

/--
info: V7.Pool.rate : ∀ (p : Cryptix.CertiFRI.FriParams), Cryptix.CertiFRI.Oracle.FractionLE (V7.Pool.lost p) (160 / 2 ^ 2048)
-/
#guard_msgs (whitespace := lax) in
#check @V7.Pool.rate

/--
info: V7.Sponge.agree : ∀ (sys : V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) {t : V7.Sponge.Trial sys b}
  {H : V7.Sponge.Padded sys b},
  ¬V7.Sponge.rejected sys b t H →
    ∀ (x : V7.Sponge.X sys b) (y : V7.Sponge.Y sys),
      (x, y) ∈ OracleReplay.trace (V7.Sponge.rawOracle sys b H) t → V7.Sponge.filledOracle sys b H x = y
-/
#guard_msgs (whitespace := lax) in
#check @V7.Sponge.agree

/--
info: @V7.Sponge.split : ∀ {sys : V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {s : V7.Schedule},
  s.Admits sys.fri →
    V7.FixedKey.check sys b = true →
      ∀ (init : Cryptix.CertiFRI.P3.Digest64) (a : V7.Sponge.Attempt) (H : V7.Sponge.Padded sys b),
        V7.Sponge.forged sys b init a (V7.Sponge.rawOracle sys b H) →
          V7.Sponge.forged sys b init a (V7.Sponge.filledOracle sys b H) ∨
            V7.Sponge.rejected sys b (V7.Sponge.cleanProgram sys b init a) H
-/
#guard_msgs (whitespace := lax) in
#check @V7.Sponge.split

/--
info: @V7.Sponge.rejection : ∀ {sys : V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {W : Type} [inst : Fintype W]
  (init : Cryptix.CertiFRI.P3.Digest64) (attempt : W → V7.Sponge.Attempt) (Q Nv : ℕ),
  V7.Sponge.calls sys b ≤ Nv →
    ∀ (A : Qrom.Prover (V7.Sponge.X sys b) (V7.Pool.Bank sys.fri) W)
      (op : V7.Pool.Bank sys.fri → Equiv.Perm (V7.Pool.Bank sys.fri)) (blank : V7.Pool.Bank sys.fri),
      (∀ (u : V7.Pool.Bank sys.fri), (op u) blank = u) →
        (Qrom.probability A op Q fun w H =>
            V7.Sponge.rejected sys b (V7.Sponge.cleanProgram sys b init (attempt w)) H) ≤
          1 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @V7.Sponge.rejection

/--
info: @V7.Sponge.filled_bound : ∀ {sys : V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {s : V7.Schedule} {W : Type}
  [inst : Fintype W] (init : Cryptix.CertiFRI.P3.Digest64) (attempt : W → V7.Sponge.Attempt) (Q Nv : ℕ),
  s.Admits sys.fri →
    sys.maxLogDegree ≤ s.maximum →
      V7.Budget.check sys b = true →
        V7.FixedKey.check sys b = true →
          V7.Sponge.calls sys b ≤ Nv →
            Q + 1 + Nv ≤ 2 ^ 128 →
              ∀ (A : Qrom.Prover (V7.Sponge.X sys b) (V7.Pool.Bank sys.fri) W)
                (op : V7.Pool.Bank sys.fri → Equiv.Perm (V7.Pool.Bank sys.fri)) (blank : V7.Pool.Bank sys.fri),
                (∀ (u : V7.Pool.Bank sys.fri), (op u) blank = u) →
                  (Qrom.probability A op Q fun w H =>
                      V7.Sponge.forged sys b init (attempt w) (V7.Sponge.filledOracle sys b H)) ≤
                    193 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @V7.Sponge.filled_bound

/--
info: @V7.Sponge.bank_bound : ∀ {sys : V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {s : V7.Schedule} {W : Type}
  [inst : Fintype W] (init : Cryptix.CertiFRI.P3.Digest64) (attempt : W → V7.Sponge.Attempt) (Q Nv : ℕ),
  s.Admits sys.fri →
    sys.maxLogDegree ≤ s.maximum →
      V7.Budget.check sys b = true →
        V7.FixedKey.check sys b = true →
          V7.Sponge.calls sys b ≤ Nv →
            Q + 1 + Nv ≤ 2 ^ 128 →
              ∀ (A : Qrom.Prover (V7.Sponge.X sys b) (V7.Pool.Bank sys.fri) W)
                (op : V7.Pool.Bank sys.fri → Equiv.Perm (V7.Pool.Bank sys.fri)) (blank : V7.Pool.Bank sys.fri),
                (∀ (u : V7.Pool.Bank sys.fri), (op u) blank = u) →
                  (Qrom.probability A op Q fun w H =>
                      V7.Sponge.forged sys b init (attempt w) (V7.Sponge.rawOracle sys b H)) ≤
                    194 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @V7.Sponge.bank_bound

/--
info: @V7.Sponge.scalar_bound : ∀ {sys : V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {s : V7.Schedule} {W : Type}
  [inst : Fintype W] (init : Cryptix.CertiFRI.P3.Digest64) (attempt : W → V7.Sponge.Attempt) (Q Nv : ℕ),
  s.Admits sys.fri →
    sys.maxLogDegree ≤ s.maximum →
      V7.Budget.check sys b = true →
        V7.FixedKey.check sys b = true →
          V7.Sponge.calls sys b ≤ Nv →
            Q + 1 + Nv ≤ 2 ^ 128 →
              ∀ (A : Qrom.Prover (V7.Sponge.Scalar sys b) Cryptix.CertiFRI.P3.Digest64 W)
                (op : Cryptix.CertiFRI.P3.Digest64 → Equiv.Perm Cryptix.CertiFRI.P3.Digest64)
                (blank : Cryptix.CertiFRI.P3.Digest64),
                (∀ (u : Cryptix.CertiFRI.P3.Digest64), (op u) blank = u) →
                  (Qrom.probability A op Q fun w H =>
                      V7.Sponge.forged sys b init (attempt w) (V7.Sponge.blocks sys b H)) ≤
                    194 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @V7.Sponge.scalar_bound

/--
info: 'Cryptix.CertiAkita.V7.Sponge.price_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Sponge.price_at

/--
info: 'Cryptix.CertiAkita.V7.Sponge.projected_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Sponge.projected_eq

/--
info: 'Cryptix.CertiAkita.V7.Sponge.project' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Sponge.project

/--
info: 'Cryptix.CertiAkita.V7.Sponge.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Sponge.witness

/--
info: 'Cryptix.CertiAkita.V7.Tape.fair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Tape.fair

/--
info: 'Cryptix.CertiAkita.V7.Pool.coin_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Pool.coin_balanced

/--
info: 'Cryptix.CertiAkita.V7.Pool.on_success' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Pool.on_success

/--
info: 'Cryptix.CertiAkita.V7.Pool.bit_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Pool.bit_value

/--
info: 'Cryptix.CertiAkita.V7.Pool.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Pool.rate

/--
info: 'Cryptix.CertiAkita.V7.Sponge.agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Sponge.agree

/--
info: 'Cryptix.CertiAkita.V7.Sponge.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Sponge.split

/--
info: 'Cryptix.CertiAkita.V7.Sponge.rejection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Sponge.rejection

/--
info: 'Cryptix.CertiAkita.V7.Sponge.filled_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Sponge.filled_bound

/--
info: 'Cryptix.CertiAkita.V7.Sponge.bank_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Sponge.bank_bound

/--
info: 'Cryptix.CertiAkita.V7.Sponge.scalar_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Sponge.scalar_bound
