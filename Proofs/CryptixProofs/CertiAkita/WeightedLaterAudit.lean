import CryptixProofs.CertiAkita.WeightedLaterStable

/-!
# Audit of M22 weighted suffix markers

These checks fix the round classifier, the per-key budget and the
stability and replay signatures. Stability requires a lawful entry
reader. A separate alignment proof supplies actual recorded keys.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted.Later

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.base : ℕ → UInt64 :=
fun k => (6 * k + 2).toUInt64
-/
#guard_msgs (whitespace := lax) in
#print base

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.message : {A : Type} →
  Option A →
    Option (Cryptix.CertiAkita.BlindedHop.Weighted.EF × Cryptix.CertiAkita.BlindedHop.Weighted.EF) →
      (A →
          Cryptix.CertiAkita.BlindedHop.Weighted.EF →
            Cryptix.CertiAkita.BlindedHop.Weighted.EF → Cryptix.CertiFRI.P3.Fp5Model → Prop) →
        Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun {A} entry coeff test y =>
  ∃ e a b, entry = some e ∧ coeff = some (a, b) ∧ Cryptix.CertiAkita.BlindedHop.Weighted.Inter.answer (test e a b) y
-/
#guard_msgs (whitespace := lax) in
#print message

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.sc₁ : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed →
  ℕ →
    Cryptix.CertiAkita.BlindedHop.Weighted.Table →
      Cryptix.CertiFRI.P3.Digest64 → ByteArray → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun seed k D s b =>
  message (Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k D s)
    (Cryptix.CertiAkita.BlindedHop.Weighted.Steps.message D b) (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₁ k D)
-/
#guard_msgs (whitespace := lax) in
#print sc₁

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.sc₂ : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed →
  ℕ →
    Cryptix.CertiAkita.BlindedHop.Weighted.Table →
      Cryptix.CertiFRI.P3.Digest64 → ByteArray → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun seed k D s b =>
  message (Cryptix.CertiWHIR.Qrom.dbInterSc1 (Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k) (base k) D s)
    (Cryptix.CertiAkita.BlindedHop.Weighted.Steps.message D b) (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₂ k D)
-/
#guard_msgs (whitespace := lax) in
#print sc₂

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.sc₃ : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed →
  ℕ →
    Cryptix.CertiAkita.BlindedHop.Weighted.Table →
      Cryptix.CertiFRI.P3.Digest64 → ByteArray → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun seed k D s b =>
  message (Cryptix.CertiWHIR.Qrom.dbInterSc2 (Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k) (base k) D s)
    (Cryptix.CertiAkita.BlindedHop.Weighted.Steps.message D b) (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₃ k D)
-/
#guard_msgs (whitespace := lax) in
#print sc₃

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.ood : ℕ →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table → ByteArray → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun k D b y =>
  k + 1 < 5 ∧
    ∃ root,
      Cryptix.CertiWHIR.Qrom.decodeDigest64 b = some root ∧
        Cryptix.CertiAkita.BlindedHop.Weighted.Peel.oodAnswer
          (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.candidates (k + 1) D root) y
-/
#guard_msgs (whitespace := lax) in
#print ood

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.tag : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed →
  ℕ →
    Cryptix.CertiAkita.BlindedHop.Weighted.Table →
      Cryptix.CertiFRI.P3.Digest64 → ByteArray → ℕ → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun seed k D s b x =>
  match (motive := ℕ → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop) x with
  | 3 => sc₁ seed k D s b
  | 4 => sc₂ seed k D s b
  | 5 => sc₃ seed k D s b
  | 0 => ood k D b
  | x => fun x => False
-/
#guard_msgs (whitespace := lax) in
#print tag

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.absorb : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    UInt64 → Cryptix.CertiFRI.P3.Digest64 → ByteArray → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun seed D r s b y => 9 ≤ r.toNat ∧ r.toNat ≤ 30 ∧ tag seed ((r.toNat - 3) / 6) D s b (r.toNat % 6) y
-/
#guard_msgs (whitespace := lax) in
#print absorb

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.powInter : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed →
  ℕ →
    Cryptix.CertiAkita.BlindedHop.Weighted.Table →
      Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun seed k D st y =>
  ∃ (h : Cryptix.CertiAkita.BlindedHop.Weighted.Inter.leaves k < 64) (space :
    Cryptix.CertiAkita.BlindedHop.Weighted.Inter.count k + 60 ≤ 192),
    ∃ s,
      Cryptix.CertiWHIR.Qrom.dbInterOodVal (Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k) (base k) D st =
          some s ∧
        Cryptix.CertiAkita.BlindedHop.Weighted.Inter.queryAnswer h space
          (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.badLeaves k D s)
          (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.shift k D s) y
-/
#guard_msgs (whitespace := lax) in
#print powInter

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.powFinal : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun seed D st y =>
  ∃ v,
    Cryptix.CertiAkita.BlindedHop.Weighted.Entry.finalRes seed D st = some v ∧
      Cryptix.CertiAkita.BlindedHop.Weighted.Inter.terminalBad D v.s3 v.residual y
-/
#guard_msgs (whitespace := lax) in
#print powFinal

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.powAt : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    Cryptix.CertiFRI.P3.Digest64 → UInt64 → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun seed D st r =>
  if r.toNat = 30 then powFinal seed D st
  else if 13 ≤ r.toNat ∧ r.toNat ≤ 25 then powInter seed ((r.toNat - 7) / 6) D st else fun x => False
-/
#guard_msgs (whitespace := lax) in
#print powAt

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.work : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun seed D st y =>
  ∃ r prev b z, Cryptix.CertiWHIR.Qrom.dbAbsorbInfo D st = some (r, prev, b, z) ∧ 8 < r.toNat ∧ powAt seed D st r y
-/
#guard_msgs (whitespace := lax) in
#print work

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.branch : Cryptix.CertiWHIR.Qrom.WhirQromX → Branch :=
fun k =>
  match Cryptix.CertiWHIR.Qrom.absorbKeyInfoOfOpt (some k) with
  | some (r, s, b) => Branch.absorb r s b
  | none => (Cryptix.CertiWHIR.Qrom.powKeyInfoOfOpt (some k)).elim Branch.disabled fun v => Branch.work v.2
-/
#guard_msgs (whitespace := lax) in
#print branch

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.mark : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed →
  Cryptix.CertiAkita.BlindedHop.Weighted.Test :=
fun seed D k =>
  match (motive := Branch → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop) branch k with
  | Branch.disabled => fun x => False
  | Branch.absorb r s b => absorb seed D r s b
  | Branch.work s => work seed D s
-/
#guard_msgs (whitespace := lax) in
#print mark

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Later.Hit : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table → Prop :=
fun seed D => ∃ k y, D k = some y ∧ mark seed D k y
-/
#guard_msgs (whitespace := lax) in
#print Hit

/--
info: @absorb_source : ∀ {k : Cryptix.CertiWHIR.Qrom.WhirQromX} {r : UInt64} {st : Cryptix.CertiFRI.P3.Digest64}
  {b : ByteArray},
  branch k = Branch.absorb r st b → Cryptix.CertiWHIR.Qrom.absorbKeyInfoOfOpt (some k) = some (r, st, b)
-/
#guard_msgs (whitespace := lax) in
#check @absorb_source

/--
info: @work_source : ∀ {k : Cryptix.CertiWHIR.Qrom.WhirQromX} {st : Cryptix.CertiFRI.P3.Digest64},
  branch k = Branch.work st → ∃ n, Cryptix.CertiWHIR.Qrom.powKeyInfoOfOpt (some k) = some (n, st)
-/
#guard_msgs (whitespace := lax) in
#check @work_source

/--
info: @classified : ∀ {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {y : Cryptix.CertiWHIR.Qrom.WhirQromY},
  mark seed D k y →
    (∃ r s b, Cryptix.CertiWHIR.Qrom.absorbKeyInfoOfOpt (some k) = some (r, s, b) ∧ 9 ≤ r.toNat ∧ r.toNat ≤ 30) ∨
      ∃ n s r prev b z,
        Cryptix.CertiWHIR.Qrom.powKeyInfoOfOpt (some k) = some (n, s) ∧
          Cryptix.CertiWHIR.Qrom.dbAbsorbInfo D s = some (r, prev, b, z) ∧ 8 < r.toNat
-/
#guard_msgs (whitespace := lax) in
#check @classified

/--
info: rate : ∀ (seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed) (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table)
  (k : Cryptix.CertiWHIR.Qrom.WhirQromX), Cryptix.CertiFRI.Oracle.FractionLE (mark seed D k) (3 / 4 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @rate

/--
info: @no_sc₁ : ∀ {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k : ℕ} {st : Cryptix.CertiFRI.P3.Digest64}
  {a b : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {y m : Cryptix.CertiWHIR.Qrom.WhirQromY}
  {e : Cryptix.CertiWHIR.Qrom.RoundEntryState (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx.mAt (k + 1) + 3)},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ¬Hit seed D →
      1 ≤ k →
        k < 5 →
          Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k D st = some e →
            D (Cryptix.CertiWHIR.Qrom.scHashKey a b) = some m →
              D (Cryptix.CertiWHIR.Qrom.absorb1Key (base k + 1) st (m 0)) = some y →
                ¬Cryptix.CertiAkita.BlindedHop.Weighted.Inter.answer
                    (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₁ k D e a b) y
-/
#guard_msgs (whitespace := lax) in
#check @no_sc₁

/--
info: @no_sc₂ : ∀ {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k : ℕ} {st : Cryptix.CertiFRI.P3.Digest64}
  {a b : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {y m : Cryptix.CertiWHIR.Qrom.WhirQromY}
  {e : Cryptix.CertiWHIR.Qrom.InterSc1State (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx.mAt (k + 1))},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ¬Hit seed D →
      1 ≤ k →
        k < 5 →
          Cryptix.CertiWHIR.Qrom.dbInterSc1 (Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k) (base k) D
                st =
              some e →
            D (Cryptix.CertiWHIR.Qrom.scHashKey a b) = some m →
              D (Cryptix.CertiWHIR.Qrom.absorb1Key (base k + 2) st (m 0)) = some y →
                ¬Cryptix.CertiAkita.BlindedHop.Weighted.Inter.answer
                    (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₂ k D e a b) y
-/
#guard_msgs (whitespace := lax) in
#check @no_sc₂

/--
info: @no_sc₃ : ∀ {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k : ℕ} {st : Cryptix.CertiFRI.P3.Digest64}
  {a b : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {y m : Cryptix.CertiWHIR.Qrom.WhirQromY}
  {e : Cryptix.CertiWHIR.Qrom.InterSc2State (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx.mAt (k + 1))},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ¬Hit seed D →
      1 ≤ k →
        k < 5 →
          Cryptix.CertiWHIR.Qrom.dbInterSc2 (Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k) (base k) D
                st =
              some e →
            D (Cryptix.CertiWHIR.Qrom.scHashKey a b) = some m →
              D (Cryptix.CertiWHIR.Qrom.absorb1Key (base k + 3) st (m 0)) = some y →
                ¬Cryptix.CertiAkita.BlindedHop.Weighted.Inter.answer
                    (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₃ k D e a b) y
-/
#guard_msgs (whitespace := lax) in
#check @no_sc₃

/--
info: @no_ood : ∀ {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k : ℕ} {st : Cryptix.CertiFRI.P3.Digest64}
  {y : Cryptix.CertiWHIR.Qrom.WhirQromY} {root : Cryptix.CertiFRI.P3.Digest64},
  ¬Hit seed D →
    1 ≤ k →
      k + 1 < 5 →
        D (Cryptix.CertiWHIR.Qrom.absorb1Key (base k + 4) st root) = some y →
          ¬Cryptix.CertiAkita.BlindedHop.Weighted.Peel.oodAnswer
              (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.candidates (k + 1) D root) y
-/
#guard_msgs (whitespace := lax) in
#check @no_ood

/--
info: @no_pow : ∀ {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {k : ℕ} {st : Cryptix.CertiFRI.P3.Digest64}
  {y : Cryptix.CertiWHIR.Qrom.WhirQromY} {n : UInt64}
  {s : Cryptix.CertiWHIR.Qrom.InterOodValState (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx.mAt (k + 1))},
  ¬Hit seed D →
    1 ≤ k →
      k + 1 < 5 →
        ∀ (h : Cryptix.CertiAkita.BlindedHop.Weighted.Inter.leaves k < 64)
          (space : Cryptix.CertiAkita.BlindedHop.Weighted.Inter.count k + 60 ≤ 192),
          Cryptix.CertiWHIR.Qrom.dbInterOodVal (Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound seed k) (base k) D
                st =
              some s →
            D (Cryptix.CertiWHIR.Qrom.powKey n st) = some y →
              ¬Cryptix.CertiAkita.BlindedHop.Weighted.Inter.queryAnswer h space
                  (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.badLeaves k D s)
                  (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.shift k D s) y
-/
#guard_msgs (whitespace := lax) in
#check @no_pow

/--
info: @no_final : ∀ {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {st : Cryptix.CertiFRI.P3.Digest64}
  {y : Cryptix.CertiWHIR.Qrom.WhirQromY} {n : UInt64}
  {v : Cryptix.CertiWHIR.Qrom.FinalResStateGen Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx},
  ¬Hit seed D →
    Cryptix.CertiAkita.BlindedHop.Weighted.Entry.finalRes seed D st = some v →
      D (Cryptix.CertiWHIR.Qrom.powKey n st) = some y →
        ¬Cryptix.CertiAkita.BlindedHop.Weighted.Inter.terminalBad D v.s3 v.residual y
-/
#guard_msgs (whitespace := lax) in
#check @no_final

/--
info: @test₁_eq : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
        ∀ {k m : ℕ} {e : Cryptix.CertiWHIR.Qrom.RoundEntryState (m + 3)},
          e.root ∈ Cryptix.CertiWHIR.Qrom.dbMentionedDigests D →
            ∀ (a b : Cryptix.CertiAkita.BlindedHop.Weighted.EF),
              Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₁ k (Function.update D x (some u)) e a b =
                Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₁ k D e a b
-/
#guard_msgs (whitespace := lax) in
#check @test₁_eq

/--
info: @test₂_eq : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
        ∀ {k m : ℕ} {e : Cryptix.CertiWHIR.Qrom.InterSc1State m},
          e.entry.root ∈ Cryptix.CertiWHIR.Qrom.dbMentionedDigests D →
            ∀ (a b : Cryptix.CertiAkita.BlindedHop.Weighted.EF),
              Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₂ k (Function.update D x (some u)) e a b =
                Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₂ k D e a b
-/
#guard_msgs (whitespace := lax) in
#check @test₂_eq

/--
info: @test₃_eq : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
        ∀ {k m : ℕ} {e : Cryptix.CertiWHIR.Qrom.InterSc2State m},
          e.s1.entry.root ∈ Cryptix.CertiWHIR.Qrom.dbMentionedDigests D →
            ∀ (a b : Cryptix.CertiAkita.BlindedHop.Weighted.EF),
              Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₃ k (Function.update D x (some u)) e a b =
                Cryptix.CertiAkita.BlindedHop.Weighted.Inter.test₃ k D e a b
-/
#guard_msgs (whitespace := lax) in
#check @test₃_eq

/--
info: @ood_eq : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
        ∀ {k : ℕ} {b : ByteArray},
          (∀ (d : Cryptix.CertiFRI.P3.Digest64), Cryptix.CertiWHIR.Qrom.decodeDigest64 b = some d → u 0 ≠ d) →
            ∀ (y : Cryptix.CertiWHIR.Qrom.WhirQromY), ood k (Function.update D x (some u)) b y ↔ ood k D b y
-/
#guard_msgs (whitespace := lax) in
#check @ood_eq

/--
info: @inter_eq : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
        ∀ {k m : ℕ} {s : Cryptix.CertiWHIR.Qrom.InterOodValState m},
          s.s4.s3.s2.s1.entry.root ∈ Cryptix.CertiWHIR.Qrom.dbMentionedDigests D ∧
              s.s4.nextRoot ∈ Cryptix.CertiWHIR.Qrom.dbMentionedDigests D →
            ∀ (h : Cryptix.CertiAkita.BlindedHop.Weighted.Inter.leaves k < 64)
              (q : Cryptix.CertiAkita.BlindedHop.Weighted.Inter.count k + 60 ≤ 192),
              Cryptix.CertiAkita.BlindedHop.Weighted.Inter.queryAnswer h q
                  (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.badLeaves k (Function.update D x (some u)) s)
                  (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.shift k (Function.update D x (some u)) s) =
                Cryptix.CertiAkita.BlindedHop.Weighted.Inter.queryAnswer h q
                  (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.badLeaves k D s)
                  (Cryptix.CertiAkita.BlindedHop.Weighted.Inter.shift k D s)
-/
#guard_msgs (whitespace := lax) in
#check @inter_eq

/--
info: @final_eq : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
        ∀ {v : Cryptix.CertiWHIR.Qrom.FinalResStateGen Cryptix.CertiAkita.BlindedHop.Weighted.Inter.ctx},
          v.s3.s2.s1.entry.root ∈ Cryptix.CertiWHIR.Qrom.dbMentionedDigests D →
            Cryptix.CertiAkita.BlindedHop.Weighted.Inter.terminalBad (Function.update D x (some u)) v.s3 v.residual =
              Cryptix.CertiAkita.BlindedHop.Weighted.Inter.terminalBad D v.s3 v.residual
-/
#guard_msgs (whitespace := lax) in
#check @final_eq

/--
info: @tag_stable : ∀ {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed},
  Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Lawful seed →
    ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
      {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
      ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
        D x = none →
          u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
            ∀ (j k : ℕ) {st : Cryptix.CertiFRI.P3.Digest64} {b : ByteArray},
              u 0 ≠ st →
                (∀ (d : Cryptix.CertiFRI.P3.Digest64), Cryptix.CertiWHIR.Qrom.decodeDigest64 b = some d → u 0 ≠ d) →
                  ∀ (y : Cryptix.CertiWHIR.Qrom.WhirQromY),
                    tag seed k (Function.update D x (some u)) st b j y ↔ tag seed k D st b j y
-/
#guard_msgs (whitespace := lax) in
#check @tag_stable

/--
info: @powInter_stable : ∀ {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed},
  Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Lawful seed →
    ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
      {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
      ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
        D x = none →
          u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
            ∀ (k : ℕ) {st : Cryptix.CertiFRI.P3.Digest64},
              u 0 ≠ st →
                ∀ (y : Cryptix.CertiWHIR.Qrom.WhirQromY),
                  powInter seed k (Function.update D x (some u)) st y ↔ powInter seed k D st y
-/
#guard_msgs (whitespace := lax) in
#check @powInter_stable

/--
info: @powFinal_stable : ∀ {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed},
  Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Lawful seed →
    ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
      {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
      ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
        D x = none →
          u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
            ∀ {st : Cryptix.CertiFRI.P3.Digest64},
              u 0 ≠ st →
                ∀ (y : Cryptix.CertiWHIR.Qrom.WhirQromY),
                  powFinal seed (Function.update D x (some u)) st y ↔ powFinal seed D st y
-/
#guard_msgs (whitespace := lax) in
#check @powFinal_stable

/--
info: @work_stable : ∀ {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed},
  Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Lawful seed →
    ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
      {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
      ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
        D x = none →
          u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
            ∀ {st : Cryptix.CertiFRI.P3.Digest64},
              u 0 ≠ st →
                ∀ (y : Cryptix.CertiWHIR.Qrom.WhirQromY),
                  work seed (Function.update D x (some u)) st y ↔ work seed D st y
-/
#guard_msgs (whitespace := lax) in
#check @work_stable

/--
info: @stable : ∀ {seed : Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed},
  Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Lawful seed → Cryptix.CertiAkita.BlindedHop.Weighted.Stable (mark seed)
-/
#guard_msgs (whitespace := lax) in
#check @stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.absorb_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms absorb_source

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.work_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms work_source

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.classified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms classified

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.no_sc₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_sc₁

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.no_sc₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_sc₂

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.no_sc₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_sc₃

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.no_ood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_ood

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.no_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_pow

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.no_final' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_final

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.test₁_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms test₁_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.test₂_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms test₂_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.test₃_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms test₃_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.ood_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ood_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.inter_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inter_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.final_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms final_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.tag_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tag_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.powInter_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms powInter_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.powFinal_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms powFinal_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.work_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms work_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Later.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stable
