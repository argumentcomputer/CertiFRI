import CryptixProofs.CertiAkita.WeightedEntryStable

/-!
# Locks for the weighted round-entry readers

The supplied initial reader must recover roots mentioned by the database
and be stable under the enlarged WHIR reference set. These assumptions
are recorded in the reader law.
-/

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiAkita.BlindedHop Cryptix.CertiAkita.BlindedHop.Weighted
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Seed : Type :=
Table → Digest64 → Option (RoundEntryState 20)
-/
#guard_msgs (whitespace := lax) in
#print Entry.Seed

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Steady : {α : Type} → (Table → Digest64 → Option α) → Prop :=
fun {α} f =>
  ∀ (D : Table) (x : WhirQromX) (u : WhirQromY) (s : Digest64),
    ¬DbHasCollision whirObs D → D x = none → u 0 ∉ touched D → u 0 ≠ s → f (Function.update D x (some u)) s = f D s
-/
#guard_msgs (whitespace := lax) in
#print Entry.Steady

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Entry.Lawful : Entry.Seed → Prop :=
fun seed =>
  (∀ (D : Table) (st : Digest64) (e : RoundEntryState 20), seed D st = some e → e.root ∈ dbMentionedDigests D) ∧
    Entry.Steady seed
-/
#guard_msgs (whitespace := lax) in
#print Entry.Lawful

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Entry.read : Entry.Seed →
  (k : ℕ) → Table → Digest64 → Option (RoundEntryState (Inter.ctx.mAt k)) :=
fun seed x x_1 x_2 =>
  Nat.brecOn (motive := fun x => Table → Digest64 → Option (RoundEntryState (Inter.ctx.mAt x))) x (Entry.read._f seed)
    x_1 x_2
-/
#guard_msgs (whitespace := lax) in
#print Entry.read

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound : Entry.Seed →
  (k : ℕ) → Table → Digest64 → Option (RoundEntryState (Inter.ctx.mAt (k + 1) + 3)) :=
fun seed k D s => if h : k < Inter.ctx.numRounds then Option.map (castRoundEntry ⋯) (Entry.read seed k D s) else none
-/
#guard_msgs (whitespace := lax) in
#print Entry.atRound

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Entry.beforeTerminal : Entry.Seed →
  Table → Digest64 → Option (InterSc3State 8) :=
fun seed => dbInterSc3 (Entry.atRound seed 4) 26
-/
#guard_msgs (whitespace := lax) in
#print Entry.beforeTerminal

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Entry.residual : Entry.FinalReader →
  Table → Digest64 → Option (FinalResStateGen Inter.ctx) :=
fun prior D s =>
  (dbAbsorbInfo D s).bind fun info =>
    if (info.1 == 30) = true then
      (decodeDigest64 info.2.2.1).bind fun d =>
        (prior D info.2.1).bind fun u =>
          Option.map (fun coeffs => { s3 := u, residual := coeffs }) (dbPreimageRes D 256 d)
    else none
-/
#guard_msgs (whitespace := lax) in
#print Entry.residual

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Entry.finalRes : Entry.Seed →
  Table → Digest64 → Option (FinalResStateGen Inter.ctx) :=
fun seed => Entry.residual (Entry.beforeTerminal seed)
-/
#guard_msgs (whitespace := lax) in
#print Entry.finalRes

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Entry.terminal : Entry.Seed → Terminal.Seed :=
fun seed => Terminal.fromFinal (Entry.beforeTerminal seed)
-/
#guard_msgs (whitespace := lax) in
#print Entry.terminal

/--
info: Entry.read_one : ∀ (seed : Entry.Seed) (D : Table) (st : Digest64), Entry.read seed 1 D st = seed D st
-/
#guard_msgs (whitespace := lax) in
#check @Entry.read_one

/--
info: Entry.read_succ : ∀ (seed : Entry.Seed) {k : ℕ},
  1 ≤ k →
    k < 5 →
      ∀ (D : Table) (s : Digest64),
        Entry.read seed (k + 1) D s = dbInterNextEntryGen Inter.ctx k (Entry.atRound seed k) (6 * k + 2).toUInt64 D s
-/
#guard_msgs (whitespace := lax) in
#check @Entry.read_succ

/--
info: Entry.atRound_eq : ∀ (seed : Entry.Seed) {k : ℕ} {D : Table} {st : Digest64} {e : RoundEntryState (Inter.ctx.mAt k)}
  (hk : k < Inter.ctx.numRounds),
  Entry.read seed k D st = some e → Entry.atRound seed k D st = some (castRoundEntry ⋯ e)
-/
#guard_msgs (whitespace := lax) in
#check @Entry.atRound_eq

/--
info: @Entry.sc1_stable : ∀ {m : ℕ} {f : Table → Digest64 → Option (RoundEntryState (m + 3))},
  Entry.Steady f → ∀ (r : UInt64), Entry.Steady (dbInterSc1 f r)
-/
#guard_msgs (whitespace := lax) in
#check @Entry.sc1_stable

/--
info: @Entry.sc2_stable : ∀ {m : ℕ} {f : Table → Digest64 → Option (RoundEntryState (m + 3))},
  Entry.Steady f → ∀ (r : UInt64), Entry.Steady (dbInterSc2 f r)
-/
#guard_msgs (whitespace := lax) in
#check @Entry.sc2_stable

/--
info: @Entry.sc3_stable : ∀ {m : ℕ} {f : Table → Digest64 → Option (RoundEntryState (m + 3))},
  Entry.Steady f → ∀ (r : UInt64), Entry.Steady (dbInterSc3 f r)
-/
#guard_msgs (whitespace := lax) in
#check @Entry.sc3_stable

/--
info: @Entry.oodPt_stable : ∀ {m : ℕ} {f : Table → Digest64 → Option (RoundEntryState (m + 3))},
  Entry.Steady f → ∀ (r : UInt64), Entry.Steady (dbInterOodPt f r)
-/
#guard_msgs (whitespace := lax) in
#check @Entry.oodPt_stable

/--
info: @Entry.oodVal_stable : ∀ {m : ℕ} {f : Table → Digest64 → Option (RoundEntryState (m + 3))},
  Entry.Steady f → ∀ (r : UInt64), Entry.Steady (dbInterOodVal f r)
-/
#guard_msgs (whitespace := lax) in
#check @Entry.oodVal_stable

/--
info: Entry.read_mem : ∀ (seed : Entry.Seed),
  Entry.Lawful seed →
    ∀ (k : ℕ) (D : Table) (st : Digest64) (e : RoundEntryState (Inter.ctx.mAt k)),
      Entry.read seed k D st = some e → e.root ∈ dbMentionedDigests D
-/
#guard_msgs (whitespace := lax) in
#check @Entry.read_mem

/--
info: Entry.atRound_mem : ∀ (seed : Entry.Seed),
  Entry.Lawful seed →
    ∀ (k : ℕ) (D : Table) (st : Digest64) (e : RoundEntryState (Inter.ctx.mAt (k + 1) + 3)),
      Entry.atRound seed k D st = some e → e.root ∈ dbMentionedDigests D
-/
#guard_msgs (whitespace := lax) in
#check @Entry.atRound_mem

/--
info: Entry.read_stable : ∀ (seed : Entry.Seed), Entry.Lawful seed → ∀ (k : ℕ), Entry.Steady (Entry.read seed k)
-/
#guard_msgs (whitespace := lax) in
#check @Entry.read_stable

/--
info: Entry.atRound_stable : ∀ (seed : Entry.Seed), Entry.Lawful seed → ∀ (k : ℕ), Entry.Steady (Entry.atRound seed k)
-/
#guard_msgs (whitespace := lax) in
#check @Entry.atRound_stable

/--
info: Entry.beforeTerminal_stable : ∀ (seed : Entry.Seed), Entry.Lawful seed → Entry.Steady (Entry.beforeTerminal seed)
-/
#guard_msgs (whitespace := lax) in
#check @Entry.beforeTerminal_stable

/--
info: @Entry.finalRes_eq : ∀ {D : Table} {s prev d : Digest64} {y : WhirQromY} {u : InterSc3State 8} {coeffs : Array EF}
  (seed : Entry.Seed),
  dbAbsorbInfo D s = some (30, prev, digest64Bytes d, y) →
    Entry.beforeTerminal seed D prev = some u →
      dbPreimageRes D 256 d = some coeffs → Entry.finalRes seed D s = some { s3 := u, residual := coeffs }
-/
#guard_msgs (whitespace := lax) in
#check @Entry.finalRes_eq

/--
info: Entry.finalRes_mem : ∀ (seed : Entry.Seed),
  Entry.Lawful seed →
    ∀ {D : Table} {st : Digest64} {v : FinalResStateGen Inter.ctx},
      Entry.finalRes seed D st = some v → v.s3.s2.s1.entry.root ∈ dbMentionedDigests D
-/
#guard_msgs (whitespace := lax) in
#check @Entry.finalRes_mem

/--
info: Entry.finalRes_stable : ∀ (seed : Entry.Seed), Entry.Lawful seed → Entry.Steady (Entry.finalRes seed)
-/
#guard_msgs (whitespace := lax) in
#check @Entry.finalRes_stable

/--
info: Entry.terminal_eq : ∀ (seed : Entry.Seed) {D : Table} {st prev d : Digest64} {y : WhirQromY}
  {r : FinalResStateGen Inter.ctx},
  dbAbsorbInfo D st = some (31, prev, digest64Bytes d, y) →
    Entry.finalRes seed D prev = some r →
      Entry.terminal seed D st =
        some { wt := r.s3.wt3, poly := polyTable 8 (polyOfArrayExt5 r.residual), claim := r.s3.claim3 }
-/
#guard_msgs (whitespace := lax) in
#check @Entry.terminal_eq

/--
info: Entry.terminal_of_keys : ∀ (seed : Entry.Seed) {D : Table} {point targets : Array EF} {em : ExtraMaskOpening}
  {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  {f : M22 D point targets em c t claim root ρ γ β ξ oods} {s : InterSc3State 8} (k : Keys f),
  ¬DbHasCollision whirObs D →
    Entry.beforeTerminal seed D f.rdFin.t1.state = some s →
      Entry.terminal seed D f.rdFin.t5.state =
        some { wt := s.wt3, poly := polyTable 8 (polyOfArrayExt5 f.rdFin.residual), claim := s.claim3 }
-/
#guard_msgs (whitespace := lax) in
#check @Entry.terminal_of_keys

/--
info: Entry.terminal_stable : ∀ (seed : Entry.Seed), Entry.Lawful seed → Entry.Steady (Entry.terminal seed)
-/
#guard_msgs (whitespace := lax) in
#check @Entry.terminal_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.read_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.read_one

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.read_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.read_succ

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.atRound_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.sc1_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.sc1_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.sc2_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.sc2_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.sc3_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.sc3_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.oodPt_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.oodPt_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.oodVal_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.oodVal_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.read_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.read_mem

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.atRound_mem

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.read_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.read_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.atRound_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.atRound_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.beforeTerminal_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.beforeTerminal_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.finalRes_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.finalRes_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.finalRes_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.finalRes_mem

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.finalRes_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.finalRes_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.terminal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.terminal_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.terminal_of_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.terminal_of_keys

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Entry.terminal_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Entry.terminal_stable
