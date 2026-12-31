import CryptixProofs.CertiAkita.WeightedTerminalBound
import CryptixProofs.CertiAkita.WeightedEntryAudit

/-!
# Weighted M22 terminal proof and query bounds

These statements cover the eight tail messages and the recorded
weighted terminal entry. The prior WHIR rounds must supply the
folded weight and incoming claim on the same execution.
-/

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiAkita.BlindedHop Cryptix.CertiAkita.BlindedHop.Weighted
  Cryptix.CertiAkita.BlindedHop.Weighted.Execution

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.Seed : Type :=
Table → Digest64 → Option (TermScState 8)
-/
#guard_msgs (whitespace := lax) in
#print Terminal.Seed

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.Correct : {m : ℕ} → TermScState m → Prop :=
fun {m} s => s.claim = whirClaimSum s.wt s.poly
-/
#guard_msgs (whitespace := lax) in
#print Terminal.Correct

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.Bad : {m : ℕ} → TermScState (m + 1) → EF → EF → WhirQromY → Prop :=
fun {m} s a b y =>
  match xofScanExt5 (wordsOf y) 0 with
  | none => True
  | some (fst, α) =>
    scStepBad {0} (fun x => s.poly) s.wt s.claim (GoldilocksExt5.toModel a) (GoldilocksExt5.toModel b) α.toModel
-/
#guard_msgs (whitespace := lax) in
#print Terminal.Bad

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.before : (j : Fin 8) →
  TermScState (8 - ↑j) → TermScState (8 - (↑j + 1) + 1) :=
fun j s => castTermScState ⋯ s
-/
#guard_msgs (whitespace := lax) in
#print Terminal.before

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.read : Terminal.Seed →
  Table → (j : ℕ) → Digest64 → Option (TermScState (8 - j)) :=
fun start D x x_1 =>
  Nat.brecOn (motive := fun x => Digest64 → Option (TermScState (8 - x))) x (Terminal.read._f start D) x_1
-/
#guard_msgs (whitespace := lax) in
#print Terminal.read

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.round : Fin 8 → UInt64 :=
fun j => 31 + (↑j + 1).toUInt64
-/
#guard_msgs (whitespace := lax) in
#print Terminal.round

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.decodeKey : WhirQromX → Option (Fin 8 × Digest64 × ByteArray) :=
fun x => do
  let __x ← absorbKeyInfoOfOpt (some x)
  match __x with
    | (r, s, b) => if h : 32 ≤ r.toNat ∧ r.toNat < 40 then some (⟨r.toNat - 32, ⋯⟩, s, b) else none
-/
#guard_msgs (whitespace := lax) in
#print Terminal.decodeKey

/--
info: structure Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.Target : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.Target.j : Fin 8
  Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.Target.prior : TermScState (8 - ↑self.j)
  Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.Target.a : EF
  Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.Target.b : EF
constructor:
  Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.Target.mk (j : Fin 8) (prior : TermScState (8 - ↑j)) (a b : EF) :
    Terminal.Target
-/
#guard_msgs (whitespace := lax) in
#print Terminal.Target

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.target : Terminal.Seed →
  Table → WhirQromX → Option Terminal.Target :=
fun start D x => do
  let __x ← Terminal.decodeKey x
  match __x with
    | (j, st, bytes) => do
      let s ← Terminal.read start D (↑j) st
      let __x ← Steps.message D bytes
      match __x with
        | (a, b) => pure { j := j, prior := s, a := a, b := b }
-/
#guard_msgs (whitespace := lax) in
#print Terminal.target

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.mark : Terminal.Seed → Test :=
fun start D x y => ∃ t, Terminal.target start D x = some t ∧ Terminal.Bad (Terminal.before t.j t.prior) t.a t.b y
-/
#guard_msgs (whitespace := lax) in
#print Terminal.mark

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.entry : {D : Table} →
  {point targets : Array EF} →
    {em : ExtraMaskOpening} →
      {c : TwoCursor} →
        {t : V7Challenger} →
          {claim : EF} →
            {root : Digest64} →
              {ρ γ β ξ : EF} →
                {oods : Array (EF × EF)} →
                  M22 D point targets em c t claim root ρ γ β ξ oods → Terminal.Weight → TermScState 8 :=
fun {D} {point targets} {em} {c} {t} {claim} {root} {ρ γ β ξ} {oods} f w =>
  { wt := w, poly := polyTable 8 (polyOfArrayExt5 f.rdFin.residual), claim := f.rdFin.claimOut.toModel }
-/
#guard_msgs (whitespace := lax) in
#print Terminal.entry

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.Hit : {D : Table} →
  {point targets : Array EF} →
    {em : ExtraMaskOpening} →
      {c : TwoCursor} →
        {t : V7Challenger} →
          {claim : EF} →
            {root : Digest64} →
              {ρ γ β ξ : EF} →
                {oods : Array (EF × EF)} →
                  {f : M22 D point targets em c t claim root ρ γ β ξ oods} → Terminal.Seed → TerminalKeys f → Prop :=
fun {D} {point targets} {em} {c} {t} {claim} {root} {ρ γ β ξ} {oods} {f} start k =>
  ∃ j m y,
    D (scHashKey (k.c0s j) (k.c2s j)) = some m ∧
      D (absorb1Key (Terminal.round j) (k.chsSc j.castSucc).state (m 0)) = some y ∧
        Terminal.mark start D (absorb1Key (Terminal.round j) (k.chsSc j.castSucc).state (m 0)) y
-/
#guard_msgs (whitespace := lax) in
#print Terminal.Hit

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.fromFinal : Entry.FinalReader → Terminal.Seed :=
fun source D s =>
  (dbAbsorbInfo D s).bind fun info =>
    if (info.1 == 31) = true then
      Option.map (fun r => { wt := r.s3.wt3, poly := polyTable 8 (polyOfArrayExt5 r.residual), claim := r.s3.claim3 })
        (Entry.residual source D info.2.1)
    else none
-/
#guard_msgs (whitespace := lax) in
#print Terminal.fromFinal

/--
info: Terminal.scan_rate : FractionLE (fun y => xofScanExt5 (wordsOf y) 0 = none) (5 / 2 ^ 384)
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.scan_rate

/--
info: @Terminal.raw_rate : ∀ {m : ℕ} (s : TermScState (m + 1)) (a b : EF),
  FractionLE (Terminal.Bad s a b) (2 / ↑(Fintype.card Fp5Model) + 5 / 2 ^ 384)
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.raw_rate

/--
info: @Terminal.rate : ∀ {m : ℕ} (s : TermScState (m + 1)) (a b : EF), FractionLE (Terminal.Bad s a b) (1 / 2 ^ 318)
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.rate

/--
info: Terminal.rounds : (∀ (j : Fin 8), Terminal.round j = (32 + ↑j).toUInt64) ∧
  (∀ (j : Fin 8), Terminal.round j = 31 + (↑j).toUInt64 + 1) ∧
    ∀ (j : Fin 8), isWhirAbsSqzRoundFor 5 (Terminal.round j) = true
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.rounds

/--
info: Terminal.decode_key : ∀ (j : Fin 8) (s d : Digest64),
  Terminal.decodeKey (absorb1Key (Terminal.round j) s d) = some (j, s, digest64Bytes d)
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.decode_key

/--
info: @Terminal.step_back : ∀ {m : ℕ} {s : TermScState (m + 1)} {a b α : EF} {y : WhirQromY} {O : WhirHashOracle}
  {t u : V7Challenger},
  XofStreamAligned O (wordsOf y) (chFlushWith O t) 0 →
    sampleChallengeExt5With O t = some (u, α) →
      ¬Terminal.Bad s a b y →
        (∃ n, xofScanExt5 (wordsOf y) 0 = some (n, α)) ∧ (Terminal.Correct (termScStepOpt s a b α) → Terminal.Correct s)
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.step_back

/--
info: Terminal.mark_rate : ∀ (start : Terminal.Seed) (D : Table) (x : WhirQromX),
  FractionLE (Terminal.mark start D x) (1 / 2 ^ 318)
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.mark_rate

/--
info: @Terminal.target_read : ∀ {start : Terminal.Seed} {D : Table} {a b : EF} {j : Fin 8} {v : TermScState (8 - ↑j)}
  {s : Digest64} {m : WhirQromY},
  ¬DbHasCollision whirObs D →
    Terminal.read start D (↑j) s = some v →
      D (scHashKey a b) = some m →
        Terminal.target start D (absorb1Key (Terminal.round j) s (m 0)) = some { j := j, prior := v, a := a, b := b }
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.target_read

/--
info: @Terminal.read_next : ∀ {start : Terminal.Seed} {D : Table} {a b α : EF} {j : Fin 8} {v : TermScState (8 - ↑j)}
  {s : Digest64} {m y : WhirQromY},
  ¬DbHasCollision whirObs D →
    Terminal.read start D (↑j) s = some v →
      D (scHashKey a b) = some m →
        D (absorb1Key (Terminal.round j) s (m 0)) = some y →
          ∀ {n : ℕ},
            xofScanExt5 (wordsOf y) 0 = some (n, α) →
              Terminal.read start D (↑j + 1) (y 0) = some (termScStepOpt (Terminal.before j v) a b α)
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.read_next

/--
info: @Terminal.aligned : ∀ {D : Table} {a b : EF} {j : Fin 8} {m y : WhirQromY} {t : V7Challenger},
  ¬DbHasCollision whirObs D →
    ChMeta t (31 + (↑j).toUInt64) t.state ByteArray.empty →
      D (scHashKey a b) = some m →
        D (absorb1Key (Terminal.round j) t.state (m 0)) = some y →
          have O := whirOracleOfDbFor 5 D;
          XofStreamAligned O (wordsOf y)
            (chFlushWith O (observeTaggedWith O t Blake2bDomain.whirSumcheck (encodeSumcheckRound a b))) 0
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.aligned

/--
info: Terminal.eval_next : ∀ (tail : Array EF) (j : Fin 8) (v : TermScState (8 - ↑j)) (a b : EF),
  have step := termScStepOpt (Terminal.before j v) a b tail[↑j]!;
  Multilinear.mleEval step.wt (Terminal.suffix tail j.succ) =
      Multilinear.mleEval v.wt (Terminal.suffix tail j.castSucc) ∧
    Multilinear.mleEval step.poly (Terminal.suffix tail j.succ) =
      Multilinear.mleEval v.poly (Terminal.suffix tail j.castSucc)
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.eval_next

/--
info: @Terminal.peel : ∀ {D : Table} {point targets : Array EF} {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger}
  {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  {f : M22 D point targets em c t claim root ρ γ β ξ oods} {start : Terminal.Seed} (k : Keys f),
  ¬DbHasCollision whirObs D →
    ∀ {w : Terminal.Weight},
      start D f.rdFin.t5.state = some (Terminal.entry f w) →
        f.td.claimFin.toModel =
            Multilinear.mleEval w (Qrom.arrayToFinExt5 8 f.td.tail) *
              Multilinear.mleEval (polyTable 8 (polyOfArrayExt5 f.rdFin.residual)) (Qrom.arrayToFinExt5 8 f.td.tail) →
          f.rdFin.claimOut.toModel = whirClaimSum w (polyTable 8 (polyOfArrayExt5 f.rdFin.residual)) ∨
            Terminal.Hit start k.kTerm
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.peel

/--
info: @Terminal.weighted_peel : ∀ {D : Table} {point targets : Array EF} {em : ExtraMaskOpening} {c : TwoCursor}
  {t : V7Challenger} {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  {f : M22 D point targets em c t claim root ρ γ β ξ oods} {start : Terminal.Seed} (k : Keys f),
  ¬DbHasCollision whirObs D →
    ∀ {w : Terminal.Weight},
      start D f.rdFin.t5.state = some (Terminal.entry f w) →
        point.size = 22 →
          oods.size = 2 →
            Multilinear.mleEval w (Qrom.arrayToFinExt5 8 f.td.tail) =
                Multilinear.mleEval (weight point em β ξ oods) (Qrom.arrayToFinExt5 23 (fullPoint f)) +
                  ∑ i, gluedValue (fullPoint f) f.gluedMid[↑i] →
              f.rdFin.claimOut.toModel = whirClaimSum w (polyTable 8 (polyOfArrayExt5 f.rdFin.residual)) ∨
                Terminal.Hit start k.kTerm
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.weighted_peel

/--
info: @Terminal.fromFinal_eq : ∀ {D : Table} {st prev d : Digest64} {y : WhirQromY} {r : FinalResStateGen Inter.ctx}
  {source : Entry.FinalReader},
  dbAbsorbInfo D st = some (31, prev, digest64Bytes d, y) →
    Entry.residual source D prev = some r →
      Terminal.fromFinal source D st =
        some { wt := r.s3.wt3, poly := polyTable 8 (polyOfArrayExt5 r.residual), claim := r.s3.claim3 }
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.fromFinal_eq

/--
info: @Terminal.fromFinal_of_keys : ∀ {D : Table} {point targets : Array EF} {em : ExtraMaskOpening} {c : TwoCursor}
  {t : V7Challenger} {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  {f : M22 D point targets em c t claim root ρ γ β ξ oods} {s : InterSc3State 8} {source : Entry.FinalReader}
  (k : Keys f),
  ¬DbHasCollision whirObs D →
    source D f.rdFin.t1.state = some s →
      Terminal.fromFinal source D f.rdFin.t5.state =
        some { wt := s.wt3, poly := polyTable 8 (polyOfArrayExt5 f.rdFin.residual), claim := s.claim3 }
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.fromFinal_of_keys

/--
info: @Terminal.final_peel : ∀ {D : Table} {point targets : Array EF} {em : ExtraMaskOpening} {c : TwoCursor}
  {t : V7Challenger} {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  {f : M22 D point targets em c t claim root ρ γ β ξ oods} {s : InterSc3State 8} {source : Entry.FinalReader}
  (k : Keys f),
  ¬DbHasCollision whirObs D →
    source D f.rdFin.t1.state = some s →
      s.claim3 = f.rdFin.claimOut.toModel →
        s.wt3 = Query.terminalWeight f →
          point.size = 22 →
            oods.size = 2 →
              s.claim3 = whirClaimSum s.wt3 (polyTable 8 (polyOfArrayExt5 f.rdFin.residual)) ∨
                Terminal.Hit (Terminal.fromFinal source) k.kTerm
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.final_peel

/--
info: @Terminal.classify : ∀ {start : Terminal.Seed} {D : Table} {x : WhirQromX} {y : WhirQromY},
  Terminal.mark start D x y → ∃ r s b, absorbKeyInfoOfOpt (some x) = some (r, s, b) ∧ 32 ≤ r.toNat ∧ r.toNat < 40
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.classify

/--
info: Terminal.rate259 : ∀ (start : Terminal.Seed) (D : Table) (x : WhirQromX),
  FractionLE (Terminal.mark start D x) (3 / 4 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.rate259

/--
info: @Terminal.Hit.stored : ∀ {start : Terminal.Seed} {D : Table} {point targets : Array EF} {em : ExtraMaskOpening}
  {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  {f : M22 D point targets em c t claim root ρ γ β ξ oods} {k : TerminalKeys f},
  Terminal.Hit start k → ∃ x y, D x = some y ∧ Terminal.mark start D x y
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.Hit.stored

/--
info: @Terminal.read_stable : ∀ {start : Terminal.Seed},
  Entry.Steady start → ∀ (j : ℕ), Entry.Steady fun x1 x2 => Terminal.read start x1 j x2
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.read_stable

/--
info: @Terminal.target_stable : ∀ {start : Terminal.Seed} {D : Table} {x : WhirQromX},
  Entry.Steady start →
    ∀ {u : WhirQromY} {key : WhirQromX},
      ¬DbHasCollision whirObs D →
        D x = none →
          u 0 ∉ touched D →
            u 0 ∉ keyRefDigests key →
              Terminal.target start (Function.update D x (some u)) key = Terminal.target start D key
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.target_stable

/--
info: @Terminal.stable : ∀ {start : Terminal.Seed}, Entry.Steady start → Stable (Terminal.mark start)
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.stable

/--
info: Terminal.stable_terminal : ∀ (seed : Entry.Seed), Entry.Lawful seed → Stable (Terminal.mark (Entry.terminal seed))
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.stable_terminal

/--
info: Terminal.terminal_budget : ∀ N ≤ 2 ^ 128,
  65 / 64 * 8 * ↑N ^ 2 * (1 / 2 ^ 318) + 65 * 180 * ↑N ^ 3 / ↑(Fintype.card Digest64) ≤ (↑N / 2 ^ 128) ^ 2 / 2 ^ 58
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.terminal_budget

/--
info: @Terminal.database_bound : ∀ {W : Type u_1} [inst : Fintype W] (seed : Entry.Seed),
  Entry.Lawful seed →
    ∀ (comp : Adv W → WhirComp Unit) {advU : ℕ → QState (Adv W) → QState (Adv W)}
      (hAdvU : ∀ (k : ℕ), IsUnitary (advU k)) {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀) (Q Nv : ℕ),
      Q + Nv ≤ 2 ^ 128 →
        measProb (fun s => Trouble (Terminal.mark (Entry.terminal seed)) s.2) (experiment comp hAdvU hψ Q Nv) ≤
          (↑(Q + Nv) / 2 ^ 128) ^ 2 / 2 ^ 58
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.database_bound

/--
info: @Terminal.database_bound_64 : ∀ {W : Type u_1} [inst : Fintype W] (seed : Entry.Seed),
  Entry.Lawful seed →
    ∀ (comp : Adv W → WhirComp Unit) {advU : ℕ → QState (Adv W) → QState (Adv W)}
      (hAdvU : ∀ (k : ℕ), IsUnitary (advU k)) {ψ₀ : QState (Adv W)} (hψ : IsUnitState ψ₀) (Q Nv : ℕ),
      Q + Nv ≤ 2 ^ 64 →
        measProb (fun s => Trouble (Terminal.mark (Entry.terminal seed)) s.2) (experiment comp hAdvU hψ Q Nv) ≤
          1 / 2 ^ 186
-/
#guard_msgs (whitespace := lax) in
#check @Terminal.database_bound_64

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.scan_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.scan_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.raw_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.raw_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.rounds' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.rounds

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.decode_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.decode_key

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.step_back' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.step_back

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.mark_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.mark_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.target_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.target_read

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.read_next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.read_next

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.aligned

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.eval_next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.eval_next

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.peel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.peel

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.weighted_peel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.weighted_peel

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.fromFinal_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.fromFinal_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.fromFinal_of_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.fromFinal_of_keys

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.final_peel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.final_peel

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.classify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.classify

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.rate259' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.rate259

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.Hit.stored' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.Hit.stored

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.read_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.read_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.target_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.target_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.stable_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.stable_terminal

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.terminal_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.terminal_budget

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.database_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.database_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Terminal.database_bound_64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.database_bound_64
