import CryptixProofs.CertiAkita.ShellAdvantageAccepted

/-!
# Acceptance-calibrated extraction audit

Pin the measured threshold calculation, the independent refresh
experiment, its conditioned joint law, and both quantitative conclusions.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.Shallow
open Cryptix.CertiAkita.Shallow.ShellJoint
open Cryptix.CertiAkita.Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.inverseBudget : ℝ → ℕ :=
fun a => ⌈a⁻¹⌉₊
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.inverseBudget

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.cutoff : ℕ → ℝ :=
fun D => 1 / ↑D
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.cutoff

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.measuredScale : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun d t k Q => 4 * d * t * k * (2 * Q + 1) ^ 2
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.measuredScale

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.measuredRounds : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun d t k Q => 2 * k * ShellAdvantage.measuredScale d t k Q ^ 3
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.measuredRounds

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.measuredGap : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → Finset (Site p) → ℕ → ℝ :=
fun {p} {B W} [Fintype W] F S k => F.success - ↑S.card * ↑k * ShellTicket.factor F.Q * ShellTicket.rate
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.measuredGap

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.source : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) → (S : Finset (Site p)) → ((j : ↥S) → ShellJoint.Layout (F.rows ↑j)) → ℕ → ℝ :=
fun {p} {B W} [Fintype W] F S L R => Cryptix.CertiFRI.Oracle.Program.avg fun j => F.indexed.sourceMass (↑j) (L j) R
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.source

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.bad : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) → (S : Finset (Site p)) → ((j : ↥S) → ShellJoint.Layout (F.rows ↑j)) → ℕ → ℝ :=
fun {p} {B W} [Fintype W] F S L R => Cryptix.CertiFRI.Oracle.Program.avg fun j => F.indexed.badMass (↑j) (L j) R
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.bad

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.matrix : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) → (S : Finset (Site p)) → ((j : ↥S) → ShellJoint.Layout (F.rows ↑j)) → ℕ → ℝ :=
fun {p} {B W} [Fintype W] F S L R => Cryptix.CertiFRI.Oracle.Program.avg fun j => F.indexed.witnessMass (↑j) (L j) R
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.matrix

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.finalState : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] → Family p B W → ShellTicket.Table p → Cryptix.CertiFRI.Qrom.QState (Lane p × Digest64 × W) :=
fun {p} {B W} [Fintype W] F H => F.prover.step F.Q (Qrom.Reprogram.before F.prover Qrom.xor H F.Q)
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.finalState

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.anchor : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → Site p → ShellTicket.Table p → ShellAdvantage.Packet p W → ℝ :=
fun {p} {B W} [Fintype W] F v H w =>
  ‖Cryptix.CertiFRI.Qrom.proj (fun t => F.indexed.event v t.2.2 H) (ShellAdvantage.finalState F H) w‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.anchor

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.lane : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → (F : Family p B W) → (v : Site p) → Fin (F.rows v).m → Lane p :=
fun {p} {B W} [Fintype W] F v i => F.indexed.target v i
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.lane

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.switch : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) → (v : Site p) → ShellTicket.Table p → Fin (F.rows v).m → Digest64 → Lane p → Digest64 :=
fun {p} {B W} [Fintype W] F v H i d => Function.update H (ShellAdvantage.lane F v i) d
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.switch

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.kept : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) → (v : Site p) → ShellTicket.Table p → Fin (F.rows v).m → ShellAdvantage.Draw p W → ℝ :=
fun {p} {B W} [Fintype W] F v H i z =>
  if slot (atSite p v) (H (ShellAdvantage.lane F v i)) = slot (atSite p v) z.1 then 0
  else ShellAdvantage.anchor F v (ShellAdvantage.switch F v H i z.1) z.2 / ↑(Fintype.card Digest64)
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.kept

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.chance : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → (F : Family p B W) → (v : Site p) → ShellTicket.Table p → Fin (F.rows v).m → ℝ :=
fun {p} {B W} [Fintype W] F v H i => ∑ z, ShellAdvantage.kept F v H i z
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.chance

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.first : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) → (v : Site p) → ShellTicket.Table p → Fin (F.rows v).m → ShellAdvantage.Draw p W → ℕ → ℝ :=
fun {p} {B W} [Fintype W] F v H i z x => Nat.brecOn x (ShellAdvantage.first._f F v H i z)
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.first

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.mass : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) →
        (v : Site p) → ShellTicket.Table p → ℕ → ShellAdvantage.Packet p W → ShellAdvantage.Neighbors F v → ℝ :=
fun {p} {B W} [Fintype W] F v H R w z => ShellAdvantage.anchor F v H w * ∏ j, ShellAdvantage.first F v H j (z j) R
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.mass

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.obtained : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → Site p → ShellTicket.Table p → ℕ → ℝ :=
fun {p} {B W} [Fintype W] F v H R => ∑ w, ∑ z, ShellAdvantage.mass F v H R w z
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.obtained

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.probability : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → Site p → ℕ → ℝ :=
fun {p} {B W} [Fintype W] F v R => Cryptix.CertiFRI.Oracle.Program.avg fun G => ShellAdvantage.obtained F v G R
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.probability

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.log : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) →
        (v : Site p) →
          ShellTicket.Table p → ShellAdvantage.Packet p W → ShellAdvantage.Neighbors F v → F.indexed.Log v :=
fun {p} {B W} [Fintype W] F v H w z i =>
  (none, H (ShellAdvantage.lane F v i), (z i).1, ShellAdvantage.reply F v w, ShellAdvantage.reply F v (z i).2)
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.log

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.score : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] → (F : Family p B W) → (v : Site p) → ℕ → (ShellTicket.Table p → F.indexed.Log v → Bool) → ℝ :=
fun {p} {B W} [Fintype W] F v R test =>
  Cryptix.CertiFRI.Oracle.Program.avg fun G =>
    ∑ w, ∑ z, ShellAdvantage.mass F v G R w z * flag (test G (ShellAdvantage.log F v G w z))
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.score

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.opened : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → (F : Family p B W) → (v : Site p) → ℕ → ShellJoint.Layout (F.rows v) → ℝ :=
fun {p} {B W} [Fintype W] F v R L =>
  ShellAdvantage.score F v R fun G a =>
    (Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p G) (F.indexed.process v L a)).1.isSome
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.opened

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.invalid : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → (F : Family p B W) → (v : Site p) → ℕ → ShellJoint.Layout (F.rows v) → ℝ :=
fun {p} {B W} [Fintype W] F v R L =>
  ShellAdvantage.score F v R fun G a =>
    (Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p G) (F.indexed.process v L a)).2.1.isSome
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.invalid

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.conflict : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → (F : Family p B W) → (v : Site p) → ℕ → ShellJoint.Layout (F.rows v) → ℝ :=
fun {p} {B W} [Fintype W] F v R L =>
  ShellAdvantage.score F v R fun G a =>
    (Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p G) (F.indexed.process v L a)).2.2.isSome
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.conflict

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.reroute : {p : Plan} →
  {α : Type} → ShellCost.Change p → ScalarProgram p α → ScalarProgram p α :=
fun {p} {α} c x => Cryptix.CertiFRI.Oracle.OracleComp.brecOn x (ShellAdvantage.reroute._f c)
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.reroute

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.observe : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] → Family p B W → ShellCost.Change p → ShellAdvantage.Packet p W → ShellCost.Script p W W :=
fun {p} {B W} [Fintype W] F c w =>
  (ShellCost.Script.gates (ShellCost.Circuit.steps (ShellCost.gate F.prover) c 0 F.Q)).seq
    (ShellCost.Script.select fun x => x = w)
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.observe

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.passes : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      Family p B W → ShellTicket.Table p → ShellCost.Change p → ShellAdvantage.Packet p W → Site p → Prop :=
fun {p} {B W} [Fintype W] F H c w v =>
  F.parent (F.packet w.2.2) = v ∧
    Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p H)
        (ShellAdvantage.reroute c (F.ordinary (F.packet w.2.2))) =
      true
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.passes

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.calls : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] → Family p B W → ShellTicket.Table p → ShellCost.Change p → ShellAdvantage.Packet p W → ℕ :=
fun {p} {B W} [Fintype W] F H c w =>
  (ShellAdvantage.observe F c w).calls +
    (OracleReplay.trace (ShellTicket.keys p H) (ShellAdvantage.reroute c (F.ordinary (F.packet w.2.2)))).length
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.calls

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.cached : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] → (F : Family p B W) → (v : Site p) → ScalarProgram p (Fin (F.rows v).m → Digest64) :=
fun {p} {B W} [Fintype W] F v => ShellTicket.readAll p (fun i => (address p) (ShellAdvantage.lane F v i)) id
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.cached

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.makeLog : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) →
        (v : Site p) →
          ShellAdvantage.Packet p W → ShellAdvantage.Neighbors F v → (Fin (F.rows v).m → Digest64) → F.indexed.Log v :=
fun {p} {B W} [Fintype W] F v w z ds i =>
  (none, ds i, (z i).1, ShellAdvantage.reply F v w, ShellAdvantage.reply F v (z i).2)
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.makeLog

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.trial : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) → (v : Site p) → ShellTicket.Table p → Fin (F.rows v).m → ShellAdvantage.Draw p W → ℝ :=
fun {p} {B W} [Fintype W] F v H i z =>
  have c := some (ShellAdvantage.lane F v i, z.1);
  have prior := Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p H) (ShellAdvantage.cached F v);
  if slot (atSite p v) (prior i) = slot (atSite p v) z.1 then 0
  else
    (if ShellAdvantage.passes F H c z.2 v then
        ‖ShellCost.Script.eval H (ShellAdvantage.observe F c z.2) (Qrom.Reprogram.euclidean F.prover.init)‖ ^ 2
      else 0) /
      ↑(Fintype.card Digest64)
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.trial

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.freshCalls : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) →
        (v : Site p) →
          ShellTicket.Table p → ShellAdvantage.Packet p W → (R : ℕ) → (Fin R → ShellAdvantage.Neighbors F v) → ℕ :=
fun {p} {B W} [Fintype W] F v H w R logs =>
  ShellAdvantage.calls F H none w + (OracleReplay.trace (ShellTicket.keys p H) (ShellAdvantage.cached F v)).length +
    ∑ j, ∑ i, ShellAdvantage.calls F H (some (ShellAdvantage.lane F v i, (logs j i).1)) (logs j i).2
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.freshCalls

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.rounds : ℕ → ℕ → ℕ :=
fun D k => D * (k.log2 + 2)
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.rounds

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.scale : ℕ → ℕ → ℕ → ℕ :=
fun d t k => 2 * d * t * k
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.scale

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.repetitions : ℕ → ℕ → ℕ → ℕ :=
fun d t k => ShellAdvantage.rounds (ShellAdvantage.scale d t k) k
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.repetitions

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.allMass : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → Finset (Site p) → ℕ → ℝ :=
fun {p} {B W} [Fintype W] F S R => ∑ j, ShellAdvantage.probability F (↑j) R
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.allMass

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.recovered : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) → (S : Finset (Site p)) → ((j : ↥S) → ShellJoint.Layout (F.rows ↑j)) → ℕ → ℝ :=
fun {p} {B W} [Fintype W] F S L R => ∑ j, ShellAdvantage.opened F (↑j) R (L j)
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.recovered

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.noncanonical : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) → (S : Finset (Site p)) → ((j : ↥S) → ShellJoint.Layout (F.rows ↑j)) → ℕ → ℝ :=
fun {p} {B W} [Fintype W] F S L R => ∑ j, ShellAdvantage.invalid F (↑j) R (L j)
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.noncanonical

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.inconsistent : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) → (S : Finset (Site p)) → ((j : ↥S) → ShellJoint.Layout (F.rows ↑j)) → ℕ → ℝ :=
fun {p} {B W} [Fintype W] F S L R => ∑ j, ShellAdvantage.conflict F (↑j) R (L j)
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.inconsistent

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.gap : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → Finset (Site p) → ℕ → ℝ :=
fun {p} {B W} [Fintype W] F S k => F.success - ↑S.card * ↑k * ShellTicket.rate
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.gap

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.recorded : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) →
        (v : Site p) →
          (L : ShellJoint.Layout (F.rows v)) →
            ShellTicket.Table p →
              ShellAdvantage.Packet p W →
                ShellAdvantage.Neighbors F v →
                  Option (Grid (atSite p v) (F.indexed.rows v).h (F.indexed.rows v).m L.width) ×
                    Option (Fin (F.indexed.rows v).m) ×
                      Option (Bind.Witness ((F.indexed.rows v).h * (atSite p v).d) (L.depth * L.width)) :=
fun {p} {B W} [Fintype W] F v L H w z =>
  Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p H) (F.indexed.process v L (ShellAdvantage.log F v H w z))
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.recorded

/--
info: def Cryptix.CertiAkita.Shallow.ShellAdvantage.transcript : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) →
        (v : Site p) →
          (L : ShellJoint.Layout (F.rows v)) →
            ShellTicket.Table p →
              ShellAdvantage.Packet p W →
                ShellAdvantage.Neighbors F v → Transcript (atSite p v) (F.rows v).h (F.rows v).m (L.depth * L.width) :=
fun {p} {B W} [Fintype W] F v L H w z => L.view (entry ∘ ShellAdvantage.log F v H w z)
-/
#guard_msgs (whitespace := lax) in
#print ShellAdvantage.transcript

/--
info: @ShellAdvantage.inverse_spec : ∀ {a : ℝ},
  0 < a →
    0 < ShellAdvantage.inverseBudget a ∧
      1 / ↑(ShellAdvantage.inverseBudget a) ≤ a ∧ ↑(ShellAdvantage.inverseBudget a) < a⁻¹ + 1
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.inverse_spec

/--
info: @ShellAdvantage.measured : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p))
  (L : (j : ↥S) → ShellJoint.Layout (F.rows ↑j)) {k d : ℕ},
  F.indexed.Budget →
    F.Eligible S →
      S.Nonempty →
        (∀ v ∈ S, 0 < (F.rows v).m) →
          (∀ v ∈ S, (F.rows v).m ≤ k) →
            0 < d →
              1 / ↑d ≤ ShellAdvantage.measuredGap F S k →
                have D := ShellAdvantage.measuredScale d S.card k F.Q;
                have R := ShellAdvantage.measuredRounds d S.card k F.Q;
                ShellAdvantage.measuredGap F S k / (4 * ↑S.card) - ↑D ^ 2 * F.matched S / 2 -
                      ShellAdvantage.bad F S L R -
                    ShellAdvantage.matrix F S L R ≤
                  ShellAdvantage.source F S L R
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.measured

/--
info: @ShellAdvantage.measured_calls : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p))
  (L : (j : ↥S) → ShellJoint.Layout (F.rows ↑j)) {k : ℕ},
  (∀ v ∈ S, (F.rows v).m ≤ k) →
    ∀ (d : ℕ) (j : ↥S) (H : ShellTicket.Table p) (a : F.indexed.Log ↑j)
      (logs : Fin (ShellAdvantage.measuredRounds d S.card k F.Q) → F.indexed.Log ↑j),
      ∑ q, ∑ i, F.indexed.trialCalls (↑j) i (logs q i) +
          (OracleReplay.trace (ShellTicket.keys p H) (F.indexed.process (↑j) (L j) a)).length ≤
        ShellAdvantage.measuredRounds d S.card k F.Q * (k * ((if F.restore = true then 4 else 3) * (F.Q + F.Nv))) + k
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.measured_calls

/--
info: @ShellAdvantage.chance_eq : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (v : Site p)
  (H : ShellTicket.Table p) (i : Fin (F.rows v).m),
  ShellAdvantage.chance F v H i =
    Cryptix.CertiFRI.Oracle.Program.avg fun d =>
      if slot (atSite p v) (H (ShellAdvantage.lane F v i)) = slot (atSite p v) d then 0
      else F.indexed.acceptAt v (ShellAdvantage.switch F v H i d)
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.chance_eq

/--
info: @ShellAdvantage.discard : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (v : Site p)
  (H : ShellTicket.Table p) (i : Fin (F.rows v).m),
  ShellAdvantage.localRate F v H i ≤ ShellAdvantage.chance F v H i + ShellTicket.rate
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.discard

/--
info: @ShellAdvantage.law : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (v : Site p)
  (H : ShellTicket.Table p) (R : ℕ),
  ShellAdvantage.obtained F v H R = F.indexed.acceptAt v H * ∏ j, (1 - (1 - ShellAdvantage.chance F v H j) ^ R)
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.law

/--
info: @ShellAdvantage.checked : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (v : Site p)
  (H : ShellTicket.Table p) {R : ℕ} {w : ShellAdvantage.Packet p W} {z : ShellAdvantage.Neighbors F v},
  ShellAdvantage.mass F v H R w z ≠ 0 →
    let s := F.rows v;
    Checked s.A s.images (F.indexed.base H v) (F.limits v) (entry ∘ ShellAdvantage.log F v H w z)
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.checked

/--
info: @ShellAdvantage.partition : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (v : Site p) (R : ℕ)
  (L : ShellJoint.Layout (F.rows v)),
  ShellAdvantage.probability F v R =
    ShellAdvantage.opened F v R L + ShellAdvantage.invalid F v R L + ShellAdvantage.conflict F v R L
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.partition

/--
info: @ShellAdvantage.physical : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (c : ShellCost.Change p)
  (w : ShellAdvantage.Packet p W), ShellCost.Realizes p (ShellAdvantage.observe F c w) F.Q
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.physical

/--
info: @ShellAdvantage.readout : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (H : ShellTicket.Table p)
  (c : ShellCost.Change p) (w : ShellAdvantage.Packet p W),
  ‖ShellCost.Script.eval H (ShellAdvantage.observe F c w) (Qrom.Reprogram.euclidean F.prover.init)‖ ^ 2 =
    ‖ShellAdvantage.finalState F (ShellCost.oracle H c) w‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.readout

/--
info: @ShellAdvantage.reroute_run : ∀ {p : Plan} {α : Type} (H : ShellTicket.Table p) (c : ShellCost.Change p)
  (a : ScalarProgram p α),
  Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p H) (ShellAdvantage.reroute c a) =
    Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p (ShellCost.oracle H c)) a
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.reroute_run

/--
info: @ShellAdvantage.measured_anchor : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W)
  (H : ShellTicket.Table p) (c : ShellCost.Change p) (w : ShellAdvantage.Packet p W) (v : Site p),
  0 < (F.rows v).m →
    ShellAdvantage.anchor F v (ShellCost.oracle H c) w =
      if ShellAdvantage.passes F H c w v then
        ‖ShellCost.Script.eval H (ShellAdvantage.observe F c w) (Qrom.Reprogram.euclidean F.prover.init)‖ ^ 2
      else 0
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.measured_anchor

/--
info: @ShellAdvantage.cached_output : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (v : Site p)
  (L : ShellJoint.Layout (F.rows v)) (H : ShellTicket.Table p) (w : ShellAdvantage.Packet p W)
  (z : ShellAdvantage.Neighbors F v),
  have ds := Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p H) (ShellAdvantage.cached F v);
  F.indexed.report v L (ShellAdvantage.makeLog F v w z ds) (Vector.ofFn ds) =
    Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p H) (F.indexed.process v L (ShellAdvantage.log F v H w z))
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.cached_output

/--
info: @ShellAdvantage.trial_eq : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (v : Site p)
  (H : ShellTicket.Table p) (i : Fin (F.rows v).m) (z : ShellAdvantage.Draw p W),
  ShellAdvantage.trial F v H i z = ShellAdvantage.kept F v H i z
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.trial_eq

/--
info: @ShellAdvantage.cost : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (v : Site p)
  (H : ShellTicket.Table p) (w : ShellAdvantage.Packet p W) {k : ℕ},
  (F.rows v).m ≤ k →
    F.indexed.Budget →
      ∀ (R : ℕ) (logs : Fin R → ShellAdvantage.Neighbors F v),
        ShellAdvantage.freshCalls F v H w R logs ≤ (1 + R * k) * (F.Q + F.Nv) + k
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.cost

/--
info: @ShellAdvantage.recovery : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (v : Site p) {k : ℕ},
  (F.rows v).m ≤ k →
    ∀ {g : ℝ},
      0 ≤ g →
        g ≤ 1 →
          ∀ (R : ℕ),
            ShellAdvantage.retainedRate k R g * (F.indexed.acceptance v - ↑k * (ShellTicket.rate + g)) ≤
              ShellAdvantage.probability F v R
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.recovery

/--
info: ShellAdvantage.polynomial : ∀ (d t k : ℕ), ShellAdvantage.repetitions d t k ≤ 2 * d * t * k * (k + 2)
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.polynomial

/--
info: @ShellAdvantage.all_bounds : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p))
  (R : ℕ),
  F.Eligible S →
    (∀ v ∈ S, 0 < (F.rows v).m) → 0 ≤ ShellAdvantage.allMass F S R ∧ ShellAdvantage.allMass F S R ≤ F.success
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.all_bounds

/--
info: @ShellAdvantage.combined : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p)) (R : ℕ)
  {k : ℕ},
  F.Eligible S →
    (∀ v ∈ S, 0 < (F.rows v).m) →
      (∀ v ∈ S, (F.rows v).m ≤ k) →
        ∀ {g : ℝ},
          0 ≤ g →
            g ≤ 1 →
              ShellAdvantage.retainedRate k R g * (ShellAdvantage.gap F S k - ↑S.card * ↑k * g) ≤
                ShellAdvantage.allMass F S R
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.combined

/--
info: @ShellAdvantage.fresh : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p))
  (L : (j : ↥S) → ShellJoint.Layout (F.rows ↑j)) {k d : ℕ},
  F.Eligible S →
    S.Nonempty →
      (∀ v ∈ S, 0 < (F.rows v).m) →
        (∀ v ∈ S, (F.rows v).m ≤ k) →
          0 < d →
            1 / ↑d ≤ ShellAdvantage.gap F S k →
              have R := ShellAdvantage.repetitions d S.card k;
              ShellAdvantage.gap F S k / 4 - ShellAdvantage.noncanonical F S L R - ShellAdvantage.inconsistent F S L R ≤
                ShellAdvantage.recovered F S L R
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.fresh

/--
info: @ShellAdvantage.calibrated : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p))
  (L : (j : ↥S) → ShellJoint.Layout (F.rows ↑j)) {k : ℕ},
  F.Eligible S →
    S.Nonempty →
      (∀ v ∈ S, 0 < (F.rows v).m) →
        (∀ v ∈ S, (F.rows v).m ≤ k) →
          0 < ShellAdvantage.gap F S k →
            have d := ShellAdvantage.inverseBudget (ShellAdvantage.gap F S k);
            have R := ShellAdvantage.repetitions d S.card k;
            ShellAdvantage.gap F S k / 4 - ShellAdvantage.noncanonical F S L R - ShellAdvantage.inconsistent F S L R ≤
              ShellAdvantage.recovered F S L R
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.calibrated

/--
info: @ShellAdvantage.counted : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p)) {k : ℕ},
  (∀ v ∈ S, (F.rows v).m ≤ k) →
    F.indexed.Budget →
      ∀ (d : ℕ) (j : ↥S) (H : ShellTicket.Table p) (w : ShellAdvantage.Packet p W)
        (logs : Fin (ShellAdvantage.repetitions d S.card k) → ShellAdvantage.Neighbors F ↑j),
        ShellAdvantage.freshCalls F (↑j) H w (ShellAdvantage.repetitions d S.card k) logs ≤
          (1 + 2 * d * S.card * k * (k + 2) * k) * (F.Q + F.Nv) + k
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.counted

/--
info: @ShellAdvantage.shifted : ∀ {m k : ℕ} (c : Fin m → ℝ),
  (∀ (i : Fin m), 0 ≤ c i) →
    ∀ {δ t : ℝ},
      0 < δ →
        0 < t →
          m ≤ k → (↑k + 1) * t ^ k ≤ ∏ i, c i + ((↑k + 1) * t ^ k * δ + t ^ (k + 1)) * (↑k - ↑m + ∑ i, (c i + δ)⁻¹)
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.shifted

/--
info: @ShellAdvantage.avg_ratio : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y] [Nonempty Y]
  (f : (X → Y) → ℝ),
  (∀ (H : X → Y), 0 ≤ f H) →
    ∀ (x : X) (g : (X → Y) → ℝ),
      (∀ (H : X → Y), fiber f x H ≤ g H) → (Cryptix.CertiFRI.Oracle.Program.avg fun H => f H / g H) ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.avg_ratio

/--
info: @ShellAdvantage.one_site : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (v : Site p) {k : ℕ},
  (F.rows v).m ≤ k →
    ∀ {t : ℝ},
      0 < t →
        (↑k + 1) * t ^ k * F.indexed.acceptance v ≤
          ShellAdvantage.probability F v 1 + ((↑k + 1) * t ^ k * ShellTicket.rate + t ^ (k + 1)) * ↑k
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.one_site

/--
info: @ShellAdvantage.one_shot : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p))
  (L : (j : ↥S) → ShellJoint.Layout (F.rows ↑j)) {k : ℕ},
  F.Eligible S →
    S.Nonempty →
      (∀ v ∈ S, 0 < (F.rows v).m) →
        (∀ v ∈ S, (F.rows v).m ≤ k) →
          0 < ShellAdvantage.gap F S k →
            (ShellAdvantage.gap F S k / ↑S.card) ^ k * ShellAdvantage.gap F S k - ShellAdvantage.noncanonical F S L 1 -
                ShellAdvantage.inconsistent F S L 1 ≤
              ShellAdvantage.recovered F S L 1
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.one_shot

/--
info: @ShellAdvantage.above_floor : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p))
  (L : (j : ↥S) → ShellJoint.Layout (F.rows ↑j)) {k : ℕ},
  F.Eligible S →
    S.Nonempty →
      (∀ v ∈ S, 0 < (F.rows v).m) →
        (∀ v ∈ S, (F.rows v).m ≤ k) →
          0 < F.success →
            2 * (↑S.card * ↑k * ShellTicket.rate) ≤ F.success →
              have d := ShellAdvantage.inverseBudget (F.success / 2);
              have R := ShellAdvantage.repetitions d S.card k;
              F.success / 8 - ShellAdvantage.noncanonical F S L R - ShellAdvantage.inconsistent F S L R ≤
                ShellAdvantage.recovered F S L R
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.above_floor

/--
info: @ShellAdvantage.one_calls : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p))
  {k : ℕ},
  (∀ v ∈ S, (F.rows v).m ≤ k) →
    F.indexed.Budget →
      ∀ (j : ↥S) (H : ShellTicket.Table p) (w : ShellAdvantage.Packet p W)
        (logs : Fin 1 → ShellAdvantage.Neighbors F ↑j),
        ShellAdvantage.freshCalls F (↑j) H w 1 logs ≤ (1 + k) * (F.Q + F.Nv) + k
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.one_calls

/--
info: @ShellAdvantage.source_spec : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (v : Site p)
  (L : ShellJoint.Layout (F.rows v)) (H : ShellTicket.Table p) (w : ShellAdvantage.Packet p W)
  (z : ShellAdvantage.Neighbors F v),
  0 < (F.rows v).m →
    ∀ {R : ℕ},
      ShellAdvantage.mass F v H R w z ≠ 0 →
        ∀ {x : Grid (atSite p v) (F.rows v).h (F.rows v).m L.width},
          (ShellAdvantage.recorded F v L H w z).1 = some x →
            have t := ShellAdvantage.transcript F v L H w z;
            have ds := F.indexed.base H v;
            have y := ShellJoint.encode L.radius L.depth x;
            F.parent (F.packet w.2.2) = v ∧
              F.accepts w.2.2 H ∧
                Recover.publicImages L.matrix y = (F.rows v).images ∧
                  Recover.fold (atSite p v) (F.rows v).h ds y = ShellAdvantage.original F v L w ∧
                    Matches ds t y ∧
                      ∀ (other : Grid (atSite p v) (F.rows v).h (F.rows v).m L.width),
                        Opens L.radius L.depth L.matrix (F.rows v).images ds t other → x = other
-/
#guard_msgs (whitespace := lax) in
#check @ShellAdvantage.source_spec

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.inverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.inverse_spec

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.measured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.measured

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.measured_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.measured_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.chance_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.chance_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.discard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.discard

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.law

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.checked

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.partition

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.physical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.physical

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.readout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.readout

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.reroute_run' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.reroute_run

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.measured_anchor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.measured_anchor

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.cached_output' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.cached_output

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.trial_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.trial_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.recovery

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.polynomial' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.polynomial

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.all_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.all_bounds

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.combined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.combined

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.fresh

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.calibrated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.calibrated

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.counted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.counted

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.shifted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.shifted

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.avg_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.avg_ratio

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.one_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.one_site

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.one_shot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.one_shot

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.above_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.above_floor

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.one_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.one_calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellAdvantage.source_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellAdvantage.source_spec
