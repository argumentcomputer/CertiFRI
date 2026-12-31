import CryptixProofs.CertiAkita.ReprogramGrid

/-!
# The measured whole-grid experiment

The output event includes the exact selected commitment and evaluation.
The fresh-query and disturbance terms, the large exponent and the
conditional selection of public statements stay visible.
-/

open Cryptix.CertiAkita.OuterAir.Paired.Public.FS

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.retained : {W : Type} →
  [inst : Fintype W] → Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Statistic W :=
fun {W} [Fintype W] s x => Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recorded s x.2
-/
#guard_msgs (whitespace := lax) in
#print retained

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.disturbance : {W : Type} →
  [inst : Fintype W] → Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Statistic W :=
fun {W} [Fintype W] s x => Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.advantage s x.2
-/
#guard_msgs (whitespace := lax) in
#print disturbance

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.jointBound : {W : Type} →
  [inst : Fintype W] →
    Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
      (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
        (W → ByteArray) →
          Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64
              W →
            ℕ → ℝ :=
fun {W} [Fintype W] s context frame A Q =>
  mean context frame A Q (retained s) + 3280 * mean context frame A Q (disturbance s) +
    8 / 2 ^ 128 * mean context frame A Q (shotStat s)
-/
#guard_msgs (whitespace := lax) in
#print jointBound

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.eligible : (Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
    Prop) →
  Address → Prop :=
fun scope x => scope x.1 ∧ x.1.cm = x.2.1.cm
-/
#guard_msgs (whitespace := lax) in
#print eligible

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.restrict : {W : Type} →
  [inst : Fintype W] → (Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Prop) → Statistic W → Statistic W :=
fun {W} [Fintype W] scope f x U ψ => if eligible scope x then f x U ψ else 0
-/
#guard_msgs (whitespace := lax) in
#print restrict

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.extracted : {W : Type} →
  [inst : Fintype W] → Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Statistic W :=
fun {W} [Fintype W] s x U ψ =>
  Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.report s x.2 U ψ fun c u z =>
    ∃ g,
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.extract s c u z = some (Sum.inl g) ∧
        Cryptix.CertiAkita.Fp128.commit s g = x.1.cm ∧
          x.2.1.value =
            Cryptix.CertiAkita.OuterAir.eval x.2.1.point.coords
              (Cryptix.CertiAkita.OuterAir.packed 9 (Cryptix.CertiAkita.OuterAir.asTrace g))
-/
#guard_msgs (whitespace := lax) in
#print extracted

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.rejected : {W : Type} →
  [inst : Fintype W] → Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Statistic W :=
fun {W} [Fintype W] s x => Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recode s x.2
-/
#guard_msgs (whitespace := lax) in
#print rejected

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.conflict : {W : Type} →
  [inst : Fintype W] → Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Statistic W :=
fun {W} [Fintype W] s x => Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.matrix s x.2
-/
#guard_msgs (whitespace := lax) in
#print conflict

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.score : {W : Type} →
  [inst : Fintype W] →
    (Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Prop) →
      (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
        (W → ByteArray) →
          Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64
              W →
            ℕ → Statistic W → ℝ :=
fun {W} [Fintype W] scope context frame A Q f => mean context frame A Q (restrict scope f)
-/
#guard_msgs (whitespace := lax) in
#print score

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.charge : {W : Type} →
  [inst : Fintype W] →
    (Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Prop) →
      Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
        (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
          (W → ByteArray) →
            Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain
                Cryptix.CertiBlake2b.Digest64 W →
              ℕ → ℝ :=
fun {W} [Fintype W] scope s context frame A Q =>
  score scope context frame A Q (extracted s) + score scope context frame A Q (rejected s) +
        score scope context frame A Q (conflict s) +
      3280 * score scope context frame A Q (disturbance s) +
    8 / 2 ^ 128 * score scope context frame A Q (shotStat s)
-/
#guard_msgs (whitespace := lax) in
#print charge

/--
info: @mean_nonneg : ∀ {W : Type} [inst : Fintype W]
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (f : Statistic W),
  (∀ (k : Address) (U : Cryptix.CertiAkita.Quantum.Strategy (Register W) Cryptix.CertiAkita.Quantum.Track.Seed Reply)
      (v : Cryptix.CertiAkita.Quantum.State (Register W)), ‖v‖ ^ 2 = 1 → 0 ≤ f k U v) →
    0 ≤ mean context frame A Q f
-/
#guard_msgs (whitespace := lax) in
#check @mean_nonneg

/--
info: @mean_cube : ∀ {W : Type} [inst : Fintype W]
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (f : Statistic W),
  (∀ (k : Address) (U : Cryptix.CertiAkita.Quantum.Strategy (Register W) Cryptix.CertiAkita.Quantum.Track.Seed Reply)
      (v : Cryptix.CertiAkita.Quantum.State (Register W)), ‖v‖ ^ 2 = 1 → 0 ≤ f k U v) →
    mean context frame A Q f ^ 3 ≤ mean context frame A Q fun k U v => f k U v ^ 3
-/
#guard_msgs (whitespace := lax) in
#check @mean_cube

/--
info: @mean_power : ∀ {W : Type} [inst : Fintype W]
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (f : Statistic W),
  (∀ (k : Address) (U : Cryptix.CertiAkita.Quantum.Strategy (Register W) Cryptix.CertiAkita.Quantum.Track.Seed Reply)
      (v : Cryptix.CertiAkita.Quantum.State (Register W)), ‖v‖ ^ 2 = 1 → 0 ≤ f k U v) →
    ∀ (j : ℕ), mean context frame A Q f ^ 3 ^ j ≤ mean context frame A Q fun k U v => f k U v ^ 3 ^ j
-/
#guard_msgs (whitespace := lax) in
#check @mean_power

/--
info: @measured_cube : ∀ {W : Type} [inst : Fintype W] (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ), mean context frame A Q (shotStat s) ^ 6561 ≤ jointBound s context frame A Q
-/
#guard_msgs (whitespace := lax) in
#check @measured_cube

/--
info: @fs_to_cube : ∀ {W : Type} [inst : Fintype W] (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (extra : W → Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → Prop)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ),
  Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (success s context frame extra) ^ 6561 ≤
    loss Q ^ 6561 * jointBound s context frame A Q
-/
#guard_msgs (whitespace := lax) in
#check @fs_to_cube

/--
info: @off_scope : ∀ {W : Type} [inst : Fintype W] (scope : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Prop)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (extra : W → Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → Prop),
  (∀ (w : W) (H : Cryptix.CertiAkita.OuterAir.Paired.Public.Hash),
      extra w H → scope (Cryptix.CertiAkita.OuterAir.Paired.Public.label (frame w))) →
    ∀ (V : Cryptix.CertiAkita.Qrom.Prover Address Cryptix.CertiAkita.OuterAir.Paired.Answers (Memory W)) (n : ℕ)
      (H : Front) (G : Table) (slot : Cryptix.CertiAkita.Qrom.Reprogram.Slot n) (x : Address),
      ¬eligible scope x →
        ∀ (h : Cryptix.CertiAkita.OuterAir.Paired.Answers), observed s context frame extra V n H G slot x h = 0
-/
#guard_msgs (whitespace := lax) in
#check @off_scope

/--
info: @scoped_slot : ∀ {W : Type} [inst : Fintype W] (scope : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Prop)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (extra : W → Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → Prop),
  (∀ (w : W) (H : Cryptix.CertiAkita.OuterAir.Paired.Public.Hash),
      extra w H → scope (Cryptix.CertiAkita.OuterAir.Paired.Public.label (frame w))) →
    ∀ (V : Cryptix.CertiAkita.Qrom.Prover Address Cryptix.CertiAkita.OuterAir.Paired.Answers (Memory W)) (n : ℕ)
      (H : Front) (G : Table) (slot : Cryptix.CertiAkita.Qrom.Reprogram.Slot n),
      (Cryptix.CertiFRI.Oracle.Program.avg fun h =>
          Cryptix.CertiAkita.Qrom.Reprogram.outcome V operation n (selectKey context frame H)
            (predicate s context frame extra H) G h slot) ≤
        1 / 2 ^ 18 * atSlot context frame V n H G slot (restrict scope (shotStat s))
-/
#guard_msgs (whitespace := lax) in
#check @scoped_slot

/--
info: @scoped_shot : ∀ {W : Type} [inst : Fintype W] (scope : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Prop)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (extra : W → Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → Prop),
  (∀ (w : W) (H : Cryptix.CertiAkita.OuterAir.Paired.Public.Hash),
      extra w H → scope (Cryptix.CertiAkita.OuterAir.Paired.Public.label (frame w))) →
    ∀
      (A :
        Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
      (Q : ℕ),
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (success s context frame extra) ≤
        loss Q * mean context frame A Q (restrict scope (shotStat s))
-/
#guard_msgs (whitespace := lax) in
#check @scoped_shot

/--
info: @score_bounds : ∀ {W : Type} [inst : Fintype W] (scope : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Prop)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ), 0 ≤ score scope context frame A Q (shotStat s) ∧ score scope context frame A Q (shotStat s) ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @score_bounds

/--
info: @score_split : ∀ {W : Type} [inst : Fintype W] (scope : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Prop)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ),
  score scope context frame A Q (retained s) =
    score scope context frame A Q (extracted s) + score scope context frame A Q (rejected s) +
      score scope context frame A Q (conflict s)
-/
#guard_msgs (whitespace := lax) in
#check @score_split

/--
info: @grid_lower : ∀ {W : Type} [inst : Fintype W] (scope : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Prop)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ), score scope context frame A Q (shotStat s) ^ 6561 ≤ charge scope s context frame A Q
-/
#guard_msgs (whitespace := lax) in
#check @grid_lower

/--
info: @fs_to_grid : ∀ {W : Type} [inst : Fintype W] (scope : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Prop)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (frame : W → ByteArray)
  (extra : W → Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → Prop)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Public.Domain Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ),
  (∀ (w : W) (H : Cryptix.CertiAkita.OuterAir.Paired.Public.Hash),
      extra w H → scope (Cryptix.CertiAkita.OuterAir.Paired.Public.label (frame w))) →
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (success s context frame extra) ^ 6561 ≤
      loss Q ^ 6561 * charge scope s context frame A Q
-/
#guard_msgs (whitespace := lax) in
#check @fs_to_grid

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.mean_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mean_nonneg

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.mean_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mean_cube

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.mean_power' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mean_power

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.measured_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measured_cube

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.fs_to_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fs_to_cube

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.off_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms off_scope

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.scoped_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scoped_slot

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.scoped_shot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scoped_shot

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.score_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms score_bounds

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.score_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms score_split

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.grid_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grid_lower

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.fs_to_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fs_to_grid
