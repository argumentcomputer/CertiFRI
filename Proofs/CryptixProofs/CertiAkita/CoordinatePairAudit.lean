import CryptixProofs.CertiAkita.CoordinatePairHonest

/-!
# Independent single-word resampling

The retained seven words are identical on both probes. These checks pin
the conditional second-moment estimate, repeated-word mass, operational
readout game, selected block and matrix event. No joint-grid recovery
claim follows here.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.Quantum
  Cryptix.CertiAkita.Fp128 Cryptix.CertiFRI.Oracle.Program Cryptix.CertiBlake2b

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.replace : Fin 8 → Track.Seed → Qrom.Word → Track.Seed :=
fun i c a => Function.update c i a
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.replace

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.pairAvg : Fin 8 → (Track.Seed → Track.Seed → ℝ) → ℝ :=
fun i f => avg fun c => avg fun a => f c (Track.Adaptive.Pair.replace i c a)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.pairAvg

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.exchange : Fin 8 → Track.Seed × Qrom.Word → Track.Seed × Qrom.Word :=
fun i p => (Track.Adaptive.Pair.replace i p.1 p.2, p.1 i)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.exchange

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.coherent : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Fin 8 → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t i U x =>
  Track.Adaptive.Pair.pairAvg i fun c d =>
    ‖U.accept (Track.Adaptive.check s t) d (U.accept (Track.Adaptive.check s t) c x)‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.coherent

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.tape : Track.Seed → Track.Seed → Fin 2 → Track.Seed :=
fun c d i => Fin.cases c (fun x => d) i
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.tape

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.recorded : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Fin 8 → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t i U x =>
  Track.Adaptive.Pair.pairAvg i fun c d => U.mass (Track.Adaptive.check s t) (Track.Adaptive.Pair.tape c d) x
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.recorded

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.duplicate : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Fin 8 → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t i U x =>
  Track.Adaptive.Pair.pairAvg i fun c d =>
    if c i = d i then U.mass (Track.Adaptive.check s t) (Track.Adaptive.Pair.tape c d) x else 0
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.duplicate

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.two : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Fin 8 → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t i U x =>
  Track.Adaptive.Pair.pairAvg i fun c d =>
    if c i = d i then 0 else U.mass (Track.Adaptive.check s t) (Track.Adaptive.Pair.tape c d) x
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.two

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.readGame : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Fin 8 → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → Bool → ℝ :=
fun {S} [Fintype S] s t i U x read =>
  Track.Adaptive.Pair.pairAvg i fun c d => U.oneReadout (Track.Adaptive.check s t) (Track.Adaptive.Pair.tape c d) x read
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.readGame

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.advantage : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Fin 8 → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t i U x =>
  |Track.Adaptive.Pair.readGame s t i U x false - Track.Adaptive.Pair.readGame s t i U x true|
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.advantage

/--
info: @[reducible] def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.Answers : Type :=
Fin 2 → Track.Adaptive.Reply
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.Answers

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.block : Fin 8 →
  Track.Seed → Track.Seed → Track.Adaptive.Pair.Answers → Option QuadraticResponse.Response :=
fun i c d z => Coordinate.block? i (Track.sample c) (Track.sample d) (z 0).2 (z 1).2
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.block

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.select : FirstFold.Setup →
  Fin 8 →
    Track.Seed →
      Track.Seed →
        Track.Adaptive.Pair.Answers → Option (QuadraticResponse.Response ⊕ Paired.Pinned.MatrixWitness.Witness) :=
fun s i c d z =>
  if c i = d i then none
  else
    if (z 0).1 = (z 1).1 then Option.map Sum.inl (Track.Adaptive.Pair.block i c d z)
    else some (Sum.inr (Paired.Pinned.MatrixWitness.input s (z 0).1 (z 1).1))
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.select

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.Recovered : FirstFold.Setup →
  Paired.Ticket → Fin 8 → Track.Seed → Track.Seed → Track.Adaptive.Pair.Answers → Prop :=
fun s t i c d z =>
  c i ≠ d i ∧
    (z 0).1 = (z 1).1 ∧
      ∃ y,
        Track.Adaptive.Pair.block i c d z = some y ∧ Coordinate.AtBlock s t.1.point (Track.Adaptive.opening t (z 0)) i y
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.Recovered

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.Conflict : FirstFold.Setup →
  Paired.Ticket → Fin 8 → Track.Seed → Track.Seed → Track.Adaptive.Pair.Answers → Prop :=
fun s t i c d z =>
  c i ≠ d i ∧
    (z 0).1 ≠ (z 1).1 ∧
      Track.Adaptive.check s t c (z 0) ∧
        Track.Adaptive.check s t d (z 1) ∧
          FirstFold.inputPayload s (z 0).1 = t.1.cm ∧
            FirstFold.inputPayload s (z 1).1 = t.1.cm ∧
              Paired.Pinned.MatrixWitness.Relation s (Paired.Pinned.MatrixWitness.input s (z 0).1 (z 1).1)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.Conflict

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.blocks : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Fin 8 → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t i U x =>
  Track.Adaptive.Pair.pairAvg i fun c d =>
    U.event (Track.Adaptive.check s t) (Track.Adaptive.Pair.tape c d) x (Track.Adaptive.Pair.Recovered s t i c d)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.blocks

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.matrix : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Fin 8 → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t i U x =>
  Track.Adaptive.Pair.pairAvg i fun c d =>
    U.event (Track.Adaptive.check s t) (Track.Adaptive.Pair.tape c d) x (Track.Adaptive.Pair.Conflict s t i c d)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Pair.matrix

/--
info: Track.Adaptive.Pair.involutive : ∀ (i : Fin 8), Function.Involutive (Track.Adaptive.Pair.exchange i)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.involutive

/--
info: Track.Adaptive.Pair.first : ∀ (i : Fin 8) (f : Track.Seed → ℝ), (Track.Adaptive.Pair.pairAvg i fun c x => f c) = avg f
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.first

/--
info: Track.Adaptive.Pair.second : ∀ (i : Fin 8) (f : Track.Seed → ℝ), (Track.Adaptive.Pair.pairAvg i fun x d => f d) = avg f
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.second

/--
info: Track.Adaptive.Pair.independent : ∀ (i : Fin 8) (f : Track.Seed → Track.Seed → ℝ),
  Track.Adaptive.Pair.pairAvg i f =
    avg fun c => avg fun a => avg fun b => f (Track.Adaptive.Pair.replace i c a) (Track.Adaptive.Pair.replace i c b)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.independent

/--
info: Track.Adaptive.Pair.add : ∀ (i : Fin 8) (f g : Track.Seed → Track.Seed → ℝ),
  (Track.Adaptive.Pair.pairAvg i fun c d => f c d + g c d) =
    Track.Adaptive.Pair.pairAvg i f + Track.Adaptive.Pair.pairAvg i g
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.add

/--
info: Track.Adaptive.Pair.sub : ∀ (i : Fin 8) (f g : Track.Seed → Track.Seed → ℝ),
  (Track.Adaptive.Pair.pairAvg i fun c d => f c d - g c d) =
    Track.Adaptive.Pair.pairAvg i f - Track.Adaptive.Pair.pairAvg i g
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.sub

/--
info: Track.Adaptive.Pair.mul : ∀ (i : Fin 8) (r : ℝ) (f : Track.Seed → Track.Seed → ℝ),
  (Track.Adaptive.Pair.pairAvg i fun c d => r * f c d) = r * Track.Adaptive.Pair.pairAvg i f
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.mul

/--
info: Track.Adaptive.Pair.mono : ∀ (i : Fin 8) {f g : Track.Seed → Track.Seed → ℝ},
  (∀ (c d : Track.Seed), f c d ≤ g c d) → Track.Adaptive.Pair.pairAvg i f ≤ Track.Adaptive.Pair.pairAvg i g
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.mono

/--
info: Track.Adaptive.Pair.diagonal : ∀ (i : Fin 8) (f : Track.Seed → ℝ),
  (Track.Adaptive.Pair.pairAvg i fun c d => if c i = d i then f c else 0) = avg f / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.diagonal

/--
info: Track.Adaptive.Pair.covariance : ∀ (i : Fin 8) {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (f : Track.Seed → H),
  0 ≤ Track.Adaptive.Pair.pairAvg i fun c d => Inner.inner ℝ (f d) (f c)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.covariance

/--
info: @Track.Adaptive.Pair.supporting : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  (P : Track.Seed → H → H),
  (∀ (c : Track.Seed) (x y : H), Inner.inner ℝ (P c x) (y - P c y) = 0) →
    ∀ (x : H) (r : ℝ) (c d : Track.Seed),
      2 * r * Inner.inner ℝ (P d x - r • x) (P c x - r • x) + r ^ 2 * ‖P d x‖ ^ 2 + 2 * r ^ 2 * ‖P c x‖ ^ 2 -
          2 * r ^ 3 * ‖x‖ ^ 2 ≤
        ‖P d (P c x)‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.supporting

/--
info: @Track.Adaptive.Pair.coherent_lower : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  (P : Track.Seed → H → H),
  (∀ (c : Track.Seed) (x y : H), Inner.inner ℝ (P c x) (y - P c y) = 0) →
    ∀ (i : Fin 8) (x : H) {r : ℝ},
      0 ≤ r →
        (3 * r ^ 2 * avg fun c => ‖P c x‖ ^ 2) - 2 * r ^ 3 * ‖x‖ ^ 2 ≤
          Track.Adaptive.Pair.pairAvg i fun c d => ‖P d (P c x)‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.coherent_lower

/--
info: @Track.Adaptive.Pair.coherent_branch : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (i : Fin 8) (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S) {r : ℝ},
  0 ≤ r → 3 * r ^ 2 * Track.Adaptive.oneShot s t U x - 2 * r ^ 3 * ‖x‖ ^ 2 ≤ Track.Adaptive.Pair.coherent s t i U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.coherent_branch

/--
info: @Track.Adaptive.Pair.coherent_cube : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (i : Fin 8) (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  ‖x‖ ^ 2 = 1 → Track.Adaptive.oneShot s t U x ^ 3 ≤ Track.Adaptive.Pair.coherent s t i U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.coherent_cube

/--
info: @Track.Adaptive.Pair.accept_record : ∀ {S C A : Type} [inst : Fintype S] (U : Strategy S C A) (V : C → A → Prop) (c : C)
  (a : A) (x : Quantum.State S), U.accept V c (U.record V c a x) = U.record V c a x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.accept_record

/--
info: @Track.Adaptive.Pair.repeated : ∀ {S A : Type} [inst : Fintype S] [inst_1 : Fintype A] (U : Strategy S Track.Seed A)
  (V : Track.Seed → A → Prop) (c : Track.Seed) (x : Quantum.State S),
  U.mass V (Track.Adaptive.Pair.tape c c) x = ‖U.accept V c x‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.repeated

/--
info: @Track.Adaptive.Pair.duplicate_exact : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (i : Fin 8) (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  Track.Adaptive.Pair.duplicate s t i U x = Track.Adaptive.oneShot s t U x / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.duplicate_exact

/--
info: @Track.Adaptive.Pair.recorded_split : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (i : Fin 8) (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  Track.Adaptive.Pair.recorded s t i U x = Track.Adaptive.Pair.two s t i U x + Track.Adaptive.Pair.duplicate s t i U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.recorded_split

/--
info: @Track.Adaptive.Pair.readout_identity : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (i : Fin 8) (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  Track.Adaptive.Pair.coherent s t i U x =
    Track.Adaptive.Pair.two s t i U x + Track.Adaptive.oneShot s t U x / 2 ^ 128 +
      (Track.Adaptive.Pair.readGame s t i U x false - Track.Adaptive.Pair.readGame s t i U x true)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.readout_identity

/--
info: @Track.Adaptive.Pair.pair_branch : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket) (i : Fin 8)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S) {r : ℝ},
  0 ≤ r →
    3 * r ^ 2 * Track.Adaptive.oneShot s t U x - 2 * r ^ 3 * ‖x‖ ^ 2 -
          (Track.Adaptive.Pair.readGame s t i U x false - Track.Adaptive.Pair.readGame s t i U x true) -
        Track.Adaptive.oneShot s t U x / 2 ^ 128 ≤
      Track.Adaptive.Pair.two s t i U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.pair_branch

/--
info: @Track.Adaptive.Pair.pair_cube : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket) (i : Fin 8)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    Track.Adaptive.oneShot s t U x ^ 3 - Track.Adaptive.Pair.advantage s t i U x -
        Track.Adaptive.oneShot s t U x / 2 ^ 128 ≤
      Track.Adaptive.Pair.two s t i U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.pair_cube

/--
info: @Track.Adaptive.Pair.common_basis : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (i : Fin 8) (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  (∀ (c d : Track.Seed), U.act c = U.act d) → Track.Adaptive.Pair.advantage s t i U x = 0
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.common_basis

/--
info: @Track.Adaptive.Pair.Recovered.block_output : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {i : Fin 8} {c d : Track.Seed}
  {z : Track.Adaptive.Pair.Answers},
  Track.Adaptive.Pair.Recovered s t i c d z →
    ∃ y,
      Track.Adaptive.Pair.select s i c d z = some (Sum.inl y) ∧
        Coordinate.AtBlock s t.1.point (Track.Adaptive.opening t (z 0)) i y
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.Recovered.block_output

/--
info: @Track.Adaptive.Pair.Conflict.matrix_output : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {i : Fin 8} {c d : Track.Seed}
  {z : Track.Adaptive.Pair.Answers},
  Track.Adaptive.Pair.Conflict s t i c d z →
    ∃ w, Track.Adaptive.Pair.select s i c d z = some (Sum.inr w) ∧ Paired.Pinned.MatrixWitness.Relation s w
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.Conflict.matrix_output

/--
info: Track.Adaptive.Pair.apart : ∀ (i : Fin 8) (c : Track.Seed) (a : Qrom.Word),
  c i ≠ Track.Adaptive.Pair.replace i c a i →
    ∀ (j : Fin 8),
      Vector.get (Track.sample c) j ≠ Vector.get (Track.sample (Track.Adaptive.Pair.replace i c a)) j ↔ j = i
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.apart

/--
info: @Track.Adaptive.Pair.outcome : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {i : Fin 8} {c : Track.Seed}
  {z : Track.Adaptive.Pair.Answers} {a : Qrom.Word},
  c i ≠ Track.Adaptive.Pair.replace i c a i →
    (∀ (j : Fin 2), Track.Adaptive.check s t (Track.Adaptive.Pair.tape c (Track.Adaptive.Pair.replace i c a) j) (z j)) →
      Track.Adaptive.Pair.Recovered s t i c (Track.Adaptive.Pair.replace i c a) z ∨
        Track.Adaptive.Pair.Conflict s t i c (Track.Adaptive.Pair.replace i c a) z
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.outcome

/--
info: @Track.Adaptive.Pair.partition : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket) (i : Fin 8)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S) (c : Track.Seed) (a : Qrom.Word),
  have d := Track.Adaptive.Pair.replace i c a;
  (if c i = d i then 0 else U.mass (Track.Adaptive.check s t) (Track.Adaptive.Pair.tape c d) x) =
    U.event (Track.Adaptive.check s t) (Track.Adaptive.Pair.tape c d) x (Track.Adaptive.Pair.Recovered s t i c d) +
      U.event (Track.Adaptive.check s t) (Track.Adaptive.Pair.tape c d) x (Track.Adaptive.Pair.Conflict s t i c d)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.partition

/--
info: @Track.Adaptive.Pair.split : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket) (i : Fin 8)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  Track.Adaptive.Pair.two s t i U x = Track.Adaptive.Pair.blocks s t i U x + Track.Adaptive.Pair.matrix s t i U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.split

/--
info: @Track.Adaptive.Pair.recorded_le : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket) (i : Fin 8)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  Track.Adaptive.Pair.recorded s t i U x ≤ Track.Adaptive.oneShot s t U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.recorded_le

/--
info: @Track.Adaptive.Pair.bounds : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket) (i : Fin 8)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  0 ≤ Track.Adaptive.Pair.blocks s t i U x ∧
    0 ≤ Track.Adaptive.Pair.matrix s t i U x ∧
      Track.Adaptive.Pair.blocks s t i U x + Track.Adaptive.Pair.matrix s t i U x +
          Track.Adaptive.oneShot s t U x / 2 ^ 128 ≤
        Track.Adaptive.oneShot s t U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.bounds

/--
info: @Track.Adaptive.Pair.extraction_branch : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (i : Fin 8) (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S) {r : ℝ},
  0 ≤ r →
    3 * r ^ 2 * Track.Adaptive.oneShot s t U x - 2 * r ^ 3 * ‖x‖ ^ 2 -
            (Track.Adaptive.Pair.readGame s t i U x false - Track.Adaptive.Pair.readGame s t i U x true) -
          Track.Adaptive.oneShot s t U x / 2 ^ 128 -
        Track.Adaptive.Pair.matrix s t i U x ≤
      Track.Adaptive.Pair.blocks s t i U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.extraction_branch

/--
info: @Track.Adaptive.Pair.extraction : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket) (i : Fin 8)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    Track.Adaptive.oneShot s t U x ^ 3 - Track.Adaptive.Pair.advantage s t i U x -
          Track.Adaptive.oneShot s t U x / 2 ^ 128 -
        Track.Adaptive.Pair.matrix s t i U x ≤
      Track.Adaptive.Pair.blocks s t i U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.extraction

/--
info: Track.Adaptive.Pair.original : ∀ (s : FirstFold.Setup) (g : Grid) (i : Fin 8) (c : Track.Seed) (a : Qrom.Word),
  c i ≠ a →
    have d := Track.Adaptive.Pair.replace i c a;
    Track.Adaptive.Pair.select s i c d (Track.Adaptive.send s g ∘ Track.Adaptive.Pair.tape c d) =
      some (Sum.inl (Vector.get (Coordinate.original g) i))
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.original

/--
info: Track.Adaptive.Pair.perfect : ∀ (s : FirstFold.Setup) (t : Paired.Ticket) (i : Fin 8) (g : Grid),
  (∀ (c : Track.Seed), Track.Adaptive.check s t c (Track.Adaptive.send s g c)) →
    have U := Strategy.deterministic (Track.Adaptive.send s g);
    Track.Adaptive.oneShot s t U initial = 1 ∧
      Track.Adaptive.Pair.advantage s t i U initial = 0 ∧
        Track.Adaptive.Pair.matrix s t i U initial = 0 ∧ Track.Adaptive.Pair.blocks s t i U initial = 1 - 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.perfect

/--
info: @Track.Adaptive.Pair.honest : ∀ {s : FirstFold.Setup} (i : Fin 8) (g : Grid) {r : Request} {H : OuterAir.Oracle 9}
  {ctx : OuterGkr.Context} {pre : ByteArray} (nonce : OuterGkr.V2.Nonce)
  (run : requestWith H ctx (commit s g) pre = some r),
  r.value = eval r.point (packed 9 (asTrace g)) →
    have p := { coords := r.point, size := ⋯ };
    have t := (Paired.honestStatement s g r p, nonce);
    have U := Strategy.deterministic (Track.Adaptive.send s g);
    Track.Adaptive.oneShot s t U initial = 1 ∧
      Track.Adaptive.Pair.advantage s t i U initial = 0 ∧
        Track.Adaptive.Pair.matrix s t i U initial = 0 ∧ Track.Adaptive.Pair.blocks s t i U initial = 1 - 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Pair.honest

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.involutive

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.first

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.second

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.independent

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.add

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.sub

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.mul

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.mono

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.diagonal

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.covariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.covariance

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.supporting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.supporting

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.coherent_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.coherent_lower

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.coherent_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.coherent_branch

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.coherent_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.coherent_cube

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.accept_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.accept_record

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.repeated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.repeated

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.duplicate_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.duplicate_exact

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.recorded_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.recorded_split

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.readout_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.readout_identity

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.pair_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.pair_branch

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.pair_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.pair_cube

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.common_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.common_basis

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.Recovered.block_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.Recovered.block_output

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.Conflict.matrix_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.Conflict.matrix_output

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.apart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.apart

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.outcome

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.partition

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.split

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.recorded_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.recorded_le

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.bounds

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.extraction_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.extraction_branch

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.extraction

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.original' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.original

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.perfect

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Pair.honest
