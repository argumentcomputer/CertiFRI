import CryptixProofs.CertiAkita.CubeGridHonest

/-!
# Recorded recursive grid extraction

These checks pin the nine selected tape positions, outcomes and joint
interactive lower bound. The retained event accounts for all 3,281
responses. The exponent and all remaining losses are explicit.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.Quantum
  Cryptix.CertiAkita.Fp128 Cryptix.CertiFRI.Oracle.Program Cryptix.CertiBlake2b

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.offset : Track.Adaptive.Cube.Axis →
  List Track.Adaptive.Cube.Axis → ℕ :=
fun i x => List.brecOn x (Track.Adaptive.Cube.offset._f i)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.offset

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.pick : Track.Adaptive.Cube.Axis → Fin (3280 + 1) :=
fun i => ⟨Track.Adaptive.Cube.offset i Track.Adaptive.Cube.axes, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.pick

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.positions : Fin 9 → Fin (3280 + 1) :=
fun i => Fin.cases 0 Track.Adaptive.Cube.pick i
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.positions

/--
info: @[reducible] def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Log : Type :=
Fin (3280 + 1) → Track.Adaptive.Reply
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.Log

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.project : Track.Adaptive.Cube.Log → Track.Adaptive.History :=
fun z => z ∘ Track.Adaptive.Cube.positions
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.project

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.draws : Track.Seed →
  Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes → Track.Adaptive.Cube.Log → Coordinate.Neighbors :=
fun c u z =>
  Vector.ofFn fun i =>
    (Track.sample (Track.Adaptive.Cube.tape c u (Track.Adaptive.Cube.pick i)), (z (Track.Adaptive.Cube.pick i)).2)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.draws

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recover : Track.Seed →
  Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes → Track.Adaptive.Cube.Log → Option Grid :=
fun c u z => Coordinate.opening? (Track.sample c) (z 0).2 (Track.Adaptive.Cube.draws c u z)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.recover

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.pair : Track.Adaptive.Cube.Log →
  Track.Adaptive.Cube.Axis → Track.Adaptive.Pair.Answers :=
fun z i i_1 => Fin.cases (z 0) (fun x => z (Track.Adaptive.Cube.pick i)) i_1
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.pair

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.extract : FirstFold.Setup →
  Track.Seed →
    Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes →
      Track.Adaptive.Cube.Log → Option (Grid ⊕ Paired.Pinned.MatrixWitness.Witness) :=
fun s c u z =>
  if Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u then
    match Track.Adaptive.mismatch (Track.Adaptive.Cube.project z) with
    | some i => some (Sum.inr (Track.Adaptive.witness s (Track.Adaptive.Cube.project z) i))
    | none => Option.map Sum.inl (Track.Adaptive.Cube.recover c u z)
  else none
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.extract

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Opened : FirstFold.Setup →
  Paired.Ticket → Track.Seed → Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes → Track.Adaptive.Cube.Log → Prop :=
fun s t c u z =>
  Track.Adaptive.mismatch (Track.Adaptive.Cube.project z) = none ∧
    ∃ g,
      Track.Adaptive.Cube.recover c u z = some g ∧
        commit s g = t.1.cm ∧
          (∀ (j : Fin 9), (Track.Adaptive.Cube.project z j).1 = CommitBinding.blocks s g) ∧
            t.1.es = QuadraticRoot.partials g t.1.point ∧ t.1.value = eval t.1.point.coords (packed 9 (asTrace g))
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.Opened

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Recode : Track.Seed →
  Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes → Track.Adaptive.Cube.Log → Prop :=
fun c u z =>
  Track.Adaptive.mismatch (Track.Adaptive.Cube.project z) = none ∧
    Track.Adaptive.Cube.recover c u z = none ∧
      Coordinate.canonical (Coordinate.restore (Track.sample c) (z 0).2 (Track.Adaptive.Cube.draws c u z)) = false
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.Recode

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Conflict : FirstFold.Setup →
  Paired.Ticket → Track.Seed → Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes → Track.Adaptive.Cube.Log → Prop :=
fun s t c u z =>
  ∃ i,
    Track.Adaptive.mismatch (Track.Adaptive.Cube.project z) = some i ∧
      Track.Adaptive.Pair.Conflict s t i c (Track.Adaptive.Cube.tape c u (Track.Adaptive.Cube.pick i))
        (Track.Adaptive.Cube.pair z i)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.Conflict

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.report : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup →
      Paired.Ticket →
        Strategy S Track.Seed Track.Adaptive.Reply →
          Quantum.State S →
            (Track.Seed → Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes → Track.Adaptive.Cube.Log → Prop) → ℝ :=
fun {S} [Fintype S] s t U x P =>
  avg fun c =>
    avg fun u =>
      if Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u then
        U.event (Track.Adaptive.check s t) (Track.Adaptive.Cube.tape c u) x (P c u)
      else 0
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.report

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.opens : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t U x => Track.Adaptive.Cube.report s t U x (Track.Adaptive.Cube.Opened s t)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.opens

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recode : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t U x => Track.Adaptive.Cube.report s t U x Track.Adaptive.Cube.Recode
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.recode

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.matrix : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t U x => Track.Adaptive.Cube.report s t U x (Track.Adaptive.Cube.Conflict s t)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.matrix

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.allowed : (u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes) →
  { c // Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u } ≃
    ((i : Track.Adaptive.Cube.Axis) → { a // a ≠ Track.Adaptive.Cube.replacement Track.Adaptive.Cube.axes u i }) :=
fun u => { toFun := fun c i => ⟨↑c i, ⋯⟩, invFun := fun v => ⟨fun i => ↑(v i), ⋯⟩, left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Cube.allowed

/--
info: Track.Adaptive.Cube.location : ∀ (ds : List Track.Adaptive.Cube.Axis) (c : Track.Seed)
  (u : Track.Adaptive.Cube.Coins ds),
  ∀ i ∈ ds,
    have d := Track.Adaptive.Pair.replace i c (Track.Adaptive.Cube.replacement ds u i);
    (Track.Adaptive.Cube.word ds c u)[Track.Adaptive.Cube.offset i ds]? = some d ∧
      (Track.Adaptive.Cube.half ds c u)[Track.Adaptive.Cube.offset i ds]? = some d
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.location

/--
info: Track.Adaptive.Cube.offsets : ∀ (i : Track.Adaptive.Cube.Axis),
  Track.Adaptive.Cube.offset i Track.Adaptive.Cube.axes = 3 ^ (7 - ↑i) ∧
    Track.Adaptive.Cube.offset i Track.Adaptive.Cube.axes < 3281
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.offsets

/--
info: Track.Adaptive.Cube.schedule : List.map Fin.val (List.ofFn Track.Adaptive.Cube.positions) =
  [0, 2187, 729, 243, 81, 27, 9, 3, 1]
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.schedule

/--
info: Track.Adaptive.Cube.unique_positions : Function.Injective Track.Adaptive.Cube.positions
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.unique_positions

/--
info: Track.Adaptive.Cube.picked : ∀ (c : Track.Seed) (u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes)
  (i : Track.Adaptive.Cube.Axis),
  Track.Adaptive.Cube.tape c u (Track.Adaptive.Cube.pick i) =
    Track.Adaptive.Pair.replace i c (Track.Adaptive.Cube.replacement Track.Adaptive.Cube.axes u i)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.picked

/--
info: Track.Adaptive.Cube.varies : ∀ (c : Track.Seed) (u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes),
  Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u →
    ∀ (i j : Track.Adaptive.Cube.Axis),
      Vector.get (Track.sample c) j ≠
          Vector.get (Track.sample (Track.Adaptive.Cube.tape c u (Track.Adaptive.Cube.pick i))) j ↔
        j = i
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.varies

/--
info: Track.Adaptive.Cube.projected : ∀ (z : Track.Adaptive.Cube.Log),
  Track.Adaptive.Cube.project z 0 = z 0 ∧
    ∀ (i : Track.Adaptive.Cube.Axis), Track.Adaptive.Cube.project z (Fin.succ i) = z (Track.Adaptive.Cube.pick i)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.projected

/--
info: @Track.Adaptive.Cube.fork : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed}
  {u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes} {z : Track.Adaptive.Cube.Log},
  Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u →
    Track.Adaptive.mismatch (Track.Adaptive.Cube.project z) = none →
      (∀ (j : Fin (3280 + 1)), Track.Adaptive.check s t (Track.Adaptive.Cube.tape c u j) (z j)) →
        Coordinate.Fork s t.1.cm (Track.Adaptive.request t) t.1.point (Track.Adaptive.opening t (z 0)) (Track.sample c)
          (Track.Adaptive.Cube.draws c u z)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.fork

/--
info: @Track.Adaptive.Cube.conflict : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed}
  {u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes} {z : Track.Adaptive.Cube.Log} {i : Track.Adaptive.Cube.Axis},
  Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u →
    Track.Adaptive.mismatch (Track.Adaptive.Cube.project z) = some i →
      (∀ (j : Fin (3280 + 1)), Track.Adaptive.check s t (Track.Adaptive.Cube.tape c u j) (z j)) →
        Track.Adaptive.Cube.Conflict s t c u z
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.conflict

/--
info: @Track.Adaptive.Cube.outcome : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed}
  {u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes} {z : Track.Adaptive.Cube.Log},
  Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u →
    (∀ (j : Fin (3280 + 1)), Track.Adaptive.check s t (Track.Adaptive.Cube.tape c u j) (z j)) →
      Track.Adaptive.Cube.Opened s t c u z ∨ Track.Adaptive.Cube.Recode c u z ∨ Track.Adaptive.Cube.Conflict s t c u z
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.outcome

/--
info: @Track.Adaptive.Cube.conflict_iff : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed}
  {u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes} {z : Track.Adaptive.Cube.Log},
  Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u →
    (∀ (j : Fin (3280 + 1)), Track.Adaptive.check s t (Track.Adaptive.Cube.tape c u j) (z j)) →
      (Track.Adaptive.Cube.Conflict s t c u z ↔
        Paired.Pinned.MatrixWitness.Success s (Track.Adaptive.matrixOutput s (Track.Adaptive.Cube.project z)))
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.conflict_iff

/--
info: @Track.Adaptive.Cube.inactive : ∀ {s : FirstFold.Setup} {c : Track.Seed}
  {u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes} {z : Track.Adaptive.Cube.Log},
  ¬Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u → Track.Adaptive.Cube.extract s c u z = none
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.inactive

/--
info: @Track.Adaptive.Cube.Opened.grid : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed}
  {u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes} {z : Track.Adaptive.Cube.Log},
  Track.Adaptive.Cube.Opened s t c u z →
    Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u →
      ∃ g,
        Track.Adaptive.Cube.extract s c u z = some (Sum.inl g) ∧
          commit s g = t.1.cm ∧
            (∀ (j : Fin 9), (Track.Adaptive.Cube.project z j).1 = CommitBinding.blocks s g) ∧
              t.1.es = QuadraticRoot.partials g t.1.point ∧ t.1.value = eval t.1.point.coords (packed 9 (asTrace g))
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.Opened.grid

/--
info: @Track.Adaptive.Cube.Conflict.selected : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed}
  {u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes} {z : Track.Adaptive.Cube.Log},
  Track.Adaptive.Cube.Conflict s t c u z →
    Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u →
      ∃ w,
        Track.Adaptive.Cube.extract s c u z = some (Sum.inr w) ∧
          Track.Adaptive.matrixOutput s (Track.Adaptive.Cube.project z) = some w ∧
            Paired.Pinned.MatrixWitness.Relation s w
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.Conflict.selected

/--
info: @Track.Adaptive.Cube.Recode.failed : ∀ {s : FirstFold.Setup} {c : Track.Seed}
  {u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes} {z : Track.Adaptive.Cube.Log},
  Track.Adaptive.Cube.Recode c u z →
    Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u → Track.Adaptive.Cube.extract s c u z = none
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.Recode.failed

/--
info: @Track.Adaptive.Cube.failed_iff : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed}
  {u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes} {z : Track.Adaptive.Cube.Log},
  Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u →
    (∀ (j : Fin (3280 + 1)), Track.Adaptive.check s t (Track.Adaptive.Cube.tape c u j) (z j)) →
      (Track.Adaptive.Cube.extract s c u z = none ↔ Track.Adaptive.Cube.Recode c u z)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.failed_iff

/--
info: @Track.Adaptive.Cube.accepted_mass : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S) (c : Track.Seed)
  (u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes),
  Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u →
    U.mass (Track.Adaptive.check s t) (Track.Adaptive.Cube.tape c u) x =
      U.event (Track.Adaptive.check s t) (Track.Adaptive.Cube.tape c u) x (Track.Adaptive.Cube.Opened s t c u) +
          U.event (Track.Adaptive.check s t) (Track.Adaptive.Cube.tape c u) x (Track.Adaptive.Cube.Recode c u) +
        U.event (Track.Adaptive.check s t) (Track.Adaptive.Cube.tape c u) x (Track.Adaptive.Cube.Conflict s t c u)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.accepted_mass

/--
info: @Track.Adaptive.Cube.matrix_event : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S) (c : Track.Seed)
  (u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes),
  Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u →
    U.event (Track.Adaptive.check s t) (Track.Adaptive.Cube.tape c u) x (Track.Adaptive.Cube.Conflict s t c u) =
      U.event (Track.Adaptive.check s t) (Track.Adaptive.Cube.tape c u) x fun z =>
        Paired.Pinned.MatrixWitness.Success s (Track.Adaptive.matrixOutput s (Track.Adaptive.Cube.project z))
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.matrix_event

/--
info: @Track.Adaptive.Cube.recorded_split : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  Track.Adaptive.Cube.recorded s t U x =
    Track.Adaptive.Cube.opens s t U x + Track.Adaptive.Cube.recode s t U x + Track.Adaptive.Cube.matrix s t U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.recorded_split

/--
info: @Track.Adaptive.Cube.report_eq : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S)
  {P Q : Track.Seed → Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes → Track.Adaptive.Cube.Log → Prop},
  (∀ (c : Track.Seed) (u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes),
      Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u →
        ∀ (z : Track.Adaptive.Cube.Log),
          (∀ (j : Fin (3280 + 1)), Track.Adaptive.check s t (Track.Adaptive.Cube.tape c u j) (z j)) →
            (P c u z ↔ Q c u z)) →
    Track.Adaptive.Cube.report s t U x P = Track.Adaptive.Cube.report s t U x Q
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.report_eq

/--
info: @Track.Adaptive.Cube.opens_eq : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  Track.Adaptive.Cube.opens s t U x =
    Track.Adaptive.Cube.report s t U x fun c u z =>
      ∃ g,
        Track.Adaptive.Cube.extract s c u z = some (Sum.inl g) ∧
          commit s g = t.1.cm ∧ t.1.value = eval t.1.point.coords (packed 9 (asTrace g))
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.opens_eq

/--
info: @Track.Adaptive.Cube.recode_eq : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  Track.Adaptive.Cube.recode s t U x =
    Track.Adaptive.Cube.report s t U x fun c u z => Track.Adaptive.Cube.extract s c u z = none
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.recode_eq

/--
info: @Track.Adaptive.Cube.matrix_eq : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  Track.Adaptive.Cube.matrix s t U x =
    Track.Adaptive.Cube.report s t U x fun x x_1 z =>
      Paired.Pinned.MatrixWitness.Success s (Track.Adaptive.matrixOutput s (Track.Adaptive.Cube.project z))
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.matrix_eq

/--
info: @Track.Adaptive.Cube.report_nonneg : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S)
  (P : Track.Seed → Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes → Track.Adaptive.Cube.Log → Prop),
  0 ≤ Track.Adaptive.Cube.report s t U x P
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.report_nonneg

/--
info: @Track.Adaptive.Cube.grid_bounds : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  0 ≤ Track.Adaptive.Cube.opens s t U x ∧
    0 ≤ Track.Adaptive.Cube.recode s t U x ∧
      0 ≤ Track.Adaptive.Cube.matrix s t U x ∧
        Track.Adaptive.Cube.opens s t U x + Track.Adaptive.Cube.recode s t U x + Track.Adaptive.Cube.matrix s t U x ≤
          ‖x‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.grid_bounds

/--
info: @Track.Adaptive.Cube.grid_identity : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  Track.Adaptive.Cube.retained s t U x =
    Track.Adaptive.Cube.opens s t U x + Track.Adaptive.Cube.recode s t U x + Track.Adaptive.Cube.matrix s t U x +
      3280 * (Track.Adaptive.Cube.readGame s t U x false - Track.Adaptive.Cube.readGame s t U x true)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.grid_identity

/--
info: @Track.Adaptive.Cube.grid_signed : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    Track.Adaptive.oneShot s t U x ^ 6561 - 8 * Track.Adaptive.oneShot s t U x / 2 ^ 128 -
            3280 * (Track.Adaptive.Cube.readGame s t U x false - Track.Adaptive.Cube.readGame s t U x true) -
          Track.Adaptive.Cube.matrix s t U x -
        Track.Adaptive.Cube.recode s t U x ≤
      Track.Adaptive.Cube.opens s t U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.grid_signed

/--
info: @Track.Adaptive.Cube.grid_lower : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    Track.Adaptive.oneShot s t U x ^ 6561 - 8 * Track.Adaptive.oneShot s t U x / 2 ^ 128 -
            3280 * Track.Adaptive.Cube.advantage s t U x -
          Track.Adaptive.Cube.matrix s t U x -
        Track.Adaptive.Cube.recode s t U x ≤
      Track.Adaptive.Cube.opens s t U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.grid_lower

/--
info: Track.Adaptive.Cube.allowed_count : ∀ (u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes),
  Fintype.card { c // Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u } = (2 ^ 128 - 1) ^ 8
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.allowed_count

/--
info: Track.Adaptive.Cube.fresh_given : ∀ (u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes),
  (avg fun c => if Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u then 1 else 0) = (1 - 1 / 2 ^ 128) ^ 8
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.fresh_given

/--
info: Track.Adaptive.Cube.fresh_probability : (avg fun c =>
    avg fun u => if Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u then 1 else 0) =
  (1 - 1 / 2 ^ 128) ^ 8
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.fresh_probability

/--
info: Track.Adaptive.Cube.original : ∀ (s : FirstFold.Setup) (g : Grid) (c : Track.Seed)
  (u : Track.Adaptive.Cube.Coins Track.Adaptive.Cube.axes),
  Track.Adaptive.Cube.Fresh Track.Adaptive.Cube.axes c u →
    Track.Adaptive.Cube.extract s c u (Track.Adaptive.send s g ∘ Track.Adaptive.Cube.tape c u) = some (Sum.inl g)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.original

/--
info: @Track.Adaptive.Cube.basis_zero : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  (∀ (c d : Track.Seed), U.act c = U.act d) → Track.Adaptive.Cube.advantage s t U x = 0
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.basis_zero

/--
info: Track.Adaptive.Cube.perfect : ∀ (s : FirstFold.Setup) (t : Paired.Ticket) (g : Grid),
  (∀ (c : Track.Seed), Track.Adaptive.check s t c (Track.Adaptive.send s g c)) →
    have U := Strategy.deterministic (Track.Adaptive.send s g);
    Track.Adaptive.oneShot s t U initial = 1 ∧
      Track.Adaptive.Cube.advantage s t U initial = 0 ∧
        Track.Adaptive.Cube.matrix s t U initial = 0 ∧
          Track.Adaptive.Cube.recode s t U initial = 0 ∧ Track.Adaptive.Cube.opens s t U initial = (1 - 1 / 2 ^ 128) ^ 8
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.perfect

/--
info: @Track.Adaptive.Cube.honest : ∀ {s : FirstFold.Setup} (g : Grid) {r : Request} {H : OuterAir.Oracle 9}
  {ctx : OuterGkr.Context} {pre : ByteArray} (nonce : OuterGkr.V2.Nonce)
  (run : requestWith H ctx (commit s g) pre = some r),
  r.value = eval r.point (packed 9 (asTrace g)) →
    have p := { coords := r.point, size := ⋯ };
    have t := (Paired.honestStatement s g r p, nonce);
    have U := Strategy.deterministic (Track.Adaptive.send s g);
    Track.Adaptive.oneShot s t U initial = 1 ∧
      Track.Adaptive.Cube.advantage s t U initial = 0 ∧
        Track.Adaptive.Cube.matrix s t U initial = 0 ∧
          Track.Adaptive.Cube.recode s t U initial = 0 ∧ Track.Adaptive.Cube.opens s t U initial = (1 - 1 / 2 ^ 128) ^ 8
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Cube.honest

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.location' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.location

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.offsets' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.offsets

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.schedule' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.schedule

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.unique_positions' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.unique_positions

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.picked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.picked

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.varies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.varies

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.projected' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.projected

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.fork

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.conflict

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.outcome

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.conflict_iff

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.inactive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.inactive

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Opened.grid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.Opened.grid

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Conflict.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.Conflict.selected

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Recode.failed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.Recode.failed

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.failed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.failed_iff

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.accepted_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.accepted_mass

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.matrix_event' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.matrix_event

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recorded_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.recorded_split

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.report_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.report_eq

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.opens_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.opens_eq

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recode_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.recode_eq

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.matrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.matrix_eq

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.report_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.report_nonneg

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.grid_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.grid_bounds

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.grid_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.grid_identity

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.grid_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.grid_signed

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.grid_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.grid_lower

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.allowed_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.allowed_count

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.fresh_given' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.fresh_given

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.fresh_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.fresh_probability

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.original' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.original

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.basis_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.basis_zero

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.perfect

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Cube.honest
