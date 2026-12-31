import CryptixProofs.CertiAkita.CoordinateAdaptiveHonest

/-!
# Interactive extraction with adaptive B inputs

These locks pin the actual paired ticket and readout of the B inputs
and folded response. Nonmatching accepted blocks produce a deterministic
matrix witness. Readout and recoding remain separate terms.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.Quantum
  Cryptix.CertiAkita.Fp128 Cryptix.CertiFRI.Oracle.Program Cryptix.CertiBlake2b

/--
info: @[reducible] def Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply : Type :=
FirstFold.Blocks × QuadraticResponse.Response
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Reply

/--
info: @[reducible] def Cryptix.CertiAkita.Quantum.Track.Adaptive.History : Type :=
Fin 9 → Track.Adaptive.Reply
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.History

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.columns : FirstFold.Blocks → Fin 8 → Fin 512 → F :=
fun a i => (Vector.get a i).get
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.columns

/--
info: @[instance_reducible] def Cryptix.CertiAkita.Quantum.Track.Adaptive.blocksFinite : Fintype FirstFold.Blocks :=
Fintype.ofInjective Track.Adaptive.columns Track.Adaptive.columns_injective
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.blocksFinite

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.request : Paired.Ticket → Request :=
fun t => { link := t.1.link, point := t.1.point.coords, value := t.1.value }
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.request

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.opening : Paired.Ticket → Track.Adaptive.Reply → FirstFold.Opening :=
fun t z => { msg := t.1.msg, inputs := z.1, partials := t.1.es, z := z.2 }
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.opening

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.check : FirstFold.Setup →
  Paired.Ticket → Track.Seed → Track.Adaptive.Reply → Prop :=
fun s t c z =>
  FirstFold.checkRows s t.1.cm (Track.Adaptive.request t) t.1.point (Track.Adaptive.opening t z) (Track.sample c) = true
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.check

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.oneShot : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t U x => avg fun c => ‖U.accept (Track.Adaptive.check s t) c x‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.oneShot

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.mismatch : Track.Adaptive.History → Option (Fin 8) :=
fun z => List.find? (fun i => decide ((z 0).1 ≠ (z i.succ).1)) (List.finRange 8)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.mismatch

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.witness : FirstFold.Setup →
  Track.Adaptive.History → Fin 8 → Paired.Pinned.MatrixWitness.Witness :=
fun s z i => Paired.Pinned.MatrixWitness.input s (z 0).1 (z i.succ).1
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.witness

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.matrixOutput : FirstFold.Setup →
  Track.Adaptive.History → Option Paired.Pinned.MatrixWitness.Witness :=
fun s z => Option.map (Track.Adaptive.witness s z) (Track.Adaptive.mismatch z)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.matrixOutput

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.responses : Track.Adaptive.History → Track.History :=
fun z i => (z i).2
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.responses

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.extract : FirstFold.Setup →
  Track.Seed → Track.Adaptive.History → Option (Grid ⊕ Paired.Pinned.MatrixWitness.Witness) :=
fun s c z =>
  match Track.Adaptive.mismatch z with
  | some i => some (Sum.inr (Track.Adaptive.witness s z i))
  | none => Option.map Sum.inl (Track.recover c (Track.Adaptive.responses z))
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.extract

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.fixed : FirstFold.Setup →
  Paired.Ticket → FirstFold.Blocks → Track.Prefix :=
fun s t xs =>
  { setup := s, cm := t.1.cm, request := Track.Adaptive.request t, point := t.1.point, msg := t.1.msg, inputs := xs,
    partials := t.1.es }
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.fixed

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Opened : FirstFold.Setup →
  Paired.Ticket → Track.Seed → Track.Adaptive.History → Prop :=
fun s t c z =>
  Track.Adaptive.mismatch z = none ∧ Track.Opened (Track.Adaptive.fixed s t (z 0).1) c (Track.Adaptive.responses z)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Opened

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Recode : Track.Seed → Track.Adaptive.History → Prop :=
fun c z => Track.Adaptive.mismatch z = none ∧ Track.Recode c (Track.Adaptive.responses z)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Recode

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Conflict : FirstFold.Setup →
  Paired.Ticket → Track.Seed → Track.Adaptive.History → Prop :=
fun s t c z =>
  ∃ i,
    Track.Adaptive.mismatch z = some i ∧
      Track.Adaptive.check s t c (z 0) ∧
        Track.Adaptive.check s t (Track.probe c i.succ) (z i.succ) ∧
          (z 0).1 ≠ (z i.succ).1 ∧
            FirstFold.inputPayload s (z 0).1 = t.1.cm ∧
              FirstFold.inputPayload s (z i.succ).1 = t.1.cm ∧
                Paired.Pinned.MatrixWitness.Relation s (Track.Adaptive.witness s z i)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.Conflict

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.opens : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t U x =>
  avg fun c => U.event (Track.Adaptive.check s t) (Track.probe c) x (Track.Adaptive.Opened s t c)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.opens

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.recode : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t U x =>
  avg fun c => U.event (Track.Adaptive.check s t) (Track.probe c) x (Track.Adaptive.Recode c)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.recode

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.matrix : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t U x =>
  avg fun c => U.event (Track.Adaptive.check s t) (Track.probe c) x (Track.Adaptive.Conflict s t c)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.matrix

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.readGame : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → Bool → ℝ :=
fun {S} [Fintype S] s t U x read => avg fun c => U.oneReadout (Track.Adaptive.check s t) (Track.probe c) x read
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.readGame

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.advantage : {S : Type} →
  [inst : Fintype S] →
    FirstFold.Setup → Paired.Ticket → Strategy S Track.Seed Track.Adaptive.Reply → Quantum.State S → ℝ :=
fun {S} [Fintype S] s t U x => |Track.Adaptive.readGame s t U x false - Track.Adaptive.readGame s t U x true|
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.advantage

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.send : FirstFold.Setup → Grid → Track.Seed → Track.Adaptive.Reply :=
fun s g c => (CommitBinding.blocks s g, Track.send g c)
-/
#guard_msgs (whitespace := lax) in
#print Track.Adaptive.send

/--
info: Track.Adaptive.columns_injective : Function.Injective Track.Adaptive.columns
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.columns_injective

/--
info: Track.Adaptive.statement : ∀ (t : Paired.Ticket) (z : Track.Adaptive.Reply),
  (Paired.statement t.1.cm (Track.Adaptive.request t) t.1.point (Track.Adaptive.opening t z), t.2) = t
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.statement

/--
info: @Track.Adaptive.request_ticket : ∀ {r : Request} {p : QuadraticRoot.Point} (cm : Commitment) (o : Paired.Proof),
  r.point = p.coords → Track.Adaptive.request (Paired.ticket cm r p o) = r
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.request_ticket

/--
info: @Track.Adaptive.check_ticket : ∀ {r : Request} {p : QuadraticRoot.Point} (s : FirstFold.Setup) (cm : Commitment)
  (o : Paired.Proof) (c : Track.Seed),
  r.point = p.coords →
    (Track.Adaptive.check s (Paired.ticket cm r p o) c (o.first.inputs, o.first.z) ↔
      FirstFold.checkRows s cm r p o.first (Track.sample c) = true)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.check_ticket

/--
info: @Track.Adaptive.check_again : ∀ {r : Request} {p : QuadraticRoot.Point} (s : FirstFold.Setup) (cm : Commitment)
  (o : Paired.Proof) (c : Track.Seed),
  r.point = p.coords →
    (Track.Adaptive.check s (Paired.ticket cm r p o) c (o.first.inputs, o.second) ↔
      FirstFold.checkRows s cm r p (Paired.again o.first o.second) (Track.sample c) = true)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.check_again

/--
info: @Track.Adaptive.payload : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed} {z : Track.Adaptive.Reply},
  Track.Adaptive.check s t c z → FirstFold.inputPayload s z.1 = t.1.cm
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.payload

/--
info: @Track.Adaptive.equal_inputs : ∀ {z : Track.Adaptive.History},
  Track.Adaptive.mismatch z = none ↔ ∀ (i : Fin 9), (z i).1 = (z 0).1
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.equal_inputs

/--
info: @Track.Adaptive.different : ∀ {z : Track.Adaptive.History} {i : Fin 8},
  Track.Adaptive.mismatch z = some i → (z 0).1 ≠ (z i.succ).1
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.different

/--
info: @Track.Adaptive.conflict : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed} {z : Track.Adaptive.History}
  {i : Fin 8},
  Track.Adaptive.mismatch z = some i →
    Track.Adaptive.check s t c (z 0) →
      Track.Adaptive.check s t (Track.probe c i.succ) (z i.succ) → Track.Adaptive.Conflict s t c z
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.conflict

/--
info: @Track.Adaptive.Conflict.selected : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed}
  {z : Track.Adaptive.History},
  Track.Adaptive.Conflict s t c z →
    ∃ w,
      Track.Adaptive.matrixOutput s z = some w ∧
        Track.Adaptive.extract s c z = some (Sum.inr w) ∧ Paired.Pinned.MatrixWitness.Relation s w
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Conflict.selected

/--
info: @Track.Adaptive.Opened.grid : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed} {z : Track.Adaptive.History},
  Track.Adaptive.Opened s t c z →
    ∃ g,
      Track.Adaptive.extract s c z = some (Sum.inl g) ∧
        commit s g = t.1.cm ∧
          (∀ (j : Fin 9), (z j).1 = CommitBinding.blocks s g) ∧
            t.1.es = QuadraticRoot.partials g t.1.point ∧ t.1.value = eval t.1.point.coords (packed 9 (asTrace g))
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Opened.grid

/--
info: @Track.Adaptive.Recode.failed : ∀ {s : FirstFold.Setup} {c : Track.Seed} {z : Track.Adaptive.History},
  Track.Adaptive.Recode c z → Track.Adaptive.extract s c z = none
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.Recode.failed

/--
info: @Track.Adaptive.compatible : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed} {z : Track.Adaptive.History},
  Track.Adaptive.mismatch z = none →
    (∀ (i : Fin 9), Track.Adaptive.check s t (Track.probe c i) (z i)) →
      ∀ (i : Fin 9), Track.check (Track.Adaptive.fixed s t (z 0).1) (Track.probe c i) (Track.Adaptive.responses z i)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.compatible

/--
info: @Track.Adaptive.outcome : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed} {z : Track.Adaptive.History},
  (∀ (i : Fin 9), Track.Adaptive.check s t (Track.probe c i) (z i)) →
    Track.Adaptive.Opened s t c z ∨ Track.Adaptive.Recode c z ∨ Track.Adaptive.Conflict s t c z
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.outcome

/--
info: @Track.Adaptive.conflict_iff : ∀ {s : FirstFold.Setup} {t : Paired.Ticket} {c : Track.Seed}
  {z : Track.Adaptive.History},
  (∀ (i : Fin 9), Track.Adaptive.check s t (Track.probe c i) (z i)) →
    (Track.Adaptive.Conflict s t c z ↔ Paired.Pinned.MatrixWitness.Success s (Track.Adaptive.matrixOutput s z))
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.conflict_iff

/--
info: @Track.Adaptive.matrix_eq : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  Track.Adaptive.matrix s t U x =
    avg fun c =>
      U.event (Track.Adaptive.check s t) (Track.probe c) x fun z =>
        Paired.Pinned.MatrixWitness.Success s (Track.Adaptive.matrixOutput s z)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.matrix_eq

/--
info: @Track.Adaptive.accepted_mass : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S) (c : Track.Seed),
  U.mass (Track.Adaptive.check s t) (Track.probe c) x =
    U.event (Track.Adaptive.check s t) (Track.probe c) x (Track.Adaptive.Opened s t c) +
        U.event (Track.Adaptive.check s t) (Track.probe c) x (Track.Adaptive.Recode c) +
      U.event (Track.Adaptive.check s t) (Track.probe c) x (Track.Adaptive.Conflict s t c)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.accepted_mass

/--
info: @Track.Adaptive.recorded : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  (avg fun c => U.mass (Track.Adaptive.check s t) (Track.probe c) x) =
    Track.Adaptive.opens s t U x + Track.Adaptive.recode s t U x + Track.Adaptive.matrix s t U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.recorded

/--
info: @Track.Adaptive.probabilities : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    (0 ≤ Track.Adaptive.oneShot s t U x ∧ Track.Adaptive.oneShot s t U x ≤ 1) ∧
      (∀ (read : Bool), 0 ≤ Track.Adaptive.readGame s t U x read ∧ Track.Adaptive.readGame s t U x read ≤ 1) ∧
        0 ≤ Track.Adaptive.opens s t U x ∧
          0 ≤ Track.Adaptive.recode s t U x ∧
            0 ≤ Track.Adaptive.matrix s t U x ∧
              Track.Adaptive.opens s t U x + Track.Adaptive.recode s t U x + Track.Adaptive.matrix s t U x ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.probabilities

/--
info: @Track.Adaptive.common_basis : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  (∀ (c d : Track.Seed), U.act c = U.act d) → Track.Adaptive.advantage s t U x = 0
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.common_basis

/--
info: @Track.Adaptive.uniform_accept : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S) (i : Fin 9),
  (avg fun c => ‖U.accept (Track.Adaptive.check s t) (Track.probe c i) x‖ ^ 2) = Track.Adaptive.oneShot s t U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.uniform_accept

/--
info: @Track.Adaptive.coherent_bound : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  ‖x‖ ^ 2 - 36 * (‖x‖ ^ 2 - Track.Adaptive.oneShot s t U x) ≤
    avg fun c => ‖U.coherent (Track.Adaptive.check s t) (List.ofFn (Track.probe c)) x‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.coherent_bound

/--
info: @Track.Adaptive.average_identity : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  (avg fun c => ‖U.coherent (Track.Adaptive.check s t) (List.ofFn (Track.probe c)) x‖ ^ 2) =
    Track.Adaptive.opens s t U x + Track.Adaptive.recode s t U x + Track.Adaptive.matrix s t U x +
      8 * (Track.Adaptive.readGame s t U x false - Track.Adaptive.readGame s t U x true)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.average_identity

/--
info: @Track.Adaptive.extraction_signed : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  ‖x‖ ^ 2 - 36 * (‖x‖ ^ 2 - Track.Adaptive.oneShot s t U x) -
          8 * (Track.Adaptive.readGame s t U x false - Track.Adaptive.readGame s t U x true) -
        Track.Adaptive.recode s t U x -
      Track.Adaptive.matrix s t U x ≤
    Track.Adaptive.opens s t U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.extraction_signed

/--
info: @Track.Adaptive.extraction_subnormalized : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  ‖x‖ ^ 2 - 36 * (‖x‖ ^ 2 - Track.Adaptive.oneShot s t U x) - 8 * Track.Adaptive.advantage s t U x -
        Track.Adaptive.recode s t U x -
      Track.Adaptive.matrix s t U x ≤
    Track.Adaptive.opens s t U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.extraction_subnormalized

/--
info: @Track.Adaptive.extraction : ∀ {S : Type} [inst : Fintype S] (s : FirstFold.Setup) (t : Paired.Ticket)
  (U : Strategy S Track.Seed Track.Adaptive.Reply) (x : Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    1 - 36 * (1 - Track.Adaptive.oneShot s t U x) - 8 * Track.Adaptive.advantage s t U x -
          Track.Adaptive.recode s t U x -
        Track.Adaptive.matrix s t U x ≤
      Track.Adaptive.opens s t U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.extraction

/--
info: Track.Adaptive.same : ∀ (s : FirstFold.Setup) (g : Grid) (c : Track.Seed),
  Track.Adaptive.mismatch (Track.Adaptive.send s g ∘ Track.probe c) = none
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.same

/--
info: Track.Adaptive.original : ∀ (s : FirstFold.Setup) (g : Grid) (c : Track.Seed),
  Track.Adaptive.extract s c (Track.Adaptive.send s g ∘ Track.probe c) = some (Sum.inl g)
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.original

/--
info: Track.Adaptive.perfect : ∀ (s : FirstFold.Setup) (t : Paired.Ticket) (g : Grid),
  (∀ (c : Track.Seed), Track.Adaptive.check s t c (Track.Adaptive.send s g c)) →
    have U := Strategy.deterministic (Track.Adaptive.send s g);
    Track.Adaptive.oneShot s t U initial = 1 ∧
      Track.Adaptive.advantage s t U initial = 0 ∧
        Track.Adaptive.recode s t U initial = 0 ∧
          Track.Adaptive.matrix s t U initial = 0 ∧
            Track.Adaptive.opens s t U initial = 1 ∧
              (avg fun c =>
                  U.event (Track.Adaptive.check s t) (Track.probe c) initial fun z =>
                    Track.Adaptive.extract s c z = some (Sum.inl g)) =
                1
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.perfect

/--
info: @Track.Adaptive.honest : ∀ {s : FirstFold.Setup} (g : Grid) {r : Request} {H : OuterAir.Oracle 9}
  {ctx : OuterGkr.Context} {pre : ByteArray} (nonce : OuterGkr.V2.Nonce)
  (run : requestWith H ctx (commit s g) pre = some r),
  r.value = eval r.point (packed 9 (asTrace g)) →
    have p := { coords := r.point, size := ⋯ };
    have t := (Paired.honestStatement s g r p, nonce);
    have U := Strategy.deterministic (Track.Adaptive.send s g);
    Track.Adaptive.oneShot s t U initial = 1 ∧
      Track.Adaptive.advantage s t U initial = 0 ∧
        Track.Adaptive.recode s t U initial = 0 ∧
          Track.Adaptive.matrix s t U initial = 0 ∧
            Track.Adaptive.opens s t U initial = 1 ∧
              (avg fun c =>
                  U.event (Track.Adaptive.check s t) (Track.probe c) initial fun z =>
                    Track.Adaptive.extract s c z = some (Sum.inl g)) =
                1
-/
#guard_msgs (whitespace := lax) in
#check @Track.Adaptive.honest

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.columns_injective' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.columns_injective

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.statement' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.statement

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.request_ticket' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.request_ticket

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.check_ticket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.check_ticket

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.check_again' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.check_again

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.payload' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.payload

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.equal_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.equal_inputs

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.different' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.different

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.conflict

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Conflict.selected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Conflict.selected

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Opened.grid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Opened.grid

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Recode.failed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.Recode.failed

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.compatible

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.outcome

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.conflict_iff

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.matrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.matrix_eq

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.accepted_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.accepted_mass

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.recorded

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.probabilities' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.probabilities

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.common_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.common_basis

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.uniform_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.uniform_accept

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.coherent_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.coherent_bound

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.average_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.average_identity

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.extraction_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.extraction_signed

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.extraction_subnormalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.extraction_subnormalized

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.extraction

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.same

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.original' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.original

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.perfect

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.Adaptive.honest
