import CryptixProofs.CertiAkita.CoordinateTapeHonest

/-!
# Interactive coordinate extraction after a fixed opening prefix

The locks cover the deployed challenge marginal, exact folded responses,
operational readout games, recoding failure and recovered grid. No
Fiat–Shamir transfer is included.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.Quantum
  Cryptix.CertiAkita.Fp128 Cryptix.CertiFRI.Oracle.Program Cryptix.CertiBlake2b

/--
info: @[reducible] def Cryptix.CertiAkita.Quantum.Track.Seed : Type :=
Fin 8 → Qrom.Word
-/
#guard_msgs (whitespace := lax) in
#print Track.Seed

/--
info: @[reducible] def Cryptix.CertiAkita.Quantum.Track.History : Type :=
Fin 9 → QuadraticResponse.Response
-/
#guard_msgs (whitespace := lax) in
#print Track.History

/--
info: structure Cryptix.CertiAkita.Quantum.Track.Prefix : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Quantum.Track.Prefix.setup : FirstFold.Setup
  Cryptix.CertiAkita.Quantum.Track.Prefix.cm : Commitment
  Cryptix.CertiAkita.Quantum.Track.Prefix.request : Request
  Cryptix.CertiAkita.Quantum.Track.Prefix.point : QuadraticRoot.Point
  Cryptix.CertiAkita.Quantum.Track.Prefix.msg : QuadraticRoot.Message
  Cryptix.CertiAkita.Quantum.Track.Prefix.inputs : FirstFold.Blocks
  Cryptix.CertiAkita.Quantum.Track.Prefix.partials : QuadraticRoot.Partials
constructor:
  Cryptix.CertiAkita.Quantum.Track.Prefix.mk (setup : FirstFold.Setup) (cm : Commitment) (request : Request)
    (point : QuadraticRoot.Point) (msg : QuadraticRoot.Message) (inputs : FirstFold.Blocks)
    (partials : QuadraticRoot.Partials) : Track.Prefix
-/
#guard_msgs (whitespace := lax) in
#print Track.Prefix

/--
info: def Cryptix.CertiAkita.Quantum.Track.Prefix.opening : Track.Prefix → QuadraticResponse.Response → FirstFold.Opening :=
fun pub z => { msg := pub.msg, inputs := pub.inputs, partials := pub.partials, z := z }
-/
#guard_msgs (whitespace := lax) in
#print Track.Prefix.opening

/--
info: def Cryptix.CertiAkita.Quantum.Track.sample : Track.Seed → QuadraticResponse.Challenges :=
fun c => Vector.ofFn fun i => Sparse.candidate ↑(c i)
-/
#guard_msgs (whitespace := lax) in
#print Track.sample

/--
info: def Cryptix.CertiAkita.Quantum.Track.check : Track.Prefix → Track.Seed → QuadraticResponse.Response → Prop :=
fun pub c z => FirstFold.checkRows pub.setup pub.cm pub.request pub.point (pub.opening z) (Track.sample c) = true
-/
#guard_msgs (whitespace := lax) in
#print Track.check

/--
info: def Cryptix.CertiAkita.Quantum.Track.shift : Fin 8 → Equiv.Perm Track.Seed :=
fun i => Equiv.addRight fun j => if j = i then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print Track.shift

/--
info: def Cryptix.CertiAkita.Quantum.Track.position : Fin 9 → Equiv.Perm Track.Seed :=
fun j => Fin.cases (Equiv.refl Track.Seed) Track.shift j
-/
#guard_msgs (whitespace := lax) in
#print Track.position

/--
info: def Cryptix.CertiAkita.Quantum.Track.probe : Track.Seed → Fin 9 → Track.Seed :=
fun c j => (Track.position j) c
-/
#guard_msgs (whitespace := lax) in
#print Track.probe

/--
info: @[reducible] def Cryptix.CertiAkita.Quantum.Track.Tail : Type :=
Fin 8 → Qrom.Word × Qrom.Word × Qrom.Word
-/
#guard_msgs (whitespace := lax) in
#print Track.Tail

/--
info: def Cryptix.CertiAkita.Quantum.Track.words : (Fin 8 → Digest64) ≃ Track.Seed × Track.Tail :=
((Equiv.refl (Fin 8)).arrowCongr Qrom.words).trans
  (Equiv.arrowProdEquivProdArrow (Fin 8) (fun a => Qrom.Word) fun a => Qrom.Word × Qrom.Word × Qrom.Word)
-/
#guard_msgs (whitespace := lax) in
#print Track.words

/--
info: def Cryptix.CertiAkita.Quantum.Track.neighbors : Track.Seed → Track.History → Coordinate.Neighbors :=
fun c z => Vector.ofFn fun i => (Track.sample (Track.probe c i.succ), z i.succ)
-/
#guard_msgs (whitespace := lax) in
#print Track.neighbors

/--
info: def Cryptix.CertiAkita.Quantum.Track.recover : Track.Seed → Track.History → Option Grid :=
fun c z => Coordinate.opening? (Track.sample c) (z 0) (Track.neighbors c z)
-/
#guard_msgs (whitespace := lax) in
#print Track.recover

/--
info: def Cryptix.CertiAkita.Quantum.Track.Opened : Track.Prefix → Track.Seed → Track.History → Prop :=
fun pub c z =>
  ∃ g,
    Track.recover c z = some g ∧
      commit pub.setup g = pub.cm ∧
        pub.inputs = CommitBinding.blocks pub.setup g ∧
          pub.partials = QuadraticRoot.partials g pub.point ∧
            pub.request.value = eval pub.request.point (packed 9 (asTrace g))
-/
#guard_msgs (whitespace := lax) in
#print Track.Opened

/--
info: def Cryptix.CertiAkita.Quantum.Track.Recode : Track.Seed → Track.History → Prop :=
fun c z =>
  Track.recover c z = none ∧
    Coordinate.canonical (Coordinate.restore (Track.sample c) (z 0) (Track.neighbors c z)) = false
-/
#guard_msgs (whitespace := lax) in
#print Track.Recode

/--
info: @[instance_reducible] def Cryptix.CertiAkita.Quantum.Track.responseFinite : Fintype QuadraticResponse.Response :=
Fintype.ofInjective FirstFold.zCols Track.response_injective
-/
#guard_msgs (whitespace := lax) in
#print Track.responseFinite

/--
info: def Cryptix.CertiAkita.Quantum.Track.openMass : {S : Type} →
  [inst : Fintype S] →
    Track.Prefix → Strategy S Track.Seed QuadraticResponse.Response → Quantum.State S → Track.Seed → ℝ :=
fun {S} [Fintype S] pub U x c => U.event (Track.check pub) (Track.probe c) x (Track.Opened pub c)
-/
#guard_msgs (whitespace := lax) in
#print Track.openMass

/--
info: def Cryptix.CertiAkita.Quantum.Track.recodeMass : {S : Type} →
  [inst : Fintype S] →
    Track.Prefix → Strategy S Track.Seed QuadraticResponse.Response → Quantum.State S → Track.Seed → ℝ :=
fun {S} [Fintype S] pub U x c => U.event (Track.check pub) (Track.probe c) x (Track.Recode c)
-/
#guard_msgs (whitespace := lax) in
#print Track.recodeMass

/--
info: def Cryptix.CertiAkita.Quantum.Track.readout : {S : Type} →
  [inst : Fintype S] →
    Track.Prefix → Strategy S Track.Seed QuadraticResponse.Response → Quantum.State S → Track.Seed → Bool → ℝ :=
fun {S} [Fintype S] pub U x c read => U.oneReadout (Track.check pub) (Track.probe c) x read
-/
#guard_msgs (whitespace := lax) in
#print Track.readout

/--
info: def Cryptix.CertiAkita.Quantum.Track.oneShot : {S : Type} →
  [inst : Fintype S] → Track.Prefix → Strategy S Track.Seed QuadraticResponse.Response → Quantum.State S → ℝ :=
fun {S} [Fintype S] pub U x => avg fun c => ‖U.accept (Track.check pub) c x‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#print Track.oneShot

/--
info: def Cryptix.CertiAkita.Quantum.Track.opens : {S : Type} →
  [inst : Fintype S] → Track.Prefix → Strategy S Track.Seed QuadraticResponse.Response → Quantum.State S → ℝ :=
fun {S} [Fintype S] pub U x => avg (Track.openMass pub U x)
-/
#guard_msgs (whitespace := lax) in
#print Track.opens

/--
info: def Cryptix.CertiAkita.Quantum.Track.recode : {S : Type} →
  [inst : Fintype S] → Track.Prefix → Strategy S Track.Seed QuadraticResponse.Response → Quantum.State S → ℝ :=
fun {S} [Fintype S] pub U x => avg (Track.recodeMass pub U x)
-/
#guard_msgs (whitespace := lax) in
#print Track.recode

/--
info: def Cryptix.CertiAkita.Quantum.Track.readGame : {S : Type} →
  [inst : Fintype S] → Track.Prefix → Strategy S Track.Seed QuadraticResponse.Response → Quantum.State S → Bool → ℝ :=
fun {S} [Fintype S] pub U x read => avg fun c => Track.readout pub U x c read
-/
#guard_msgs (whitespace := lax) in
#print Track.readGame

/--
info: def Cryptix.CertiAkita.Quantum.Track.advantage : {S : Type} →
  [inst : Fintype S] → Track.Prefix → Strategy S Track.Seed QuadraticResponse.Response → Quantum.State S → ℝ :=
fun {S} [Fintype S] pub U x => |Track.readGame pub U x false - Track.readGame pub U x true|
-/
#guard_msgs (whitespace := lax) in
#print Track.advantage

/--
info: def Cryptix.CertiAkita.Quantum.Track.send : Grid → Track.Seed → QuadraticResponse.Response :=
fun g c => QuadraticResponse.response g (Track.sample c)
-/
#guard_msgs (whitespace := lax) in
#print Track.send

/--
info: def Cryptix.CertiAkita.Quantum.Track.honestPrefix : FirstFold.Setup →
  Grid → Request → QuadraticRoot.Point → Track.Prefix :=
fun s g r p =>
  { setup := s, cm := commit s g, request := r, point := p, msg := QuadraticRoot.opening s g p,
    inputs := CommitBinding.blocks s g, partials := QuadraticRoot.partials g p }
-/
#guard_msgs (whitespace := lax) in
#print Track.honestPrefix

/--
info: Track.anchor : ∀ (c : Track.Seed), Track.probe c 0 = c
-/
#guard_msgs (whitespace := lax) in
#check @Track.anchor

/--
info: Track.neighbor : ∀ (c : Track.Seed) (i j : Fin 8), Track.probe c i.succ j = c j + if j = i then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#check @Track.neighbor

/--
info: Track.marginal : ∀ (i : Fin 9) (f : Track.Seed → ℝ), (avg fun c => f (Track.probe c i)) = avg f
-/
#guard_msgs (whitespace := lax) in
#check @Track.marginal

/--
info: Track.deployed : ∀ (ds : Fin 8 → Digest64), Paired.batch ds = Track.sample (Track.words ds).1
-/
#guard_msgs (whitespace := lax) in
#check @Track.deployed

/--
info: Track.digest_marginal : ∀ (f : Track.Seed → ℝ), (avg fun ds => f (Track.words ds).1) = avg f
-/
#guard_msgs (whitespace := lax) in
#check @Track.digest_marginal

/--
info: Track.batch_marginal : ∀ (i : Fin 9) (f : QuadraticResponse.Challenges → ℝ),
  (avg fun c => f (Track.sample (Track.probe c i))) = avg fun ds => f (Paired.batch ds)
-/
#guard_msgs (whitespace := lax) in
#check @Track.batch_marginal

/--
info: Track.sample_valid : ∀ (c : Track.Seed) (i : Fin 8), Sparse.Valid (Vector.get (Track.sample c) i)
-/
#guard_msgs (whitespace := lax) in
#check @Track.sample_valid

/--
info: Track.distinct : ∀ (a b : Qrom.Word), Sparse.candidate ↑a ≠ Sparse.candidate ↑b ↔ a ≠ b
-/
#guard_msgs (whitespace := lax) in
#check @Track.distinct

/--
info: Track.vary : ∀ (c : Track.Seed) (i j : Fin 8),
  Vector.get (Track.sample c) j ≠ Vector.get (Track.sample (Track.probe c i.succ)) j ↔ j = i
-/
#guard_msgs (whitespace := lax) in
#check @Track.vary

/--
info: Track.fork : ∀ (pub : Track.Prefix) (c : Track.Seed) (z : Track.History),
  (∀ (i : Fin 9), Track.check pub (Track.probe c i) (z i)) →
    Coordinate.Fork pub.setup pub.cm pub.request pub.point (pub.opening (z 0)) (Track.sample c) (Track.neighbors c z)
-/
#guard_msgs (whitespace := lax) in
#check @Track.fork

/--
info: Track.outcome : ∀ (pub : Track.Prefix) (c : Track.Seed) (z : Track.History),
  (∀ (i : Fin 9), Track.check pub (Track.probe c i) (z i)) → Track.Opened pub c z ∨ Track.Recode c z
-/
#guard_msgs (whitespace := lax) in
#check @Track.outcome

/--
info: Track.disjoint : ∀ (pub : Track.Prefix) (c : Track.Seed) (z : Track.History),
  Track.Opened pub c z → Track.Recode c z → False
-/
#guard_msgs (whitespace := lax) in
#check @Track.disjoint

/--
info: Track.response_injective : Function.Injective FirstFold.zCols
-/
#guard_msgs (whitespace := lax) in
#check @Track.response_injective

/--
info: @Track.accepted_mass : ∀ {S : Type} [inst : Fintype S] (pub : Track.Prefix)
  (U : Strategy S Track.Seed QuadraticResponse.Response) (x : Quantum.State S) (c : Track.Seed),
  U.mass (Track.check pub) (Track.probe c) x = Track.openMass pub U x c + Track.recodeMass pub U x c
-/
#guard_msgs (whitespace := lax) in
#check @Track.accepted_mass

/--
info: @Track.mass_bounds : ∀ {S : Type} [inst : Fintype S] (pub : Track.Prefix)
  (U : Strategy S Track.Seed QuadraticResponse.Response) (x : Quantum.State S) (c : Track.Seed),
  ‖x‖ ^ 2 = 1 →
    0 ≤ Track.openMass pub U x c ∧
      0 ≤ Track.recodeMass pub U x c ∧ Track.openMass pub U x c + Track.recodeMass pub U x c ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Track.mass_bounds

/--
info: @Track.identity : ∀ {S : Type} [inst : Fintype S] (pub : Track.Prefix)
  (U : Strategy S Track.Seed QuadraticResponse.Response) (x : Quantum.State S) (c : Track.Seed),
  ‖U.coherent (Track.check pub) (List.ofFn (Track.probe c)) x‖ ^ 2 =
    Track.openMass pub U x c + Track.recodeMass pub U x c +
      8 * (Track.readout pub U x c false - Track.readout pub U x c true)
-/
#guard_msgs (whitespace := lax) in
#check @Track.identity

/--
info: @Track.fixed : ∀ {S : Type} [inst : Fintype S] (pub : Track.Prefix)
  (U : Strategy S Track.Seed QuadraticResponse.Response) (x : Quantum.State S) (c : Track.Seed),
  ‖x‖ ^ 2 = 1 →
    U.tapeBase (Track.check pub) (Track.probe c) x -
          8 * (Track.readout pub U x c false - Track.readout pub U x c true) -
        Track.recodeMass pub U x c ≤
      Track.openMass pub U x c
-/
#guard_msgs (whitespace := lax) in
#check @Track.fixed

/--
info: @Track.uniform_accept : ∀ {S : Type} [inst : Fintype S] (pub : Track.Prefix)
  (U : Strategy S Track.Seed QuadraticResponse.Response) (x : Quantum.State S) (i : Fin 9),
  (avg fun c => ‖U.accept (Track.check pub) (Track.probe c i) x‖ ^ 2) = Track.oneShot pub U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.uniform_accept

/--
info: @Track.baseline : ∀ {S : Type} [inst : Fintype S] (pub : Track.Prefix)
  (U : Strategy S Track.Seed QuadraticResponse.Response) (x : Quantum.State S),
  (avg fun c => U.tapeBase (Track.check pub) (Track.probe c) x) = 1 - 36 * (1 - Track.oneShot pub U x)
-/
#guard_msgs (whitespace := lax) in
#check @Track.baseline

/--
info: @Track.average_identity : ∀ {S : Type} [inst : Fintype S] (pub : Track.Prefix)
  (U : Strategy S Track.Seed QuadraticResponse.Response) (x : Quantum.State S),
  (avg fun c => ‖U.coherent (Track.check pub) (List.ofFn (Track.probe c)) x‖ ^ 2) =
    Track.opens pub U x + Track.recode pub U x + 8 * (Track.readGame pub U x false - Track.readGame pub U x true)
-/
#guard_msgs (whitespace := lax) in
#check @Track.average_identity

/--
info: @Track.bounds : ∀ {S : Type} [inst : Fintype S] (pub : Track.Prefix)
  (U : Strategy S Track.Seed QuadraticResponse.Response) (x : Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    (0 ≤ Track.oneShot pub U x ∧ Track.oneShot pub U x ≤ 1) ∧
      (0 ≤ Track.opens pub U x ∧ 0 ≤ Track.recode pub U x ∧ Track.opens pub U x + Track.recode pub U x ≤ 1) ∧
        ∀ (read : Bool), 0 ≤ Track.readGame pub U x read ∧ Track.readGame pub U x read ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Track.bounds

/--
info: @Track.extraction : ∀ {S : Type} [inst : Fintype S] (pub : Track.Prefix)
  (U : Strategy S Track.Seed QuadraticResponse.Response) (x : Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    1 - 36 * (1 - Track.oneShot pub U x) - 8 * Track.advantage pub U x - Track.recode pub U x ≤ Track.opens pub U x
-/
#guard_msgs (whitespace := lax) in
#check @Track.extraction

/--
info: @Track.common_basis : ∀ {S : Type} [inst : Fintype S] (pub : Track.Prefix)
  (U : Strategy S Track.Seed QuadraticResponse.Response) (x : Quantum.State S),
  (∀ (c d : Track.Seed), U.act c = U.act d) → Track.advantage pub U x = 0
-/
#guard_msgs (whitespace := lax) in
#check @Track.common_basis

/--
info: Track.original : ∀ (g : Grid) (c : Track.Seed), Track.recover c (Track.send g ∘ Track.probe c) = some g
-/
#guard_msgs (whitespace := lax) in
#check @Track.original

/--
info: Track.honest_mass : ∀ (pub : Track.Prefix) (g : Grid) (c : Track.Seed),
  (∀ (i : Fin 9), Track.check pub (Track.probe c i) (Track.send g (Track.probe c i))) →
    Track.openMass pub (Strategy.deterministic (Track.send g)) initial c = 1 ∧
      ((Strategy.deterministic (Track.send g)).event (Track.check pub) (Track.probe c) initial fun z =>
          Track.recover c z = some g) =
        1
-/
#guard_msgs (whitespace := lax) in
#check @Track.honest_mass

/--
info: Track.perfect : ∀ (pub : Track.Prefix) (g : Grid),
  (∀ (c : Track.Seed), Track.check pub c (Track.send g c)) →
    have U := Strategy.deterministic (Track.send g);
    Track.oneShot pub U initial = 1 ∧
      Track.advantage pub U initial = 0 ∧
        Track.recode pub U initial = 0 ∧
          Track.opens pub U initial = 1 ∧
            (avg fun c => U.event (Track.check pub) (Track.probe c) initial fun z => Track.recover c z = some g) = 1
-/
#guard_msgs (whitespace := lax) in
#check @Track.perfect

/--
info: @Track.honest : ∀ {s : FirstFold.Setup} (g : Grid) {r : Request} {H : OuterAir.Oracle 9} {ctx : OuterGkr.Context}
  {pre : ByteArray} (run : requestWith H ctx (commit s g) pre = some r),
  r.value = eval r.point (packed 9 (asTrace g)) →
    have p := { coords := r.point, size := ⋯ };
    have pub := Track.honestPrefix s g r p;
    have U := Strategy.deterministic (Track.send g);
    Track.oneShot pub U initial = 1 ∧
      Track.advantage pub U initial = 0 ∧
        Track.recode pub U initial = 0 ∧
          Track.opens pub U initial = 1 ∧
            (avg fun c => U.event (Track.check pub) (Track.probe c) initial fun z => Track.recover c z = some g) = 1
-/
#guard_msgs (whitespace := lax) in
#check @Track.honest

/--
info: 'Cryptix.CertiAkita.Quantum.Track.anchor' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.anchor

/--
info: 'Cryptix.CertiAkita.Quantum.Track.neighbor' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.neighbor

/--
info: 'Cryptix.CertiAkita.Quantum.Track.marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.marginal

/--
info: 'Cryptix.CertiAkita.Quantum.Track.deployed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.deployed

/--
info: 'Cryptix.CertiAkita.Quantum.Track.digest_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.digest_marginal

/--
info: 'Cryptix.CertiAkita.Quantum.Track.batch_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.batch_marginal

/--
info: 'Cryptix.CertiAkita.Quantum.Track.sample_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.sample_valid

/--
info: 'Cryptix.CertiAkita.Quantum.Track.distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.distinct

/--
info: 'Cryptix.CertiAkita.Quantum.Track.vary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.vary

/--
info: 'Cryptix.CertiAkita.Quantum.Track.fork' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.fork

/--
info: 'Cryptix.CertiAkita.Quantum.Track.outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.outcome

/--
info: 'Cryptix.CertiAkita.Quantum.Track.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.disjoint

/--
info: 'Cryptix.CertiAkita.Quantum.Track.response_injective' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.response_injective

/--
info: 'Cryptix.CertiAkita.Quantum.Track.accepted_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.accepted_mass

/--
info: 'Cryptix.CertiAkita.Quantum.Track.mass_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.mass_bounds

/--
info: 'Cryptix.CertiAkita.Quantum.Track.identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.identity

/--
info: 'Cryptix.CertiAkita.Quantum.Track.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.fixed

/--
info: 'Cryptix.CertiAkita.Quantum.Track.uniform_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.uniform_accept

/--
info: 'Cryptix.CertiAkita.Quantum.Track.baseline' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.baseline

/--
info: 'Cryptix.CertiAkita.Quantum.Track.average_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.average_identity

/--
info: 'Cryptix.CertiAkita.Quantum.Track.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.bounds

/--
info: 'Cryptix.CertiAkita.Quantum.Track.extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.extraction

/--
info: 'Cryptix.CertiAkita.Quantum.Track.common_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.common_basis

/--
info: 'Cryptix.CertiAkita.Quantum.Track.original' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.original

/--
info: 'Cryptix.CertiAkita.Quantum.Track.honest_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.honest_mass

/--
info: 'Cryptix.CertiAkita.Quantum.Track.perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.perfect

/--
info: 'Cryptix.CertiAkita.Quantum.Track.honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Track.honest
