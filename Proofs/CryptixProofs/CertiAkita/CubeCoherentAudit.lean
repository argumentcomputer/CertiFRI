import CryptixProofs.CertiAkita.CubeLinear
import CryptixProofs.CertiAkita.CubeRanges

/-! Conditional coherent and readout bounds on the eight-coordinate word. -/

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis →
  Type :=
fun x => List.brecOn x Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins._f
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis :=
List.finRange 8
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.word : (ds :
    List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) →
  Cryptix.CertiAkita.Quantum.Track.Seed →
    Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds → List Cryptix.CertiAkita.Quantum.Track.Seed :=
fun x x_1 x_2 =>
  List.brecOn (motive := fun x =>
    Cryptix.CertiAkita.Quantum.Track.Seed →
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins x → List Cryptix.CertiAkita.Quantum.Track.Seed)
    x Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.word._f x_1 x_2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.word

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half : (ds :
    List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) →
  Cryptix.CertiAkita.Quantum.Track.Seed →
    Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds → List Cryptix.CertiAkita.Quantum.Track.Seed :=
fun x x_1 x_2 =>
  List.brecOn (motive := fun x =>
    Cryptix.CertiAkita.Quantum.Track.Seed →
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins x → List Cryptix.CertiAkita.Quantum.Track.Seed)
    x Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half._f x_1 x_2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action.{u_1} : {H : Type u_1} →
  (Cryptix.CertiAkita.Quantum.Track.Seed → H → H) →
    (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) →
      Cryptix.CertiAkita.Quantum.Track.Seed → Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds → H → H :=
fun {H} P ds c u x =>
  Cryptix.CertiAkita.Quantum.sequential P x (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.word ds c u)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.energy.{u_1} : {H : Type u_1} →
  [inst : NormedAddCommGroup H] →
    [InnerProductSpace ℝ H] →
      (Cryptix.CertiAkita.Quantum.Track.Seed → H → H) →
        (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) →
          Cryptix.CertiAkita.Quantum.Track.Seed → Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds → H → ℝ :=
fun {H} [NormedAddCommGroup H] [InnerProductSpace ℝ H] P ds c u x =>
  inner ℝ x (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action P ds c u x)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.energy

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator.{u_1} : {H : Type u_1} →
  [inst : NormedAddCommGroup H] →
    [inst_1 : InnerProductSpace ℝ H] →
      (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H) →
        (∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) (x y : H), inner ℝ (P c x) (y - P c y) = 0) →
          (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) →
            Cryptix.CertiAkita.Quantum.Track.Seed →
              Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds → H →L[ℝ] H :=
fun {H} [NormedAddCommGroup H] [InnerProductSpace ℝ H] P ortho ds c u =>
  let L := { toFun := Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action P ds c u, map_add' := ⋯, map_smul' := ⋯ };
  L.mkContinuous 1 ⋯
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.joint : {T : Type} →
  [Fintype T] →
    Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis →
      (Cryptix.CertiAkita.Quantum.Track.Seed → T → Cryptix.CertiAkita.Quantum.Track.Seed → T → ℝ) → ℝ :=
fun {T} [Fintype T] i f =>
  Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.pairAvg i fun c d =>
    Cryptix.CertiFRI.Oracle.Program.avg fun l => Cryptix.CertiFRI.Oracle.Program.avg fun r => f c l d r
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.joint

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean.{u_1} : {H : Type u_1} →
  [inst : NormedAddCommGroup H] →
    [InnerProductSpace ℝ H] →
      (Cryptix.CertiAkita.Quantum.Track.Seed → H → H) →
        List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis → H → ℝ :=
fun {H} [NormedAddCommGroup H] [InnerProductSpace ℝ H] P ds x =>
  Cryptix.CertiFRI.Oracle.Program.avg fun c =>
    Cryptix.CertiFRI.Oracle.Program.avg fun u => Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.energy P ds c u x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coherent : {S : Type} →
  [inst : Fintype S] →
    Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
      Cryptix.CertiAkita.OuterAir.Paired.Ticket →
        Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
            Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply →
          Cryptix.CertiAkita.Quantum.State S → List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis → ℝ :=
fun {S} [Fintype S] s t U x ds =>
  Cryptix.CertiFRI.Oracle.Program.avg fun c =>
    Cryptix.CertiFRI.Oracle.Program.avg fun u =>
      ‖U.coherent (Cryptix.CertiAkita.Quantum.Track.Adaptive.check s t)
            (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half ds c u) x‖ ^
        2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coherent

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.replacement : (ds :
    List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) →
  Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds → Cryptix.CertiAkita.Quantum.Track.Seed :=
fun x x_1 =>
  List.brecOn (motive := fun x =>
    Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins x → Cryptix.CertiAkita.Quantum.Track.Seed) x
    Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.replacement._f x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.replacement

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Fresh : (ds :
    List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) →
  Cryptix.CertiAkita.Quantum.Track.Seed → Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds → Prop :=
fun ds c u =>
  ∀ (i : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis),
    c i ≠ Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.replacement ds u i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Fresh

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.tape : Cryptix.CertiAkita.Quantum.Track.Seed →
  Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes →
    Fin (3280 + 1) → Cryptix.CertiAkita.Quantum.Track.Seed :=
fun c u =>
  Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.tabulate✝
    (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes c u) ⋯
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.tape

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.retained : {S : Type} →
  [inst : Fintype S] →
    Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
      Cryptix.CertiAkita.OuterAir.Paired.Ticket →
        Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
            Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply →
          Cryptix.CertiAkita.Quantum.State S → ℝ :=
fun {S} [Fintype S] s t U x =>
  Cryptix.CertiFRI.Oracle.Program.avg fun c =>
    Cryptix.CertiFRI.Oracle.Program.avg fun u =>
      if
          Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Fresh Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes c
            u then
        ‖U.coherent (Cryptix.CertiAkita.Quantum.Track.Adaptive.check s t)
              (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes c
                u)
              x‖ ^
          2
      else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.retained

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recorded : {S : Type} →
  [inst : Fintype S] →
    Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
      Cryptix.CertiAkita.OuterAir.Paired.Ticket →
        Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
            Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply →
          Cryptix.CertiAkita.Quantum.State S → ℝ :=
fun {S} [Fintype S] s t U x =>
  Cryptix.CertiFRI.Oracle.Program.avg fun c =>
    Cryptix.CertiFRI.Oracle.Program.avg fun u =>
      if
          Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Fresh Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes c
            u then
        U.mass (Cryptix.CertiAkita.Quantum.Track.Adaptive.check s t)
          (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.tape c u) x
      else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recorded

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readGame : {S : Type} →
  [inst : Fintype S] →
    Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
      Cryptix.CertiAkita.OuterAir.Paired.Ticket →
        Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
            Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply →
          Cryptix.CertiAkita.Quantum.State S → Bool → ℝ :=
fun {S} [Fintype S] s t U x read =>
  Cryptix.CertiFRI.Oracle.Program.avg fun c =>
    Cryptix.CertiFRI.Oracle.Program.avg fun u =>
      if
          Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Fresh Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes c
            u then
        U.oneReadout (Cryptix.CertiAkita.Quantum.Track.Adaptive.check s t)
          (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.tape c u) x read
      else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readGame

/--
info: def Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.advantage : {S : Type} →
  [inst : Fintype S] →
    Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
      Cryptix.CertiAkita.OuterAir.Paired.Ticket →
        Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
            Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply →
          Cryptix.CertiAkita.Quantum.State S → ℝ :=
fun {S} [Fintype S] s t U x =>
  |Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readGame s t U x false -
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readGame s t U x true|
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.advantage

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coins_avg : ∀ (i : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis)
  (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis)
  (f : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins (i :: ds) → ℝ),
  Cryptix.CertiFRI.Oracle.Program.avg f =
    Cryptix.CertiFRI.Oracle.Program.avg fun a =>
      Cryptix.CertiFRI.Oracle.Program.avg fun l => Cryptix.CertiFRI.Oracle.Program.avg fun r => f (a, l, r)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coins_avg

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.palindrome : ∀
  (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds),
  (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.word ds c u).reverse =
    Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.word ds c u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.palindrome

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.word_length : ∀
  (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds),
  (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.word ds c u).length = 3 ^ ds.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.word_length

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half_length : ∀
  (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds),
  2 * (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half ds c u).length = 3 ^ ds.length + 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half_length

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.costs : ∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes),
  (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.word Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes c u).length =
      6561 ∧
    (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes c
          u).length =
      3281
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.costs

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coins_card : ∀
  (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis),
  Fintype.card (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds) =
    Fintype.card Cryptix.CertiAkita.Qrom.Word ^ (2 ^ ds.length - 1)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coins_card

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coins_eight : Fintype.card
    (Cryptix.CertiAkita.Quantum.Track.Seed ×
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes) =
  Fintype.card Cryptix.CertiAkita.Qrom.Word ^ 263
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coins_eight

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action_step : ∀ {H : Type u_1}
  (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H) (i : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis)
  (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (a : Cryptix.CertiAkita.Qrom.Word) (l r : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds) (x : H),
  Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action P (i :: ds) c (a, l, r) x =
    Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action P ds c l
      (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action P ds
        (Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.replace i c a) r
        (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action P ds c l x))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action_step

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.self_adjoint : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H),
  (∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) (x y : H), inner ℝ (P c x) (y - P c y) = 0) →
    ∀ (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (c : Cryptix.CertiAkita.Quantum.Track.Seed)
      (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds) (x y : H),
      inner ℝ x (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action P ds c u y) =
        inner ℝ (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action P ds c u x) y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.self_adjoint

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half_energy : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H),
  (∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) (x y : H), inner ℝ (P c x) (y - P c y) = 0) →
    ∀ (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (c : Cryptix.CertiAkita.Quantum.Track.Seed)
      (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds) (x : H),
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.energy P ds c u x =
        ‖Cryptix.CertiAkita.Quantum.sequential P x (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half ds c u)‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half_energy

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.positive : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H),
  (∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) (x y : H), inner ℝ (P c x) (y - P c y) = 0) →
    ∀ (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (c : Cryptix.CertiAkita.Quantum.Track.Seed)
      (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds) (x : H),
      0 ≤ Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.energy P ds c u x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.positive

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.contraction : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H),
  (∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) (x y : H), inner ℝ (P c x) (y - P c y) = 0) →
    ∀ (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (c : Cryptix.CertiAkita.Quantum.Track.Seed)
      (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds) (x : H),
      ‖Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action P ds c u x‖ ≤ ‖x‖
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.contraction

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_apply : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H)
  (ortho : ∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) (x y : H), inner ℝ (P c x) (y - P c y) = 0)
  (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds) (x : H),
  (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator P ortho ds c u) x =
    Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action P ds c u x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_apply

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_positive : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H)
  (ortho : ∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) (x y : H), inner ℝ (P c x) (y - P c y) = 0)
  (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds),
  (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator P ortho ds c u).IsPositive
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_positive

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_bound : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H)
  (ortho : ∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) (x y : H), inner ℝ (P c x) (y - P c y) = 0)
  (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds),
  ‖Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator P ortho ds c u‖ ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_bound

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_adjoint : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H)
  (ortho : ∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) (x y : H), inner ℝ (P c x) (y - P c y) = 0)
  (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds) [inst_2 : CompleteSpace H],
  IsSelfAdjoint (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator P ortho ds c u)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_adjoint

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.covariance : ∀ {T : Type} [inst : Fintype T]
  (i : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) {H : Type u_1} [inst_1 : NormedAddCommGroup H]
  [inst_2 : InnerProductSpace ℝ H] (f : Cryptix.CertiAkita.Quantum.Track.Seed → T → H),
  0 ≤ Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.joint i fun c l d r => inner ℝ (f d r) (f c l)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.covariance

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.joint_step : ∀ (i : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis)
  (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis)
  (f :
    Cryptix.CertiAkita.Quantum.Track.Seed →
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds →
        Cryptix.CertiAkita.Quantum.Track.Seed → Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds → ℝ),
  Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.joint i f =
    Cryptix.CertiFRI.Oracle.Program.avg fun c =>
      Cryptix.CertiFRI.Oracle.Program.avg fun u =>
        have v := u;
        f c v.2.1 (Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.replace i c v.1) v.2.2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.joint_step

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.supporting : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (B : H → H),
  (∀ (a b : H), inner ℝ a (B b) = inner ℝ (B a) b) →
    (∀ (a : H), 0 ≤ inner ℝ a (B a)) →
      ∀ (x y : H) (r : ℝ),
        2 * r * inner ℝ (B x - r • x) (y - r • x) + r ^ 2 * inner ℝ x (B x) + 2 * r ^ 2 * inner ℝ x y -
            2 * r ^ 3 * ‖x‖ ^ 2 ≤
          inner ℝ y (B y)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.supporting

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_step : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H),
  (∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) (x y : H), inner ℝ (P c x) (y - P c y) = 0) →
    ∀ (i : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis)
      (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (x : H),
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean P (i :: ds) x =
        Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.joint i fun c l d r =>
          Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.energy P ds d r
            (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action P ds c l x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_step

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_support : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H),
  (∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) (x y : H), inner ℝ (P c x) (y - P c y) = 0) →
    ∀ (i : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis)
      (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (x : H) {r : ℝ},
      0 ≤ r →
        3 * r ^ 2 * Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean P ds x - 2 * r ^ 3 * ‖x‖ ^ 2 ≤
          Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean P (i :: ds) x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_support

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_cube : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H),
  (∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) (x y : H), inner ℝ (P c x) (y - P c y) = 0) →
    ∀ (i : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis)
      (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (x : H),
      ‖x‖ ^ 2 = 1 →
        Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean P ds x ^ 3 ≤
          Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean P (i :: ds) x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_cube

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_power : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (P : Cryptix.CertiAkita.Quantum.Track.Seed → H → H),
  (∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) (x y : H), inner ℝ (P c x) (y - P c y) = 0) →
    ∀ (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (x : H),
      ‖x‖ ^ 2 = 1 →
        (Cryptix.CertiFRI.Oracle.Program.avg fun c => ‖P c x‖ ^ 2) ^ 3 ^ ds.length ≤
          Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean P ds x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_power

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coherent_power : ∀ {S : Type} [inst : Fintype S]
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (t : Cryptix.CertiAkita.OuterAir.Paired.Ticket)
  (U :
    Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply)
  (x : Cryptix.CertiAkita.Quantum.State S) (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis),
  ‖x‖ ^ 2 = 1 →
    Cryptix.CertiAkita.Quantum.Track.Adaptive.oneShot s t U x ^ 3 ^ ds.length ≤
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coherent s t U x ds
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coherent_power

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coherent_eight : ∀ {S : Type} [inst : Fintype S]
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (t : Cryptix.CertiAkita.OuterAir.Paired.Ticket)
  (U :
    Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply)
  (x : Cryptix.CertiAkita.Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    Cryptix.CertiAkita.Quantum.Track.Adaptive.oneShot s t U x ^ 6561 ≤
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coherent s t U x
        Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coherent_eight

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.replacement_avg : ∀
  (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis),
  ∀ i ∈ ds,
    ∀ (g : Cryptix.CertiAkita.Qrom.Word → ℝ),
      (Cryptix.CertiFRI.Oracle.Program.avg fun u =>
          g (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.replacement ds u i)) =
        Cryptix.CertiFRI.Oracle.Program.avg g
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.replacement_avg

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.direct : ∀
  (ds : List Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins ds),
  ∀ i ∈ ds,
    have d :=
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Pair.replace i c
        (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.replacement ds u i);
    d ∈ Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.word ds c u ∧
      d ∈ Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half ds c u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.direct

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.neighbors : ∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes),
  Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Fresh Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes c u →
    ∀ (i : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis),
      ∃ d ∈ Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes c u,
        ∀ (j : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis),
          Vector.get (Cryptix.CertiAkita.Quantum.Track.sample c) j ≠
              Vector.get (Cryptix.CertiAkita.Quantum.Track.sample d) j ↔
            j = i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.neighbors

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.anchor : ∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes),
  Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.tape c u 0 = c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.anchor

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.neighbor : ∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes),
  Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Fresh Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes c u →
    ∀ (i : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis),
      ∃ j,
        ∀ (k : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis),
          Vector.get (Cryptix.CertiAkita.Quantum.Track.sample c) k ≠
              Vector.get
                (Cryptix.CertiAkita.Quantum.Track.sample (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.tape c u j))
                k ↔
            k = i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.neighbor

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.tape_eq : ∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (u : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Coins Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes),
  List.ofFn (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.tape c u) =
    Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes c u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.tape_eq

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.diagonal : ∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed)
  (i : Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Axis) (a : ℝ),
  (Cryptix.CertiFRI.Oracle.Program.avg fun u =>
      if
          c i =
            Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.replacement
              Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes u i then
        a
      else 0) =
    a / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.diagonal

/--
info: Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.charge : ∀ (c : Cryptix.CertiAkita.Quantum.Track.Seed) {a : ℝ},
  0 ≤ a →
    (Cryptix.CertiFRI.Oracle.Program.avg fun u =>
        if
            Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.Fresh Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes c
              u then
          0
        else a) ≤
      8 * a / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.charge

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.repeat_bound : ∀ {S : Type} [inst : Fintype S]
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (t : Cryptix.CertiAkita.OuterAir.Paired.Ticket)
  (U :
    Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply)
  (x : Cryptix.CertiAkita.Quantum.State S),
  Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coherent s t U x Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.axes ≤
    Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.retained s t U x +
      8 * Cryptix.CertiAkita.Quantum.Track.Adaptive.oneShot s t U x / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.repeat_bound

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readout_identity : ∀ {S : Type} [inst : Fintype S]
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (t : Cryptix.CertiAkita.OuterAir.Paired.Ticket)
  (U :
    Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply)
  (x : Cryptix.CertiAkita.Quantum.State S),
  Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.retained s t U x =
    Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recorded s t U x +
      3280 *
        (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readGame s t U x false -
          Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readGame s t U x true)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readout_identity

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.signed : ∀ {S : Type} [inst : Fintype S]
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (t : Cryptix.CertiAkita.OuterAir.Paired.Ticket)
  (U :
    Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply)
  (x : Cryptix.CertiAkita.Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    Cryptix.CertiAkita.Quantum.Track.Adaptive.oneShot s t U x ^ 6561 ≤
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recorded s t U x +
          3280 *
            (Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readGame s t U x false -
              Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readGame s t U x true) +
        8 * Cryptix.CertiAkita.Quantum.Track.Adaptive.oneShot s t U x / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.signed

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.extraction : ∀ {S : Type} [inst : Fintype S]
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (t : Cryptix.CertiAkita.OuterAir.Paired.Ticket)
  (U :
    Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply)
  (x : Cryptix.CertiAkita.Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    Cryptix.CertiAkita.Quantum.Track.Adaptive.oneShot s t U x ^ 6561 ≤
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recorded s t U x +
          3280 * Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.advantage s t U x +
        8 * Cryptix.CertiAkita.Quantum.Track.Adaptive.oneShot s t U x / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.extraction

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recorded_bounds : ∀ {S : Type} [inst : Fintype S]
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (t : Cryptix.CertiAkita.OuterAir.Paired.Ticket)
  (U :
    Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply)
  (x : Cryptix.CertiAkita.Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    0 ≤ Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recorded s t U x ∧
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recorded s t U x ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recorded_bounds

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.read_bounds : ∀ {S : Type} [inst : Fintype S]
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (t : Cryptix.CertiAkita.OuterAir.Paired.Ticket)
  (U :
    Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply)
  (x : Cryptix.CertiAkita.Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    ∀ (read : Bool),
      0 ≤ Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readGame s t U x read ∧
        Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readGame s t U x read ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.read_bounds

/--
info: @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.advantage_bounds : ∀ {S : Type} [inst : Fintype S]
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (t : Cryptix.CertiAkita.OuterAir.Paired.Ticket)
  (U :
    Cryptix.CertiAkita.Quantum.Strategy S Cryptix.CertiAkita.Quantum.Track.Seed
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Reply)
  (x : Cryptix.CertiAkita.Quantum.State S),
  ‖x‖ ^ 2 = 1 →
    0 ≤ Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.advantage s t U x ∧
      Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.advantage s t U x ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.advantage_bounds

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coins_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coins_avg

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.palindrome' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.palindrome

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.word_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.word_length

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half_length

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.costs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.costs

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coins_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coins_card

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coins_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coins_eight

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action_step' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.action_step

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.self_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.self_adjoint

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.half_energy

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.positive

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.contraction

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_apply

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_positive

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_bound

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.operator_adjoint

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.covariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.covariance

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.joint_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.joint_step

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.supporting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.supporting

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_step

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_support

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_cube

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_power' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.mean_power

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coherent_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coherent_power

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coherent_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.coherent_eight

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.replacement_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.replacement_avg

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.direct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.direct

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.neighbors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.neighbors

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.anchor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.anchor

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.neighbor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.neighbor

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.tape_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.tape_eq

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.diagonal

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.charge

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.repeat_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.repeat_bound

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readout_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.readout_identity

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.signed

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.extraction

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recorded_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.recorded_bounds

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.read_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.read_bounds

/--
info: 'Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.advantage_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube.advantage_bounds
