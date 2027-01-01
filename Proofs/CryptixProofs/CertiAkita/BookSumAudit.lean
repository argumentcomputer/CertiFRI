import CryptixProofs.CertiAkita.BookComplete

/-! Compact sum-check replay and physical norm equations. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.BookSum.eval : Cryptix.CertiAkita.Fp128.F →
  List Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun x x_1 => List.brecOn x_1 (Cryptix.CertiAkita.BookSum.eval._f x)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.eval

/--
info: def Cryptix.CertiAkita.BookSum.standard : Cryptix.CertiAkita.Fp128.F →
  Cryptix.CertiAkita.Fp128.F → List Cryptix.CertiAkita.Fp128.F → List Cryptix.CertiAkita.Fp128.F :=
fun claim c0 tail => c0 :: List.foldl (fun x1 x2 => x1 - x2) (claim - c0 - c0) tail :: tail
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.standard

/--
info: def Cryptix.CertiAkita.BookSum.factored : Cryptix.CertiAkita.Fp128.F →
  Cryptix.CertiAkita.Fp128.F → List Cryptix.CertiAkita.Fp128.F → List Cryptix.CertiAkita.Fp128.F :=
fun claim tau body => (claim - tau * List.foldl (fun x1 x2 => x1 + x2) 0 body) :: body
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.factored

/--
info: def Cryptix.CertiAkita.BookSum.expand? : ℕ →
  Cryptix.CertiAkita.Fp128.F →
    Option Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Option (List Cryptix.CertiAkita.Fp128.F) :=
fun degree claim tau body =>
  if body.size = degree then
    match body.toList with
    | [] => none
    | c :: cs =>
      some
        (match tau with
        | none => Cryptix.CertiAkita.BookSum.standard claim c cs
        | some y => Cryptix.CertiAkita.BookSum.factored claim y (c :: cs))
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.expand?

/--
info: def Cryptix.CertiAkita.BookSum.round? : ℕ →
  Cryptix.CertiAkita.Fp128.F →
    Option Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Option Cryptix.CertiAkita.Fp128.F :=
fun degree claim tau body r =>
  Option.map (Cryptix.CertiAkita.BookSum.eval r) (Cryptix.CertiAkita.BookSum.expand? degree claim tau body)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.round?

/--
info: def Cryptix.CertiAkita.BookSum.standard? : ℕ →
  Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Option Cryptix.CertiAkita.Fp128.F :=
fun degree claim body r => Cryptix.CertiAkita.BookSum.round? degree claim none body r
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.standard?

/--
info: def Cryptix.CertiAkita.BookSum.factored? : ℕ →
  Cryptix.CertiAkita.Fp128.F →
    Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Option Cryptix.CertiAkita.Fp128.F :=
fun degree claim tau body r => Cryptix.CertiAkita.BookSum.round? degree claim (some tau) body r
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.factored?

/--
info: def Cryptix.CertiAkita.BookSum.shapeOK : ℕ → ℕ → Option (Array Cryptix.CertiAkita.Fp128.F) → Bool :=
fun rounds degree tau =>
  decide (0 < degree ∧ rounds < 2 ^ 32 ∧ rounds * degree < 2 ^ 64) &&
    match tau with
    | none => true
    | some xs => decide (0 < rounds ∧ xs.size = rounds)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.shapeOK

/--
info: def Cryptix.CertiAkita.BookSum.coordinates : ℕ →
  Option (Array Cryptix.CertiAkita.Fp128.F) → List (Option Cryptix.CertiAkita.Fp128.F) :=
fun rounds x =>
  match x with
  | none => List.replicate rounds none
  | some xs => List.map some xs.toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.coordinates

/--
info: def Cryptix.CertiAkita.BookSum.replayList? : ℕ →
  Cryptix.CertiAkita.Fp128.F →
    List (Option Cryptix.CertiAkita.Fp128.F) →
      List (Array Cryptix.CertiAkita.Fp128.F) → List Cryptix.CertiAkita.Fp128.F → Option Cryptix.CertiAkita.Fp128.F :=
fun degree x x_1 x_2 x_3 =>
  List.brecOn (motive := fun x =>
    Cryptix.CertiAkita.Fp128.F →
      List (Array Cryptix.CertiAkita.Fp128.F) → List Cryptix.CertiAkita.Fp128.F → Option Cryptix.CertiAkita.Fp128.F)
    x_1 (Cryptix.CertiAkita.BookSum.replayList?._f degree) x x_2 x_3
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.replayList?

/--
info: def Cryptix.CertiAkita.BookSum.replay? : ℕ →
  ℕ →
    Cryptix.CertiAkita.Fp128.F →
      Option (Array Cryptix.CertiAkita.Fp128.F) →
        Array (Array Cryptix.CertiAkita.Fp128.F) →
          Array Cryptix.CertiAkita.Fp128.F → Option Cryptix.CertiAkita.Fp128.F :=
fun rounds degree claim tau bodies challenges =>
  if
      (Cryptix.CertiAkita.BookSum.shapeOK rounds degree tau && bodies.size == rounds && challenges.size == rounds) =
        true then
    Cryptix.CertiAkita.BookSum.replayList? degree claim (Cryptix.CertiAkita.BookSum.coordinates rounds tau)
      bodies.toList challenges.toList
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.replay?

/--
info: def Cryptix.CertiAkita.BookSum.continue? : {A : Type} →
  ℕ →
    ℕ →
      Cryptix.CertiAkita.Fp128.F →
        Option (Array Cryptix.CertiAkita.Fp128.F) →
          Array (Array Cryptix.CertiAkita.Fp128.F) →
            Array Cryptix.CertiAkita.Fp128.F →
              (Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Option A) → Option A :=
fun {A} rounds degree claim tau bodies challenges finish => do
  let last ← Cryptix.CertiAkita.BookSum.replay? rounds degree claim tau bodies challenges
  finish last challenges
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.continue?

/--
info: def Cryptix.CertiAkita.BookSum.verify : ℕ →
  ℕ →
    Cryptix.CertiAkita.Fp128.F →
      Option (Array Cryptix.CertiAkita.Fp128.F) →
        Array (Array Cryptix.CertiAkita.Fp128.F) →
          Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Bool :=
fun rounds degree claim tau bodies challenges expected =>
  Cryptix.CertiAkita.BookSum.replay? rounds degree claim tau bodies challenges == some expected
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.verify

/--
info: def Cryptix.CertiAkita.BookSum.point? : ℕ →
  Array Cryptix.CertiAkita.Fp128.F → Option (Array Cryptix.CertiAkita.Fp128.F) :=
fun lowBits tau0 =>
  if lowBits ≤ tau0.size then
    have split := tau0.size - lowBits;
    some (tau0.extract split ++ tau0.extract 0 split)
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.point?

/--
info: def Cryptix.CertiAkita.BookSum.quartic : Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun x => x * (x - 2) * (x - 6) * (x - 12)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.quartic

/--
info: def Cryptix.CertiAkita.BookSum.leaf8 : ℕ →
  Array Cryptix.CertiAkita.Fp128.F →
    Array (Array Cryptix.CertiAkita.Fp128.F) → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Bool :=
fun rounds tau bodies challenges image =>
  Cryptix.CertiAkita.BookSum.verify rounds 4 0 (some tau) bodies challenges (Cryptix.CertiAkita.BookSum.quartic image)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.leaf8

/--
info: def Cryptix.CertiAkita.BookSum.root : ℕ →
  ℕ →
    Array Cryptix.CertiAkita.Fp128.F →
      Array (Array Cryptix.CertiAkita.Fp128.F) → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Bool :=
fun rounds lowBits tau0 bodies challenges image =>
  match Cryptix.CertiAkita.BookSum.point? lowBits tau0 with
  | none => false
  | some tau => Cryptix.CertiAkita.BookSum.leaf8 rounds tau bodies challenges image
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.root

/--
info: structure Cryptix.CertiAkita.BookSum.Pass : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookSum.Pass.bodies : Array (Array Cryptix.CertiAkita.Fp128.F)
  Cryptix.CertiAkita.BookSum.Pass.challenges : Array Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.BookSum.Pass.mk (bodies : Array (Array Cryptix.CertiAkita.Fp128.F))
    (challenges : Array Cryptix.CertiAkita.Fp128.F) : Cryptix.CertiAkita.BookSum.Pass
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Pass

/--
info: structure Cryptix.CertiAkita.BookSum.Product : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookSum.Product.pass : Cryptix.CertiAkita.BookSum.Pass
  Cryptix.CertiAkita.BookSum.Product.children : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookSum.Product.gamma : Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.BookSum.Product.mk (pass : Cryptix.CertiAkita.BookSum.Pass)
    (children : Array Cryptix.CertiAkita.Fp128.F) (gamma : Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.BookSum.Product
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Product

/--
info: structure Cryptix.CertiAkita.BookSum.Direct : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookSum.Direct.square : ℕ
  Cryptix.CertiAkita.BookSum.Direct.subclaims : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookSum.Direct.virtuals : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookSum.Direct.merge : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookSum.Direct.eta : Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.BookSum.Direct.mk (square : ℕ) (subclaims virtuals : Array Cryptix.CertiAkita.Fp128.F)
    (merge eta : Cryptix.CertiAkita.Fp128.F) : Cryptix.CertiAkita.BookSum.Direct
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Direct

/--
info: structure Cryptix.CertiAkita.BookSum.Level : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookSum.Level.rounds : ℕ
  Cryptix.CertiAkita.BookSum.Level.lowBits : ℕ
  Cryptix.CertiAkita.BookSum.Level.basis : ℕ
  Cryptix.CertiAkita.BookSum.Level.cap : Option ℕ
  Cryptix.CertiAkita.BookSum.Level.packing : Bool
constructor:
  Cryptix.CertiAkita.BookSum.Level.mk (rounds lowBits basis : ℕ) (cap : Option ℕ) (packing : Bool) :
    Cryptix.CertiAkita.BookSum.Level
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Level

/--
info: def Cryptix.CertiAkita.BookSum.levels : ℕ → Array Cryptix.CertiAkita.BookSum.Level :=
fun x =>
  match x with
  | 28 =>
    #[{ rounds := 26, lowBits := 6, basis := 8, cap := none, packing := true },
      { rounds := 23, lowBits := 6, basis := 8, cap := none, packing := true },
      { rounds := 21, lowBits := 6, basis := 8, cap := none, packing := false },
      { rounds := 19, lowBits := 6, basis := 32, cap := some 426755939, packing := false },
      { rounds := 17, lowBits := 6, basis := 64, cap := some 1516200567, packing := false },
      { rounds := 17, lowBits := 6, basis := 64, cap := some 2572867742, packing := false }]
  | 32 =>
    #[{ rounds := 28, lowBits := 7, basis := 8, cap := none, packing := true },
      { rounds := 24, lowBits := 6, basis := 8, cap := none, packing := true },
      { rounds := 21, lowBits := 6, basis := 8, cap := none, packing := false },
      { rounds := 20, lowBits := 6, basis := 8, cap := none, packing := false },
      { rounds := 19, lowBits := 6, basis := 32, cap := none, packing := false },
      { rounds := 17, lowBits := 6, basis := 64, cap := some 1253656419, packing := false },
      { rounds := 17, lowBits := 6, basis := 64, cap := some 2562482807, packing := false }]
  | 30 =>
    #[{ rounds := 27, lowBits := 7, basis := 8, cap := none, packing := true },
      { rounds := 23, lowBits := 6, basis := 8, cap := none, packing := true },
      { rounds := 21, lowBits := 6, basis := 8, cap := none, packing := false },
      { rounds := 20, lowBits := 6, basis := 8, cap := none, packing := false },
      { rounds := 19, lowBits := 6, basis := 32, cap := none, packing := false },
      { rounds := 17, lowBits := 6, basis := 64, cap := some 1186154339, packing := false },
      { rounds := 17, lowBits := 6, basis := 64, cap := some 2562482807, packing := false }]
  | x => #[]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.levels

/--
info: def Cryptix.CertiAkita.BookSum.arities? : ℕ → Option (List ℕ) :=
fun x =>
  match x with
  | 8 => some []
  | 32 => some [4]
  | 64 => some [2, 4]
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.arities?

/--
info: structure Cryptix.CertiAkita.BookSum.State : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookSum.State.tau : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookSum.State.claim : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookSum.State.weights : List Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.BookSum.State.mk (tau : Array Cryptix.CertiAkita.Fp128.F) (claim : Cryptix.CertiAkita.Fp128.F)
    (weights : List Cryptix.CertiAkita.Fp128.F) : Cryptix.CertiAkita.BookSum.State
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.State

/--
info: def Cryptix.CertiAkita.BookSum.powers : Cryptix.CertiAkita.Fp128.F →
  ℕ → Cryptix.CertiAkita.Fp128.F → List Cryptix.CertiAkita.Fp128.F :=
fun gamma x x_1 =>
  Nat.brecOn (motive := fun x => Cryptix.CertiAkita.Fp128.F → List Cryptix.CertiAkita.Fp128.F) x
    (Cryptix.CertiAkita.BookSum.powers._f gamma) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.powers

/--
info: def Cryptix.CertiAkita.BookSum.products : ℕ →
  List Cryptix.CertiAkita.Fp128.F → List Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun arity x x_1 =>
  List.brecOn (motive := fun x => List Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F) x
    (Cryptix.CertiAkita.BookSum.products._f arity) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.products

/--
info: def Cryptix.CertiAkita.BookSum.advance? : ℕ →
  ℕ → Cryptix.CertiAkita.BookSum.State → Cryptix.CertiAkita.BookSum.Product → Option Cryptix.CertiAkita.BookSum.State :=
fun rounds arity st p =>
  if
      p.children.size = arity * st.weights.length ∧
        Cryptix.CertiAkita.BookSum.verify rounds arity st.claim (some st.tau) p.pass.bodies p.pass.challenges
            (Cryptix.CertiAkita.BookSum.products arity st.weights p.children.toList) =
          true then
    some
      { tau := p.pass.challenges, claim := Cryptix.CertiAkita.BookSum.eval p.gamma p.children.toList,
        weights := Cryptix.CertiAkita.BookSum.powers p.gamma p.children.size 1 }
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.advance?

/--
info: def Cryptix.CertiAkita.BookSum.walk? : ℕ →
  List ℕ →
    List Cryptix.CertiAkita.BookSum.Product →
      Cryptix.CertiAkita.BookSum.State → Option Cryptix.CertiAkita.BookSum.State :=
fun rounds x x_1 x_2 =>
  List.brecOn (motive := fun x =>
    List Cryptix.CertiAkita.BookSum.Product →
      Cryptix.CertiAkita.BookSum.State → Option Cryptix.CertiAkita.BookSum.State)
    x (Cryptix.CertiAkita.BookSum.walk?._f rounds) x_1 x_2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.walk?

/--
info: def Cryptix.CertiAkita.BookSum.initial? : Cryptix.CertiAkita.BookSum.Level →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.BookSum.Product → Option Cryptix.CertiAkita.BookSum.State :=
fun level tau0 nodes => do
  guard ((tau0.size == level.rounds) = true)
  let arities ← Cryptix.CertiAkita.BookSum.arities? level.basis
  let tau ← Cryptix.CertiAkita.BookSum.point? level.lowBits tau0
  Cryptix.CertiAkita.BookSum.walk? level.rounds arities nodes.toList { tau := tau, claim := 0, weights := [1] }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.initial?

/--
info: def Cryptix.CertiAkita.BookSum.digitRoot : ℕ → Cryptix.CertiAkita.Fp128.F :=
fun k => Fin.ofNat Cryptix.CertiAkita.Fp128.q (k * (k + 1))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.digitRoot

/--
info: def Cryptix.CertiAkita.BookSum.limb : ℕ → Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun i x =>
  have k := 4 * i;
  (x - Cryptix.CertiAkita.BookSum.digitRoot k) * (x - Cryptix.CertiAkita.BookSum.digitRoot (k + 1)) *
      (x - Cryptix.CertiAkita.BookSum.digitRoot (k + 2)) *
    (x - Cryptix.CertiAkita.BookSum.digitRoot (k + 3))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.limb

/--
info: def Cryptix.CertiAkita.BookSum.leaf : Cryptix.CertiAkita.Fp128.F →
  ℕ → List Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun x x_1 x_2 =>
  List.brecOn (motive := fun x => ℕ → Cryptix.CertiAkita.Fp128.F) x_2 (Cryptix.CertiAkita.BookSum.leaf._f x) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.leaf

/--
info: def Cryptix.CertiAkita.BookSum.equality : List Cryptix.CertiAkita.Fp128.F →
  List Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun x x_1 =>
  List.brecOn (motive := fun x => List Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F) x
    Cryptix.CertiAkita.BookSum.equality._f x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.equality

/--
info: structure Cryptix.CertiAkita.BookSum.Endpoint : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookSum.Endpoint.point : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookSum.Endpoint.image : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookSum.Endpoint.physical : Option Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.BookSum.Endpoint.mk (point : Array Cryptix.CertiAkita.Fp128.F) (image : Cryptix.CertiAkita.Fp128.F)
    (physical : Option Cryptix.CertiAkita.Fp128.F) : Cryptix.CertiAkita.BookSum.Endpoint
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Endpoint

/--
info: def Cryptix.CertiAkita.BookSum.Direct.valid : Cryptix.CertiAkita.BookSum.Direct → ℕ → Bool :=
fun norm cap =>
  decide
    (norm.square ≤ cap ∧ norm.square < Cryptix.CertiAkita.Fp128.q ∧ norm.subclaims.size = 0 ∧ norm.virtuals.size = 1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Direct.valid

/--
info: def Cryptix.CertiAkita.BookSum.finish? : Cryptix.CertiAkita.BookSum.Level →
  Cryptix.CertiAkita.BookSum.State →
    Cryptix.CertiAkita.BookSum.Pass →
      Cryptix.CertiAkita.Fp128.F →
        Option Cryptix.CertiAkita.BookSum.Direct → Option Cryptix.CertiAkita.BookSum.Endpoint :=
fun level st p image norm =>
  have y := Cryptix.CertiAkita.BookSum.leaf image 0 st.weights;
  match level.cap, norm with
  | none, none =>
    if Cryptix.CertiAkita.BookSum.verify level.rounds 4 st.claim (some st.tau) p.bodies p.challenges y = true then
      some { point := p.challenges, image := image, physical := none }
    else none
  | some cap, some b =>
    have v := b.virtuals.getD 0 0;
    have initial := st.claim + b.merge * Fin.ofNat Cryptix.CertiAkita.Fp128.q b.square;
    have expected := Cryptix.CertiAkita.BookSum.equality st.tau.toList p.challenges.toList * y + b.merge * (v * v);
    if
        (b.valid cap && st.tau.size == level.rounds &&
            Cryptix.CertiAkita.BookSum.verify level.rounds 5 initial none p.bodies p.challenges expected) =
          true then
      some { point := p.challenges, image := image, physical := some (v * b.eta) }
    else none
  | x, x_1 => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.finish?

/--
info: def Cryptix.CertiAkita.BookSum.stage1? : ℕ →
  ℕ →
    Array Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.BookSum.Product →
        Cryptix.CertiAkita.BookSum.Pass →
          Cryptix.CertiAkita.Fp128.F →
            Option Cryptix.CertiAkita.BookSum.Direct → Option Cryptix.CertiAkita.BookSum.Endpoint :=
fun nv index tau0 nodes p image norm => do
  let level ← (Cryptix.CertiAkita.BookSum.levels nv)[index]?
  let st ← Cryptix.CertiAkita.BookSum.initial? level tau0 nodes
  Cryptix.CertiAkita.BookSum.finish? level st p image norm
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.stage1?

/--
info: def Cryptix.CertiAkita.BookSum.Shape : ℕ → ℕ → Option (Array Cryptix.CertiAkita.Fp128.F) → Prop :=
fun n d tau =>
  (0 < d ∧ n < 2 ^ 32 ∧ n * d < 2 ^ 64) ∧
    match tau with
    | none => True
    | some xs => 0 < n ∧ xs.size = n
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Shape

/--
info: def Cryptix.CertiAkita.BookSum.Accepted : ℕ →
  ℕ →
    Cryptix.CertiAkita.Fp128.F →
      Option (Array Cryptix.CertiAkita.Fp128.F) →
        Array (Array Cryptix.CertiAkita.Fp128.F) →
          Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Prop :=
fun n d claim tau bs rs last =>
  Cryptix.CertiAkita.BookSum.Shape n d tau ∧
    bs.size = n ∧
      rs.size = n ∧
        Cryptix.CertiAkita.BookSum.History d claim (Cryptix.CertiAkita.BookSum.coordinates n tau) bs.toList rs.toList
          last
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Accepted

/--
info: def Cryptix.CertiAkita.BookSum.Equation : ℕ →
  ℕ →
    Cryptix.CertiAkita.Fp128.F →
      Option (Array Cryptix.CertiAkita.Fp128.F) →
        Cryptix.CertiAkita.BookSum.Pass → Cryptix.CertiAkita.BookSum.K → Prop :=
fun n d claim tau p target =>
  ∃ last,
    Cryptix.CertiAkita.BookSum.Accepted n d claim tau p.bodies p.challenges last ∧
      Cryptix.CertiAkita.Fp128.Ext.scalar last = target
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Equation

/--
info: def Cryptix.CertiAkita.BookSum.Direct.Bounds : Cryptix.CertiAkita.BookSum.Direct → ℕ → Prop :=
fun d cap => d.square ≤ cap ∧ d.square < Cryptix.CertiAkita.Fp128.q ∧ d.subclaims.size = 0 ∧ d.virtuals.size = 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Direct.Bounds

/--
info: def Cryptix.CertiAkita.BookSum.Finish : Cryptix.CertiAkita.BookSum.Level →
  Cryptix.CertiAkita.BookSum.State →
    Cryptix.CertiAkita.BookSum.Pass →
      Cryptix.CertiAkita.Fp128.F →
        Option Cryptix.CertiAkita.BookSum.Direct → Cryptix.CertiAkita.BookSum.Endpoint → Prop :=
fun level st p image norm out =>
  have y :=
    Polynomial.eval (Cryptix.CertiAkita.Fp128.Ext.scalar image)
      (Cryptix.CertiAkita.BookSum.leafPolynomial 0 (List.map Cryptix.CertiAkita.Fp128.Ext.scalar st.weights));
  match level.cap, norm with
  | none, none =>
    Cryptix.CertiAkita.BookSum.Equation level.rounds 4 st.claim (some st.tau) p y ∧
      { point := p.challenges, image := image, physical := none } = out
  | some cap, some d =>
    have v := d.virtuals.getD 0 0;
    have claim := st.claim + d.merge * Fin.ofNat Cryptix.CertiAkita.Fp128.q d.square;
    have eq :=
      Cryptix.CertiAkita.BookSum.eqMle (List.map Cryptix.CertiAkita.Fp128.Ext.scalar st.tau.toList)
        (List.map Cryptix.CertiAkita.Fp128.Ext.scalar p.challenges.toList);
    ((d.Bounds cap ∧ st.tau.size = level.rounds) ∧
        Cryptix.CertiAkita.BookSum.Equation level.rounds 5 claim none p
          (eq * y +
            Cryptix.CertiAkita.Fp128.Ext.scalar d.merge *
              (Cryptix.CertiAkita.Fp128.Ext.scalar v * Cryptix.CertiAkita.Fp128.Ext.scalar v))) ∧
      { point := p.challenges, image := image, physical := some (v * d.eta) } = out
  | x, x_1 => False
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Finish

/--
info: def Cryptix.CertiAkita.BookSum.rootFactor : ℕ → Polynomial Cryptix.CertiAkita.BookSum.K :=
fun k => Polynomial.X - Polynomial.C ↑(k * (k + 1))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.rootFactor

/--
info: def Cryptix.CertiAkita.BookSum.quarticAt : ℕ → Polynomial Cryptix.CertiAkita.BookSum.K :=
fun i =>
  Cryptix.CertiAkita.BookSum.rootFactor (4 * i) * Cryptix.CertiAkita.BookSum.rootFactor (4 * i + 1) *
      Cryptix.CertiAkita.BookSum.rootFactor (4 * i + 2) *
    Cryptix.CertiAkita.BookSum.rootFactor (4 * i + 3)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.quarticAt

/--
info: def Cryptix.CertiAkita.BookSum.leafPolynomial : ℕ →
  List Cryptix.CertiAkita.BookSum.K → Polynomial Cryptix.CertiAkita.BookSum.K :=
fun x x_1 =>
  List.brecOn (motive := fun x => ℕ → Polynomial Cryptix.CertiAkita.BookSum.K) x_1
    Cryptix.CertiAkita.BookSum.leafPolynomial._f x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.leafPolynomial

/--
info: def Cryptix.CertiAkita.BookSum.eqMle : List Cryptix.CertiAkita.BookSum.K →
  List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K :=
fun xs ys => (List.zipWith (fun x y => x * y + (1 - x) * (1 - y)) xs ys).prod
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.eqMle

/--
info: def Cryptix.CertiAkita.BookSum.Walk : ℕ →
  List ℕ →
    List Cryptix.CertiAkita.BookSum.Product →
      Cryptix.CertiAkita.BookSum.State → Cryptix.CertiAkita.BookSum.State → Prop :=
fun n x x_1 x_2 x_3 =>
  List.brecOn (motive := fun x =>
    List Cryptix.CertiAkita.BookSum.Product →
      Cryptix.CertiAkita.BookSum.State → Cryptix.CertiAkita.BookSum.State → Prop)
    x (Cryptix.CertiAkita.BookSum.Walk._f n) x_1 x_2 x_3
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Walk

/--
info: def Cryptix.CertiAkita.BookSum.Prefix : Cryptix.CertiAkita.BookSum.Level →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.BookSum.Product → Cryptix.CertiAkita.BookSum.State → Prop :=
fun level tau0 nodes out =>
  tau0.size = level.rounds ∧
    ∃ ar,
      Cryptix.CertiAkita.BookSum.arities? level.basis = some ar ∧
        ∃ tau,
          Cryptix.CertiAkita.BookSum.point? level.lowBits tau0 = some tau ∧
            Cryptix.CertiAkita.BookSum.Walk level.rounds ar nodes.toList { tau := tau, claim := 0, weights := [1] } out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Prefix

/--
info: def Cryptix.CertiAkita.BookSum.geometric : Cryptix.CertiAkita.BookSum.K → ℕ → List Cryptix.CertiAkita.BookSum.K :=
fun gamma n => List.map (fun i => gamma ^ i) (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.geometric

/--
info: def Cryptix.CertiAkita.BookSum.batch : List Cryptix.CertiAkita.BookSum.K →
  List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K :=
fun ws xs => (List.zipWith (fun x1 x2 => x1 * x2) ws xs).sum
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.batch

/--
info: def Cryptix.CertiAkita.BookSum.blockSum : ℕ →
  List Cryptix.CertiAkita.BookSum.K → List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K :=
fun a x x_1 =>
  List.brecOn (motive := fun x => List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K) x
    (Cryptix.CertiAkita.BookSum.blockSum._f a) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.blockSum

/--
info: def Cryptix.CertiAkita.BookSum.ProductStep : ℕ →
  ℕ → Cryptix.CertiAkita.BookSum.State → Cryptix.CertiAkita.BookSum.Product → Cryptix.CertiAkita.BookSum.State → Prop :=
fun n a st p out =>
  p.children.size = a * st.weights.length ∧
    (∃ last,
        Cryptix.CertiAkita.BookSum.Accepted n a st.claim (some st.tau) p.pass.bodies p.pass.challenges last ∧
          Cryptix.CertiAkita.Fp128.Ext.scalar last =
            Cryptix.CertiAkita.BookSum.blockSum a (List.map Cryptix.CertiAkita.Fp128.Ext.scalar st.weights)
              (List.map Cryptix.CertiAkita.Fp128.Ext.scalar p.children.toList)) ∧
      out.tau = p.pass.challenges ∧
        Cryptix.CertiAkita.Fp128.Ext.scalar out.claim =
            Cryptix.CertiAkita.BookSum.batch
              (Cryptix.CertiAkita.BookSum.geometric (Cryptix.CertiAkita.Fp128.Ext.scalar p.gamma) p.children.size)
              (List.map Cryptix.CertiAkita.Fp128.Ext.scalar p.children.toList) ∧
          List.map Cryptix.CertiAkita.Fp128.Ext.scalar out.weights =
            Cryptix.CertiAkita.BookSum.geometric (Cryptix.CertiAkita.Fp128.Ext.scalar p.gamma) p.children.size
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.ProductStep

/--
info: def Cryptix.CertiAkita.BookSum.range8 : Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K :=
fun x => x * (x - 2) * (x - 6) * (x - 12)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.range8

/--
info: inductive Cryptix.CertiAkita.BookSum.Encoding : Option Cryptix.CertiAkita.Fp128.F →
  List Cryptix.CertiAkita.Fp128.F → List Cryptix.CertiAkita.Fp128.F → Prop
number of parameters: 0
constructors:
Cryptix.CertiAkita.BookSum.Encoding.plain : ∀ (a b : Cryptix.CertiAkita.Fp128.F) (xs : List Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSum.Encoding none (a :: xs) (a :: b :: xs)
Cryptix.CertiAkita.BookSum.Encoding.inner : ∀ (t a b : Cryptix.CertiAkita.Fp128.F)
  (xs : List Cryptix.CertiAkita.Fp128.F), Cryptix.CertiAkita.BookSum.Encoding (some t) (b :: xs) (a :: b :: xs)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Encoding

/--
info: def Cryptix.CertiAkita.BookSum.Round : ℕ →
  Cryptix.CertiAkita.Fp128.F →
    Option Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Prop :=
fun d claim tau body r last =>
  body.size = d ∧
    ∃ cs,
      Cryptix.CertiAkita.BookSum.Encoding tau body.toList cs ∧
        (Cryptix.CertiAkita.BookSum.polynomial cs).natDegree ≤ d ∧
          Cryptix.CertiAkita.BookSum.endpoints tau (Cryptix.CertiAkita.BookSum.polynomial cs) =
              Cryptix.CertiAkita.Fp128.Ext.scalar claim ∧
            Polynomial.eval (Cryptix.CertiAkita.Fp128.Ext.scalar r) (Cryptix.CertiAkita.BookSum.polynomial cs) =
              Cryptix.CertiAkita.Fp128.Ext.scalar last
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Round

/--
info: inductive Cryptix.CertiAkita.BookSum.History : ℕ →
  Cryptix.CertiAkita.Fp128.F →
    List (Option Cryptix.CertiAkita.Fp128.F) →
      List (Array Cryptix.CertiAkita.Fp128.F) → List Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Prop
number of parameters: 1
constructors:
Cryptix.CertiAkita.BookSum.History.nil : ∀ {d : ℕ} (h : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSum.History d h [] [] [] h
Cryptix.CertiAkita.BookSum.History.cons : ∀ {d : ℕ} {h h' last r : Cryptix.CertiAkita.Fp128.F}
  {t : Option Cryptix.CertiAkita.Fp128.F} {b : Array Cryptix.CertiAkita.Fp128.F}
  {ts : List (Option Cryptix.CertiAkita.Fp128.F)} {bs : List (Array Cryptix.CertiAkita.Fp128.F)}
  {rs : List Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.Round d h t b r h' →
    Cryptix.CertiAkita.BookSum.History d h' ts bs rs last →
      Cryptix.CertiAkita.BookSum.History d h (t :: ts) (b :: bs) (r :: rs) last
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.History

/--
info: @[reducible] def Cryptix.CertiAkita.BookSum.K : Type :=
ZMod Cryptix.CertiAkita.Fp128.q
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.K

/--
info: def Cryptix.CertiAkita.BookSum.polynomial : List Cryptix.CertiAkita.Fp128.F → Polynomial Cryptix.CertiAkita.BookSum.K :=
fun x => List.brecOn x Cryptix.CertiAkita.BookSum.polynomial._f
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.polynomial

/--
info: def Cryptix.CertiAkita.BookSum.endpoints : Option Cryptix.CertiAkita.Fp128.F →
  Polynomial Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K :=
fun tau p =>
  match tau with
  | none => Polynomial.eval 0 p + Polynomial.eval 1 p
  | some y =>
    (1 - Cryptix.CertiAkita.Fp128.Ext.scalar y) * Polynomial.eval 0 p +
      Cryptix.CertiAkita.Fp128.Ext.scalar y * Polynomial.eval 1 p
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.endpoints

/--
info: def Cryptix.CertiAkita.BookSum.Stage1 : ℕ →
  ℕ →
    Array Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.BookSum.Product →
        Cryptix.CertiAkita.BookSum.Pass →
          Cryptix.CertiAkita.Fp128.F →
            Option Cryptix.CertiAkita.BookSum.Direct → Cryptix.CertiAkita.BookSum.Endpoint → Prop :=
fun nv index tau0 nodes p image norm out =>
  ∃ level,
    (Cryptix.CertiAkita.BookSum.levels nv)[index]? = some level ∧
      ∃ st,
        Cryptix.CertiAkita.BookSum.Prefix level tau0 nodes st ∧
          Cryptix.CertiAkita.BookSum.Finish level st p image norm out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSum.Stage1

/--
info: @Cryptix.CertiAkita.BookSum.shape_iff : ∀ {n d : ℕ} {tau : Option (Array Cryptix.CertiAkita.Fp128.F)},
  Cryptix.CertiAkita.BookSum.shapeOK n d tau = true ↔ Cryptix.CertiAkita.BookSum.Shape n d tau
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.shape_iff

/--
info: @Cryptix.CertiAkita.BookSum.replay_iff : ∀ {n d : ℕ} {tau : Option (Array Cryptix.CertiAkita.Fp128.F)}
  {claim last : Cryptix.CertiAkita.Fp128.F} {bs : Array (Array Cryptix.CertiAkita.Fp128.F)}
  {rs : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.replay? n d claim tau bs rs = some last ↔
    Cryptix.CertiAkita.BookSum.Accepted n d claim tau bs rs last
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.replay_iff

/--
info: @Cryptix.CertiAkita.BookSum.continue_iff : ∀ {n d : ℕ} {tau : Option (Array Cryptix.CertiAkita.Fp128.F)}
  {claim : Cryptix.CertiAkita.Fp128.F} {bs : Array (Array Cryptix.CertiAkita.Fp128.F)}
  {rs : Array Cryptix.CertiAkita.Fp128.F} {A : Type}
  {finish : Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Option A} {out : A},
  Cryptix.CertiAkita.BookSum.continue? n d claim tau bs rs finish = some out ↔
    ∃ x, Cryptix.CertiAkita.BookSum.Accepted n d claim tau bs rs x ∧ finish x rs = some out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.continue_iff

/--
info: @Cryptix.CertiAkita.BookSum.verify_iff : ∀ {n d : ℕ} {tau : Option (Array Cryptix.CertiAkita.Fp128.F)}
  {claim last : Cryptix.CertiAkita.Fp128.F} {bs : Array (Array Cryptix.CertiAkita.Fp128.F)}
  {rs : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.verify n d claim tau bs rs last = true ↔
    Cryptix.CertiAkita.BookSum.Accepted n d claim tau bs rs last
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.verify_iff

/--
info: @Cryptix.CertiAkita.BookSum.Accepted.unique : ∀ {n d : ℕ} {tau : Option (Array Cryptix.CertiAkita.Fp128.F)}
  {claim last : Cryptix.CertiAkita.Fp128.F} {bs : Array (Array Cryptix.CertiAkita.Fp128.F)}
  {rs : Array Cryptix.CertiAkita.Fp128.F} {other : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.Accepted n d claim tau bs rs last →
    Cryptix.CertiAkita.BookSum.Accepted n d claim tau bs rs other → last = other
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Accepted.unique

/--
info: @Cryptix.CertiAkita.BookSum.Accepted.scalar_check : ∀ {n d : ℕ} {tau : Option (Array Cryptix.CertiAkita.Fp128.F)}
  {claim last : Cryptix.CertiAkita.Fp128.F} {bs : Array (Array Cryptix.CertiAkita.Fp128.F)}
  {rs : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.Accepted n d claim tau bs rs last →
    ∀ (other : Cryptix.CertiAkita.Fp128.F),
      Cryptix.CertiAkita.BookSum.verify n d claim tau bs rs other = true ↔
        Cryptix.CertiAkita.Fp128.Ext.scalar last = Cryptix.CertiAkita.Fp128.Ext.scalar other
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Accepted.scalar_check

/--
info: Cryptix.CertiAkita.BookSum.zero_standard : ∀ (claim : Cryptix.CertiAkita.Fp128.F) {d : ℕ},
  0 < d → Cryptix.CertiAkita.BookSum.replay? 0 d claim none #[] #[] = some claim
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.zero_standard

/--
info: Cryptix.CertiAkita.BookSum.zero_factored : ∀ (d : ℕ) (claim : Cryptix.CertiAkita.Fp128.F)
  (tau : Array Cryptix.CertiAkita.Fp128.F) (bs : Array (Array Cryptix.CertiAkita.Fp128.F))
  (rs : Array Cryptix.CertiAkita.Fp128.F), Cryptix.CertiAkita.BookSum.replay? 0 d claim (some tau) bs rs = none
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.zero_factored

/--
info: @Cryptix.CertiAkita.BookSum.equation_iff : ∀ {n d : ℕ} {claim expected : Cryptix.CertiAkita.Fp128.F}
  {tau : Option (Array Cryptix.CertiAkita.Fp128.F)} {p : Cryptix.CertiAkita.BookSum.Pass},
  Cryptix.CertiAkita.BookSum.verify n d claim tau p.bodies p.challenges expected = true ↔
    Cryptix.CertiAkita.BookSum.Equation n d claim tau p (Cryptix.CertiAkita.Fp128.Ext.scalar expected)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.equation_iff

/--
info: @Cryptix.CertiAkita.BookSum.Equation.shape : ∀ {n d : ℕ} {claim : Cryptix.CertiAkita.Fp128.F}
  {tau : Option (Array Cryptix.CertiAkita.Fp128.F)} {p : Cryptix.CertiAkita.BookSum.Pass}
  {y : Cryptix.CertiAkita.BookSum.K},
  Cryptix.CertiAkita.BookSum.Equation n d claim tau p y → p.bodies.size = n ∧ p.challenges.size = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Equation.shape

/--
info: @Cryptix.CertiAkita.BookSum.checked_return : ∀ {A : Type} {ok : Bool} {x y : A},
  (if ok = true then some x else none) = some y ↔ ok = true ∧ x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.checked_return

/--
info: @Cryptix.CertiAkita.BookSum.Direct.valid_iff : ∀ {d : Cryptix.CertiAkita.BookSum.Direct} {cap : ℕ},
  d.valid cap = true ↔ d.Bounds cap
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Direct.valid_iff

/--
info: @Cryptix.CertiAkita.BookSum.Direct.Bounds.canonical : ∀ {d : Cryptix.CertiAkita.BookSum.Direct} {cap : ℕ},
  d.Bounds cap → (Cryptix.CertiAkita.Fp128.Ext.scalar (Fin.ofNat Cryptix.CertiAkita.Fp128.q d.square)).val = d.square
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Direct.Bounds.canonical

/--
info: @Cryptix.CertiAkita.BookSum.finish_iff : ∀ {level : Cryptix.CertiAkita.BookSum.Level}
  {st : Cryptix.CertiAkita.BookSum.State} {p : Cryptix.CertiAkita.BookSum.Pass} {image : Cryptix.CertiAkita.Fp128.F}
  {norm : Option Cryptix.CertiAkita.BookSum.Direct} {out : Cryptix.CertiAkita.BookSum.Endpoint},
  Cryptix.CertiAkita.BookSum.finish? level st p image norm = some out ↔
    Cryptix.CertiAkita.BookSum.Finish level st p image norm out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.finish_iff

/--
info: @Cryptix.CertiAkita.BookSum.Finish.shape : ∀ {level : Cryptix.CertiAkita.BookSum.Level}
  {st : Cryptix.CertiAkita.BookSum.State} {p : Cryptix.CertiAkita.BookSum.Pass} {image : Cryptix.CertiAkita.Fp128.F}
  {norm : Option Cryptix.CertiAkita.BookSum.Direct} {out : Cryptix.CertiAkita.BookSum.Endpoint},
  Cryptix.CertiAkita.BookSum.Finish level st p image norm out →
    p.bodies.size = level.rounds ∧
      p.challenges.size = level.rounds ∧
        out.point = p.challenges ∧ out.image = image ∧ out.physical.isSome = level.cap.isSome
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Finish.shape

/--
info: @Cryptix.CertiAkita.BookSum.Finish.physical : ∀ {level : Cryptix.CertiAkita.BookSum.Level}
  {st : Cryptix.CertiAkita.BookSum.State} {p : Cryptix.CertiAkita.BookSum.Pass} {image : Cryptix.CertiAkita.Fp128.F}
  {out : Cryptix.CertiAkita.BookSum.Endpoint} {cap : ℕ} {d : Cryptix.CertiAkita.BookSum.Direct},
  level.cap = some cap →
    Cryptix.CertiAkita.BookSum.Finish level st p image (some d) out →
      d.Bounds cap ∧
        (Cryptix.CertiAkita.Fp128.Ext.scalar (Fin.ofNat Cryptix.CertiAkita.Fp128.q d.square)).val = d.square ∧
          Cryptix.CertiAkita.Fp128.Ext.scalar (st.claim + d.merge * Fin.ofNat Cryptix.CertiAkita.Fp128.q d.square) =
              Cryptix.CertiAkita.Fp128.Ext.scalar st.claim + Cryptix.CertiAkita.Fp128.Ext.scalar d.merge * ↑d.square ∧
            Option.map Cryptix.CertiAkita.Fp128.Ext.scalar out.physical =
              some
                (Cryptix.CertiAkita.Fp128.Ext.scalar (d.virtuals.getD 0 0) * Cryptix.CertiAkita.Fp128.Ext.scalar d.eta)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Finish.physical

/--
info: Cryptix.CertiAkita.BookSum.scalar_nat : ∀ (n : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Fin.ofNat Cryptix.CertiAkita.Fp128.q n) = ↑n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.scalar_nat

/--
info: Cryptix.CertiAkita.BookSum.quarticAt_degree : ∀ (i : ℕ), (Cryptix.CertiAkita.BookSum.quarticAt i).natDegree ≤ 4
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.quarticAt_degree

/--
info: Cryptix.CertiAkita.BookSum.leafPolynomial_degree : ∀ (i : ℕ) (weights : List Cryptix.CertiAkita.BookSum.K),
  (Cryptix.CertiAkita.BookSum.leafPolynomial i weights).natDegree ≤ 4
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.leafPolynomial_degree

/--
info: Cryptix.CertiAkita.BookSum.limb_scalar : ∀ (i : ℕ) (x : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookSum.limb i x) =
    Polynomial.eval (Cryptix.CertiAkita.Fp128.Ext.scalar x) (Cryptix.CertiAkita.BookSum.quarticAt i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.limb_scalar

/--
info: Cryptix.CertiAkita.BookSum.leaf_scalar : ∀ (x : Cryptix.CertiAkita.Fp128.F) (i : ℕ)
  (ws : List Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookSum.leaf x i ws) =
    Polynomial.eval (Cryptix.CertiAkita.Fp128.Ext.scalar x)
      (Cryptix.CertiAkita.BookSum.leafPolynomial i (List.map Cryptix.CertiAkita.Fp128.Ext.scalar ws))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.leaf_scalar

/--
info: Cryptix.CertiAkita.BookSum.leaf_singleton : ∀ (x : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSum.leaf x 0 [1] = Cryptix.CertiAkita.BookSum.quartic x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.leaf_singleton

/--
info: Cryptix.CertiAkita.BookSum.equality_scalar : ∀ (xs ys : List Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookSum.equality xs ys) =
    Cryptix.CertiAkita.BookSum.eqMle (List.map Cryptix.CertiAkita.Fp128.Ext.scalar xs)
      (List.map Cryptix.CertiAkita.Fp128.Ext.scalar ys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.equality_scalar

/--
info: @Cryptix.CertiAkita.BookSum.walk_iff : ∀ {n : ℕ} {ar : List ℕ} {ps : List Cryptix.CertiAkita.BookSum.Product}
  {st out : Cryptix.CertiAkita.BookSum.State},
  Cryptix.CertiAkita.BookSum.walk? n ar ps st = some out ↔ Cryptix.CertiAkita.BookSum.Walk n ar ps st out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.walk_iff

/--
info: @Cryptix.CertiAkita.BookSum.Walk.shape : ∀ {n : ℕ} {ar : List ℕ} {ps : List Cryptix.CertiAkita.BookSum.Product}
  {st out : Cryptix.CertiAkita.BookSum.State},
  Cryptix.CertiAkita.BookSum.Walk n ar ps st out →
    st.tau.size = n → ps.length = ar.length ∧ out.tau.size = n ∧ out.weights.length = ar.prod * st.weights.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Walk.shape

/--
info: @Cryptix.CertiAkita.BookSum.initial_iff : ∀ {level : Cryptix.CertiAkita.BookSum.Level}
  {tau0 : Array Cryptix.CertiAkita.Fp128.F} {nodes : Array Cryptix.CertiAkita.BookSum.Product}
  {out : Cryptix.CertiAkita.BookSum.State},
  Cryptix.CertiAkita.BookSum.initial? level tau0 nodes = some out ↔
    Cryptix.CertiAkita.BookSum.Prefix level tau0 nodes out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.initial_iff

/--
info: @Cryptix.CertiAkita.BookSum.arities_leaves : ∀ {basis : ℕ} {ar : List ℕ},
  Cryptix.CertiAkita.BookSum.arities? basis = some ar → ar.prod * 8 = basis
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.arities_leaves

/--
info: @Cryptix.CertiAkita.BookSum.Prefix.shape : ∀ {level : Cryptix.CertiAkita.BookSum.Level}
  {tau0 : Array Cryptix.CertiAkita.Fp128.F} {nodes : Array Cryptix.CertiAkita.BookSum.Product}
  {out : Cryptix.CertiAkita.BookSum.State},
  Cryptix.CertiAkita.BookSum.Prefix level tau0 nodes out →
    out.tau.size = level.rounds ∧
      out.weights.length * 8 = level.basis ∧
        ∃ ar, Cryptix.CertiAkita.BookSum.arities? level.basis = some ar ∧ nodes.size = ar.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Prefix.shape

/--
info: @Cryptix.CertiAkita.BookSum.Prefix.unique : ∀ {level : Cryptix.CertiAkita.BookSum.Level}
  {tau0 : Array Cryptix.CertiAkita.Fp128.F} {nodes : Array Cryptix.CertiAkita.BookSum.Product}
  {out other : Cryptix.CertiAkita.BookSum.State},
  Cryptix.CertiAkita.BookSum.Prefix level tau0 nodes out →
    Cryptix.CertiAkita.BookSum.Prefix level tau0 nodes other → out = other
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Prefix.unique

/--
info: Cryptix.CertiAkita.BookSum.powers_scalar_aux : ∀ (gamma : Cryptix.CertiAkita.Fp128.F) (n : ℕ)
  (w : Cryptix.CertiAkita.Fp128.F),
  List.map Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookSum.powers gamma n w) =
    List.map (fun i => Cryptix.CertiAkita.Fp128.Ext.scalar w * Cryptix.CertiAkita.Fp128.Ext.scalar gamma ^ i)
      (List.range n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.powers_scalar_aux

/--
info: Cryptix.CertiAkita.BookSum.powers_scalar : ∀ (gamma : Cryptix.CertiAkita.Fp128.F) (n : ℕ),
  List.map Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookSum.powers gamma n 1) =
    Cryptix.CertiAkita.BookSum.geometric (Cryptix.CertiAkita.Fp128.Ext.scalar gamma) n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.powers_scalar

/--
info: Cryptix.CertiAkita.BookSum.powers_length : ∀ (gamma : Cryptix.CertiAkita.Fp128.F) (n : ℕ)
  (w : Cryptix.CertiAkita.Fp128.F), (Cryptix.CertiAkita.BookSum.powers gamma n w).length = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.powers_length

/--
info: Cryptix.CertiAkita.BookSum.batch_eval_aux : ∀ (gamma : Cryptix.CertiAkita.Fp128.F)
  (xs : List Cryptix.CertiAkita.Fp128.F) (w : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSum.batch
      (List.map Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookSum.powers gamma xs.length w))
      (List.map Cryptix.CertiAkita.Fp128.Ext.scalar xs) =
    Cryptix.CertiAkita.Fp128.Ext.scalar w *
      Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookSum.eval gamma xs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.batch_eval_aux

/--
info: Cryptix.CertiAkita.BookSum.batch_eval : ∀ (gamma : Cryptix.CertiAkita.Fp128.F) (xs : List Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookSum.eval gamma xs) =
    Cryptix.CertiAkita.BookSum.batch
      (Cryptix.CertiAkita.BookSum.geometric (Cryptix.CertiAkita.Fp128.Ext.scalar gamma) xs.length)
      (List.map Cryptix.CertiAkita.Fp128.Ext.scalar xs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.batch_eval

/--
info: Cryptix.CertiAkita.BookSum.mul_fold : ∀ (xs : List Cryptix.CertiAkita.Fp128.F) (seed : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (List.foldl (fun x1 x2 => x1 * x2) seed xs) =
    Cryptix.CertiAkita.Fp128.Ext.scalar seed * (List.map Cryptix.CertiAkita.Fp128.Ext.scalar xs).prod
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.mul_fold

/--
info: Cryptix.CertiAkita.BookSum.products_scalar : ∀ (a : ℕ) (ws xs : List Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookSum.products a ws xs) =
    Cryptix.CertiAkita.BookSum.blockSum a (List.map Cryptix.CertiAkita.Fp128.Ext.scalar ws)
      (List.map Cryptix.CertiAkita.Fp128.Ext.scalar xs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.products_scalar

/--
info: @Cryptix.CertiAkita.BookSum.advance_iff : ∀ {n a : ℕ} {st out : Cryptix.CertiAkita.BookSum.State}
  {p : Cryptix.CertiAkita.BookSum.Product},
  Cryptix.CertiAkita.BookSum.advance? n a st p = some out ↔ Cryptix.CertiAkita.BookSum.ProductStep n a st p out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.advance_iff

/--
info: @Cryptix.CertiAkita.BookSum.ProductStep.shape : ∀ {n a : ℕ} {st out : Cryptix.CertiAkita.BookSum.State}
  {p : Cryptix.CertiAkita.BookSum.Product},
  Cryptix.CertiAkita.BookSum.ProductStep n a st p out →
    st.tau.size = n ∧ out.tau.size = n ∧ out.weights.length = a * st.weights.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.ProductStep.shape

/--
info: @Cryptix.CertiAkita.BookSum.point_iff : ∀ {low : ℕ} {tau0 tau : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.point? low tau0 = some tau ↔
    low ≤ tau0.size ∧ tau = tau0.extract (tau0.size - low) ++ tau0.extract 0 (tau0.size - low)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.point_iff

/--
info: @Cryptix.CertiAkita.BookSum.point_size : ∀ {low : ℕ} {tau0 tau : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.point? low tau0 = some tau → tau.size = tau0.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.point_size

/--
info: Cryptix.CertiAkita.BookSum.quartic_eq : ∀ (x : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookSum.quartic x) =
    Cryptix.CertiAkita.BookSum.range8 (Cryptix.CertiAkita.Fp128.Ext.scalar x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.quartic_eq

/--
info: Cryptix.CertiAkita.BookSum.range8_roots : ∀ (x : Cryptix.CertiAkita.BookSum.K),
  Cryptix.CertiAkita.BookSum.range8 x = 0 ↔ x = 0 ∨ x = 2 ∨ x = 6 ∨ x = 12
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.range8_roots

/--
info: @Cryptix.CertiAkita.BookSum.leaf8_iff : ∀ {n : ℕ} {tau rs : Array Cryptix.CertiAkita.Fp128.F}
  {bs : Array (Array Cryptix.CertiAkita.Fp128.F)} {image : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.leaf8 n tau bs rs image = true ↔
    ∃ last,
      Cryptix.CertiAkita.BookSum.Accepted n 4 0 (some tau) bs rs last ∧
        Cryptix.CertiAkita.Fp128.Ext.scalar last =
          Cryptix.CertiAkita.BookSum.range8 (Cryptix.CertiAkita.Fp128.Ext.scalar image)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.leaf8_iff

/--
info: @Cryptix.CertiAkita.BookSum.root_iff : ∀ {n low : ℕ} {tau0 rs : Array Cryptix.CertiAkita.Fp128.F}
  {bs : Array (Array Cryptix.CertiAkita.Fp128.F)} {image : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.root n low tau0 bs rs image = true ↔
    ∃ t last,
      Cryptix.CertiAkita.BookSum.point? low tau0 = some t ∧
        Cryptix.CertiAkita.BookSum.Accepted n 4 0 (some t) bs rs last ∧
          Cryptix.CertiAkita.Fp128.Ext.scalar last =
            Cryptix.CertiAkita.BookSum.range8 (Cryptix.CertiAkita.Fp128.Ext.scalar image)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.root_iff

/--
info: @Cryptix.CertiAkita.BookSum.root_shape : ∀ {n low : ℕ} {tau0 rs : Array Cryptix.CertiAkita.Fp128.F}
  {bs : Array (Array Cryptix.CertiAkita.Fp128.F)} {image : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.root n low tau0 bs rs image = true →
    0 < n ∧ low ≤ n ∧ tau0.size = n ∧ bs.size = n ∧ rs.size = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.root_shape

/--
info: @Cryptix.CertiAkita.BookSum.Encoding.length : ∀ {t : Option Cryptix.CertiAkita.Fp128.F}
  {body cs : List Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.Encoding t body cs → cs.length = body.length + 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Encoding.length

/--
info: @Cryptix.CertiAkita.BookSum.expand_iff : ∀ {d : ℕ} {claim : Cryptix.CertiAkita.Fp128.F}
  {tau : Option Cryptix.CertiAkita.Fp128.F} {body : Array Cryptix.CertiAkita.Fp128.F}
  {cs : List Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.expand? d claim tau body = some cs ↔
    body.size = d ∧
      Cryptix.CertiAkita.BookSum.Encoding tau body.toList cs ∧
        Cryptix.CertiAkita.BookSum.endpoints tau (Cryptix.CertiAkita.BookSum.polynomial cs) =
          Cryptix.CertiAkita.Fp128.Ext.scalar claim
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.expand_iff

/--
info: @Cryptix.CertiAkita.BookSum.round_iff : ∀ {d : ℕ} {claim r last : Cryptix.CertiAkita.Fp128.F}
  {tau : Option Cryptix.CertiAkita.Fp128.F} {body : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.round? d claim tau body r = some last ↔
    Cryptix.CertiAkita.BookSum.Round d claim tau body r last
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.round_iff

/--
info: @Cryptix.CertiAkita.BookSum.list_iff : ∀ {d : ℕ} {claim last : Cryptix.CertiAkita.Fp128.F}
  {ts : List (Option Cryptix.CertiAkita.Fp128.F)} {bs : List (Array Cryptix.CertiAkita.Fp128.F)}
  {rs : List Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.replayList? d claim ts bs rs = some last ↔
    Cryptix.CertiAkita.BookSum.History d claim ts bs rs last
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.list_iff

/--
info: @Cryptix.CertiAkita.BookSum.History.unique : ∀ {d : ℕ} {claim x y : Cryptix.CertiAkita.Fp128.F}
  {ts : List (Option Cryptix.CertiAkita.Fp128.F)} {bs : List (Array Cryptix.CertiAkita.Fp128.F)}
  {rs : List Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSum.History d claim ts bs rs x → Cryptix.CertiAkita.BookSum.History d claim ts bs rs y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.History.unique

/--
info: Cryptix.CertiAkita.BookSum.scalar_injective : Function.Injective Cryptix.CertiAkita.Fp128.Ext.scalar
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.scalar_injective

/--
info: Cryptix.CertiAkita.BookSum.scalar_zero : Cryptix.CertiAkita.Fp128.Ext.scalar 0 = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.scalar_zero

/--
info: Cryptix.CertiAkita.BookSum.scalar_one : Cryptix.CertiAkita.Fp128.Ext.scalar 1 = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.scalar_one

/--
info: Cryptix.CertiAkita.BookSum.scalar_add : ∀ (x y : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (x + y) =
    Cryptix.CertiAkita.Fp128.Ext.scalar x + Cryptix.CertiAkita.Fp128.Ext.scalar y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.scalar_add

/--
info: Cryptix.CertiAkita.BookSum.scalar_sub : ∀ (x y : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (x - y) =
    Cryptix.CertiAkita.Fp128.Ext.scalar x - Cryptix.CertiAkita.Fp128.Ext.scalar y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.scalar_sub

/--
info: Cryptix.CertiAkita.BookSum.scalar_mul : ∀ (x y : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (x * y) =
    Cryptix.CertiAkita.Fp128.Ext.scalar x * Cryptix.CertiAkita.Fp128.Ext.scalar y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.scalar_mul

/--
info: Cryptix.CertiAkita.BookSum.evaluate : ∀ (x : Cryptix.CertiAkita.Fp128.F) (cs : List Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookSum.eval x cs) =
    Polynomial.eval (Cryptix.CertiAkita.Fp128.Ext.scalar x) (Cryptix.CertiAkita.BookSum.polynomial cs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.evaluate

/--
info: Cryptix.CertiAkita.BookSum.degree_bound : ∀ (cs : List Cryptix.CertiAkita.Fp128.F),
  (Cryptix.CertiAkita.BookSum.polynomial cs).natDegree ≤ cs.length - 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.degree_bound

/--
info: Cryptix.CertiAkita.BookSum.add_fold : ∀ (xs : List Cryptix.CertiAkita.Fp128.F) (a : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (List.foldl (fun x1 x2 => x1 + x2) a xs) =
    Cryptix.CertiAkita.Fp128.Ext.scalar a + Polynomial.eval 1 (Cryptix.CertiAkita.BookSum.polynomial xs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.add_fold

/--
info: Cryptix.CertiAkita.BookSum.sub_fold : ∀ (xs : List Cryptix.CertiAkita.Fp128.F) (a : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (List.foldl (fun x1 x2 => x1 - x2) a xs) =
    Cryptix.CertiAkita.Fp128.Ext.scalar a - Polynomial.eval 1 (Cryptix.CertiAkita.BookSum.polynomial xs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.sub_fold

/--
info: Cryptix.CertiAkita.BookSum.linear_iff : ∀ (claim a b : Cryptix.CertiAkita.Fp128.F)
  (xs : List Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSum.endpoints none (Cryptix.CertiAkita.BookSum.polynomial (a :: b :: xs)) =
      Cryptix.CertiAkita.Fp128.Ext.scalar claim ↔
    b = List.foldl (fun x1 x2 => x1 - x2) (claim - a - a) xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.linear_iff

/--
info: Cryptix.CertiAkita.BookSum.constant_iff : ∀ (claim tau a : Cryptix.CertiAkita.Fp128.F)
  (xs : List Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSum.endpoints (some tau) (Cryptix.CertiAkita.BookSum.polynomial (a :: xs)) =
      Cryptix.CertiAkita.Fp128.Ext.scalar claim ↔
    a = claim - tau * List.foldl (fun x1 x2 => x1 + x2) 0 xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.constant_iff

/--
info: @Cryptix.CertiAkita.BookSum.stage1_iff : ∀ {nv index : ℕ} {tau0 : Array Cryptix.CertiAkita.Fp128.F}
  {nodes : Array Cryptix.CertiAkita.BookSum.Product} {p : Cryptix.CertiAkita.BookSum.Pass}
  {image : Cryptix.CertiAkita.Fp128.F} {norm : Option Cryptix.CertiAkita.BookSum.Direct}
  {out : Cryptix.CertiAkita.BookSum.Endpoint},
  Cryptix.CertiAkita.BookSum.stage1? nv index tau0 nodes p image norm = some out ↔
    Cryptix.CertiAkita.BookSum.Stage1 nv index tau0 nodes p image norm out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.stage1_iff

/--
info: @Cryptix.CertiAkita.BookSum.stage1_at : ∀ {nv index : ℕ} {tau0 : Array Cryptix.CertiAkita.Fp128.F}
  {nodes : Array Cryptix.CertiAkita.BookSum.Product} {p : Cryptix.CertiAkita.BookSum.Pass}
  {image : Cryptix.CertiAkita.Fp128.F} {norm : Option Cryptix.CertiAkita.BookSum.Direct}
  {out : Cryptix.CertiAkita.BookSum.Endpoint} {level : Cryptix.CertiAkita.BookSum.Level},
  (Cryptix.CertiAkita.BookSum.levels nv)[index]? = some level →
    (Cryptix.CertiAkita.BookSum.Stage1 nv index tau0 nodes p image norm out ↔
      ∃ st,
        Cryptix.CertiAkita.BookSum.Prefix level tau0 nodes st ∧
          Cryptix.CertiAkita.BookSum.Finish level st p image norm out)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.stage1_at

/--
info: @Cryptix.CertiAkita.BookSum.Stage1.unique : ∀ {nv index : ℕ} {tau0 : Array Cryptix.CertiAkita.Fp128.F}
  {nodes : Array Cryptix.CertiAkita.BookSum.Product} {p : Cryptix.CertiAkita.BookSum.Pass}
  {image : Cryptix.CertiAkita.Fp128.F} {norm : Option Cryptix.CertiAkita.BookSum.Direct}
  {out other : Cryptix.CertiAkita.BookSum.Endpoint},
  Cryptix.CertiAkita.BookSum.Stage1 nv index tau0 nodes p image norm out →
    Cryptix.CertiAkita.BookSum.Stage1 nv index tau0 nodes p image norm other → out = other
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Stage1.unique

/--
info: @Cryptix.CertiAkita.BookSum.Stage1.shape : ∀ {nv index : ℕ} {tau0 : Array Cryptix.CertiAkita.Fp128.F}
  {nodes : Array Cryptix.CertiAkita.BookSum.Product} {p : Cryptix.CertiAkita.BookSum.Pass}
  {image : Cryptix.CertiAkita.Fp128.F} {norm : Option Cryptix.CertiAkita.BookSum.Direct}
  {out : Cryptix.CertiAkita.BookSum.Endpoint} {level : Cryptix.CertiAkita.BookSum.Level},
  Cryptix.CertiAkita.BookSum.Stage1 nv index tau0 nodes p image norm out →
    (Cryptix.CertiAkita.BookSum.levels nv)[index]? = some level →
      tau0.size = level.rounds ∧
        p.bodies.size = level.rounds ∧
          out.point.size = level.rounds ∧
            out.point = p.challenges ∧ out.image = image ∧ out.physical.isSome = level.cap.isSome
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Stage1.shape

/--
info: @Cryptix.CertiAkita.BookSum.Stage1.direct : ∀ {nv index : ℕ} {tau0 : Array Cryptix.CertiAkita.Fp128.F}
  {nodes : Array Cryptix.CertiAkita.BookSum.Product} {p : Cryptix.CertiAkita.BookSum.Pass}
  {image : Cryptix.CertiAkita.Fp128.F} {out : Cryptix.CertiAkita.BookSum.Endpoint}
  {level : Cryptix.CertiAkita.BookSum.Level} {d : Cryptix.CertiAkita.BookSum.Direct} {cap : ℕ},
  Cryptix.CertiAkita.BookSum.Stage1 nv index tau0 nodes p image (some d) out →
    (Cryptix.CertiAkita.BookSum.levels nv)[index]? = some level →
      level.cap = some cap →
        ∃ st,
          Cryptix.CertiAkita.BookSum.Prefix level tau0 nodes st ∧
            st.weights.length * 8 = level.basis ∧
              d.Bounds cap ∧
                (Cryptix.CertiAkita.Fp128.Ext.scalar (Fin.ofNat Cryptix.CertiAkita.Fp128.q d.square)).val = d.square ∧
                  Cryptix.CertiAkita.Fp128.Ext.scalar
                        (st.claim + d.merge * Fin.ofNat Cryptix.CertiAkita.Fp128.q d.square) =
                      Cryptix.CertiAkita.Fp128.Ext.scalar st.claim +
                        Cryptix.CertiAkita.Fp128.Ext.scalar d.merge * ↑d.square ∧
                    Option.map Cryptix.CertiAkita.Fp128.Ext.scalar out.physical =
                      some
                        (Cryptix.CertiAkita.Fp128.Ext.scalar (d.virtuals.getD 0 0) *
                          Cryptix.CertiAkita.Fp128.Ext.scalar d.eta)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.Stage1.direct

/--
info: @Cryptix.CertiAkita.BookSum.stage1_root_iff : ∀ {nv index : ℕ} {tau0 : Array Cryptix.CertiAkita.Fp128.F}
  {p : Cryptix.CertiAkita.BookSum.Pass} {image : Cryptix.CertiAkita.Fp128.F} {level : Cryptix.CertiAkita.BookSum.Level},
  (Cryptix.CertiAkita.BookSum.levels nv)[index]? = some level →
    level.basis = 8 →
      level.cap = none →
        (Cryptix.CertiAkita.BookSum.stage1? nv index tau0 #[] p image none =
            some { point := p.challenges, image := image, physical := none } ↔
          Cryptix.CertiAkita.BookSum.root level.rounds level.lowBits tau0 p.bodies p.challenges image = true)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSum.stage1_root_iff

/--
info: 'Cryptix.CertiAkita.BookSum.shape_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.shape_iff

/--
info: 'Cryptix.CertiAkita.BookSum.replay_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.replay_iff

/--
info: 'Cryptix.CertiAkita.BookSum.continue_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.continue_iff

/--
info: 'Cryptix.CertiAkita.BookSum.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.verify_iff

/--
info: 'Cryptix.CertiAkita.BookSum.Accepted.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Accepted.unique

/--
info: 'Cryptix.CertiAkita.BookSum.Accepted.scalar_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Accepted.scalar_check

/--
info: 'Cryptix.CertiAkita.BookSum.zero_standard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.zero_standard

/--
info: 'Cryptix.CertiAkita.BookSum.zero_factored' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.zero_factored

/--
info: 'Cryptix.CertiAkita.BookSum.equation_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.equation_iff

/--
info: 'Cryptix.CertiAkita.BookSum.Equation.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Equation.shape

/--
info: 'Cryptix.CertiAkita.BookSum.checked_return' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.checked_return

/--
info: 'Cryptix.CertiAkita.BookSum.Direct.valid_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Direct.valid_iff

/--
info: 'Cryptix.CertiAkita.BookSum.Direct.Bounds.canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Direct.Bounds.canonical

/--
info: 'Cryptix.CertiAkita.BookSum.finish_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.finish_iff

/--
info: 'Cryptix.CertiAkita.BookSum.Finish.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Finish.shape

/--
info: 'Cryptix.CertiAkita.BookSum.Finish.physical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Finish.physical

/--
info: 'Cryptix.CertiAkita.BookSum.scalar_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.scalar_nat

/--
info: 'Cryptix.CertiAkita.BookSum.quarticAt_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.quarticAt_degree

/--
info: 'Cryptix.CertiAkita.BookSum.leafPolynomial_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.leafPolynomial_degree

/--
info: 'Cryptix.CertiAkita.BookSum.limb_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.limb_scalar

/--
info: 'Cryptix.CertiAkita.BookSum.leaf_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.leaf_scalar

/--
info: 'Cryptix.CertiAkita.BookSum.leaf_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.leaf_singleton

/--
info: 'Cryptix.CertiAkita.BookSum.equality_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.equality_scalar

/--
info: 'Cryptix.CertiAkita.BookSum.walk_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.walk_iff

/--
info: 'Cryptix.CertiAkita.BookSum.Walk.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Walk.shape

/--
info: 'Cryptix.CertiAkita.BookSum.initial_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.initial_iff

/--
info: 'Cryptix.CertiAkita.BookSum.arities_leaves' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.arities_leaves

/--
info: 'Cryptix.CertiAkita.BookSum.Prefix.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Prefix.shape

/--
info: 'Cryptix.CertiAkita.BookSum.Prefix.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Prefix.unique

/--
info: 'Cryptix.CertiAkita.BookSum.powers_scalar_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.powers_scalar_aux

/--
info: 'Cryptix.CertiAkita.BookSum.powers_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.powers_scalar

/--
info: 'Cryptix.CertiAkita.BookSum.powers_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.powers_length

/--
info: 'Cryptix.CertiAkita.BookSum.batch_eval_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.batch_eval_aux

/--
info: 'Cryptix.CertiAkita.BookSum.batch_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.batch_eval

/--
info: 'Cryptix.CertiAkita.BookSum.mul_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.mul_fold

/--
info: 'Cryptix.CertiAkita.BookSum.products_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.products_scalar

/--
info: 'Cryptix.CertiAkita.BookSum.advance_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.advance_iff

/--
info: 'Cryptix.CertiAkita.BookSum.ProductStep.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.ProductStep.shape

/--
info: 'Cryptix.CertiAkita.BookSum.point_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.point_iff

/--
info: 'Cryptix.CertiAkita.BookSum.point_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.point_size

/--
info: 'Cryptix.CertiAkita.BookSum.quartic_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.quartic_eq

/--
info: 'Cryptix.CertiAkita.BookSum.range8_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.range8_roots

/--
info: 'Cryptix.CertiAkita.BookSum.leaf8_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.leaf8_iff

/--
info: 'Cryptix.CertiAkita.BookSum.root_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.root_iff

/--
info: 'Cryptix.CertiAkita.BookSum.root_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.root_shape

/--
info: 'Cryptix.CertiAkita.BookSum.Encoding.length' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Encoding.length

/--
info: 'Cryptix.CertiAkita.BookSum.expand_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.expand_iff

/--
info: 'Cryptix.CertiAkita.BookSum.round_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.round_iff

/--
info: 'Cryptix.CertiAkita.BookSum.list_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.list_iff

/--
info: 'Cryptix.CertiAkita.BookSum.History.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.History.unique

/--
info: 'Cryptix.CertiAkita.BookSum.scalar_injective' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.scalar_injective

/--
info: 'Cryptix.CertiAkita.BookSum.scalar_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.scalar_zero

/--
info: 'Cryptix.CertiAkita.BookSum.scalar_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.scalar_one

/--
info: 'Cryptix.CertiAkita.BookSum.scalar_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.scalar_add

/--
info: 'Cryptix.CertiAkita.BookSum.scalar_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.scalar_sub

/--
info: 'Cryptix.CertiAkita.BookSum.scalar_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.scalar_mul

/--
info: 'Cryptix.CertiAkita.BookSum.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.evaluate

/--
info: 'Cryptix.CertiAkita.BookSum.degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.degree_bound

/--
info: 'Cryptix.CertiAkita.BookSum.add_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.add_fold

/--
info: 'Cryptix.CertiAkita.BookSum.sub_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.sub_fold

/--
info: 'Cryptix.CertiAkita.BookSum.linear_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.linear_iff

/--
info: 'Cryptix.CertiAkita.BookSum.constant_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.constant_iff

/--
info: 'Cryptix.CertiAkita.BookSum.stage1_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.stage1_iff

/--
info: 'Cryptix.CertiAkita.BookSum.stage1_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.stage1_at

/--
info: 'Cryptix.CertiAkita.BookSum.Stage1.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Stage1.unique

/--
info: 'Cryptix.CertiAkita.BookSum.Stage1.shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Stage1.shape

/--
info: 'Cryptix.CertiAkita.BookSum.Stage1.direct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.Stage1.direct

/--
info: 'Cryptix.CertiAkita.BookSum.stage1_root_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSum.stage1_root_iff
