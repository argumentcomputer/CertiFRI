import CryptixProofs.CertiAkita.BlindedJointTree

/-!
# Locks for the joint quantum observer at the first WHIR tree

The keyed distinguishing term is evaluated on this actual report
test. The fixed opened rows must be obtainable from the public data.
The algebraic challenge coins are independent uniform samples.
-/

open Cryptix.CertiAkita.BlindedHop

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Joint.Output : Type → Type → Type → Type → Type :=
fun A I J B => A → (J → Cryptix.CertiWHIR.WhirZk.Salt64) → Leaf.Oracle → (I → Cryptix.CertiWHIR.Qrom.WhirQromY) → B
-/
#guard_msgs (whitespace := lax) in
#print Joint.Output

/--
info: def Cryptix.CertiAkita.BlindedHop.Joint.test.{u_1} : {I J W A B : Type} →
  [inst : Fintype W] →
    {Ω : Type u_1} →
      [Fintype Ω] →
        Joint.Output A I J B →
          (B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY) →
            (B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) →
              (B → ℕ) →
                (Ω → A) →
                  (Ω → I → Leaf.Payload) →
                    (J → Cryptix.CertiWHIR.WhirZk.Salt64) → (I → Cryptix.CertiWHIR.WhirZk.Salt64) → ℝ :=
fun {I J W A B} [Fintype W] {Ω} [Fintype Ω] view obs aux q f rows shown hidden =>
  Cryptix.CertiFRI.Oracle.Program.avg fun r =>
    Cryptix.CertiFRI.Oracle.Program.avg fun H =>
      Salt.run (view (f r) shown) obs aux q H fun i => H (Leaf.key (rows r i) (hidden i))
-/
#guard_msgs (whitespace := lax) in
#print Joint.test

/--
info: def Cryptix.CertiAkita.BlindedHop.Joint.independent.{u_1} : {I J W A B : Type} →
  [Fintype I] →
    [DecidableEq I] →
      [Fintype J] →
        [DecidableEq J] →
          [inst : Fintype W] →
            {Ω : Type u_1} →
              [Fintype Ω] →
                Joint.Output A I J B →
                  (B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY) →
                    (B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) →
                      (B → ℕ) → (Ω → A) → (Ω → I → Leaf.Payload) → ℝ :=
fun {I J W A B} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W] {Ω} [Fintype Ω] view obs aux q f
    rows =>
  Cryptix.CertiFRI.Oracle.Program.avg fun shown =>
    Cryptix.CertiFRI.Oracle.Program.avg fun hidden => Joint.test view obs aux q f rows shown hidden
-/
#guard_msgs (whitespace := lax) in
#print Joint.independent

/--
info: def Cryptix.CertiAkita.BlindedHop.Joint.response : {I J W A B : Type} →
  [Fintype I] →
    [DecidableEq I] →
      [Fintype J] →
        [DecidableEq J] →
          [inst : Fintype W] →
            Joint.Output A I J B →
              (B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY) →
                (B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) → (B → ℕ) → A → ℝ :=
fun {I J W A B} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W] view obs aux q a =>
  Cryptix.CertiFRI.Oracle.Program.avg fun shown => Salt.ideal64 (view a shown) obs aux q
-/
#guard_msgs (whitespace := lax) in
#print Joint.response

/--
info: def Cryptix.CertiAkita.BlindedHop.Joint.simulated.{u_2} : {I J W A B : Type} →
  [Fintype I] →
    [DecidableEq I] →
      [Fintype J] →
        [DecidableEq J] →
          [inst : Fintype W] →
            {Ω' : Type u_2} →
              [Fintype Ω'] →
                Joint.Output A I J B →
                  (B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY) →
                    (B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) → (B → ℕ) → (Ω' → A) → ℝ :=
fun {I J W A B} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W] {Ω'} [Fintype Ω'] view obs aux q
    g =>
  Cryptix.CertiFRI.Zk.unifExpect g (Joint.response view obs aux q)
-/
#guard_msgs (whitespace := lax) in
#print Joint.simulated

/--
info: def Cryptix.CertiAkita.BlindedHop.Joint.tableTest.{u_1} : {I J W A B : Type} →
  [inst : Fintype W] →
    {Ω : Type u_1} →
      [Fintype Ω] →
        I ⊕ J ≃ Fin (2 ^ 24) →
          Joint.Output A I J B →
            (B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY) →
              (B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) →
                (B → ℕ) → (Ω → A) → (Ω → I → Leaf.Payload) → Keyed.Salts → ℝ :=
fun {I J W A B} [Fintype W] {Ω} [Fintype Ω] packing view obs aux q f rows =>
  Keyed.observe packing (Joint.test view obs aux q f rows)
-/
#guard_msgs (whitespace := lax) in
#print Joint.tableTest

/--
info: def Cryptix.CertiAkita.BlindedHop.Joint.keyed.{u_1} : {I J W A B : Type} →
  [inst : Fintype W] →
    {Ω : Type u_1} →
      [Fintype Ω] →
        I ⊕ J ≃ Fin (2 ^ 24) →
          Joint.Output A I J B →
            (B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY) →
              (B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) → (B → ℕ) → (Ω → A) → (Ω → I → Leaf.Payload) → ℝ :=
fun {I J W A B} [Fintype W] {Ω} [Fintype Ω] packing view obs aux q f rows =>
  Cryptix.CertiFRI.Oracle.Program.avg fun k => Joint.tableTest packing view obs aux q f rows (Keyed.derive k)
-/
#guard_msgs (whitespace := lax) in
#print Joint.keyed

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Joint.Coins : Type → Type :=
fun U => (Cryptix.CertiFRI.P3.Fp5Model × Cryptix.CertiFRI.P3.Fp5Model × Columns × Full) × U
-/
#guard_msgs (whitespace := lax) in
#print Joint.Coins

/--
info: def Cryptix.CertiAkita.BlindedHop.Joint.actual : {A : Type} →
  {k : ℕ} →
    {R U : Type} →
      Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
        Columns →
          (Fin k → Cryptix.CertiFRI.P3.GoldilocksField) →
            Downstream R →
              (Observer.Public k R → U → A) →
                (Cryptix.CertiFRI.P3.Fp5Model × Cryptix.CertiFRI.P3.Fp5Model × Columns × Full) × U → A :=
fun {A} {k} {R U} point polys xs rest wrap => wrapped wrap (tagged fun γ => tagged (real point polys xs rest γ))
-/
#guard_msgs (whitespace := lax) in
#print Joint.actual

/--
info: def Cryptix.CertiAkita.BlindedHop.Joint.ideal : {A : Type} →
  {k : ℕ} →
    {R U : Type} →
      Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
        Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
          (Fin k → Cryptix.CertiFRI.P3.GoldilocksField) →
            Downstream R →
              (Observer.Public k R → U → A) →
                (Cryptix.CertiFRI.P3.Fp5Model ×
                      Cryptix.CertiFRI.P3.Fp5Model × (Fin 20 → Fin k → Cryptix.CertiFRI.P3.GoldilocksField) × Full) ×
                    U →
                  A :=
fun {A} {k} {R U} point targets xs rest wrap => wrapped wrap (tagged fun γ => tagged (sim point targets xs rest γ))
-/
#guard_msgs (whitespace := lax) in
#print Joint.ideal

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Joint.Index : Type :=
Fin (2 ^ 24)
-/
#guard_msgs (whitespace := lax) in
#print Joint.Index

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Joint.Row : Type :=
Leaf.Row 0
-/
#guard_msgs (whitespace := lax) in
#print Joint.Row

/--
info: def Cryptix.CertiAkita.BlindedHop.Joint.treeTest.{u_1} : {Ω : Type u_1} →
  [Fintype Ω] →
    {A B W : Type} →
      [inst : Fintype W] →
        (opened : Finset Joint.Index) →
          (A → Leaf.Exposure opened → B) →
            (B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY) →
              (B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) →
                (B → ℕ) → (Ω → A) → (Ω → Joint.Index → Joint.Row) → Keyed.Salts → ℝ :=
fun {Ω} [Fintype Ω] {A B W} [Fintype W] opened finish obs aux q f rows σ =>
  Cryptix.CertiFRI.Oracle.Program.avg fun r =>
    Cryptix.CertiFRI.Oracle.Program.avg fun H =>
      have salts := fun j => σ ↑((Cryptix.CertiFRI.Zk.openedEquiv opened) j);
      have d := fun i =>
        have pos := ↑((Cryptix.CertiFRI.Zk.unopenedEquiv opened) i);
        H (Leaf.key (Leaf.payload (rows r pos)) (σ pos)) 0;
      have tree := Leaf.tree 24 opened (fun i => Leaf.payload (rows r ↑i)) salts H d;
      have b := finish (f r) tree;
      Observer.accept (obs b) (aux b) (q b) H
-/
#guard_msgs (whitespace := lax) in
#print Joint.treeTest

/--
info: def Cryptix.CertiAkita.BlindedHop.Joint.treeSim.{u_2} : {Ω' : Type u_2} →
  [Fintype Ω'] →
    {A B W : Type} →
      [inst : Fintype W] →
        (opened : Finset Joint.Index) →
          (A → Merkle.Shown opened → Joint.Row) →
            (A → Leaf.Exposure opened → B) →
              (B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY) →
                (B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) → (B → ℕ) → (Ω' → A) → ℝ :=
fun {Ω'} [Fintype Ω'] {A B W} [Fintype W] opened known finish obs aux q g =>
  Cryptix.CertiFRI.Zk.unifExpect g fun a =>
    Leaf.ideal 24 opened (fun i => Leaf.payload (known a i)) (fun t => obs (finish a t)) (fun t => aux (finish a t))
      fun t => q (finish a t)
-/
#guard_msgs (whitespace := lax) in
#print Joint.treeSim

/--
info: def Cryptix.CertiAkita.BlindedHop.Joint.output : {A B : Type} →
  (opened : Finset Joint.Index) →
    (A → Merkle.Shown opened → Joint.Row) →
      (A → Leaf.Exposure opened → B) →
        A → Merkle.Salts opened → Leaf.Oracle → (Merkle.Hidden opened → Cryptix.CertiWHIR.Qrom.WhirQromY) → B :=
fun {A B} opened known finish => Leaf.output 24 opened (fun a i => Leaf.payload (known a i)) finish
-/
#guard_msgs (whitespace := lax) in
#print Joint.output

/--
info: def Cryptix.CertiAkita.BlindedHop.Joint.unopened.{u_1} : {Ω : Type u_1} →
  (opened : Finset Joint.Index) → (Ω → Joint.Index → Joint.Row) → Ω → Merkle.Hidden opened → Leaf.Payload :=
fun {Ω} opened rows r => Leaf.hidden opened fun i => Leaf.payload (rows r i)
-/
#guard_msgs (whitespace := lax) in
#print Joint.unopened

/--
info: @Joint.test_bounds : ∀ {I J W A B : Type} [inst : Fintype W] {Ω : Type u_1} [inst_1 : Fintype Ω]
  (view : Joint.Output A I J B)
  (obs : B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) (q : B → ℕ) (f : Ω → A) (rows : Ω → I → Leaf.Payload)
  [Nonempty Ω] (shown : J → Cryptix.CertiWHIR.WhirZk.Salt64) (hidden : I → Cryptix.CertiWHIR.WhirZk.Salt64),
  0 ≤ Joint.test view obs aux q f rows shown hidden ∧ Joint.test view obs aux q f rows shown hidden ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Joint.test_bounds

/--
info: @Joint.response_bounds : ∀ {I J W A B : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] [inst_4 : Fintype W] (view : Joint.Output A I J B)
  (obs : B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) (q : B → ℕ) (a : A),
  0 ≤ Joint.response view obs aux q a ∧ Joint.response view obs aux q a ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Joint.response_bounds

/--
info: @Joint.hide : ∀ {I J W A B : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] [inst_4 : Fintype W] {Ω : Type u_1} [inst_5 : Fintype Ω] (view : Joint.Output A I J B)
  (obs : B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) (q : B → ℕ) (f : Ω → A) (rows : Ω → I → Leaf.Payload)
  [Nonempty Ω],
  Fintype.card I + Fintype.card J ≤ 2 ^ 24 →
    (∀ (b : B), q b ≤ 2 ^ 64) →
      (∀ (r : Ω) (shown : J → Cryptix.CertiWHIR.WhirZk.Salt64), Leaf.Off (rows r) shown (view (f r) shown)) →
        |Joint.independent view obs aux q f rows - Joint.simulated view obs aux q f| ≤ Leaf.rate
-/
#guard_msgs (whitespace := lax) in
#check @Joint.hide

/--
info: @Joint.compare : ∀ {I J W A B : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] [inst_4 : Fintype W] {Ω : Type u_1} {Ω' : Type u_2} [inst_5 : Fintype Ω]
  [inst_6 : Fintype Ω'] (view : Joint.Output A I J B)
  (obs : B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) (q : B → ℕ) (f : Ω → A) (rows : Ω → I → Leaf.Payload)
  [inst_7 : Fintype A] [Nonempty Ω] [Nonempty Ω'] (g : Ω' → A),
  Fintype.card I + Fintype.card J ≤ 2 ^ 24 →
    (∀ (b : B), q b ≤ 2 ^ 64) →
      (∀ (r : Ω) (shown : J → Cryptix.CertiWHIR.WhirZk.Salt64), Leaf.Off (rows r) shown (view (f r) shown)) →
        |Joint.independent view obs aux q f rows - Joint.simulated view obs aux q g| ≤
          Leaf.rate + Cryptix.CertiFRI.Zk.tvDist f g
-/
#guard_msgs (whitespace := lax) in
#check @Joint.compare

/--
info: @Joint.bounded : ∀ {I J W A B : Type} [inst : Fintype W] {Ω : Type u_1} [inst_1 : Fintype Ω]
  (packing : I ⊕ J ≃ Fin (2 ^ 24)) (view : Joint.Output A I J B)
  (obs : B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) (q : B → ℕ) (f : Ω → A) (rows : Ω → I → Leaf.Payload)
  [Nonempty Ω], Keyed.Bounded (Joint.tableTest packing view obs aux q f rows)
-/
#guard_msgs (whitespace := lax) in
#check @Joint.bounded

/--
info: @Joint.reduction : ∀ {I J W A B : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] [inst_4 : Fintype W] {Ω : Type u_1} {Ω' : Type u_2} [inst_5 : Fintype Ω]
  [inst_6 : Fintype Ω'] (packing : I ⊕ J ≃ Fin (2 ^ 24)) (view : Joint.Output A I J B)
  (obs : B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) (q : B → ℕ) (f : Ω → A) (rows : Ω → I → Leaf.Payload)
  [inst_7 : Fintype A] [Nonempty Ω] [Nonempty Ω'] (g : Ω' → A),
  (∀ (b : B), q b ≤ 2 ^ 64) →
    (∀ (r : Ω) (shown : J → Cryptix.CertiWHIR.WhirZk.Salt64), Leaf.Off (rows r) shown (view (f r) shown)) →
      |Joint.keyed packing view obs aux q f rows - Joint.simulated view obs aux q g| ≤
        Keyed.prfGap (Joint.tableTest packing view obs aux q f rows) + (Leaf.rate + Cryptix.CertiFRI.Zk.tvDist f g)
-/
#guard_msgs (whitespace := lax) in
#check @Joint.reduction

/--
info: @Joint.m22 : ∀ {I J W A B : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq J] [inst_4 : Fintype W] (packing : I ⊕ J ≃ Fin (2 ^ 24)) (view : Joint.Output A I J B)
  (obs : B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) (q : B → ℕ) {k : ℕ} {R U : Type} [Fintype R]
  [inst_6 : Fintype U] [Nonempty U] [Fintype A] {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5}
  {polys : Columns} {xs : Fin k → Cryptix.CertiFRI.P3.GoldilocksField},
  honest point targets polys →
    k ≤ sampleCap →
      Function.Injective xs →
        (∀ (i : Fin k), xs i ≠ 0) →
          ∀ (rest : Downstream R) (wrap : Observer.Public k R → U → A) (payload : Joint.Coins U → I → Leaf.Payload),
            (∀ (b : B), q b ≤ 2 ^ 64) →
              (∀ (r : Joint.Coins U) (shown : J → Cryptix.CertiWHIR.WhirZk.Salt64),
                  Leaf.Off (payload r) shown (view (Joint.actual point polys xs rest wrap r) shown)) →
                have a := Joint.actual point polys xs rest wrap;
                have b := Joint.ideal point targets xs rest wrap;
                have t := Joint.tableTest packing view obs aux q a payload;
                Keyed.Bounded t ∧
                  |Joint.keyed packing view obs aux q a payload - Joint.simulated view obs aux q b| ≤
                    Keyed.prfGap t + (Leaf.rate + 1 / 2 ^ 319)
-/
#guard_msgs (whitespace := lax) in
#check @Joint.m22

/--
info: @Joint.tree_eq : ∀ {Ω : Type u_1} [inst : Fintype Ω] {A B W : Type} [inst_1 : Fintype W] (opened : Finset Joint.Index)
  (known : A → Merkle.Shown opened → Joint.Row) (finish : A → Leaf.Exposure opened → B)
  (obs : B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) (q : B → ℕ) (f : Ω → A)
  (rows : Ω → Joint.Index → Joint.Row),
  (∀ (r : Ω) (i : Merkle.Shown opened), known (f r) i = rows r ↑i) →
    Joint.treeTest opened finish obs aux q f rows =
      Joint.tableTest (Leaf.partition opened) (Joint.output opened known finish) obs aux q f
        (Joint.unopened opened rows)
-/
#guard_msgs (whitespace := lax) in
#check @Joint.tree_eq

/--
info: @Joint.sim_eq : ∀ {Ω' : Type u_1} [inst : Fintype Ω'] {A B W : Type} [inst_1 : Fintype W] (opened : Finset Joint.Index)
  (known : A → Merkle.Shown opened → Joint.Row) (finish : A → Leaf.Exposure opened → B)
  (obs : B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) (q : B → ℕ) (g : Ω' → A),
  Joint.treeSim opened known finish obs aux q g = Joint.simulated (Joint.output opened known finish) obs aux q g
-/
#guard_msgs (whitespace := lax) in
#check @Joint.sim_eq

/--
info: Joint.statistical : Leaf.rate + 1 / 2 ^ 319 ≤ 1 / 2 ^ 178
-/
#guard_msgs (whitespace := lax) in
#check @Joint.statistical

/--
info: @Joint.first_tree : ∀ {A B W : Type} [inst : Fintype W] (opened : Finset Joint.Index)
  (known : A → Merkle.Shown opened → Joint.Row) (finish : A → Leaf.Exposure opened → B)
  (obs : B → Observer.Strategy Cryptix.CertiWHIR.Qrom.WhirQromX W Cryptix.CertiWHIR.Qrom.WhirQromY)
  (aux : B → Observer.Aux Cryptix.CertiWHIR.Qrom.WhirQromX W) (q : B → ℕ) {k : ℕ} {R U : Type} [Fintype R]
  [inst_2 : Fintype U] [Nonempty U] [Fintype A] {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5}
  {polys : Columns} {xs : Fin k → Cryptix.CertiFRI.P3.GoldilocksField},
  honest point targets polys →
    k ≤ sampleCap →
      Function.Injective xs →
        (∀ (i : Fin k), xs i ≠ 0) →
          ∀ (rest : Downstream R) (wrap : Observer.Public k R → U → A)
            (table : Joint.Coins U → Joint.Index → Joint.Row),
            (∀ (b : B), q b ≤ 2 ^ 64) →
              (∀ (r : (Cryptix.CertiFRI.P3.Fp5Model × Cryptix.CertiFRI.P3.Fp5Model × Columns × Full) × U)
                  (i : Merkle.Shown opened), known (Joint.actual point polys xs rest wrap r) i = table r ↑i) →
                have t := Joint.treeTest opened finish obs aux q (Joint.actual point polys xs rest wrap) table;
                have sim := Joint.treeSim opened known finish obs aux q (Joint.ideal point targets xs rest wrap);
                Keyed.Bounded t ∧
                  |(Cryptix.CertiFRI.Oracle.Program.avg fun key => t (Keyed.derive key)) - sim| ≤
                    Keyed.byteGap (Keyed.byteTest t) + (Leaf.rate + 1 / 2 ^ 319)
-/
#guard_msgs (whitespace := lax) in
#check @Joint.first_tree

/--
info: 'Cryptix.CertiAkita.BlindedHop.Joint.test_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Joint.test_bounds

/--
info: 'Cryptix.CertiAkita.BlindedHop.Joint.response_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Joint.response_bounds

/--
info: 'Cryptix.CertiAkita.BlindedHop.Joint.hide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Joint.hide

/--
info: 'Cryptix.CertiAkita.BlindedHop.Joint.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Joint.compare

/--
info: 'Cryptix.CertiAkita.BlindedHop.Joint.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Joint.bounded

/--
info: 'Cryptix.CertiAkita.BlindedHop.Joint.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Joint.reduction

/--
info: 'Cryptix.CertiAkita.BlindedHop.Joint.m22' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Joint.m22

/--
info: 'Cryptix.CertiAkita.BlindedHop.Joint.tree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Joint.tree_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Joint.sim_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Joint.sim_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Joint.statistical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Joint.statistical

/--
info: 'Cryptix.CertiAkita.BlindedHop.Joint.first_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Joint.first_tree
