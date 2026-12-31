import CryptixProofs.CertiAkita.MutableProgress

/-! Guards on both directions of the compressed query and the final recording estimate. -/

set_option pp.proofs true

/--
info: structure Cryptix.CertiAkita.Qrom.MutableProgress.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [Fintype X] [DecidableEq X]
  [Fintype Y] (bad : (X → Option Y) → Prop) (N : ℕ) (ε δ : ℝ) : Prop
number of parameters: 9
fields:
  Cryptix.CertiAkita.Qrom.MutableProgress.enter_nonneg : 0 ≤ ε
  Cryptix.CertiAkita.Qrom.MutableProgress.leave_nonneg : 0 ≤ δ
  Cryptix.CertiAkita.Qrom.MutableProgress.empty : ¬bad Cryptix.CertiFRI.Qrom.emptyDB
  Cryptix.CertiAkita.Qrom.MutableProgress.enter : ∀ (D : X → Option Y) (x : X),
      Cryptix.CertiFRI.Qrom.dbSize D < N →
        D x = none → ¬bad D → Cryptix.CertiFRI.Oracle.FractionLE (fun y => bad (Function.update D x (some y))) ε
  Cryptix.CertiAkita.Qrom.MutableProgress.leave : ∀ (D : X → Option Y) (x : X),
      Cryptix.CertiFRI.Qrom.dbSize D < N →
        D x = none → bad D → Cryptix.CertiFRI.Oracle.FractionLE (fun y => ¬bad (Function.update D x (some y))) δ
constructor:
  Cryptix.CertiAkita.Qrom.MutableProgress.mk.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [Fintype X] [DecidableEq X]
    [Fintype Y] {bad : (X → Option Y) → Prop} {N : ℕ} {ε δ : ℝ} (enter_nonneg : 0 ≤ ε) (leave_nonneg : 0 ≤ δ)
    (empty : ¬bad Cryptix.CertiFRI.Qrom.emptyDB)
    (enter :
      ∀ (D : X → Option Y) (x : X),
        Cryptix.CertiFRI.Qrom.dbSize D < N →
          D x = none → ¬bad D → Cryptix.CertiFRI.Oracle.FractionLE (fun y => bad (Function.update D x (some y))) ε)
    (leave :
      ∀ (D : X → Option Y) (x : X),
        Cryptix.CertiFRI.Qrom.dbSize D < N →
          D x = none → bad D → Cryptix.CertiFRI.Oracle.FractionLE (fun y => ¬bad (Function.update D x (some y))) δ) :
    Cryptix.CertiAkita.Qrom.MutableProgress bad N ε δ
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.MutableProgress

/--
info: def Cryptix.CertiAkita.Qrom.recordedBad : {X Y W : Type} →
  ((X → Option Y) → Prop) → (V : ℕ) → Cryptix.CertiFRI.Qrom.VerState X Y W V → Prop :=
fun {X Y W} bad V s =>
  ∀ (D : X → Option Y),
    (∀ (i : Fin V) (x : X), Cryptix.CertiFRI.Qrom.verTrX s i = some x → D x = some (Cryptix.CertiFRI.Qrom.verTrY s i)) →
      bad D
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.recordedBad

/--
info: @Cryptix.CertiAkita.Qrom.mutable_fiber_sq : ∀ {W : Type u_1} {Y : Type u_2} [inst : Fintype W] [inst_1 : Fintype Y]
  [Nonempty Y] {V : Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W},
  (∀ (u : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V u)) →
    ∀ (bad : Option Y → Prop) [inst_3 : DecidablePred bad] {enter leave : ℝ},
      (¬bad none → Cryptix.CertiFRI.Oracle.FractionLE (fun y => bad (some y)) enter) →
        (bad none → Cryptix.CertiFRI.Oracle.FractionLE (fun y => ¬bad (some y)) leave) →
          ∀ (f : Cryptix.CertiFRI.Qrom.QState (W × Option Y)),
            (∀ (w : W) (o : Option Y), bad o → f (w, o) = 0) →
              Cryptix.CertiFRI.Qrom.sqNorm
                  (Cryptix.CertiFRI.Qrom.proj (fun p => bad p.2) (Cryptix.CertiFRI.Qrom.compressedOracleFiber V f)) ≤
                max (8 * enter) (20 * leave) * Cryptix.CertiFRI.Qrom.sqNorm f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.mutable_fiber_sq

/--
info: @Cryptix.CertiAkita.Qrom.mutable_transition_bound : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : Fintype X]
  [inst_1 : DecidableEq X] [inst_2 : Fintype W] [inst_3 : Fintype Y] [Nonempty Y]
  {V : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W},
  (∀ (x : X) (y : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V x y)) →
    ∀ (bad : (X → Option Y) → Prop) [inst_5 : DecidablePred bad] {k : ℕ} {enter leave : ℝ},
      0 ≤ max (8 * enter) (20 * leave) →
        (∀ (D : X → Option Y) (x : X),
            Cryptix.CertiFRI.Qrom.dbSize D ≤ k →
              D x = none →
                ¬bad D → Cryptix.CertiFRI.Oracle.FractionLE (fun y => bad (Function.update D x (some y))) enter) →
          (∀ (D : X → Option Y) (x : X),
              Cryptix.CertiFRI.Qrom.dbSize D ≤ k →
                D x = none →
                  bad D → Cryptix.CertiFRI.Oracle.FractionLE (fun y => ¬bad (Function.update D x (some y))) leave) →
            ∀ {ψ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiFRI.Qrom.COState (X × W) X Y)},
              (∀ (s : Cryptix.CertiFRI.Qrom.COState (X × W) X Y), ψ s ≠ 0 → Cryptix.CertiFRI.Qrom.dbSize s.2 ≤ k) →
                Cryptix.CertiFRI.Qrom.normQ
                    (Cryptix.CertiFRI.Qrom.proj (fun s => bad s.2)
                      (Cryptix.CertiFRI.Qrom.compressedOracle V (Cryptix.CertiFRI.Qrom.proj (fun s => ¬bad s.2) ψ))) ≤
                  √(max (8 * enter) (20 * leave)) * Cryptix.CertiFRI.Qrom.normQ ψ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.mutable_transition_bound

/--
info: @Cryptix.CertiAkita.Qrom.MutableProgress.bound : ∀ {X : Type u_1} {Y : Type u_2} {W : Type u_3} [inst : Fintype X]
  [inst_1 : DecidableEq X] [inst_2 : Fintype Y] [Nonempty Y] [inst_4 : Fintype W] {bad : (X → Option Y) → Prop} {N : ℕ}
  {ε δ : ℝ},
  Cryptix.CertiAkita.Qrom.MutableProgress bad N ε δ →
    ∀ {V : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W},
      (∀ (x : X) (y : Y), Cryptix.CertiFRI.Qrom.IsUnitary (V x y)) →
        ∀ (alg : Cryptix.CertiFRI.Qrom.QQueryAlgorithm (X × W) X Y),
          (∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V) →
            Cryptix.CertiFRI.Qrom.measProb (fun s => bad s.2) (Cryptix.CertiFRI.Qrom.runAlg alg N) ≤
              max (8 * ε) (20 * δ) * ↑N ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.MutableProgress.bound

/--
info: @Cryptix.CertiAkita.Qrom.Progress.toMutable : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : Fintype Y] {bad : (X → Option Y) → Prop} {ε : ℝ} {N : ℕ},
  Cryptix.CertiAkita.Qrom.Progress bad N ε → Cryptix.CertiAkita.Qrom.MutableProgress bad N ε 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Progress.toMutable

/--
info: @Cryptix.CertiAkita.Qrom.records_bad : ∀ {X Y W : Type} [inst : DecidableEq X] {bad : (X → Option Y) → Prop} {α : Type}
  (comp : W → Cryptix.CertiFRI.Oracle.OracleComp (fun x => Y) α) (P : W → (X → Y) → Prop) (op : Y → Equiv.Perm Y)
  (x₀ : X) (y₀ : Y),
  (∀ (y : Y), (op y) y₀ = y) →
    ∀ (V : ℕ),
      (∀ (w : W), (comp w).QueryBound V) →
        Cryptix.CertiAkita.Qrom.witnesses comp P bad →
          ∀ (a : X × Y × W) (H : X → Y),
            P a.2.2 H →
              Cryptix.CertiAkita.Qrom.recordedBad bad V
                ((Cryptix.CertiFRI.Qrom.verFullPerm (fun z => comp z.2.2) op x₀ y₀ V H)
                  (a.1, a.2.1, a.2.2, Cryptix.CertiFRI.Qrom.verRegInit x₀ y₀ V))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.records_bad

/--
info: @Cryptix.CertiAkita.Qrom.mutable_database_bound : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : Fintype Y] [DecidableEq Y] [Nonempty Y] [inst_5 : Fintype W] {bad : (X → Option Y) → Prop} {ε δ : ℝ}
  {α : Type} (comp : W → Cryptix.CertiFRI.Oracle.OracleComp (fun x => Y) α) (P : W → (X → Y) → Prop)
  (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y),
  (∀ (y : Y), (op y) y₀ = y) →
    ∀ (Q V : ℕ),
      (∀ (w : W), (comp w).QueryBound V) →
        Cryptix.CertiAkita.Qrom.witnesses comp P bad →
          Cryptix.CertiAkita.Qrom.MutableProgress bad (Q + 1 + V) ε δ →
            Cryptix.CertiAkita.Qrom.probability A op Q P ≤
              max (8 * ε) (20 * δ) * ↑(Q + 1 + V) ^ 2 + 2 * ↑V / ↑(Fintype.card Y)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.mutable_database_bound

/--
info: 'Cryptix.CertiAkita.Qrom.mutable_fiber_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.mutable_fiber_sq

/--
info: 'Cryptix.CertiAkita.Qrom.mutable_transition_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.mutable_transition_bound

/--
info: 'Cryptix.CertiAkita.Qrom.MutableProgress.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.MutableProgress.bound

/--
info: 'Cryptix.CertiAkita.Qrom.Progress.toMutable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Progress.toMutable

/--
info: 'Cryptix.CertiAkita.Qrom.records_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.records_bad

/--
info: 'Cryptix.CertiAkita.Qrom.mutable_database_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.mutable_database_bound
