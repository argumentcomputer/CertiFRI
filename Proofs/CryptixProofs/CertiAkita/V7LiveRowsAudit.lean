import CryptixProofs.CertiAkita.V7LiveBound

/-! Log support, fresh digest collisions and changes to recorded roots. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.LiveRows.domain : {A : Type} →
  [Fintype A] → {k : ℕ} → (A → Option (Cryptix.CertiAkita.Qrom.Chain.Row k)) → Finset A :=
fun {A} [Fintype A] {k} D => {i | (D i).isSome = true}
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.domain

/--
info: def Cryptix.CertiAkita.V7.LiveRows.first : {k : ℕ} →
  Cryptix.CertiAkita.Qrom.Chain.Row k → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun {k} v => Cryptix.CertiBlake2b.P3Bridge.toP3Digest (v 0)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.first

/--
info: def Cryptix.CertiAkita.V7.LiveRows.reply : {A : Type} →
  {k : ℕ} → (A → Option (Cryptix.CertiAkita.Qrom.Chain.Row k)) → A → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun {A} {k} D i => Cryptix.CertiAkita.V7.LiveRows.first ((D i).getD fun x => Cryptix.CertiBlake2b.Digest64.zero)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.reply

/--
info: def Cryptix.CertiAkita.V7.LiveRows.log : {A : Type} →
  [Fintype A] →
    {k : ℕ} →
      (A ↪ Cryptix.CertiAkita.V7.RowLog.Query) →
        (A → Option (Cryptix.CertiAkita.Qrom.Chain.Row k)) → Cryptix.CertiAkita.V7.RowLog.Log :=
fun {A} [Fintype A] {k} label D =>
  List.map (fun i => (label i, Cryptix.CertiAkita.V7.LiveRows.reply D i))
    (Cryptix.CertiAkita.V7.LiveRows.domain D).toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.log

/--
info: def Cryptix.CertiAkita.V7.LiveRows.clash : {A : Type} →
  [Fintype A] →
    {k : ℕ} → (A ↪ Cryptix.CertiAkita.V7.RowLog.Query) → (A → Option (Cryptix.CertiAkita.Qrom.Chain.Row k)) → Prop :=
fun {A} [Fintype A] {k} label D => Cryptix.CertiAkita.V7.RowLog.Collision (Cryptix.CertiAkita.V7.LiveRows.log label D)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.clash

/--
info: def Cryptix.CertiAkita.V7.LiveRows.names : {M : Type} →
  (M → List Cryptix.CertiFRI.P3.Digest64) → Cryptix.CertiAkita.Qrom.Chain.Key M → List Cryptix.CertiFRI.P3.Digest64 :=
fun {M} roots x =>
  match x with
  | Sum.inl m => roots m
  | Sum.inr val => []
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.names

/--
info: def Cryptix.CertiAkita.V7.LiveRows.watched : {M : Type} →
  (M → List Cryptix.CertiFRI.P3.Digest64) →
    [Fintype M] → {k : ℕ} → Cryptix.CertiAkita.Qrom.Chain.DB M k → List Cryptix.CertiFRI.P3.Digest64 :=
fun {M} roots [Fintype M] {k} D =>
  List.flatMap (Cryptix.CertiAkita.V7.LiveRows.names roots) (Cryptix.CertiAkita.V7.LiveRows.domain D).toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.watched

/--
info: def Cryptix.CertiAkita.V7.LiveRows.Local : {M : Type} →
  {k : ℕ} →
    (M → List Cryptix.CertiFRI.P3.Digest64) →
      (Cryptix.CertiAkita.V7.DrawPins.Rows → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop) → Prop :=
fun {M} {k} refs check =>
  ∀ (c d : Cryptix.CertiAkita.V7.DrawPins.Rows) (ms : List M),
    Cryptix.CertiAkita.V7.RowLocal.Agree c d (List.flatMap refs ms) → check c ms = check d ms
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.Local

/--
info: def Cryptix.CertiAkita.V7.LiveRows.applyRows : {M : Type} →
  {k : ℕ} →
    {A : Type} →
      [Fintype A] →
        (A ↪ Cryptix.CertiAkita.V7.RowLog.Query) →
          (Cryptix.CertiAkita.V7.DrawPins.Rows → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop) →
            Cryptix.CertiAkita.Qrom.LiveChain.Aux A k → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop :=
fun {M} {k} {A} [Fintype A] label test D =>
  test (Cryptix.CertiAkita.V7.RowLog.com (Cryptix.CertiAkita.V7.LiveRows.log label D))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.applyRows

/--
info: def Cryptix.CertiAkita.V7.LiveRows.bad : {A M : Type} →
  [Fintype A] →
    {k : ℕ} →
      (A ↪ Cryptix.CertiAkita.V7.RowLog.Query) →
        (M → Cryptix.CertiAkita.V7.WireHash.Reply) →
          ℕ →
            (Cryptix.CertiAkita.V7.DrawPins.Rows → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop) →
              Cryptix.CertiAkita.Qrom.LiveChain.Table A M k → Prop :=
fun {A M} [Fintype A] {k} label prev n test =>
  Cryptix.CertiAkita.Qrom.LiveChain.bad (Cryptix.CertiAkita.V7.LiveRows.clash label) prev n
    (Cryptix.CertiAkita.V7.LiveRows.applyRows label test)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.bad

/--
info: structure Cryptix.CertiAkita.V7.LiveRows.Certified {M : Type} {k : ℕ}
  (test : Cryptix.CertiAkita.V7.DrawPins.Rows → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  (roots : M → List Cryptix.CertiFRI.P3.Digest64) (ε : ℝ) : Prop
number of parameters: 5
fields:
  Cryptix.CertiAkita.V7.LiveRows.Certified.small : ∀ (m : M), (roots m).length ≤ 2
  Cryptix.CertiAkita.V7.LiveRows.Certified.localTest : Cryptix.CertiAkita.V7.LiveRows.Local roots test
  Cryptix.CertiAkita.V7.LiveRows.Certified.positive : 0 ≤ ε
  Cryptix.CertiAkita.V7.LiveRows.Certified.price : ∀ (c : Cryptix.CertiAkita.V7.DrawPins.Rows) (ms : List M),
      Cryptix.CertiFRI.Oracle.FractionLE (test c ms) ε
constructor:
  Cryptix.CertiAkita.V7.LiveRows.Certified.mk {M : Type} {k : ℕ}
    {test : Cryptix.CertiAkita.V7.DrawPins.Rows → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop}
    {roots : M → List Cryptix.CertiFRI.P3.Digest64} {ε : ℝ} (small : ∀ (m : M), (roots m).length ≤ 2)
    (localTest : Cryptix.CertiAkita.V7.LiveRows.Local roots test) (positive : 0 ≤ ε)
    (price :
      ∀ (c : Cryptix.CertiAkita.V7.DrawPins.Rows) (ms : List M), Cryptix.CertiFRI.Oracle.FractionLE (test c ms) ε) :
    Cryptix.CertiAkita.V7.LiveRows.Certified test roots ε
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.Certified

/--
info: def Cryptix.CertiAkita.V7.LiveRows.enter : ℕ → ℝ → ℝ :=
fun N ε => max (↑N / 2 ^ 512 + 4 * ↑N / 2 ^ 512) (max ε (2 * ↑N / 2 ^ 512))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.enter

/--
info: def Cryptix.CertiAkita.V7.LiveRows.leave : ℕ → ℝ :=
fun N => 4 * ↑N / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.LiveRows.leave

/--
info: @Cryptix.CertiAkita.V7.LiveRows.length : ∀ {A : Type} [inst : Fintype A] {k : ℕ}
  (label : A ↪ Cryptix.CertiAkita.V7.RowLog.Query) (D : A → Option (Cryptix.CertiAkita.Qrom.Chain.Row k)),
  List.length (Cryptix.CertiAkita.V7.LiveRows.log label D) = Cryptix.CertiFRI.Qrom.dbSize D
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.length

/--
info: @Cryptix.CertiAkita.V7.LiveRows.distinct : ∀ {A : Type} [inst : Fintype A] {k : ℕ}
  (label : A ↪ Cryptix.CertiAkita.V7.RowLog.Query) (D : A → Option (Cryptix.CertiAkita.Qrom.Chain.Row k)),
  Cryptix.CertiAkita.V7.RowLog.Distinct (Cryptix.CertiAkita.V7.LiveRows.log label D)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.distinct

/--
info: @Cryptix.CertiAkita.V7.LiveRows.mem : ∀ {A : Type} [inst : Fintype A] {k : ℕ}
  (label : A ↪ Cryptix.CertiAkita.V7.RowLog.Query) (D : A → Option (Cryptix.CertiAkita.Qrom.Chain.Row k))
  {q : Cryptix.CertiAkita.V7.RowLog.Query} {d : Cryptix.CertiFRI.P3.Digest64},
  (q, d) ∈ Cryptix.CertiAkita.V7.LiveRows.log label D ↔
    ∃ i v, D i = some v ∧ label i = q ∧ Cryptix.CertiAkita.V7.LiveRows.first v = d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.mem

/--
info: @Cryptix.CertiAkita.V7.LiveRows.fresh : ∀ {A : Type} [inst : Fintype A] {k : ℕ}
  (label : A ↪ Cryptix.CertiAkita.V7.RowLog.Query) {D : A → Option (Cryptix.CertiAkita.Qrom.Chain.Row k)} {i : A},
  D i = none → Cryptix.CertiAkita.V7.RowLog.lookup (Cryptix.CertiAkita.V7.LiveRows.log label D) (label i) = none
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.fresh

/--
info: @Cryptix.CertiAkita.V7.LiveRows.cons : ∀ {A : Type} [inst : Fintype A] {k : ℕ}
  (label : A ↪ Cryptix.CertiAkita.V7.RowLog.Query) {D : A → Option (Cryptix.CertiAkita.Qrom.Chain.Row k)}
  [inst_1 : DecidableEq A] {i : A},
  D i = none →
    ∀ (v : Cryptix.CertiAkita.Qrom.Chain.Row k) (q : Cryptix.CertiAkita.V7.RowLog.Query)
      (d : Cryptix.CertiFRI.P3.Digest64),
      (q, d) ∈ Cryptix.CertiAkita.V7.LiveRows.log label (Function.update D i (some v)) ↔
        (q, d) ∈ (label i, Cryptix.CertiAkita.V7.LiveRows.first v) :: Cryptix.CertiAkita.V7.LiveRows.log label D
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.cons

/--
info: @Cryptix.CertiAkita.V7.LiveRows.clash_iff : ∀ {A : Type} [inst : Fintype A] {k : ℕ}
  (label : A ↪ Cryptix.CertiAkita.V7.RowLog.Query) (D : A → Option (Cryptix.CertiAkita.Qrom.Chain.Row k)),
  Cryptix.CertiAkita.V7.LiveRows.clash label D ↔
    ∃ a b u v,
      a ≠ b ∧
        D a = some u ∧ D b = some v ∧ Cryptix.CertiAkita.V7.LiveRows.first u = Cryptix.CertiAkita.V7.LiveRows.first v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.clash_iff

/--
info: @Cryptix.CertiAkita.V7.LiveRows.first_rate : ∀ {k : ℕ} (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiFRI.Oracle.FractionLE (fun v => Cryptix.CertiAkita.V7.LiveRows.first v = d) (1 / 2 ^ 512)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.first_rate

/--
info: @Cryptix.CertiAkita.V7.LiveRows.list_rate : ∀ {k : ℕ} (xs : List Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiFRI.Oracle.FractionLE (fun v => Cryptix.CertiAkita.V7.LiveRows.first v ∈ xs) (↑xs.length / 2 ^ 512)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.list_rate

/--
info: @Cryptix.CertiAkita.V7.LiveRows.creates : ∀ {A : Type} [inst : Fintype A] {k : ℕ}
  (label : A ↪ Cryptix.CertiAkita.V7.RowLog.Query) (D : A → Option (Cryptix.CertiAkita.Qrom.Chain.Row k))
  [inst_1 : DecidableEq A] {i : A} {v : Cryptix.CertiAkita.Qrom.Chain.Row k},
  ¬Cryptix.CertiAkita.V7.LiveRows.clash label D →
    Cryptix.CertiAkita.V7.LiveRows.clash label (Function.update D i (some v)) →
      Cryptix.CertiAkita.V7.LiveRows.first v ∈ List.map Prod.snd (Cryptix.CertiAkita.V7.LiveRows.log label D)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.creates

/--
info: @Cryptix.CertiAkita.V7.LiveRows.progress : ∀ {A : Type} [inst : Fintype A] {k : ℕ}
  (label : A ↪ Cryptix.CertiAkita.V7.RowLog.Query) [inst_1 : DecidableEq A] (N : ℕ),
  Cryptix.CertiAkita.Qrom.Progress (Cryptix.CertiAkita.V7.LiveRows.clash label) N (↑N / 2 ^ 512)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.progress

/--
info: @Cryptix.CertiAkita.V7.LiveRows.watch_size : ∀ {M : Type} (roots : M → List Cryptix.CertiFRI.P3.Digest64)
  [inst : Fintype M] {k : ℕ},
  (∀ (m : M), (roots m).length ≤ 2) →
    ∀ (D : Cryptix.CertiAkita.Qrom.Chain.DB M k),
      (Cryptix.CertiAkita.V7.LiveRows.watched roots D).length ≤ 2 * Cryptix.CertiFRI.Qrom.dbSize D
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.watch_size

/--
info: @Cryptix.CertiAkita.V7.LiveRows.watch_path : ∀ {M : Type} (roots : M → List Cryptix.CertiFRI.P3.Digest64)
  [inst : Fintype M] {k : ℕ} {prev : M → Cryptix.CertiAkita.V7.WireHash.Reply}
  {D : Cryptix.CertiAkita.Qrom.Chain.DB M k} {ms : List M} {d : Cryptix.CertiAkita.V7.WireHash.Reply},
  Cryptix.CertiAkita.Qrom.Chain.path prev D ms d →
    List.flatMap roots ms ⊆ Cryptix.CertiAkita.V7.LiveRows.watched roots D
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.watch_path

/--
info: @Cryptix.CertiAkita.V7.LiveRows.stable : ∀ {M : Type} (roots : M → List Cryptix.CertiFRI.P3.Digest64) [inst : Fintype M]
  {k : ℕ} {A : Type} [inst_1 : Fintype A] [inst_2 : DecidableEq A] (label : A ↪ Cryptix.CertiAkita.V7.RowLog.Query)
  (prev : M → Cryptix.CertiAkita.V7.WireHash.Reply) (n : ℕ)
  (test : Cryptix.CertiAkita.V7.DrawPins.Rows → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop),
  (∀ (m : M), (roots m).length ≤ 2) →
    Cryptix.CertiAkita.V7.LiveRows.Local roots test →
      ∀ (N : ℕ),
        Cryptix.CertiAkita.Qrom.LiveChain.Stable (Cryptix.CertiAkita.V7.LiveRows.clash label) prev n
          (Cryptix.CertiAkita.V7.LiveRows.applyRows label test) N (4 * ↑N / 2 ^ 512)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.stable

/--
info: @Cryptix.CertiAkita.V7.LiveRows.changes : ∀ {A M : Type} [inst : Fintype A] [inst_1 : Fintype M] {k : ℕ}
  (label : A ↪ Cryptix.CertiAkita.V7.RowLog.Query) (prev : M → Cryptix.CertiAkita.V7.WireHash.Reply) (n : ℕ)
  (test : Cryptix.CertiAkita.V7.DrawPins.Rows → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  [inst_2 : DecidableEq A] [inst_3 : DecidableEq M] {roots : M → List Cryptix.CertiFRI.P3.Digest64} {ε : ℝ},
  Cryptix.CertiAkita.V7.LiveRows.Certified test roots ε →
    ∀ (N : ℕ),
      Cryptix.CertiAkita.Qrom.MutableProgress (Cryptix.CertiAkita.V7.LiveRows.bad label prev n test) N
        (Cryptix.CertiAkita.V7.LiveRows.enter N ε) (Cryptix.CertiAkita.V7.LiveRows.leave N)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.changes

/--
info: @Cryptix.CertiAkita.V7.LiveRows.bound : ∀ {A M : Type} [inst : Fintype A] [inst_1 : Fintype M] {k : ℕ}
  (label : A ↪ Cryptix.CertiAkita.V7.RowLog.Query) (prev : M → Cryptix.CertiAkita.V7.WireHash.Reply) (n : ℕ)
  (test : Cryptix.CertiAkita.V7.DrawPins.Rows → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  [inst_2 : DecidableEq A] [inst_3 : DecidableEq M] {roots : M → List Cryptix.CertiFRI.P3.Digest64} {ε : ℝ},
  Cryptix.CertiAkita.V7.LiveRows.Certified test roots ε →
    ∀ {W : Type} [inst_4 : Fintype W] {α : Type}
      (comp : W → Cryptix.CertiFRI.Oracle.OracleComp (fun x => Cryptix.CertiAkita.Qrom.Chain.Row k) α)
      (P : W → (Cryptix.CertiAkita.Qrom.LiveChain.Domain A M → Cryptix.CertiAkita.Qrom.Chain.Row k) → Prop)
      (B :
        Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Qrom.LiveChain.Domain A M)
          (Cryptix.CertiAkita.Qrom.Chain.Row k) W)
      (Q V : ℕ),
      (∀ (w : W), (comp w).QueryBound V) →
        Cryptix.CertiAkita.Qrom.witnesses comp P (Cryptix.CertiAkita.V7.LiveRows.bad label prev n test) →
          have N := Q + 1 + V;
          Cryptix.CertiAkita.Qrom.probability B
              (Cryptix.CertiAkita.Qrom.VectorOracle.operation Cryptix.CertiAkita.Qrom.xor) Q P ≤
            max (8 * Cryptix.CertiAkita.V7.LiveRows.enter N ε) (20 * Cryptix.CertiAkita.V7.LiveRows.leave N) * ↑N ^ 2 +
              2 * ↑V / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.LiveRows.bound

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.length

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.distinct

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.mem

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.fresh

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.cons

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.clash_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.clash_iff

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.first_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.first_rate

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.list_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.list_rate

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.creates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.creates

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.progress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.progress

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.watch_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.watch_size

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.watch_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.watch_path

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.stable

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.changes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.changes

/--
info: 'Cryptix.CertiAkita.V7.LiveRows.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.LiveRows.bound
