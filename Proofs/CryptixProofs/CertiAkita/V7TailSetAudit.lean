import CryptixProofs.CertiAkita.V7TailSetWords

/-! Guards on finite query counts, the independent work answer and physical row projection. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.V7.TailSet.Index : Cryptix.CertiAkita.V7.PcsStep.Run → Type :=
fun u => Fin (2 ^ u.P.n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TailSet.Index

/--
info: @[reducible] def Cryptix.CertiAkita.V7.TailSet.Indices : Cryptix.CertiAkita.V7.PcsStep.Run → Type :=
fun u => Fin u.P.queries → Cryptix.CertiAkita.V7.TailSet.Index u
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TailSet.Indices

/--
info: def Cryptix.CertiAkita.V7.TailSet.point : (u : Cryptix.CertiAkita.V7.PcsStep.Run) →
  Cryptix.CertiAkita.V7.TailSet.Index u → Cryptix.CertiFRI.P3.Fp5Model :=
fun u i => Cryptix.CertiFRI.pointOfIndex u.P.ω u.P.n u.P.n ↑i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TailSet.point

/--
info: def Cryptix.CertiAkita.V7.TailSet.hit : (u : Cryptix.CertiAkita.V7.PcsStep.Run) →
  Cryptix.CertiAkita.V7.DrawPins.Rows → Cryptix.CertiAkita.V7.TailSet.Indices u → Prop :=
fun u com xs => ∀ (t : Fin u.P.queries), Cryptix.CertiAkita.V7.TailSet.point u (xs t) ∈ u.accepting com
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TailSet.hit

/--
info: def Cryptix.CertiAkita.V7.TailSet.paid : (u : Cryptix.CertiAkita.V7.PcsStep.Run) →
  Cryptix.CertiAkita.V7.DrawPins.Rows → (bits : ℕ) → Fin (2 ^ bits) × Cryptix.CertiAkita.V7.TailSet.Indices u → Prop :=
fun u com bits draw => ↑draw.1 = 0 ∧ Cryptix.CertiAkita.V7.TailSet.hit u com draw.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TailSet.paid

/--
info: def Cryptix.CertiAkita.V7.TailSet.extract : (u : Cryptix.CertiAkita.V7.PcsStep.Run) →
  u.P.queries ≤ 187 → Cryptix.CertiAkita.Qrom.Chain.Row 23 → Fin (2 ^ 28) × Cryptix.CertiAkita.V7.TailSet.Indices u :=
fun u q row =>
  have x := Cryptix.CertiAkita.V7.Tail.projection u.P.n row;
  (x.1, fun i => x.2 (Fin.castLE q i))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TailSet.extract

/--
info: def Cryptix.CertiAkita.V7.TailSet.hits : (u : Cryptix.CertiAkita.V7.PcsStep.Run) →
  Cryptix.CertiAkita.V7.DrawPins.Rows → u.P.queries ≤ 187 → Cryptix.CertiAkita.Qrom.Chain.Row 23 → Prop :=
fun u com q row => Cryptix.CertiAkita.V7.TailSet.paid u com 28 (Cryptix.CertiAkita.V7.TailSet.extract u q row)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TailSet.hits

/--
info: def Cryptix.CertiAkita.V7.TailSet.miss : (u : Cryptix.CertiAkita.V7.PcsStep.Run) →
  Cryptix.CertiAkita.V7.DrawPins.Rows → ℝ → u.P.queries ≤ 187 → Cryptix.CertiAkita.Qrom.Chain.Row 23 → Prop :=
fun u com θ q row => u.pending com θ u.P.rounds ∧ Cryptix.CertiAkita.V7.TailSet.hits u com q row
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TailSet.miss

/--
info: def Cryptix.CertiAkita.V7.TailSet.redraw : (u : Cryptix.CertiAkita.V7.PcsStep.Run) →
  Cryptix.CertiAkita.V7.TailSet.Indices u → Cryptix.CertiAkita.V7.PcsStep.Run :=
fun u xs =>
  { P := u.P, W := u.W, M := u.M, coord := u.coord, pf := u.pf, msg := u.msg, r := u.r, β := u.β,
    idx := fun i => ↑(xs i) }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.TailSet.redraw

/--
info: Cryptix.CertiAkita.V7.TailSet.pointEquiv : (u : Cryptix.CertiAkita.V7.PcsStep.Run) →
  Cryptix.CertiAkita.V7.TailSet.Index u ≃ ↥(u.P.ldt.domain 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.pointEquiv

/--
info: Cryptix.CertiAkita.V7.TailSet.count_one : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (com : Cryptix.CertiAkita.V7.DrawPins.Rows),
  {i | Cryptix.CertiAkita.V7.TailSet.point u i ∈ u.accepting com}.card = (u.accepting com).card
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.count_one

/--
info: Cryptix.CertiAkita.V7.TailSet.count : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (com : Cryptix.CertiAkita.V7.DrawPins.Rows),
  (Finset.filter (Cryptix.CertiAkita.V7.TailSet.hit u com) Finset.univ).card = (u.accepting com).card ^ u.P.queries
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.count

/--
info: Cryptix.CertiAkita.V7.TailSet.count_paid : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (com : Cryptix.CertiAkita.V7.DrawPins.Rows) (bits : ℕ),
  (Finset.filter (Cryptix.CertiAkita.V7.TailSet.paid u com bits) Finset.univ).card =
    (u.accepting com).card ^ u.P.queries
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.count_paid

/--
info: Cryptix.CertiAkita.V7.TailSet.total : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run),
  Fintype.card (Cryptix.CertiAkita.V7.TailSet.Indices u) = (u.P.ldt.domain 0).card ^ u.P.queries
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.total

/--
info: @Cryptix.CertiAkita.V7.TailSet.uniform : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ},
  u.pending com θ u.P.rounds →
    Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.TailSet.hit u com) (θ ^ u.P.queries)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.uniform

/--
info: @Cryptix.CertiAkita.V7.TailSet.uniform_paid : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ},
  u.pending com θ u.P.rounds →
    ∀ (bits : ℕ),
      Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.TailSet.paid u com bits) (θ ^ u.P.queries / 2 ^ bits)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.uniform_paid

/--
info: @Cryptix.CertiAkita.V7.TailSet.work28 : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ},
  u.pending com θ u.P.rounds →
    Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.TailSet.paid u com 28) (θ ^ u.P.queries / 2 ^ 28)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.work28

/--
info: @Cryptix.CertiAkita.V7.TailSet.observed : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} (range : ∀ (t : Fin u.P.queries), u.idx t < 2 ^ u.P.n),
  u.QueryMiss com θ ↔ u.pending com θ u.P.rounds ∧ Cryptix.CertiAkita.V7.TailSet.hit u com fun t => ⟨u.idx t, range t⟩
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.observed

/--
info: @Cryptix.CertiAkita.V7.TailSet.admitted : ∀ {com : Cryptix.CertiAkita.V7.DrawPins.Rows}
  {s : Cryptix.CertiAkita.V7.Schedule} {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  s.Admits f.params →
    (f.actual ok).pending com s.theta (f.actual ok).P.rounds →
      Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.TailSet.paid (f.actual ok) com f.params.queryPowBits)
        Cryptix.CertiAkita.V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.admitted

/--
info: @Cryptix.CertiAkita.V7.TailSet.admitted28 : ∀ {com : Cryptix.CertiAkita.V7.DrawPins.Rows}
  {s : Cryptix.CertiAkita.V7.Schedule} {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  s.Admits f.params →
    (f.actual ok).pending com s.theta (f.actual ok).P.rounds →
      Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.TailSet.paid (f.actual ok) com 28)
        Cryptix.CertiAkita.V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.admitted28

/--
info: Cryptix.CertiAkita.V7.TailSet.projection : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run),
  u.P.n ≤ 32 → ∀ (q : u.P.queries ≤ 187), Cryptix.CertiFRI.Oracle.Balanced (Cryptix.CertiAkita.V7.TailSet.extract u q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.projection

/--
info: Cryptix.CertiAkita.V7.TailSet.fixed : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (com : Cryptix.CertiAkita.V7.DrawPins.Rows) (xs : Cryptix.CertiAkita.V7.TailSet.Indices u),
  (Cryptix.CertiAkita.V7.TailSet.redraw u xs).accepting com = u.accepting com
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.fixed

/--
info: Cryptix.CertiAkita.V7.TailSet.experiment : ∀ (u : Cryptix.CertiAkita.V7.PcsStep.Run)
  (com : Cryptix.CertiAkita.V7.DrawPins.Rows) (θ : ℝ) (q : u.P.queries ≤ 187)
  (row : Cryptix.CertiAkita.Qrom.Chain.Row 23),
  Cryptix.CertiAkita.V7.TailSet.miss u com θ q row ↔
    ↑(Cryptix.CertiAkita.V7.TailSet.extract u q row).1 = 0 ∧
      (Cryptix.CertiAkita.V7.TailSet.redraw u (Cryptix.CertiAkita.V7.TailSet.extract u q row).2).QueryMiss com θ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.experiment

/--
info: @Cryptix.CertiAkita.V7.TailSet.word_rate : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ},
  u.pending com θ u.P.rounds →
    u.P.n ≤ 32 →
      ∀ (q : u.P.queries ≤ 187),
        Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.TailSet.hits u com q) (θ ^ u.P.queries / 2 ^ 28)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.word_rate

/--
info: @Cryptix.CertiAkita.V7.TailSet.miss_rate : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ},
  0 ≤ θ →
    u.P.n ≤ 32 →
      ∀ (q : u.P.queries ≤ 187),
        Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.TailSet.miss u com θ q) (θ ^ u.P.queries / 2 ^ 28)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.miss_rate

/--
info: @Cryptix.CertiAkita.V7.TailSet.word_iff : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {row : Cryptix.CertiAkita.Qrom.Chain.Row 23}
  (q : u.P.queries ≤ 187),
  ↑(Cryptix.CertiAkita.V7.Tail.projection u.P.n row).1 = 0 →
    (∀ (i : Fin u.P.queries), u.idx i = ↑((Cryptix.CertiAkita.V7.Tail.projection u.P.n row).2 (Fin.castLE q i))) →
      (u.QueryMiss com θ ↔ Cryptix.CertiAkita.V7.TailSet.miss u com θ q row)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.word_iff

/--
info: @Cryptix.CertiAkita.V7.TailSet.raw_iff : ∀ {u : Cryptix.CertiAkita.V7.PcsStep.Run}
  {com : Cryptix.CertiAkita.V7.DrawPins.Rows} {θ : ℝ} {row : Cryptix.CertiAkita.Qrom.Chain.Row 23}
  (q : u.P.queries ≤ 187),
  (Cryptix.CertiAkita.V7.Tail.word row 0).toNat % 2 ^ 28 = 0 →
    (∀ (i : Fin u.P.queries), u.idx i = (Cryptix.CertiAkita.V7.Tail.wordAt row (Fin.castLE q i)).toNat % 2 ^ u.P.n) →
      (u.QueryMiss com θ ↔ Cryptix.CertiAkita.V7.TailSet.miss u com θ q row)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.raw_iff

/--
info: @Cryptix.CertiAkita.V7.TailSet.height : ∀ {f : Cryptix.CertiAkita.V7.PcsStep.Frame} (ok : f.Shape),
  (f.actual ok).P.n ≤ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.height

/--
info: @Cryptix.CertiAkita.V7.TailSet.word_cap : ∀ {com : Cryptix.CertiAkita.V7.DrawPins.Rows}
  {s : Cryptix.CertiAkita.V7.Schedule} {f : Cryptix.CertiAkita.V7.PcsStep.Frame} {ok : f.Shape},
  s.Admits f.params →
    (f.actual ok).pending com s.theta (f.actual ok).P.rounds →
      ∀ (q : f.params.numQueries ≤ 187),
        Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.TailSet.hits (f.actual ok) com q)
          Cryptix.CertiAkita.V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.word_cap

/--
info: @Cryptix.CertiAkita.V7.TailSet.miss_cap : ∀ {com : Cryptix.CertiAkita.V7.DrawPins.Rows}
  {s : Cryptix.CertiAkita.V7.Schedule} {f : Cryptix.CertiAkita.V7.PcsStep.Frame},
  s.Admits f.params →
    ∀ (ok : f.Shape) (q : f.params.numQueries ≤ 187),
      Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.V7.TailSet.miss (f.actual ok) com s.theta q)
        Cryptix.CertiAkita.V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.TailSet.miss_cap

/--
info: 'Cryptix.CertiAkita.V7.TailSet.pointEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.pointEquiv

/--
info: 'Cryptix.CertiAkita.V7.TailSet.count_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.count_one

/--
info: 'Cryptix.CertiAkita.V7.TailSet.count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.count

/--
info: 'Cryptix.CertiAkita.V7.TailSet.count_paid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.count_paid

/--
info: 'Cryptix.CertiAkita.V7.TailSet.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.total

/--
info: 'Cryptix.CertiAkita.V7.TailSet.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.uniform

/--
info: 'Cryptix.CertiAkita.V7.TailSet.uniform_paid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.uniform_paid

/--
info: 'Cryptix.CertiAkita.V7.TailSet.work28' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.work28

/--
info: 'Cryptix.CertiAkita.V7.TailSet.observed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.observed

/--
info: 'Cryptix.CertiAkita.V7.TailSet.admitted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.admitted

/--
info: 'Cryptix.CertiAkita.V7.TailSet.admitted28' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.admitted28

/--
info: 'Cryptix.CertiAkita.V7.TailSet.projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.projection

/--
info: 'Cryptix.CertiAkita.V7.TailSet.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.fixed

/--
info: 'Cryptix.CertiAkita.V7.TailSet.experiment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.experiment

/--
info: 'Cryptix.CertiAkita.V7.TailSet.word_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.word_rate

/--
info: 'Cryptix.CertiAkita.V7.TailSet.miss_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.miss_rate

/--
info: 'Cryptix.CertiAkita.V7.TailSet.word_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.word_iff

/--
info: 'Cryptix.CertiAkita.V7.TailSet.raw_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.raw_iff

/--
info: 'Cryptix.CertiAkita.V7.TailSet.height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.height

/--
info: 'Cryptix.CertiAkita.V7.TailSet.word_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.word_cap

/--
info: 'Cryptix.CertiAkita.V7.TailSet.miss_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.TailSet.miss_cap
