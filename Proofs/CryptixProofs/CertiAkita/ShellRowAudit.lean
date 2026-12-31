import CryptixProofs.CertiAkita.ShellRowNative

/-! The native row uses the individual shell lanes and the actual packed polynomial implementation. -/

/--
info: def Cryptix.CertiAkita.ShellRow.pack : {d n : ℕ} →
  (Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d) →
    (Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d) → Vector (Fin Cryptix.CertiAkita.Fp128.q) d :=
fun {d n} c x => Cryptix.CertiAkita.Poly.Packed.row c x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ShellRow.pack

/--
info: def Cryptix.CertiAkita.ShellRow.diff : {d n : ℕ} →
  (Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d) →
    (Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d) →
      Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d :=
fun {d n} x y i j => x i j - y i j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ShellRow.diff

/--
info: def Cryptix.CertiAkita.ShellRow.coefficients : {n : ℕ} →
  (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile) →
    (Fin n → Cryptix.CertiBlake2b.Digest64) → Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q p.d :=
fun {n} p ds i => (Cryptix.CertiAkita.Fp128.UnitShell.draw p (ds i)).get
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ShellRow.coefficients

/--
info: def Cryptix.CertiAkita.ShellRow.packDraws : {d n : ℕ} →
  (Fin n → Vector Cryptix.CertiAkita.Fp128.F d) →
    (Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d) → Vector (Fin Cryptix.CertiAkita.Fp128.q) d :=
fun {d n} c x =>
  have cache := Vector.ofFn c;
  Cryptix.CertiAkita.ShellRow.pack (fun i => (cache.get i).get) x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ShellRow.packDraws

/--
info: def Cryptix.CertiAkita.ShellRow.fold : {n : ℕ} →
  (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile) →
    (Fin n → Cryptix.CertiBlake2b.Digest64) →
      (Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q p.d) → Vector (Fin Cryptix.CertiAkita.Fp128.q) p.d :=
fun {n} p ds x => Cryptix.CertiAkita.ShellRow.packDraws (fun i => Cryptix.CertiAkita.Fp128.UnitShell.draw p (ds i)) x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ShellRow.fold

/--
info: def Cryptix.CertiAkita.ShellRow.different : {d n : ℕ} →
  (Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d) →
    (Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d) → Bool :=
fun {d n} x y => !(List.finRange n).all fun i => (List.finRange d).all fun j => x i j == y i j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ShellRow.different

/--
info: def Cryptix.CertiAkita.ShellRow.native : {n : ℕ} →
  (plan : Cryptix.CertiAkita.Shallow.Plan) →
    (level : Fin plan.levels.length) →
      Cryptix.CertiBlake2b.Digest64 →
        n ≤ 2 ^ 64 →
          (Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q (plan.levels.get level).d) →
            Vector (Fin Cryptix.CertiAkita.Fp128.q) (plan.levels.get level).d :=
fun {n} plan level link fits x =>
  Cryptix.CertiAkita.ShellRow.packDraws
    (fun i => Cryptix.CertiAkita.Shallow.challenge plan (level, Fin.castLE fits i, link)) x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ShellRow.native

/--
info: def Cryptix.CertiAkita.ShellRow.collision : {n : ℕ} →
  (plan : Cryptix.CertiAkita.Shallow.Plan) →
    (level : Fin plan.levels.length) →
      Cryptix.CertiBlake2b.Digest64 →
        n ≤ 2 ^ 64 →
          (Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q (plan.levels.get level).d) →
            (Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q (plan.levels.get level).d) → Bool :=
fun {n} plan level link fits x y =>
  Cryptix.CertiAkita.ShellRow.different x y &&
    Cryptix.CertiAkita.ShellRow.native plan level link fits x ==
      Cryptix.CertiAkita.ShellRow.native plan level link fits y
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ShellRow.collision

/--
info: def Cryptix.CertiAkita.ShellRow.test : {n : ℕ} →
  (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile) →
    n ≤ 2 ^ 64 →
      Cryptix.CertiAkita.Separation.Shell.Blocks p n →
        Cryptix.CertiAkita.Separation.Shell.Blocks p n → Cryptix.CertiAkita.Shallow.Test p :=
fun {n} p fits x y =>
  { size := n, fits := fits, coefficients := Cryptix.CertiAkita.ShellRow.diff x y, target := fun x => 0 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.ShellRow.test

/--
info: @Cryptix.CertiAkita.ShellRow.packDraws_eq : ∀ {d n : ℕ} (c : Fin n → Vector Cryptix.CertiAkita.Fp128.F d)
  (x : Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d),
  Cryptix.CertiAkita.ShellRow.packDraws c x = Cryptix.CertiAkita.ShellRow.pack (fun i => (c i).get) x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.packDraws_eq

/--
info: @Cryptix.CertiAkita.ShellRow.fold_eq : ∀ {n : ℕ} (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile)
  (ds : Fin n → Cryptix.CertiBlake2b.Digest64) (x : Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q p.d),
  Cryptix.CertiAkita.ShellRow.fold p ds x =
    Cryptix.CertiAkita.ShellRow.pack (Cryptix.CertiAkita.ShellRow.coefficients p ds) x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.fold_eq

/--
info: @Cryptix.CertiAkita.ShellRow.pack_correct : ∀ {d n : ℕ}
  (c x : Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d) (k : Fin d),
  (Cryptix.CertiAkita.ShellRow.pack c x).get k = Cryptix.CertiAkita.Poly.action (fun x => c) x 0 k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.pack_correct

/--
info: @Cryptix.CertiAkita.ShellRow.different_iff : ∀ {d n : ℕ}
  (x y : Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d),
  Cryptix.CertiAkita.ShellRow.different x y = true ↔ x ≠ y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.different_iff

/--
info: @Cryptix.CertiAkita.ShellRow.collision_iff : ∀ {n : ℕ} (plan : Cryptix.CertiAkita.Shallow.Plan)
  (level : Fin plan.levels.length) (link : Cryptix.CertiBlake2b.Digest64) (fits : n ≤ 2 ^ 64)
  (x y : Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q (plan.levels.get level).d),
  Cryptix.CertiAkita.ShellRow.collision plan level link fits x y = true ↔
    Cryptix.CertiAkita.ShellRow.native plan level link fits x =
        Cryptix.CertiAkita.ShellRow.native plan level link fits y ∧
      x ≠ y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.collision_iff

/--
info: @Cryptix.CertiAkita.ShellRow.pack_vec : ∀ {n d : ℕ}
  (c x : Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d),
  Cryptix.CertiAkita.Separation.Shell.vec (Cryptix.CertiAkita.ShellRow.pack c x).get =
    ∑ i, Cryptix.CertiAkita.Separation.Shell.vec ((c i).mul (x i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.pack_vec

/--
info: @Cryptix.CertiAkita.ShellRow.diff_nonzero : ∀ {n d : ℕ}
  (x y : Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d),
  (∃ i, Cryptix.CertiAkita.ShellRow.diff x y i ≠ fun x => 0) ↔ x ≠ y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.diff_nonzero

/--
info: @Cryptix.CertiAkita.ShellRow.fold_vec : ∀ {n : ℕ} (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile)
  (x : Cryptix.CertiAkita.Separation.Shell.Blocks p n) (ds : Fin n → Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.Separation.Shell.vec (Cryptix.CertiAkita.ShellRow.fold p ds x).get =
    Cryptix.CertiAkita.Separation.Shell.fold p x ds
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.fold_vec

/--
info: @Cryptix.CertiAkita.ShellRow.difference : ∀ {n : ℕ} (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile)
  (x y : Cryptix.CertiAkita.Separation.Shell.Blocks p n) (ds : Fin n → Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.Separation.Shell.fold p (Cryptix.CertiAkita.ShellRow.diff x y) ds =
    Cryptix.CertiAkita.Separation.Shell.vec (Cryptix.CertiAkita.ShellRow.fold p ds x).get -
      Cryptix.CertiAkita.Separation.Shell.vec (Cryptix.CertiAkita.ShellRow.fold p ds y).get
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.difference

/--
info: @Cryptix.CertiAkita.ShellRow.equation_iff : ∀ {n : ℕ} (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile)
  (x y : Cryptix.CertiAkita.Separation.Shell.Blocks p n) (ds : Fin n → Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.Separation.Shell.equation p (Cryptix.CertiAkita.ShellRow.diff x y) (fun x => 0) ds ↔
    Cryptix.CertiAkita.ShellRow.fold p ds x = Cryptix.CertiAkita.ShellRow.fold p ds y ∧ x ≠ y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.equation_iff

/--
info: @Cryptix.CertiAkita.ShellRow.equation : ∀ {n : ℕ} (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile)
  (x y : Cryptix.CertiAkita.Separation.Shell.Blocks p n) (ds : Fin n → Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.ShellRow.pack (Cryptix.CertiAkita.ShellRow.coefficients p ds) x =
      Cryptix.CertiAkita.ShellRow.pack (Cryptix.CertiAkita.ShellRow.coefficients p ds) y →
    x ≠ y → Cryptix.CertiAkita.Separation.Shell.equation p (Cryptix.CertiAkita.ShellRow.diff x y) (fun x => 0) ds
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.equation

/--
info: @Cryptix.CertiAkita.ShellRow.holds_iff : ∀ {n : ℕ} (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile) (fits : n ≤ 2 ^ 64)
  (x y : Cryptix.CertiAkita.Separation.Shell.Blocks p n) (lanes : Fin (2 ^ 64) → Cryptix.CertiBlake2b.Digest64),
  (Cryptix.CertiAkita.ShellRow.test p fits x y).holds lanes ↔
    Cryptix.CertiAkita.ShellRow.fold p (lanes ∘ Fin.castLE fits) x =
        Cryptix.CertiAkita.ShellRow.fold p (lanes ∘ Fin.castLE fits) y ∧
      x ≠ y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.holds_iff

/--
info: @Cryptix.CertiAkita.ShellRow.site_iff : ∀ {n : ℕ} (plan : Cryptix.CertiAkita.Shallow.Plan)
  (site : Cryptix.CertiAkita.Shallow.Site plan) (fits : n ≤ 2 ^ 64)
  (x y : Cryptix.CertiAkita.Separation.Shell.Blocks (Cryptix.CertiAkita.Shallow.atSite plan site) n)
  (H : Cryptix.CertiAkita.Shallow.Lane plan → Cryptix.CertiBlake2b.Digest64),
  ((Cryptix.CertiAkita.ShellRow.test (Cryptix.CertiAkita.Shallow.atSite plan site) fits x y).holds fun j =>
      H (site, j)) ↔
    have ds := fun i => H (site, Fin.castLE fits i);
    Cryptix.CertiAkita.ShellRow.fold (Cryptix.CertiAkita.Shallow.atSite plan site) ds x =
        Cryptix.CertiAkita.ShellRow.fold (Cryptix.CertiAkita.Shallow.atSite plan site) ds y ∧
      x ≠ y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.site_iff

/--
info: @Cryptix.CertiAkita.ShellRow.address_eq : ∀ {n : ℕ} (plan : Cryptix.CertiAkita.Shallow.Plan)
  (site : Cryptix.CertiAkita.Shallow.Site plan) (fits : n ≤ 2 ^ 64) (i : Fin n),
  (Cryptix.CertiAkita.Shallow.address plan) (site, Fin.castLE fits i) = (site.1, Fin.castLE fits i, site.2)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.address_eq

/--
info: @Cryptix.CertiAkita.ShellRow.lane_eq : ∀ {n : ℕ} (plan : Cryptix.CertiAkita.Shallow.Plan)
  (site : Cryptix.CertiAkita.Shallow.Site plan) (fits : n ≤ 2 ^ 64) (i : Fin n),
  have ds := fun j =>
    Cryptix.CertiAkita.Shallow.blake plan ((Cryptix.CertiAkita.Shallow.address plan) (site, Fin.castLE fits j));
  Cryptix.CertiAkita.ShellRow.coefficients (Cryptix.CertiAkita.Shallow.atSite plan site) ds i =
    (Cryptix.CertiAkita.Shallow.challenge plan (site.1, Fin.castLE fits i, site.2)).get
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.lane_eq

/--
info: @Cryptix.CertiAkita.ShellRow.native_eq : ∀ {n : ℕ} (plan : Cryptix.CertiAkita.Shallow.Plan)
  (site : Cryptix.CertiAkita.Shallow.Site plan) (fits : n ≤ 2 ^ 64)
  (x : Cryptix.CertiAkita.Separation.Shell.Blocks (Cryptix.CertiAkita.Shallow.atSite plan site) n),
  Cryptix.CertiAkita.ShellRow.native plan site.1 site.2 fits x =
    Cryptix.CertiAkita.ShellRow.fold (Cryptix.CertiAkita.Shallow.atSite plan site)
      (fun i =>
        Cryptix.CertiAkita.Shallow.blake plan ((Cryptix.CertiAkita.Shallow.address plan) (site, Fin.castLE fits i)))
      x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.native_eq

/--
info: @Cryptix.CertiAkita.ShellRow.native_iff : ∀ {n : ℕ} (plan : Cryptix.CertiAkita.Shallow.Plan)
  (site : Cryptix.CertiAkita.Shallow.Site plan) (fits : n ≤ 2 ^ 64)
  (x y : Cryptix.CertiAkita.Separation.Shell.Blocks (Cryptix.CertiAkita.Shallow.atSite plan site) n),
  ((Cryptix.CertiAkita.ShellRow.test (Cryptix.CertiAkita.Shallow.atSite plan site) fits x y).holds fun j =>
      Cryptix.CertiAkita.Shallow.blake plan ((Cryptix.CertiAkita.Shallow.address plan) (site, j))) ↔
    Cryptix.CertiAkita.ShellRow.native plan site.1 site.2 fits x =
        Cryptix.CertiAkita.ShellRow.native plan site.1 site.2 fits y ∧
      x ≠ y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.native_iff

/--
info: @Cryptix.CertiAkita.ShellRow.native_collision : ∀ {n : ℕ} (plan : Cryptix.CertiAkita.Shallow.Plan)
  (site : Cryptix.CertiAkita.Shallow.Site plan) (fits : n ≤ 2 ^ 64)
  (x y : Cryptix.CertiAkita.Separation.Shell.Blocks (Cryptix.CertiAkita.Shallow.atSite plan site) n),
  Cryptix.CertiAkita.ShellRow.collision plan site.1 site.2 fits x y = true ↔
    (Cryptix.CertiAkita.ShellRow.test (Cryptix.CertiAkita.Shallow.atSite plan site) fits x y).holds fun j =>
      Cryptix.CertiAkita.Shallow.blake plan ((Cryptix.CertiAkita.Shallow.address plan) (site, j))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.ShellRow.native_collision

/--
info: 'Cryptix.CertiAkita.ShellRow.packDraws_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.packDraws_eq

/--
info: 'Cryptix.CertiAkita.ShellRow.fold_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.fold_eq

/--
info: 'Cryptix.CertiAkita.ShellRow.pack_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.pack_correct

/--
info: 'Cryptix.CertiAkita.ShellRow.different_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.different_iff

/--
info: 'Cryptix.CertiAkita.ShellRow.collision_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.collision_iff

/--
info: 'Cryptix.CertiAkita.ShellRow.pack_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.pack_vec

/--
info: 'Cryptix.CertiAkita.ShellRow.diff_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.diff_nonzero

/--
info: 'Cryptix.CertiAkita.ShellRow.fold_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.fold_vec

/--
info: 'Cryptix.CertiAkita.ShellRow.difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.difference

/--
info: 'Cryptix.CertiAkita.ShellRow.equation_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.equation_iff

/--
info: 'Cryptix.CertiAkita.ShellRow.equation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.equation

/--
info: 'Cryptix.CertiAkita.ShellRow.holds_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.holds_iff

/--
info: 'Cryptix.CertiAkita.ShellRow.site_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.site_iff

/--
info: 'Cryptix.CertiAkita.ShellRow.address_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.address_eq

/--
info: 'Cryptix.CertiAkita.ShellRow.lane_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.lane_eq

/--
info: 'Cryptix.CertiAkita.ShellRow.native_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.native_eq

/--
info: 'Cryptix.CertiAkita.ShellRow.native_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.native_iff

/--
info: 'Cryptix.CertiAkita.ShellRow.native_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.ShellRow.native_collision
