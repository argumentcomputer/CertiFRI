import CryptixProofs.CertiAkita.V7SampleFill

/-! Simulation-only completion, rejection and product fairness locks. -/

/--
info: def Cryptix.CertiAkita.V7Sample.fill : Cryptix.CertiAkita.V7Sample.Source → Cryptix.CertiFRI.P3.Fp5Model :=
fun x => (Cryptix.CertiAkita.V7Sample.extModel x.1).getD x.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7Sample.fill

/--
info: @Cryptix.CertiAkita.V7Sample.on_success : ∀ {b : Cryptix.CertiAkita.V7Sample.Blocks 40}
  {x : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.V7Sample.extModel b = some x →
    ∀ (fallback : Cryptix.CertiFRI.P3.Fp5Model), Cryptix.CertiAkita.V7Sample.fill (b, fallback) = x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.on_success

/--
info: @Cryptix.CertiAkita.V7Sample.on_failure : ∀ {b : Cryptix.CertiAkita.V7Sample.Blocks 40},
  Cryptix.CertiAkita.V7Sample.extModel b = none →
    ∀ (fallback : Cryptix.CertiFRI.P3.Fp5Model), Cryptix.CertiAkita.V7Sample.fill (b, fallback) = fallback
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.on_failure

/--
info: Cryptix.CertiAkita.V7Sample.accepted_iff : ∀ (b : Cryptix.CertiAkita.V7Sample.Blocks 40)
  (fallback x : Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiAkita.V7Sample.extModel b = some x ↔
    (Cryptix.CertiAkita.V7Sample.extModel b).isSome = true ∧ Cryptix.CertiAkita.V7Sample.fill (b, fallback) = x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.accepted_iff

/--
info: @Cryptix.CertiAkita.V7Sample.physical_fill : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Cryptix.CertiAkita.V7Sample.Boundary c →
    ∀ {x : Cryptix.CertiFRI.P3.GoldilocksExt5},
      (Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 c).2 = some x →
        ∀ (fallback : Cryptix.CertiFRI.P3.Fp5Model),
          Cryptix.CertiAkita.V7Sample.fill (Cryptix.CertiAkita.V7Sample.physical 40 c, fallback) = x.toModel
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.physical_fill

/--
info: @Cryptix.CertiAkita.V7Sample.physical_failure : ∀ {c : Cryptix.CertiFRI.P3.V7.V7Challenger},
  Cryptix.CertiAkita.V7Sample.Boundary c →
    (Cryptix.CertiFRI.P3.V7.V7Challenger.sampleExt5Aux 64 c).2 = none →
      ∀ (fallback : Cryptix.CertiFRI.P3.Fp5Model),
        (Cryptix.CertiAkita.V7Sample.extModel (Cryptix.CertiAkita.V7Sample.physical 40 c)).isSome = false ∧
          Cryptix.CertiAkita.V7Sample.fill (Cryptix.CertiAkita.V7Sample.physical 40 c, fallback) = fallback
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.physical_failure

/--
info: Cryptix.CertiAkita.V7Sample.fill_mass : ∀ (x : Cryptix.CertiFRI.P3.Fp5Model),
  (Cryptix.CertiFRI.Oracle.Program.avg fun u => if Cryptix.CertiAkita.V7Sample.fill u = x then 1 else 0) =
    1 / ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.fill_mass

/--
info: Cryptix.CertiAkita.V7Sample.fill_fiber : ∀ (x : Cryptix.CertiFRI.P3.Fp5Model),
  Fintype.card { u // Cryptix.CertiAkita.V7Sample.fill u = x } = Fintype.card (Cryptix.CertiAkita.V7Sample.Blocks 40)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.fill_fiber

/--
info: Cryptix.CertiAkita.V7Sample.split_first : ∀ (u : Cryptix.CertiAkita.V7Sample.Source),
  (Cryptix.CertiAkita.V7Sample.split u).1 = Cryptix.CertiAkita.V7Sample.fill u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.split_first

/--
info: Cryptix.CertiAkita.V7Sample.fill_balanced : Cryptix.CertiFRI.Oracle.Balanced Cryptix.CertiAkita.V7Sample.fill
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.fill_balanced

/--
info: Cryptix.CertiAkita.V7Sample.fill_product : ∀ (ι : Type) [Finite ι],
  Cryptix.CertiFRI.Oracle.Balanced fun u i => Cryptix.CertiAkita.V7Sample.fill (u i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.fill_product

/--
info: @Cryptix.CertiAkita.V7Sample.fill_fraction : ∀ {p : Cryptix.CertiFRI.P3.Fp5Model → Prop} {ε : ℝ},
  Cryptix.CertiFRI.Oracle.FractionLE p ε →
    Cryptix.CertiFRI.Oracle.FractionLE (fun u => p (Cryptix.CertiAkita.V7Sample.fill u)) ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7Sample.fill_fraction

/--
info: 'Cryptix.CertiAkita.V7Sample.on_success' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.on_success

/--
info: 'Cryptix.CertiAkita.V7Sample.on_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.on_failure

/--
info: 'Cryptix.CertiAkita.V7Sample.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.accepted_iff

/--
info: 'Cryptix.CertiAkita.V7Sample.physical_fill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.physical_fill

/--
info: 'Cryptix.CertiAkita.V7Sample.physical_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.physical_failure

/--
info: 'Cryptix.CertiAkita.V7Sample.fill_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.fill_mass

/--
info: 'Cryptix.CertiAkita.V7Sample.fill_fiber' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.fill_fiber

/--
info: 'Cryptix.CertiAkita.V7Sample.split_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.split_first

/--
info: 'Cryptix.CertiAkita.V7Sample.fill_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.fill_balanced

/--
info: 'Cryptix.CertiAkita.V7Sample.fill_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.fill_product

/--
info: 'Cryptix.CertiAkita.V7Sample.fill_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7Sample.fill_fraction
