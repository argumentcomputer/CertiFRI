import CryptixProofs.CertiAkita.ShellLift

/-! Signed coefficient lifts retain the executable shell and its exact weight. -/

/--
info: def Cryptix.CertiAkita.Separation.lifted : (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile) →
  Cryptix.CertiBlake2b.Digest64 → Fin p.d → ℤ :=
fun p d i => Cryptix.CertiAkita.Separation.signed ((Cryptix.CertiAkita.Fp128.UnitShell.draw p d).get i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Separation.lifted

/--
info: @Cryptix.CertiAkita.Separation.signed_unit : ∀ {a : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.Fp128.UnitShell.allowed a = true →
    ↑(Cryptix.CertiAkita.Separation.signed a) = Cryptix.CertiAkita.Fp128.Ext.scalar a ∧
      |Cryptix.CertiAkita.Separation.signed a| = if Cryptix.CertiAkita.Fp128.Sparse.isUnit a = true then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Separation.signed_unit

/--
info: @Cryptix.CertiAkita.Separation.lift_weight : ∀ {d w : ℕ} {v : Vector Cryptix.CertiAkita.Fp128.F d},
  Cryptix.CertiAkita.Fp128.UnitShell.Valid w v → ∑ i, |Cryptix.CertiAkita.Separation.signed (v.get i)| = ↑w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Separation.lift_weight

/--
info: Cryptix.CertiAkita.Separation.lifted_value : ∀ (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile)
  (d : Cryptix.CertiBlake2b.Digest64) (i : Fin p.d),
  ↑(Cryptix.CertiAkita.Separation.lifted p d i) =
    Cryptix.CertiAkita.Fp128.Ext.scalar ((Cryptix.CertiAkita.Fp128.UnitShell.draw p d).get i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Separation.lifted_value

/--
info: Cryptix.CertiAkita.Separation.lifted_weight : ∀ (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile)
  (d : Cryptix.CertiBlake2b.Digest64), ∑ i, |Cryptix.CertiAkita.Separation.lifted p d i| = ↑p.w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Separation.lifted_weight

/--
info: Cryptix.CertiAkita.Separation.lifted_ne : ∀ (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile)
  (d e : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.Fp128.UnitShell.slot p d ≠ Cryptix.CertiAkita.Fp128.UnitShell.slot p e →
    Cryptix.CertiAkita.Separation.lifted p d ≠ Cryptix.CertiAkita.Separation.lifted p e
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Separation.lifted_ne

/--
info: Cryptix.CertiAkita.Separation.shell_difference_weight : ∀ (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile)
  (d e : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.Fp128.UnitShell.slot p d ≠ Cryptix.CertiAkita.Fp128.UnitShell.slot p e →
    ∃ a,
      a ≠ 0 ∧
        ∑ i, |a i| ≤ 2 * ↑p.w ∧
          ∀ (i : Fin p.d),
            ↑(a i) =
              Cryptix.CertiAkita.Fp128.Ext.scalar ((Cryptix.CertiAkita.Fp128.UnitShell.draw p d).get i) -
                Cryptix.CertiAkita.Fp128.Ext.scalar ((Cryptix.CertiAkita.Fp128.UnitShell.draw p e).get i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Separation.shell_difference_weight

/--
info: Cryptix.CertiAkita.Separation.shell_difference : ∀ (p : Cryptix.CertiAkita.Fp128.UnitShell.Profile)
  (d e : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.Fp128.UnitShell.slot p d ≠ Cryptix.CertiAkita.Fp128.UnitShell.slot p e →
    ∃ a,
      a ≠ 0 ∧
        ∑ i, |a i| ≤ 128 ∧
          ∀ (i : Fin p.d),
            ↑(a i) =
              Cryptix.CertiAkita.Fp128.Ext.scalar ((Cryptix.CertiAkita.Fp128.UnitShell.draw p d).get i) -
                Cryptix.CertiAkita.Fp128.Ext.scalar ((Cryptix.CertiAkita.Fp128.UnitShell.draw p e).get i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Separation.shell_difference

/--
info: 'Cryptix.CertiAkita.Separation.signed_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Separation.signed_unit

/--
info: 'Cryptix.CertiAkita.Separation.lift_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Separation.lift_weight

/--
info: 'Cryptix.CertiAkita.Separation.lifted_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Separation.lifted_value

/--
info: 'Cryptix.CertiAkita.Separation.lifted_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Separation.lifted_weight

/--
info: 'Cryptix.CertiAkita.Separation.lifted_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Separation.lifted_ne

/--
info: 'Cryptix.CertiAkita.Separation.shell_difference_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Separation.shell_difference_weight

/--
info: 'Cryptix.CertiAkita.Separation.shell_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Separation.shell_difference
