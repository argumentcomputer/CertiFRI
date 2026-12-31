import CryptixProofs.CertiAkita.ReprogramWork

/-! Exact averaging over all paid APQ2 lanes, with the full auxiliary input retained. -/

/--
info: @[reducible] def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Other : Type :=
{ j // j ≠ 8 } → Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Other

/--
info: @[reducible] def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Paid : Type :=
Cryptix.CertiAkita.Quantum.Track.Tail ×
  Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Other ×
    Cryptix.CertiAkita.Qrom.Word × Cryptix.CertiAkita.Qrom.Word × Cryptix.CertiAkita.Qrom.Word × Fin (2 ^ 110)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Paid

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.splitWork : Fin (2 ^ 18) ×
    Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Paid ≃
  Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Rest :=
Cryptix.CertiAkita.OuterAir.Paired.Public.FS.rearrange✝.trans Cryptix.CertiAkita.OuterAir.Paired.Public.FS.unpack✝.symm
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.Public.FS.splitWork

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embed : Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Paid →
  Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Rest :=
fun u => Cryptix.CertiAkita.OuterAir.Paired.Public.FS.splitWork (0, u)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embed

/--
info: Cryptix.CertiAkita.OuterAir.Paired.Public.FS.split_work_iff : ∀ (z : Fin (2 ^ 18))
  (u : Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Paid),
  Cryptix.CertiAkita.OuterAir.Paired.work ((Cryptix.CertiAkita.OuterAir.Paired.Public.FS.splitWork (z, u)).2 8) = true ↔
    z = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.FS.split_work_iff

/--
info: Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embedded : ∀ (u : Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Paid),
  Cryptix.CertiAkita.OuterAir.Paired.work ((Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embed u).2 8) = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embedded

/--
info: Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embed_injective : Function.Injective
  Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embed_injective

/--
info: Cryptix.CertiAkita.OuterAir.Paired.Public.FS.paid_iff : ∀ (u : Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Rest),
  Cryptix.CertiAkita.OuterAir.Paired.work (u.2 8) = true ↔
    ∃! p, Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embed p = u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.FS.paid_iff

/--
info: Cryptix.CertiAkita.OuterAir.Paired.Public.FS.work_average : ∀
  (f : Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Rest → ℝ),
  (Cryptix.CertiFRI.Oracle.Program.avg fun u =>
      if Cryptix.CertiAkita.OuterAir.Paired.work (u.2 8) = true then f u else 0) =
    1 / 2 ^ 18 * Cryptix.CertiFRI.Oracle.Program.avg fun u => f (Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embed u)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.FS.work_average

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.split_work_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.FS.split_work_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embedded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embedded

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embed_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.FS.embed_injective

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.paid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.FS.paid_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.work_average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.FS.work_average
