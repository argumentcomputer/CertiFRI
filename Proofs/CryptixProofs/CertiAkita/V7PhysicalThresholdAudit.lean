import CryptixProofs.CertiAkita.V7PhysicalThreshold

/-! Physical Johnson agreement and terminal rate. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.Schedule.physicalTheta : Cryptix.CertiAkita.V7.Schedule → ℝ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.V7.Schedule.inner => 105 / 256
  | Cryptix.CertiAkita.V7.Schedule.wide => 5 / 16
  | Cryptix.CertiAkita.V7.Schedule.ep1 => 19 / 64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Schedule.physicalTheta

/--
info: def Cryptix.CertiAkita.V7.Schedule.physicalPrice : Cryptix.CertiAkita.V7.Schedule → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.V7.Schedule.inner => 5400000
  | Cryptix.CertiAkita.V7.Schedule.wide => 3000000
  | Cryptix.CertiAkita.V7.Schedule.ep1 => 6000000
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Schedule.physicalPrice

/--
info: def Cryptix.CertiAkita.V7.Schedule.terminalRate : ℝ :=
3 / 4 / 2 ^ 268
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Schedule.terminalRate

/--
info: Cryptix.CertiAkita.V7.Schedule.physical_range : ∀ (s : Cryptix.CertiAkita.V7.Schedule),
  0 < s.physicalTheta ∧ s.physicalTheta ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Schedule.physical_range

/--
info: Cryptix.CertiAkita.V7.Schedule.physical_gap : ∀ (s : Cryptix.CertiAkita.V7.Schedule),
  (1 / 2) ^ s.lb < s.physicalTheta ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Schedule.physical_gap

/--
info: Cryptix.CertiAkita.V7.Schedule.physical_list : ∀ (s : Cryptix.CertiAkita.V7.Schedule),
  (s.physicalTheta - (1 / 2) ^ s.lb) / (s.physicalTheta ^ 2 - (1 / 2) ^ s.lb) < ↑10 + 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Schedule.physical_list

/--
info: Cryptix.CertiAkita.V7.Schedule.physical_coeff : ∀ (s : Cryptix.CertiAkita.V7.Schedule) {n d : ℕ},
  256 ≤ d →
    n = 2 ^ s.lb * d →
      Cryptix.CertiFRI.CurveListCAProof.curveListCoeff n d ⌈s.physicalTheta * ↑n⌉₊ ≤ s.physicalPrice * n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Schedule.physical_coeff

/--
info: Cryptix.CertiAkita.V7.Schedule.terminal_rate : ∀ (s : Cryptix.CertiAkita.V7.Schedule),
  s.physicalTheta ^ 187 / 2 ^ 28 ≤ Cryptix.CertiAkita.V7.Schedule.terminalRate
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Schedule.terminal_rate

/--
info: Cryptix.CertiAkita.V7.Schedule.terminal_le : Cryptix.CertiAkita.V7.Schedule.terminalRate ≤
  Cryptix.CertiAkita.V7.allowance
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Schedule.terminal_le

/--
info: 'Cryptix.CertiAkita.V7.Schedule.physical_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Schedule.physical_range

/--
info: 'Cryptix.CertiAkita.V7.Schedule.physical_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Schedule.physical_gap

/--
info: 'Cryptix.CertiAkita.V7.Schedule.physical_list' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Schedule.physical_list

/--
info: 'Cryptix.CertiAkita.V7.Schedule.physical_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Schedule.physical_coeff

/--
info: 'Cryptix.CertiAkita.V7.Schedule.terminal_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Schedule.terminal_rate

/--
info: 'Cryptix.CertiAkita.V7.Schedule.terminal_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Schedule.terminal_le
