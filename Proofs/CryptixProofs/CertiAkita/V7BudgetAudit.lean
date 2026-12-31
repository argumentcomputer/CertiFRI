import CryptixProofs.CertiAkita.V7Budget
import CryptixProofs.CertiAkita.V7BudgetBoundary

/-!
# Pinned layout-8 round budget

The five integer conditions are checked on the supplied system and
batch bounds. These locks retain the guarded point calculation, the
conversion to CertiFRI proof bounds, and the numerical controls.
-/

open Cryptix.CertiAkita.V7 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.Exec.Stark

/--
info: def Cryptix.CertiAkita.V7.Budget.fits : ℕ → Bool :=
fun x => decide (4 * 2 ^ 261 * x ≤ 3 * Goldilocks.order ^ 5)
-/
#guard_msgs (whitespace := lax) in
#print Budget.fits

/--
info: def Cryptix.CertiAkita.V7.Budget.pointOk : System Goldilocks Digest64 → Bool :=
fun sys =>
  if sys.circuits.size = 0 then true
  else
    if sys.maxLogDegree + sys.fri.logBlowup < 56 then
      Budget.fits (10 * Admissible.zetaBound sys + Admissible.cosetBound sys)
    else false
-/
#guard_msgs (whitespace := lax) in
#print Budget.pointOk

/--
info: def Cryptix.CertiAkita.V7.Budget.check : System Goldilocks Digest64 → BatchBounds → Bool :=
fun sys B =>
  Budget.pointOk sys && Budget.fits (10 * (Admissible.constraintBound sys 5 - 1)) &&
        Budget.fits (2 * Admissible.rowItemBound B) &&
      Budget.fits (2 * Admissible.rowItemBound B * Admissible.lenBound sys B) &&
    Budget.fits (45 * B.rows)
-/
#guard_msgs (whitespace := lax) in
#print Budget.check

/--
info: structure Cryptix.CertiAkita.V7.Budget.Valid (sys : System Goldilocks Digest64) (B : Bounds) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.V7.Budget.Valid.constraint : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤
      3 * Goldilocks.order ^ 5
  Cryptix.CertiAkita.V7.Budget.Valid.point : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤
      3 * Goldilocks.order ^ 5
  Cryptix.CertiAkita.V7.Budget.Valid.beta : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5
  Cryptix.CertiAkita.V7.Budget.Valid.gamma : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤
      3 * Goldilocks.order ^ 5
  Cryptix.CertiAkita.V7.Budget.Valid.pin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5
constructor:
  Cryptix.CertiAkita.V7.Budget.Valid.mk {sys : System Goldilocks Digest64} {B : Bounds}
    (constraint : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5)
    (point : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 5)
    (beta : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 5)
    (gamma : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 5)
    (pin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5) : Budget.Valid sys B
-/
#guard_msgs (whitespace := lax) in
#print Budget.Valid

/--
info: Budget.exponent_limit : ∀ (sys : System Goldilocks Digest64),
  0 < sys.circuits.size →
    4 * 2 ^ 261 * (10 * Admissible.zetaBound sys + Admissible.cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 →
      sys.maxLogDegree + sys.fri.logBlowup < 56
-/
#guard_msgs (whitespace := lax) in
#check @Budget.exponent_limit

/--
info: Budget.point_iff : ∀ (sys : System Goldilocks Digest64),
  Budget.pointOk sys = true ↔
    4 * 2 ^ 261 * (10 * Admissible.zetaBound sys + Admissible.cosetBound sys) ≤ 3 * Goldilocks.order ^ 5
-/
#guard_msgs (whitespace := lax) in
#check @Budget.point_iff

/--
info: Budget.check_spec : ∀ (sys : System Goldilocks Digest64) (B : BatchBounds),
  Budget.check sys B = true ↔
    4 * 2 ^ 261 * (10 * (Admissible.constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order ^ 5 ∧
      4 * 2 ^ 261 * (10 * Admissible.zetaBound sys + Admissible.cosetBound sys) ≤ 3 * Goldilocks.order ^ 5 ∧
        4 * 2 ^ 261 * (2 * Admissible.rowItemBound B) ≤ 3 * Goldilocks.order ^ 5 ∧
          4 * 2 ^ 261 * (2 * Admissible.rowItemBound B * Admissible.lenBound sys B) ≤ 3 * Goldilocks.order ^ 5 ∧
            4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Goldilocks.order ^ 5
-/
#guard_msgs (whitespace := lax) in
#check @Budget.check_spec

/--
info: Budget.check_iff : ∀ (sys : System Goldilocks Digest64) (B : BatchBounds),
  Budget.check sys B = true ↔ Budget.Valid sys B.toBounds
-/
#guard_msgs (whitespace := lax) in
#check @Budget.check_iff

/--
info: @Budget.valid : ∀ {sys : System Goldilocks Digest64} {B : BatchBounds},
  Budget.check sys B = true → Budget.Valid sys B.toBounds
-/
#guard_msgs (whitespace := lax) in
#check @Budget.valid

/--
info: @Budget.Valid.round : ∀ {sys : System Goldilocks Digest64} {bounds : Bounds},
  Budget.Valid sys bounds →
    ∀ (i : ℕ), roundErrP GoldilocksExt5.starkModel sys bounds 10 (3 / 4 / 2 ^ 261) i ≤ 3 / 4 / 2 ^ 261
-/
#guard_msgs (whitespace := lax) in
#check @Budget.Valid.round

/--
info: @Budget.round : ∀ {sys : System Goldilocks Digest64} {B : BatchBounds},
  Budget.check sys B = true →
    ∀ (i : ℕ), roundErrP GoldilocksExt5.starkModel sys B.toBounds 10 (3 / 4 / 2 ^ 261) i ≤ 3 / 4 / 2 ^ 261
-/
#guard_msgs (whitespace := lax) in
#check @Budget.round

/--
info: Budget.cutoff : ∀ (x : ℕ), Budget.fits x = true ↔ x ≤ 432345563724251136
-/
#guard_msgs (whitespace := lax) in
#check @Budget.cutoff

/--
info: Budget.Controls.exponent_edges : Budget.pointOk (Cryptix.CertiAkita.V7.Budget.Controls.probe✝ true 0 55) = true ∧
  Budget.pointOk (Cryptix.CertiAkita.V7.Budget.Controls.probe✝ true 0 56) = false ∧
    Budget.pointOk (Cryptix.CertiAkita.V7.Budget.Controls.probe✝ true (2 ^ 60) 3) = false ∧
      Budget.pointOk (Cryptix.CertiAkita.V7.Budget.Controls.probe✝ false (2 ^ 60) 3) = true
-/
#guard_msgs (whitespace := lax) in
#check @Budget.Controls.exponent_edges

/--
info: Budget.Controls.batch_edges : have sys := Cryptix.CertiAkita.V7.Budget.Controls.probe✝ true 29 3;
have limit := 432345563724251136;
have B := { shards := 1, claims := 1, messages := 0, len := 0, rows := 0, lookupRows := 0 };
Budget.check sys
      { shards := B.shards, claims := B.claims, messages := B.messages, len := B.len, rows := limit / 45,
        lookupRows := B.lookupRows } =
    true ∧
  Budget.check sys
        { shards := B.shards, claims := B.claims, messages := B.messages, len := B.len, rows := limit / 45 + 1,
          lookupRows := B.lookupRows } =
      false ∧
    Budget.check sys
          { shards := B.shards, claims := B.claims, messages := limit / 2 - 1, len := B.len, rows := B.rows,
            lookupRows := B.lookupRows } =
        true ∧
      Budget.check sys
            { shards := B.shards, claims := B.claims, messages := limit / 2, len := B.len, rows := B.rows,
              lookupRows := B.lookupRows } =
          false ∧
        Budget.check sys
              { shards := B.shards, claims := B.claims, messages := B.messages, len := limit / 2, rows := B.rows,
                lookupRows := B.lookupRows } =
            true ∧
          Budget.check sys
              { shards := B.shards, claims := B.claims, messages := B.messages, len := limit / 2 + 1, rows := B.rows,
                lookupRows := B.lookupRows } =
            false
-/
#guard_msgs (whitespace := lax) in
#check @Budget.Controls.batch_edges

/--
info: 'Cryptix.CertiAkita.V7.Budget.exponent_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budget.exponent_limit

/--
info: 'Cryptix.CertiAkita.V7.Budget.point_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budget.point_iff

/--
info: 'Cryptix.CertiAkita.V7.Budget.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budget.check_spec

/--
info: 'Cryptix.CertiAkita.V7.Budget.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budget.check_iff

/--
info: 'Cryptix.CertiAkita.V7.Budget.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budget.valid

/--
info: 'Cryptix.CertiAkita.V7.Budget.Valid.round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budget.Valid.round

/--
info: 'Cryptix.CertiAkita.V7.Budget.round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budget.round

/--
info: 'Cryptix.CertiAkita.V7.Budget.cutoff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budget.cutoff

/--
info: 'Cryptix.CertiAkita.V7.Budget.Controls.exponent_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budget.Controls.exponent_edges

/--
info: 'Cryptix.CertiAkita.V7.Budget.Controls.batch_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Budget.Controls.batch_edges
