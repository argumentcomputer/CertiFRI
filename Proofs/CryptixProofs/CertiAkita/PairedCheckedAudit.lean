import CryptixProofs.CertiAkita.PairedCheckedEp1

/-!
# Byte specialization of the quantified APQ2 client

The comparison is against an externally fixed canonical prefix. Both
executable forms agree on all inputs. The theorem uses the same measured
security statement and the same pin for the public multiplication grid.
-/

open Cryptix.CertiAkita.OuterAir.Paired

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.payload : ByteArray → ByteArray :=
fun bs => bs.extract 324 bs.size
-/
#guard_msgs (whitespace := lax) in
#print Public.payload

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.framedFor : Public.Statement → ByteArray → Bool :=
fun expected bs => decide (bs.size < 100000) && bs.extract 0 324 == Public.header ++ Public.scopeBytes expected
-/
#guard_msgs (whitespace := lax) in
#print Public.framedFor

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.verifyBytes : Public.Statement →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) → ByteArray → Bool :=
fun expected s context bs =>
  Public.framedFor expected bs &&
    verifyWith (fun k => Cryptix.CertiAkita.OuterAir.Work.filter k (Public.raw expected k)) (Public.fold expected) s
      (context expected.claim) expected.cm (Public.payload bs)
-/
#guard_msgs (whitespace := lax) in
#print Public.verifyBytes

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.Bytes.verify : ByteArray → Bool :=
fun bs =>
  if bs.size ≥ 100000 then false
  else
    Option.any (fun s => Public.verifyBytes PublicFixture.expected s PublicFixture.context bs)
      (Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed)
-/
#guard_msgs (whitespace := lax) in
#print PublicFixture.Bytes.verify

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes.cell : List Cryptix.CertiAkita.Fp128.F →
  ℕ → Cryptix.CertiAkita.Fp128.F :=
fun x x_1 => List.brecOn (motive := fun x => ℕ → Cryptix.CertiAkita.Fp128.F) x PublicCert.Bytes.cell._f x_1
-/
#guard_msgs (whitespace := lax) in
#print PublicCert.Bytes.cell

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes.publicGrid : Cryptix.CertiAkita.OuterAir.Grid :=
Vector.ofFn fun k =>
  have r := Cryptix.CertiAkita.OuterAir.Example.rows[↑k % 512];
  PublicCert.Bytes.cell (Cryptix.CertiAkita.OuterAir.cells r) (↑k / 512)
-/
#guard_msgs (whitespace := lax) in
#print PublicCert.Bytes.publicGrid

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes.setup? : Option Cryptix.CertiAkita.OuterAir.FirstFold.Setup :=
(Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed).bind fun s =>
  if
      Cryptix.CertiAkita.OuterAir.Disclosure.same (Cryptix.CertiAkita.Fp128.commit s PublicCert.Bytes.publicGrid)
          Cryptix.CertiAkita.OuterAir.Example.commitment =
        true then
    some s
  else none
-/
#guard_msgs (whitespace := lax) in
#print PublicCert.Bytes.setup?

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes.verify : ByteArray → Bool :=
fun bs =>
  if bs.size ≥ 100000 then false
  else
    Option.any (fun s => Public.verifyBytes PublicFixture.expected s PublicFixture.context bs) PublicCert.Bytes.setup?
-/
#guard_msgs (whitespace := lax) in
#print PublicCert.Bytes.verify

/--
info: Public.payload_encode : ∀ (expected : Public.Statement) (b : ByteArray), Public.payload (Public.encode expected b) = b
-/
#guard_msgs (whitespace := lax) in
#check @Public.payload_encode

/--
info: Public.framedFor_iff : ∀ (expected : Public.Statement) (bs : ByteArray),
  Public.framedFor expected bs = true ↔ Public.parse? bs = some (expected, Public.payload bs)
-/
#guard_msgs (whitespace := lax) in
#check @Public.framedFor_iff

/--
info: Public.verifyBytes_eq : ∀ (expected : Public.Statement) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (bs : ByteArray),
  Public.verifyBytes expected s context bs = Public.verifyFor expected s context bs
-/
#guard_msgs (whitespace := lax) in
#check @Public.verifyBytes_eq

/--
info: PublicFixture.Bytes.verify_eq : ∀ (bs : ByteArray), PublicFixture.Bytes.verify bs = PublicFixture.verify bs
-/
#guard_msgs (whitespace := lax) in
#check @PublicFixture.Bytes.verify_eq

/--
info: PublicFixture.Bytes.accepts : ∀ (bs : ByteArray),
  PublicFixture.Bytes.verify bs = true →
    bs.size < 100000 ∧
      ∃ s o,
        Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s ∧
          Public.verifyFor PublicFixture.expected s PublicFixture.context bs = true ∧
            Public.parse? bs = some (PublicFixture.expected, encode o) ∧
              Public.encode PublicFixture.expected (encode o) = bs ∧ Fits o ∧ (encode o).size < 99676
-/
#guard_msgs (whitespace := lax) in
#check @PublicFixture.Bytes.accepts

/--
info: PublicCert.Bytes.cell_eq : ∀ (xs : List Cryptix.CertiAkita.Fp128.F) (i : ℕ), PublicCert.Bytes.cell xs i = xs[i]?.getD 0
-/
#guard_msgs (whitespace := lax) in
#check @PublicCert.Bytes.cell_eq

/--
info: PublicCert.Bytes.publicGrid_eq : PublicCert.Bytes.publicGrid =
  Cryptix.CertiAkita.OuterAir.grid Cryptix.CertiAkita.OuterAir.Example.rows
-/
#guard_msgs (whitespace := lax) in
#check @PublicCert.Bytes.publicGrid_eq

/--
info: PublicCert.Bytes.setup_eq : PublicCert.Bytes.setup? = Cryptix.CertiAkita.OuterAir.Example.pin?
-/
#guard_msgs (whitespace := lax) in
#check @PublicCert.Bytes.setup_eq

/--
info: PublicCert.Bytes.verify_eq : ∀ (bs : ByteArray), PublicCert.Bytes.verify bs = PublicCert.checked bs
-/
#guard_msgs (whitespace := lax) in
#check @PublicCert.Bytes.verify_eq

/--
info: PublicCert.Bytes.allowed : ∀ (bs : ByteArray),
  PublicCert.Bytes.verify bs = true →
    bs.size < 100000 ∧
      ∃ s,
        Cryptix.CertiAkita.OuterAir.Example.pin? = some s ∧
          Public.verifyFor PublicFixture.expected s PublicFixture.context bs = true
-/
#guard_msgs (whitespace := lax) in
#check @PublicCert.Bytes.allowed

/--
info: PublicCert.Bytes.exact_program : ∀ (bs : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.run Family.concrete (PublicFixture.program bs) = PublicCert.Bytes.verify bs
-/
#guard_msgs (whitespace := lax) in
#check @PublicCert.Bytes.exact_program

/--
info: PublicCert.Bytes.sound_ep1 : ∀ (bs : ByteArray),
  PublicCert.Bytes.verify bs = true →
    bs.size < 100000 ∧
      PublicCert.checkOK = true ∧
        ∃ s o,
          PublicCert.pin? = some s ∧
            Public.parse? bs = some (PublicFixture.expected, encode o) ∧
              Public.encode PublicFixture.expected (encode o) = bs ∧
                Fits o ∧
                  (encode o).size < 99676 ∧
                    Public.verifyFor PublicFixture.expected s PublicFixture.context bs = true ∧
                      Cryptix.CertiFRI.Oracle.OracleComp.run Family.concrete (PublicFixture.program bs) = true ∧
                        (∀ (input : ByteArray),
                            Cryptix.CertiFRI.Oracle.OracleComp.run Family.concrete (PublicFixture.program input) =
                              PublicCert.Bytes.verify input) ∧
                          PublicCert.Security s
-/
#guard_msgs (whitespace := lax) in
#check @PublicCert.Bytes.sound_ep1

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.payload_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.payload_encode

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.framedFor_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.framedFor_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.verifyBytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.verifyBytes_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.Bytes.verify_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicFixture.Bytes.verify_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.Bytes.accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicFixture.Bytes.accepts

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes.cell_eq' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicCert.Bytes.cell_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes.publicGrid_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicCert.Bytes.publicGrid_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes.setup_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicCert.Bytes.setup_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes.verify_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicCert.Bytes.verify_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes.allowed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicCert.Bytes.allowed

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes.exact_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicCert.Bytes.exact_program

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Bytes.sound_ep1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicCert.Bytes.sound_ep1
