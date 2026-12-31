import Cryptix.CertiAkita.PairedPublicCert
import CryptixProofs.CertiAkita.PairedPublicRelation
import CryptixProofs.CertiAkita.PairedHonest

/-!
# Audit of the APQ2 reference certificate

The allowance is the tagged verifier's additive information term.
The public relation still charges matrix discrepancies. In the wire
calculation, all 324 envelope bytes are charged before either response.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.PublicCert

open PublicFixture Fp128

theorem wire_limit (st : Public.Statement) (o : Paired.Proof)
    (width : o.pre.size = OuterAir.byteSize 9) :
    (Public.encode st (Paired.encode o)).size < 100000 ↔
      QuadraticResponse.active o.first.z + QuadraticResponse.active o.second ≤
        (if FirstFold.compact o.first.partials then 18 else 4) := by
  rw [Public.encoded_size,Paired.size o width,FirstFold.partialSize]
  split <;> omega

theorem measured (s : FirstFold.Setup) (bs : ByteArray) :
    (Public.real (fun st => decide (st = PublicFixture.expected)) s context bs).QueryBound
      (accounting.airCalls + accounting.foldCalls) :=
  Public.real_cost ..

theorem concrete (bs : ByteArray) :
    checked bs = true ↔ ∃ s, Example.pin? = some s ∧
      (Public.real (fun st => decide (st = PublicFixture.expected)) s context bs).run Family.concrete = true := by
  simp only [checked_pin,Public.real_concrete,Public.verifyFor]

theorem budget (Q : ℕ) :
    foldCost (2*Q) + airCost (2*Q) ≤
      (accounting.numerator : ℝ) / accounting.denominator * (((count Q : ℕ) : ℝ) / 2^128)^2 := by
  rw [show accounting.numerator = 21 from rfl,show accounting.denominator = 256 from rfl]
  push_cast
  exact Pinned.standard_budget Q

end Cryptix.CertiAkita.OuterAir.Paired.PublicCert

-- Checked declarations

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.scopeBytes : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
  ByteArray :=
fun st => st.claim.toBytes ++ Cryptix.CertiAkita.Fp128.encode st.cm
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.Public.scopeBytes

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.freshDomain : ByteArray :=
"Ix-Akita-Q2-PU01".toUTF8
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.Public.freshDomain

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.input : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
  ByteArray → ByteArray → ByteArray :=
fun st oldPersonal oldInput => Cryptix.CertiAkita.OuterAir.Paired.Public.scopeBytes st ++ (oldPersonal ++ oldInput)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.Public.input

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.raw : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
  Cryptix.CertiAkita.OuterAir.Oracle 9 :=
fun st k =>
  Cryptix.CertiBlake2b.hashWithPersonal Cryptix.CertiAkita.OuterAir.Paired.Public.freshDomain
    (Cryptix.CertiAkita.OuterAir.Paired.Public.input st (Cryptix.CertiAkita.OuterAir.Work.domain k) k.input)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.Public.raw

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.fold : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
  Cryptix.CertiAkita.OuterAir.Paired.Coins :=
fun st k =>
  Cryptix.CertiBlake2b.hashWithPersonal Cryptix.CertiAkita.OuterAir.Paired.Public.freshDomain
    (Cryptix.CertiAkita.OuterAir.Paired.Public.input st Cryptix.CertiAkita.OuterAir.Paired.personal
      (Cryptix.CertiAkita.OuterAir.Paired.input k))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.Public.fold

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.parse? : ByteArray →
  Option (Cryptix.CertiAkita.OuterAir.Paired.Public.Statement × ByteArray) :=
fun bs =>
  if bs.size ≥ 100000 then none
  else
    if (bs.extract 0 4 != Cryptix.CertiAkita.OuterAir.Paired.Public.header) = true then none
    else
      have rest := bs.extract 4 bs.size;
      do
      let st ← Cryptix.CertiAkita.OuterAir.Paired.Public.readScope? (rest.extract 0 320)
      pure (st, rest.extract 320 rest.size)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.Public.parse?

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.verifyWith : (Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
    Cryptix.CertiAkita.OuterAir.Oracle 9) →
  (Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Cryptix.CertiAkita.OuterAir.Paired.Coins) →
    Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
      (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) → ByteArray → Bool :=
fun air folds s context bs =>
  match Cryptix.CertiAkita.OuterAir.Paired.Public.parse? bs with
  | none => false
  | some (st, b) =>
    Cryptix.CertiAkita.OuterAir.Paired.verifyWith (fun k => Cryptix.CertiAkita.OuterAir.Work.filter k (air st k))
      (folds st) s (context st.claim) st.cm b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.Public.verifyWith

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.verifyFor : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) → ByteArray → Bool :=
fun expected => Cryptix.CertiAkita.OuterAir.Paired.Public.verifyAuthorized fun st => decide (st = expected)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.Public.verifyFor

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.verifyAuthorized : (Cryptix.CertiAkita.OuterAir.Paired.Public.Statement →
    Bool) →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) → ByteArray → Bool :=
fun permit s context bs =>
  match Cryptix.CertiAkita.OuterAir.Paired.Public.parse? bs with
  | none => false
  | some (st, b) =>
    permit st &&
      Cryptix.CertiAkita.OuterAir.Paired.verifyWith
        (fun k => Cryptix.CertiAkita.OuterAir.Work.filter k (Cryptix.CertiAkita.OuterAir.Paired.Public.raw st k))
        (Cryptix.CertiAkita.OuterAir.Paired.Public.fold st) s (context st.claim) st.cm b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.Public.verifyAuthorized

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicCert.accounting : Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Accounting :=
{ airCalls := Cryptix.CertiAkita.ParamCert.transcript.airQueries,
  foldCalls := Cryptix.CertiAkita.ParamCert.transcript.foldQueries, finalCalls := 1, numerator := 21,
  denominator := 256, ceiling := Cryptix.CertiAkita.ParamCert.transcript.ceiling }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.PublicCert.accounting

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicCert.count : ℕ → ℕ :=
fun Q =>
  Q +
    (Cryptix.CertiAkita.OuterAir.Paired.PublicCert.accounting.airCalls +
        Cryptix.CertiAkita.OuterAir.Paired.PublicCert.accounting.foldCalls +
      Cryptix.CertiAkita.OuterAir.Paired.PublicCert.accounting.finalCalls)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.PublicCert.count

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicCert.format : Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Format :=
{ magic := Cryptix.CertiAkita.OuterAir.Paired.Public.header, innerMagic := Cryptix.CertiAkita.OuterAir.Paired.header,
  domain := Cryptix.CertiAkita.OuterAir.Paired.Public.freshDomain,
  claimBytes := Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.expected.claim.toBytes.size,
  commitmentBytes :=
    (Cryptix.CertiAkita.Fp128.encode Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.expected.cm).size,
  compactOnly := false, cap := 100000 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.PublicCert.format

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checkFormat : Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Format →
  Bool :=
fun fmt =>
  decide
    (fmt.magic = "APQ2".toUTF8 ∧
      fmt.innerMagic = "AFQ2".toUTF8 ∧
        fmt.domain = "Ix-Akita-Q2-PU01".toUTF8 ∧
          fmt.domain.size = 16 ∧
            fmt.claimBytes = 64 ∧
              fmt.commitmentBytes = 256 ∧
                fmt.overhead = 324 ∧ fmt.compactOnly = false ∧ fmt.cap = 100000 ∧ fmt.innerCap = 99676)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checkFormat

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checkShared : Bool :=
Cryptix.CertiAkita.ParamCert.geometry.fits &&
  decide
    (Cryptix.CertiAkita.ParamCert.geometry.modulus = Cryptix.CertiAkita.Fp128.q ∧
      Cryptix.CertiAkita.ParamCert.geometry.extension = 2 ∧
        Cryptix.CertiAkita.ParamCert.geometry.nonresidue = 7 ∧
          Cryptix.CertiAkita.ParamCert.geometry.airVariables = 9 ∧
            Cryptix.CertiAkita.ParamCert.geometry.pcsVariables = 14 ∧
              Cryptix.CertiAkita.ParamCert.geometry.setupScalars = 65536 ∧
                Cryptix.CertiAkita.ParamCert.geometry.commitment =
                    [{ columns := 52, dimension := 512, radius := 512 },
                      { columns := 344, dimension := 64, radius := 4 },
                      { columns := 2048, dimension := 32, radius := 1 },
                      { columns := 256, dimension := 16, radius := 1 }] ∧
                  Cryptix.CertiAkita.ParamCert.geometry.dLimb =
                      [{ columns := 344, dimension := 64, radius := 4 },
                        { columns := 256, dimension := 32, radius := 1 },
                        { columns := 256, dimension := 16, radius := 1 }] ∧
                    Cryptix.CertiAkita.ParamCert.paired =
                        { nonterminal := [{ dimension := 64, units := 31, doubles := 10, bits := 128 }],
                          terminal := none, responses := 2, blocks := 8, maxAbs := 208896 } ∧
                      Cryptix.CertiAkita.ParamCert.transcript.airWork = 12 ∧
                        Cryptix.CertiAkita.ParamCert.transcript.extraWork = 3 ∧
                          Cryptix.CertiAkita.ParamCert.transcript.foldWork = 18 ∧
                            Cryptix.CertiAkita.ParamCert.transcript.workLane = 16 ∧
                              Cryptix.CertiAkita.OuterAir.Paired.PublicCert.accounting =
                                  { airCalls := 83, foldCalls := 17, finalCalls := 1, numerator := 21,
                                    denominator := 256, ceiling := 2 ^ 64 } ∧
                                Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.expected.claim =
                                    Cryptix.CertiAkita.OuterAir.Example.context.anchor ∧
                                  Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.expected.cm =
                                      Cryptix.CertiAkita.OuterAir.Example.commitment ∧
                                    Cryptix.CertiAkita.Fp128.seed = Cryptix.CertiAkita.Fp128.le 32 16045690984503098046)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checkShared

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checkOK : Bool :=
Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checkFormat Cryptix.CertiAkita.OuterAir.Paired.PublicCert.format &&
  Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checkShared
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checkOK

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicCert.pin? : Option Cryptix.CertiAkita.OuterAir.FirstFold.Setup :=
if Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checkOK = true then Cryptix.CertiAkita.OuterAir.Example.pin? else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.PublicCert.pin?

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked : ByteArray → Bool :=
fun bs =>
  match Cryptix.CertiAkita.OuterAir.Paired.Public.parse? bs with
  | none => false
  | some (st, b) =>
    if st = Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.expected then
      Option.any
        (fun s =>
          Cryptix.CertiAkita.OuterAir.Paired.verifyWith
            (fun k => Cryptix.CertiAkita.OuterAir.Work.filter k (Cryptix.CertiAkita.OuterAir.Paired.Public.raw st k))
            (Cryptix.CertiAkita.OuterAir.Paired.Public.fold st) s
            (Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.context st.claim) st.cm b)
        Cryptix.CertiAkita.OuterAir.Paired.PublicCert.pin?
    else false
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked

/--
info: @Cryptix.CertiAkita.OuterAir.Paired.Public.scope_injective : ∀
  {st st' : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement},
  Cryptix.CertiAkita.OuterAir.Paired.Public.scopeBytes st = Cryptix.CertiAkita.OuterAir.Paired.Public.scopeBytes st' →
    st = st'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.scope_injective

/--
info: Cryptix.CertiAkita.OuterAir.Paired.Public.domains : Cryptix.CertiAkita.OuterAir.Paired.Public.freshDomain.size = 16 ∧
  [Cryptix.CertiAkita.OuterAir.Paired.Public.freshDomain, Cryptix.CertiAkita.OuterAir.Paired.personal,
      Cryptix.CertiAkita.OuterAir.FirstFold.personal, Cryptix.CertiAkita.OuterAir.Work.freshPersonal,
      Cryptix.CertiAkita.OuterAir.personal, Cryptix.CertiAkita.OuterGkr.V2.personal,
      Cryptix.CertiAkita.OuterAir.commitDomain, Cryptix.CertiAkita.Shallow.personal,
      Cryptix.CertiAkita.OuterRound.personal].Nodup
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.domains

/--
info: @Cryptix.CertiAkita.OuterAir.Paired.Public.input_injective : ∀
  {st st' : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement} {p p' x x' : ByteArray},
  p.size = 16 →
    p'.size = 16 →
      Cryptix.CertiAkita.OuterAir.Paired.Public.input st p x =
          Cryptix.CertiAkita.OuterAir.Paired.Public.input st' p' x' →
        st = st' ∧ p = p' ∧ x = x'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.input_injective

/--
info: Cryptix.CertiAkita.OuterAir.Paired.Public.read_commitment_iff : ∀ (b : ByteArray)
  (cm : Cryptix.CertiAkita.OuterAir.Commitment),
  Cryptix.CertiAkita.OuterAir.Paired.Public.readCommitment? b = some cm ↔ Cryptix.CertiAkita.Fp128.encode cm = b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.read_commitment_iff

/--
info: Cryptix.CertiAkita.OuterAir.Paired.Public.scope_iff : ∀ (b : ByteArray)
  (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement),
  Cryptix.CertiAkita.OuterAir.Paired.Public.readScope? b = some st ↔
    Cryptix.CertiAkita.OuterAir.Paired.Public.scopeBytes st = b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.scope_iff

/--
info: Cryptix.CertiAkita.OuterAir.Paired.Public.parse_iff : ∀ (bs : ByteArray)
  (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement) (b : ByteArray),
  Cryptix.CertiAkita.OuterAir.Paired.Public.parse? bs = some (st, b) ↔
    bs.size < 100000 ∧ Cryptix.CertiAkita.OuterAir.Paired.Public.encode st b = bs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.parse_iff

/--
info: Cryptix.CertiAkita.OuterAir.Paired.Public.canonical : ∀
  (air : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Cryptix.CertiAkita.OuterAir.Oracle 9)
  (folds : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Cryptix.CertiAkita.OuterAir.Paired.Coins)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (bs : ByteArray),
  Cryptix.CertiAkita.OuterAir.Paired.Public.verifyWith air folds s context bs = true →
    bs.size < 100000 ∧
      ∃ st o,
        bs = Cryptix.CertiAkita.OuterAir.Paired.Public.encode st (Cryptix.CertiAkita.OuterAir.Paired.encode o) ∧
          Cryptix.CertiAkita.OuterAir.Paired.Fits o ∧ (Cryptix.CertiAkita.OuterAir.Paired.encode o).size < 99676
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.canonical

/--
info: Cryptix.CertiAkita.OuterAir.Paired.Public.verifyAuthorized_iff : ∀
  (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (bs : ByteArray),
  Cryptix.CertiAkita.OuterAir.Paired.Public.verifyAuthorized permit s context bs = true ↔
    Cryptix.CertiAkita.OuterAir.Paired.Public.verify s context bs = true ∧
      ∃ st b, Cryptix.CertiAkita.OuterAir.Paired.Public.parse? bs = some (st, b) ∧ permit st = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.verifyAuthorized_iff

/--
info: Cryptix.CertiAkita.OuterAir.Paired.Public.verifyFor_iff : ∀
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (bs : ByteArray),
  Cryptix.CertiAkita.OuterAir.Paired.Public.verifyFor expected s context bs = true ↔
    Cryptix.CertiAkita.OuterAir.Paired.Public.verify s context bs = true ∧
      ∃ b, Cryptix.CertiAkita.OuterAir.Paired.Public.parse? bs = some (expected, b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.verifyFor_iff

/--
info: Cryptix.CertiAkita.OuterAir.Paired.Public.verifyFor_encoded : ∀
  (expected : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context)
  (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement) (b : ByteArray),
  Cryptix.CertiAkita.OuterAir.Paired.Public.verifyFor expected s context
        (Cryptix.CertiAkita.OuterAir.Paired.Public.encode st b) =
      true ↔
    st = expected ∧
      b.size < 99676 ∧
        Cryptix.CertiAkita.OuterAir.Paired.verifyWith
            (fun k => Cryptix.CertiAkita.OuterAir.Work.filter k (Cryptix.CertiAkita.OuterAir.Paired.Public.raw st k))
            (Cryptix.CertiAkita.OuterAir.Paired.Public.fold st) s (context st.claim) st.cm b =
          true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.Public.verifyFor_encoded

/--
info: Cryptix.CertiAkita.OuterAir.Paired.PublicCert.count_eq : ∀ (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Paired.PublicCert.count Q = Q + 101
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.PublicCert.count_eq

/--
info: Cryptix.CertiAkita.OuterAir.Paired.PublicCert.check_ok : Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checkOK = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.PublicCert.check_ok

/--
info: Cryptix.CertiAkita.OuterAir.Paired.PublicCert.inner_size : ∀ (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (b : ByteArray),
  (Cryptix.CertiAkita.OuterAir.Paired.Public.encode st b).size <
      Cryptix.CertiAkita.OuterAir.Paired.PublicCert.format.cap ↔
    b.size < Cryptix.CertiAkita.OuterAir.Paired.PublicCert.format.innerCap
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.PublicCert.inner_size

/--
info: Cryptix.CertiAkita.OuterAir.Paired.PublicCert.trace_pin : Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.context
      Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.expected.claim =
    Cryptix.CertiAkita.OuterAir.Example.context ∧
  Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.expected.cm = Cryptix.CertiAkita.OuterAir.Example.commitment ∧
    Cryptix.CertiAkita.ParamCert.paired.nonterminal = [Cryptix.CertiAkita.ParamCert.sparse] ∧
      Cryptix.CertiAkita.ParamCert.sparse.Tight
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.PublicCert.trace_pin

/--
info: Cryptix.CertiAkita.OuterAir.Paired.PublicCert.pin_eq : Cryptix.CertiAkita.OuterAir.Paired.PublicCert.pin? =
  Cryptix.CertiAkita.OuterAir.Example.pin?
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.PublicCert.pin_eq

/--
info: Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked_pin : ∀ (bs : ByteArray),
  Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked bs = true ↔
    ∃ s,
      Cryptix.CertiAkita.OuterAir.Example.pin? = some s ∧
        Cryptix.CertiAkita.OuterAir.Paired.Public.verifyFor Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.expected s
            Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.context bs =
          true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked_pin

/--
info: Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked_iff : ∀ (bs : ByteArray),
  Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked bs = true ↔
    Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.verify bs = true ∧
      ∃ s, Cryptix.CertiAkita.OuterAir.Example.pin? = some s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked_iff

/--
info: Cryptix.CertiAkita.OuterAir.Paired.PublicCert.oversize : ∀ (bs : ByteArray),
  100000 ≤ bs.size → Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked bs = false
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.PublicCert.oversize

/--
info: Cryptix.CertiAkita.OuterAir.Paired.PublicCert.wire_limit : ∀ (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
  (o : Cryptix.CertiAkita.OuterAir.Paired.Proof),
  o.pre.size = Cryptix.CertiAkita.OuterAir.byteSize 9 →
    ((Cryptix.CertiAkita.OuterAir.Paired.Public.encode st (Cryptix.CertiAkita.OuterAir.Paired.encode o)).size < 100000 ↔
      Cryptix.CertiAkita.Fp128.QuadraticResponse.active o.first.z +
          Cryptix.CertiAkita.Fp128.QuadraticResponse.active o.second ≤
        if Cryptix.CertiAkita.OuterAir.FirstFold.compact o.first.partials = true then 18 else 4)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.PublicCert.wire_limit

/--
info: Cryptix.CertiAkita.OuterAir.Paired.PublicCert.measured : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (bs : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound
    (Cryptix.CertiAkita.OuterAir.Paired.Public.real
      (fun st => decide (st = Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.expected)) s
      Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.context bs)
    (Cryptix.CertiAkita.OuterAir.Paired.PublicCert.accounting.airCalls +
      Cryptix.CertiAkita.OuterAir.Paired.PublicCert.accounting.foldCalls)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.PublicCert.measured

/--
info: Cryptix.CertiAkita.OuterAir.Paired.PublicCert.concrete : ∀ (bs : ByteArray),
  Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked bs = true ↔
    ∃ s,
      Cryptix.CertiAkita.OuterAir.Example.pin? = some s ∧
        Cryptix.CertiFRI.Oracle.OracleComp.run Cryptix.CertiAkita.OuterAir.Paired.Family.concrete
            (Cryptix.CertiAkita.OuterAir.Paired.Public.real
              (fun st => decide (st = Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.expected)) s
              Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.context bs) =
          true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.PublicCert.concrete

/--
info: Cryptix.CertiAkita.OuterAir.Paired.PublicCert.budget : ∀ (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Paired.foldCost (2 * Q) + Cryptix.CertiAkita.OuterAir.Paired.airCost (2 * Q) ≤
    ↑Cryptix.CertiAkita.OuterAir.Paired.PublicCert.accounting.numerator /
        ↑Cryptix.CertiAkita.OuterAir.Paired.PublicCert.accounting.denominator *
      (↑(Cryptix.CertiAkita.OuterAir.Paired.PublicCert.count Q) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.OuterAir.Paired.PublicCert.budget

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.scope_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.scope_injective

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.domains' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.domains

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.input_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.input_injective

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.read_commitment_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.read_commitment_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.scope_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.scope_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.parse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.parse_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.canonical

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.verifyAuthorized_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.verifyAuthorized_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.verifyFor_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.verifyFor_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.verifyFor_encoded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.Public.verifyFor_encoded

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.count_eq' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.PublicCert.count_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.check_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.PublicCert.check_ok

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.inner_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.PublicCert.inner_size

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.trace_pin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.PublicCert.trace_pin

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.pin_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.PublicCert.pin_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked_pin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked_pin

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.oversize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.PublicCert.oversize

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.wire_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.PublicCert.wire_limit

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.measured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.PublicCert.measured

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.PublicCert.concrete

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.OuterAir.Paired.PublicCert.budget
