import CryptixProofs.CertiAkita.LinkResult
import CryptixProofs.CertiAkita.LinkCoin

/-! QROM reduction for the complete linked opening checks. -/

set_option pp.proofs true
attribute [local irreducible] Cryptix.CertiAkita.LinkPath.cost Cryptix.CertiAkita.LinkCoin.cost

/--
info: def Cryptix.CertiAkita.LinkCoin.Supported : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.LinkCheck.Packet →
        Cryptix.CertiAkita.WideAir.Obligations →
          Cryptix.CertiAkita.LinkWire.Transcript → Cryptix.CertiAkita.Book.Checked → Prop :=
fun H A x b o t c =>
  ∃ a,
    ∃ (h : Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a),
      ∃ xs,
        Cryptix.CertiAkita.LinkCoin.Calls.Covers (Cryptix.CertiAkita.LinkCoin.Run.receipt h) xs ∧
          xs.card ≤ 262819 ∧
            ∑ q ∈ xs, Cryptix.CertiAkita.LinkCoin.Calls.blocks q ≤ 271154 ∧
              (o.pcs.nv = 30 → xs.card ≤ 131713 ∧ ∑ q ∈ xs, Cryptix.CertiAkita.LinkCoin.Calls.blocks q ≤ 140048) ∧
                ∀ (G : Cryptix.CertiAkita.LinkPath.Hash),
                  (∀ q ∈ xs, G q = H q) → Cryptix.CertiAkita.LinkCoin.Run G A x b o t c a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Supported

/--
info: @[irreducible] def Cryptix.CertiAkita.LinkCoin.cost : ℕ → ℝ :=
fun Q =>
  Cryptix.CertiAkita.LinkPath.cost Q +
    (Cryptix.CertiAkita.Qrom.Chain.price Q 2 (19 / 2 ^ 300) +
      (Cryptix.CertiAkita.Qrom.Chain.price Q 2 (1 / 2 ^ 290) +
        Cryptix.CertiAkita.Qrom.Chain.price Q 3 (16 * 834 / 2 ^ 128)))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.cost

/--
info: def Cryptix.CertiAkita.LinkCoin.GoldError : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun X A x b H =>
  have p := Cryptix.CertiAkita.LinkPath.pick A x b;
  Cryptix.CertiAkita.LinkCoin.MixerBad X A x p.seed
    (Cryptix.CertiAkita.LinkCoin.goldStream.view H (Cryptix.CertiAkita.LinkCoin.d0 H p))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.GoldError

/--
info: def Cryptix.CertiAkita.LinkCoin.SignError : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun X A x b H =>
  have p := Cryptix.CertiAkita.LinkPath.pick A x b;
  Cryptix.CertiAkita.LinkCoin.SignBad X A x p.seed
    (Cryptix.CertiAkita.LinkCoin.signStream.view H (Cryptix.CertiAkita.LinkCoin.d0 H p))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.SignError

/--
info: def Cryptix.CertiAkita.LinkCoin.ReportError : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun X A x b H =>
  have p := Cryptix.CertiAkita.LinkPath.pick A x b;
  Cryptix.CertiAkita.LinkCoin.After X A x (Cryptix.CertiAkita.LinkCoin.goldStream.view H)
    (Cryptix.CertiAkita.LinkCoin.signStream.view H) p.seed (Cryptix.CertiAkita.LinkCoin.boundKey H p)
    (Cryptix.CertiAkita.LinkCoin.postStream.view H (Cryptix.CertiAkita.LinkCoin.d1 H p))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.ReportError

/--
info: def Cryptix.CertiAkita.LinkCoin.SumError : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun X A x b H =>
  ∃ o t c a,
    Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a ∧
      Cryptix.CertiAkita.LinkCombined.SumcheckMiss t (Cryptix.CertiAkita.LinkPath.matrix X o.pcs.root t)
        (Cryptix.CertiAkita.LinkCombined.atWeight t a
          (Cryptix.CertiAkita.LinkCoin.probes (Cryptix.CertiAkita.LinkCoin.signStream.view H) t))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.SumError

/--
info: def Cryptix.CertiAkita.LinkCoin.OpeningError : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun X A x b H =>
  ∃ o t c, Cryptix.CertiAkita.LinkCoin.Accept H A x b o t c ∧ Cryptix.CertiAkita.LinkPath.OpeningError X o t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.OpeningError

/--
info: def Cryptix.CertiAkita.LinkCoin.Failure : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun X A x b H => ∃ o t c, Cryptix.CertiAkita.LinkCoin.Accept H A x b o t c ∧ ¬Cryptix.CertiAkita.LinkPath.Correct X o t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Failure

/--
info: def Cryptix.CertiAkita.LinkCoin.check : (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.SignRow) →
  Cryptix.CertiAkita.LinkWire.Transcript → Cryptix.CertiAkita.LinkAxis.Axes → Cryptix.CertiAkita.Fp128.F → Prop :=
fun S t a v =>
  ∃ y,
    Cryptix.CertiAkita.LinkKernel.final? t = some y ∧
      Cryptix.CertiAkita.Fp128.Ext.scalar y =
        Cryptix.CertiAkita.Fp128.Ext.scalar v *
          Cryptix.CertiAkita.LinkCombined.mle t
            (Cryptix.CertiAkita.LinkCombined.atWeight t a (Cryptix.CertiAkita.LinkCoin.probes S t))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.check

/--
info: def Cryptix.CertiAkita.LinkCoin.targetAt : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiFRI.P3.Digest64 →
    (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.SignRow) →
      Cryptix.CertiAkita.LinkWire.Transcript → Cryptix.CertiAkita.LinkAxis.Axes → Cryptix.CertiAkita.LinkRound.Target :=
fun X root S t a =>
  Cryptix.CertiAkita.LinkPath.target t (Cryptix.CertiAkita.LinkPath.matrix X root t)
    (Cryptix.CertiAkita.LinkCombined.atWeight t a (Cryptix.CertiAkita.LinkCoin.probes S t))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.targetAt

/--
info: def Cryptix.CertiAkita.LinkCoin.policy : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.LinkGame.Fields →
        (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.SignRow) → Cryptix.CertiAkita.LinkPath.Policy :=
fun X A x f S s b d => do
  let o ← Cryptix.CertiAkita.LinkCoin.air? A x s
  let n ← Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size
  let t ← Cryptix.CertiAkita.LinkHeader.parse? n s b d f
  let a ← Cryptix.CertiAkita.LinkAxis.axes? t o
  pure (Cryptix.CertiAkita.LinkCoin.targetAt X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) S t a)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.policy

/--
info: def Cryptix.CertiAkita.LinkCoin.fixed : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      (Cryptix.CertiAkita.Qrom.Restriction.Extra Cryptix.CertiAkita.LinkDigest.place → Cryptix.CertiBlake2b.Digest64) →
        Cryptix.CertiAkita.LinkPath.Policy :=
fun X A x G =>
  have H := Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.LinkDigest.place G;
  Cryptix.CertiAkita.LinkCoin.policy X A x (Cryptix.CertiAkita.LinkCoin.fields H)
    (Cryptix.CertiAkita.LinkCoin.signStream.view H)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.fixed

/--
info: def Cryptix.CertiAkita.LinkCoin.conditioned : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.LinkCoin.Side Cryptix.CertiAkita.LinkCoin.postStream →
        Cryptix.CertiAkita.LinkDigest.Seed →
          Cryptix.CertiAkita.LinkDigest.Bind → Cryptix.CertiAkita.LinkCoin.PostRow → Prop :=
fun X A x G =>
  have H := Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.LinkCoin.postStream.embed G;
  Cryptix.CertiAkita.LinkCoin.After X A x (Cryptix.CertiAkita.LinkCoin.goldStream.view H)
    (Cryptix.CertiAkita.LinkCoin.signStream.view H)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.conditioned

/--
info: structure Cryptix.CertiAkita.LinkCoin.Run (H : Cryptix.CertiAkita.LinkPath.Hash) (A : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (b : Cryptix.CertiAkita.LinkCheck.Packet)
  (o : Cryptix.CertiAkita.WideAir.Obligations) (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (c : Cryptix.CertiAkita.Book.Checked) (a : Cryptix.CertiAkita.LinkAxis.Axes) : Prop
number of parameters: 8
fields:
  Cryptix.CertiAkita.LinkCoin.Run.first : Cryptix.CertiAkita.LinkCheck.prepareWith A x b.ctx b.pcs b.air = some o
  Cryptix.CertiAkita.LinkCoin.Run.link : Cryptix.CertiAkita.LinkGame.replay? (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place)
        o.pcs.nv b.ctx o.pcs.root b.air b.link (Cryptix.CertiAkita.LinkCoin.fields H) =
      some t
  Cryptix.CertiAkita.LinkCoin.Run.axes : Cryptix.CertiAkita.LinkAxis.axes? t o.air = some a
  Cryptix.CertiAkita.LinkCoin.Run.endpoint : Cryptix.CertiAkita.LinkCoin.check
      (Cryptix.CertiAkita.LinkCoin.signStream.view H) t a o.pcs.value
  Cryptix.CertiAkita.LinkCoin.Run.opened : Cryptix.CertiAkita.LinkCheck.verifyAt? o.pcs t = some c
constructor:
  Cryptix.CertiAkita.LinkCoin.Run.mk {H : Cryptix.CertiAkita.LinkPath.Hash} {A : Cryptix.CertiWHIR.WhirHashOracle}
    {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.LinkCheck.Packet}
    {o : Cryptix.CertiAkita.WideAir.Obligations} {t : Cryptix.CertiAkita.LinkWire.Transcript}
    {c : Cryptix.CertiAkita.Book.Checked} {a : Cryptix.CertiAkita.LinkAxis.Axes}
    (first : Cryptix.CertiAkita.LinkCheck.prepareWith A x b.ctx b.pcs b.air = some o)
    (link :
      Cryptix.CertiAkita.LinkGame.replay? (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place) o.pcs.nv b.ctx o.pcs.root b.air
          b.link (Cryptix.CertiAkita.LinkCoin.fields H) =
        some t)
    (axes : Cryptix.CertiAkita.LinkAxis.axes? t o.air = some a)
    (endpoint : Cryptix.CertiAkita.LinkCoin.check (Cryptix.CertiAkita.LinkCoin.signStream.view H) t a o.pcs.value)
    (opened : Cryptix.CertiAkita.LinkCheck.verifyAt? o.pcs t = some c) : Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Run

/--
info: def Cryptix.CertiAkita.LinkCoin.Accept : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.LinkCheck.Packet →
        Cryptix.CertiAkita.WideAir.Obligations →
          Cryptix.CertiAkita.LinkWire.Transcript → Cryptix.CertiAkita.Book.Checked → Prop :=
fun H A x b o t c => ∃ a, Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Accept

/--
info: @Cryptix.CertiAkita.LinkCoin.Run.stable : ∀ {H H' : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} (h : Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a),
  (∀ q ∈ Cryptix.CertiAkita.LinkCoin.Calls.support (Cryptix.CertiAkita.LinkCoin.Run.receipt h), H' q = H q) →
    Cryptix.CertiAkita.LinkCoin.Run H' A x b o t c a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Run.stable

/--
info: @Cryptix.CertiAkita.LinkCoin.supported : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.LinkCheck.Packet}
  {o : Cryptix.CertiAkita.WideAir.Obligations} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {c : Cryptix.CertiAkita.Book.Checked},
  Cryptix.CertiAkita.LinkCoin.Accept H A x b o t c → Cryptix.CertiAkita.LinkCoin.Supported H A x b o t c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.supported

/--
info: Cryptix.CertiAkita.LinkCoin.cost_le : ∀ (Q : ℕ),
  Q + 36 ≤ 2 ^ 64 → Cryptix.CertiAkita.LinkCoin.cost Q ≤ ↑(Q + 36) ^ 2 / 2 ^ 107
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.cost_le

/--
info: Cryptix.CertiAkita.LinkCoin.cost_limit : ∀ (Q : ℕ), Q + 36 = 2 ^ 64 → 1 < Cryptix.CertiAkita.LinkCoin.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.cost_limit

/--
info: Cryptix.CertiAkita.LinkCoin.weight_exists : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    t.point.size = t.nv →
      ∀ {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {a : Cryptix.CertiAkita.LinkAxis.Axes},
        Cryptix.CertiAkita.LinkAxis.Receipt t o a → ∃ w, Cryptix.CertiAkita.LinkKernel.weight? t a = some w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.weight_exists

/--
info: Cryptix.CertiAkita.LinkCoin.check_blake : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    t.point.size = t.nv →
      ∀ (a : Cryptix.CertiAkita.LinkAxis.Axes) (v : Cryptix.CertiAkita.Fp128.F)
        {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult},
        Cryptix.CertiAkita.LinkAxis.axes? t o = some a →
          (Cryptix.CertiAkita.LinkCoin.check
              (Cryptix.CertiAkita.LinkCoin.signStream.view Cryptix.CertiAkita.LinkDigest.blake) t a v ↔
            Cryptix.CertiAkita.LinkKernel.check t a v = true)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.check_blake

/--
info: @Cryptix.CertiAkita.LinkCoin.discrepancy : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full}
  {coins : Cryptix.CertiAkita.LinkGame.Fields} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    ∀ (ha : Cryptix.CertiAkita.LinkAxis.Receipt t o.air a)
      (S : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.SignRow),
      Cryptix.CertiAkita.LinkCoin.check S t a o.pcs.value →
        ∀ (X : Cryptix.CertiAkita.LinkPath.Source),
          ¬Cryptix.CertiAkita.LinkPath.OpeningError X o t →
            ¬Cryptix.CertiAkita.LinkCombined.SumcheckMiss t (Cryptix.CertiAkita.LinkPath.matrix X o.pcs.root t)
                  (Cryptix.CertiAkita.LinkCombined.atWeight t a (Cryptix.CertiAkita.LinkCoin.probes S t)) →
              ¬Cryptix.CertiAkita.LinkPath.Correct X o t →
                have Z := Cryptix.CertiAkita.LinkPath.matrix X o.pcs.root t;
                have d := Cryptix.CertiAkita.LinkCoin.probes S t;
                have c := Cryptix.CertiAkita.LinkPath.observed t a (Cryptix.CertiAkita.LinkAxis.mixer t);
                have u := (d, Cryptix.CertiAkita.Fp128.Ext.scalar t.r, Cryptix.CertiAkita.Fp128.Ext.scalar t.s);
                Cryptix.CertiAkita.LinkCombined.Collision ha.domain Z (Cryptix.CertiAkita.LinkAxis.mixer t) ∨
                  Cryptix.CertiAkita.LinkCombined.Test Z c (u, Cryptix.CertiAkita.Fp128.Ext.scalar t.w) ∧
                    Cryptix.CertiAkita.LinkCombined.Invalid Z c u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.discrepancy

/--
info: Cryptix.CertiAkita.LinkCoin.fixed_eq : ∀ (X : Cryptix.CertiAkita.LinkPath.Source) (A : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (H : Cryptix.CertiAkita.LinkPath.Hash),
  Cryptix.CertiAkita.LinkCoin.fixed X A x (Cryptix.CertiAkita.LinkPath.outside Cryptix.CertiAkita.LinkDigest.place H) =
    Cryptix.CertiAkita.LinkCoin.policy X A x (Cryptix.CertiAkita.LinkCoin.fields H)
      (Cryptix.CertiAkita.LinkCoin.signStream.view H)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.fixed_eq

/--
info: Cryptix.CertiAkita.LinkCoin.erased_target : ∀ (X : Cryptix.CertiAkita.LinkPath.Source)
  (root : Cryptix.CertiFRI.P3.Digest64) (S : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.SignRow)
  (t : Cryptix.CertiAkita.LinkWire.Transcript) (a : Cryptix.CertiAkita.LinkAxis.Axes),
  Cryptix.CertiAkita.LinkCoin.targetAt X root S (Cryptix.CertiAkita.LinkHeader.truncate t) a =
    Cryptix.CertiAkita.LinkCoin.targetAt X root S t a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.erased_target

/--
info: @Cryptix.CertiAkita.LinkCoin.Run.agrees : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} (run : Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a)
  (X : Cryptix.CertiAkita.LinkPath.Source),
  Cryptix.CertiAkita.LinkPath.Agrees (Cryptix.CertiAkita.LinkCoin.Run.receipt run)
    (Cryptix.CertiAkita.LinkCoin.fixed X A x
      (Cryptix.CertiAkita.LinkPath.outside Cryptix.CertiAkita.LinkDigest.place H))
    (Cryptix.CertiAkita.LinkPath.matrix X o.pcs.root t)
    (Cryptix.CertiAkita.LinkCombined.atWeight t a
      (Cryptix.CertiAkita.LinkCoin.probes (Cryptix.CertiAkita.LinkCoin.signStream.view H) t))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Run.agrees

/--
info: @Cryptix.CertiAkita.LinkCoin.marked : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.LinkCheck.Packet}
  {X : Cryptix.CertiAkita.LinkPath.Source},
  Cryptix.CertiAkita.LinkCoin.SumError X A x b H →
    Cryptix.CertiAkita.LinkPath.Marked
      (Cryptix.CertiAkita.LinkCoin.fixed X A x
        (Cryptix.CertiAkita.LinkPath.outside Cryptix.CertiAkita.LinkDigest.place H))
      (Cryptix.CertiAkita.LinkPath.pick A x b) (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.marked

/--
info: @Cryptix.CertiAkita.LinkCoin.gold_bound : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.LinkPath.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (bytes : W → Cryptix.CertiAkita.LinkCheck.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
      Cryptix.CertiAkita.LinkCoin.GoldError X A x (bytes w)) ≤
    Cryptix.CertiAkita.Qrom.Chain.price Q 2 (19 / 2 ^ 300)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.gold_bound

/--
info: @Cryptix.CertiAkita.LinkCoin.sign_bound : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.LinkPath.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (bytes : W → Cryptix.CertiAkita.LinkCheck.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
      Cryptix.CertiAkita.LinkCoin.SignError X A x (bytes w)) ≤
    Cryptix.CertiAkita.Qrom.Chain.price Q 2 (1 / 2 ^ 290)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.sign_bound

/--
info: Cryptix.CertiAkita.LinkCoin.conditioned_eq : ∀ (X : Cryptix.CertiAkita.LinkPath.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public) (H : Cryptix.CertiAkita.LinkPath.Hash),
  Cryptix.CertiAkita.LinkCoin.conditioned X A x
      (Cryptix.CertiAkita.LinkCoin.prior Cryptix.CertiAkita.LinkCoin.postStream H) =
    Cryptix.CertiAkita.LinkCoin.After X A x (Cryptix.CertiAkita.LinkCoin.goldStream.view H)
      (Cryptix.CertiAkita.LinkCoin.signStream.view H)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.conditioned_eq

/--
info: @Cryptix.CertiAkita.LinkCoin.report_bound : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.LinkPath.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (bytes : W → Cryptix.CertiAkita.LinkCheck.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
      Cryptix.CertiAkita.LinkCoin.ReportError X A x (bytes w)) ≤
    Cryptix.CertiAkita.Qrom.Chain.price Q 3 (16 * 834 / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.report_bound

/--
info: @Cryptix.CertiAkita.LinkCoin.sum_bound : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.LinkPath.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (bytes : W → Cryptix.CertiAkita.LinkCheck.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
      Cryptix.CertiAkita.LinkCoin.SumError X A x (bytes w)) ≤
    Cryptix.CertiAkita.LinkPath.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.sum_bound

/--
info: @Cryptix.CertiAkita.LinkCoin.failure_cases : ∀ {X : Cryptix.CertiAkita.LinkPath.Source}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {H : Cryptix.CertiAkita.LinkPath.Hash},
  Cryptix.CertiAkita.LinkCoin.Failure X A x b H →
    Cryptix.CertiAkita.LinkCoin.OpeningError X A x b H ∨
      Cryptix.CertiAkita.LinkCoin.SumError X A x b H ∨
        Cryptix.CertiAkita.LinkCoin.GoldError X A x b H ∨
          Cryptix.CertiAkita.LinkCoin.SignError X A x b H ∨ Cryptix.CertiAkita.LinkCoin.ReportError X A x b H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.failure_cases

/--
info: @Cryptix.CertiAkita.LinkCoin.reduction : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.LinkPath.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (bytes : W → Cryptix.CertiAkita.LinkCheck.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
      Cryptix.CertiAkita.LinkCoin.Failure X A x (bytes w)) ≤
    (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
        Cryptix.CertiAkita.LinkCoin.OpeningError X A x (bytes w)) +
      Cryptix.CertiAkita.LinkCoin.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.reduction

/--
info: @Cryptix.CertiAkita.LinkCoin.explicit_reduction : ∀ {W : Type} [inst : Fintype W]
  (X : Cryptix.CertiAkita.LinkPath.Source) (A : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (bytes : W → Cryptix.CertiAkita.LinkCheck.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Q + 36 ≤ 2 ^ 64 →
    (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
        Cryptix.CertiAkita.LinkCoin.Failure X A x (bytes w)) ≤
      (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
          Cryptix.CertiAkita.LinkCoin.OpeningError X A x (bytes w)) +
        ↑(Q + 36) ^ 2 / 2 ^ 107
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.explicit_reduction

/--
info: @Cryptix.CertiAkita.LinkCoin.Run.picked_d0 : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a →
    Cryptix.CertiAkita.LinkCoin.d0 H (Cryptix.CertiAkita.LinkPath.pick A x b) =
      Cryptix.CertiAkita.LinkDigest.toDigest t.seed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Run.picked_d0

/--
info: @Cryptix.CertiAkita.LinkCoin.Run.picked_d1 : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a →
    Cryptix.CertiAkita.LinkCoin.d1 H (Cryptix.CertiAkita.LinkPath.pick A x b) =
      Cryptix.CertiAkita.LinkDigest.toDigest t.state0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Run.picked_d1

/--
info: @Cryptix.CertiAkita.LinkCoin.Run.picked_root : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a →
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest (Cryptix.CertiAkita.LinkPath.pick A x b).seed.root = o.pcs.root
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Run.picked_root

/--
info: @Cryptix.CertiAkita.LinkCoin.Run.picked_air : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a →
    Cryptix.CertiAkita.LinkCoin.air? A x (Cryptix.CertiAkita.LinkPath.pick A x b).seed = some o.air
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Run.picked_air

/--
info: @Cryptix.CertiAkita.LinkCoin.Run.dimension : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a → Cryptix.CertiAkita.LinkAxis.nv? o.air.zWhir.size = some t.nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Run.dimension

/--
info: @Cryptix.CertiAkita.LinkCoin.Run.picked_gold : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a →
    Cryptix.CertiAkita.LinkCoin.golds
        (Cryptix.CertiAkita.LinkCoin.goldStream.view H
          (Cryptix.CertiAkita.LinkCoin.d0 H (Cryptix.CertiAkita.LinkPath.pick A x b))) =
      some t.gold
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Run.picked_gold

/--
info: @Cryptix.CertiAkita.LinkCoin.Run.picked_header : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a →
    Cryptix.CertiAkita.LinkCoin.before? (Cryptix.CertiAkita.LinkCoin.goldStream.view H) t.nv
        (Cryptix.CertiAkita.LinkPath.pick A x b).seed
        (Cryptix.CertiAkita.LinkCoin.boundKey H (Cryptix.CertiAkita.LinkPath.pick A x b)) =
      some (Cryptix.CertiAkita.LinkCoin.erase t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Run.picked_header

/--
info: @Cryptix.CertiAkita.LinkCoin.Run.picked_post : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a →
    have v :=
      Cryptix.CertiAkita.LinkCoin.postStream.view H
        (Cryptix.CertiAkita.LinkCoin.d1 H (Cryptix.CertiAkita.LinkPath.pick A x b));
    Cryptix.CertiAkita.LinkCoin.post v 0 = some t.r ∧
      Cryptix.CertiAkita.LinkCoin.post v 1 = some t.s ∧ Cryptix.CertiAkita.LinkCoin.post v 2 = some t.w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Run.picked_post

/--
info: @Cryptix.CertiAkita.LinkCoin.split : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.LinkCheck.Packet}
  {o : Cryptix.CertiAkita.WideAir.Obligations} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {c : Cryptix.CertiAkita.Book.Checked} {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a →
    ∀ (X : Cryptix.CertiAkita.LinkPath.Source),
      ¬Cryptix.CertiAkita.LinkPath.Correct X o t →
        ¬Cryptix.CertiAkita.LinkPath.OpeningError X o t →
          ¬Cryptix.CertiAkita.LinkCombined.SumcheckMiss t (Cryptix.CertiAkita.LinkPath.matrix X o.pcs.root t)
                (Cryptix.CertiAkita.LinkCombined.atWeight t a
                  (Cryptix.CertiAkita.LinkCoin.probes (Cryptix.CertiAkita.LinkCoin.signStream.view H) t)) →
            Cryptix.CertiAkita.LinkCoin.GoldError X A x b H ∨
              Cryptix.CertiAkita.LinkCoin.SignError X A x b H ∨ Cryptix.CertiAkita.LinkCoin.ReportError X A x b H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.split

/--
info: @Cryptix.CertiAkita.LinkCoin.Run.receipt : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a →
    Cryptix.CertiAkita.LinkGame.Receipt (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place) o.pcs.nv b.ctx o.pcs.root b.air
      b.link t (Cryptix.CertiAkita.LinkCoin.fields H)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Run.receipt

/--
info: @Cryptix.CertiAkita.LinkCoin.Run.prepared : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a → Cryptix.CertiAkita.LinkCheck.Prepared A x b.ctx b.pcs b.air o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Run.prepared

/--
info: @Cryptix.CertiAkita.LinkCoin.Run.pick : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.LinkCheck.Packet}
  {o : Cryptix.CertiAkita.WideAir.Obligations} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {c : Cryptix.CertiAkita.Book.Checked} {a : Cryptix.CertiAkita.LinkAxis.Axes}
  (h : Cryptix.CertiAkita.LinkCoin.Run H A x b o t c a),
  Cryptix.CertiAkita.LinkPath.pick A x b =
    Cryptix.CertiAkita.LinkPath.chosen (Cryptix.CertiAkita.LinkCoin.Run.receipt h)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Run.pick

/--
info: Cryptix.CertiAkita.LinkCoin.true_link : ∀ (o : Cryptix.CertiAkita.WideAir.Obligations)
  (b : Cryptix.CertiAkita.LinkCheck.Packet) (t : Cryptix.CertiAkita.LinkWire.Transcript),
  Cryptix.CertiAkita.LinkCheck.link? o b.ctx b.air b.link = some t ↔
    Cryptix.CertiAkita.LinkWire.replay? o.pcs.nv b.ctx o.pcs.root b.air b.link = some t ∧
      ∃ a,
        Cryptix.CertiAkita.LinkAxis.axes? t o.air = some a ∧ Cryptix.CertiAkita.LinkKernel.check t a o.pcs.value = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.true_link

/--
info: Cryptix.CertiAkita.LinkCoin.parser_eq : ∀ (o : Cryptix.CertiAkita.WideAir.Obligations)
  (b : Cryptix.CertiAkita.LinkCheck.Packet),
  b.air.size ≤ 2 ^ 20 →
    Cryptix.CertiAkita.LinkGame.replay? (Cryptix.CertiAkita.LinkDigest.blake ∘ ⇑Cryptix.CertiAkita.LinkDigest.place)
        o.pcs.nv b.ctx o.pcs.root b.air b.link
        (Cryptix.CertiAkita.LinkCoin.fields Cryptix.CertiAkita.LinkDigest.blake) =
      Cryptix.CertiAkita.LinkWire.replay? o.pcs.nv b.ctx o.pcs.root b.air b.link
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.parser_eq

/--
info: Cryptix.CertiAkita.LinkCoin.accept_iff : ∀ (A : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (b : Cryptix.CertiAkita.LinkCheck.Packet)
  (o : Cryptix.CertiAkita.WideAir.Obligations) (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (c : Cryptix.CertiAkita.Book.Checked),
  Cryptix.CertiAkita.LinkCoin.Accept Cryptix.CertiAkita.LinkDigest.blake A x b o t c ↔ b.run A x = some (o, t, c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.accept_iff

/--
info: 'Cryptix.CertiAkita.LinkCoin.Run.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Run.stable

/--
info: 'Cryptix.CertiAkita.LinkCoin.supported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.supported

/--
info: 'Cryptix.CertiAkita.LinkCoin.cost_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.cost_le

/--
info: 'Cryptix.CertiAkita.LinkCoin.cost_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.cost_limit

/--
info: 'Cryptix.CertiAkita.LinkCoin.weight_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.weight_exists

/--
info: 'Cryptix.CertiAkita.LinkCoin.check_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.check_blake

/--
info: 'Cryptix.CertiAkita.LinkCoin.discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.discrepancy

/--
info: 'Cryptix.CertiAkita.LinkCoin.fixed_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.fixed_eq

/--
info: 'Cryptix.CertiAkita.LinkCoin.erased_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.erased_target

/--
info: 'Cryptix.CertiAkita.LinkCoin.Run.agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Run.agrees

/--
info: 'Cryptix.CertiAkita.LinkCoin.marked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.marked

/--
info: 'Cryptix.CertiAkita.LinkCoin.gold_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.gold_bound

/--
info: 'Cryptix.CertiAkita.LinkCoin.sign_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.sign_bound

/--
info: 'Cryptix.CertiAkita.LinkCoin.conditioned_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.conditioned_eq

/--
info: 'Cryptix.CertiAkita.LinkCoin.report_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.report_bound

/--
info: 'Cryptix.CertiAkita.LinkCoin.sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.sum_bound

/--
info: 'Cryptix.CertiAkita.LinkCoin.failure_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.failure_cases

/--
info: 'Cryptix.CertiAkita.LinkCoin.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.reduction

/--
info: 'Cryptix.CertiAkita.LinkCoin.explicit_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.explicit_reduction

/--
info: 'Cryptix.CertiAkita.LinkCoin.Run.picked_d0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Run.picked_d0

/--
info: 'Cryptix.CertiAkita.LinkCoin.Run.picked_d1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Run.picked_d1

/--
info: 'Cryptix.CertiAkita.LinkCoin.Run.picked_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Run.picked_root

/--
info: 'Cryptix.CertiAkita.LinkCoin.Run.picked_air' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Run.picked_air

/--
info: 'Cryptix.CertiAkita.LinkCoin.Run.dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Run.dimension

/--
info: 'Cryptix.CertiAkita.LinkCoin.Run.picked_gold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Run.picked_gold

/--
info: 'Cryptix.CertiAkita.LinkCoin.Run.picked_header' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Run.picked_header

/--
info: 'Cryptix.CertiAkita.LinkCoin.Run.picked_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Run.picked_post

/--
info: 'Cryptix.CertiAkita.LinkCoin.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.split

/--
info: 'Cryptix.CertiAkita.LinkCoin.Run.receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Run.receipt

/--
info: 'Cryptix.CertiAkita.LinkCoin.Run.prepared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Run.prepared

/--
info: 'Cryptix.CertiAkita.LinkCoin.Run.pick' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Run.pick

/--
info: 'Cryptix.CertiAkita.LinkCoin.true_link' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.true_link

/--
info: 'Cryptix.CertiAkita.LinkCoin.parser_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.parser_eq

/--
info: 'Cryptix.CertiAkita.LinkCoin.accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.accept_iff
