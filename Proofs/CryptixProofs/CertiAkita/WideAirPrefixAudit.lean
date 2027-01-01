import CryptixProofs.CertiAkita.WideAirPrefixPublic

/-! Byte-level AIR, GKR, shift and signed public sum checks. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Prefix : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiWHIR.WhirParams →
    ByteArray →
      Array Cryptix.CertiWHIR.Hop4Air.SignedPubEntry →
        ByteArray →
          Cryptix.CertiFRI.P3.Digest64 →
            Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.GoldilocksExt5 → Prop :=
fun H p ctx publicTerms air root α β =>
  ∃ c₀ c₁ ch₂ ch₃ pubRat c₂ ch₄ r num den,
    Cryptix.CertiWHIR.TwoCursor.init air = some (Cryptix.CertiWHIR.WhirMode.transparent, c₀) ∧
      c₀.readFrontDigest64 = some (c₁, root) ∧
        Cryptix.CertiWHIR.sampleChallengeExt5With H
              ((Cryptix.CertiWHIR.Hop4Air.initAirChallengerWith H p ctx).observeDigest64 root) =
            some (ch₂, α) ∧
          Cryptix.CertiWHIR.sampleChallengeExt5With H ch₂ = some (ch₃, β) ∧
            Cryptix.CertiWHIR.Hop4Air.computeSignedPubRat α β publicTerms = some pubRat ∧
              Cryptix.CertiWHIR.Hop4Air.verifyGkrLogupTransparentWith H (p.logNumRows + 2) pubRat c₁ ch₃ =
                  some (c₂, ch₄, r, num, den) ∧
                r.size = p.logNumRows + 2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Prefix

/--
info: structure Cryptix.CertiAkita.WideAirPrefix.Receipt (H : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (ctx air : ByteArray) (s : Cryptix.CertiAkita.WideAir.Shape)
  (root : Cryptix.CertiFRI.P3.Digest64) (α β : Cryptix.CertiFRI.P3.GoldilocksExt5) : Prop
number of parameters: 8
fields:
  Cryptix.CertiAkita.WideAirPrefix.Receipt.gkr : Cryptix.CertiAkita.WideAirPrefix.Prefix H s.params ctx
      (Cryptix.CertiAkita.WideAir.entries x) air root α β
constructor:
  Cryptix.CertiAkita.WideAirPrefix.Receipt.mk {H : Cryptix.CertiWHIR.WhirHashOracle}
    {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
    {root : Cryptix.CertiFRI.P3.Digest64} {α β : Cryptix.CertiFRI.P3.GoldilocksExt5}
    (gkr : Cryptix.CertiAkita.WideAirPrefix.Prefix H s.params ctx (Cryptix.CertiAkita.WideAir.entries x) air root α β) :
    Cryptix.CertiAkita.WideAirPrefix.Receipt H x ctx air s root α β
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Receipt

/--
info: @[reducible] def Cryptix.CertiAkita.WideAirPrefix.Gkr.E : Type :=
Cryptix.CertiFRI.P3.GoldilocksExt5
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.E

/--
info: @[reducible] def Cryptix.CertiAkita.WideAirPrefix.Gkr.Values : Type :=
Array Cryptix.CertiAkita.WideAirPrefix.Gkr.E
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.Values

/--
info: @[reducible] def Cryptix.CertiAkita.WideAirPrefix.Gkr.State : Type :=
Cryptix.CertiWHIR.TwoCursor ×
  Cryptix.CertiFRI.P3.V7.V7Challenger ×
    Cryptix.CertiAkita.WideAirPrefix.Gkr.Values ×
      Cryptix.CertiAkita.WideAirPrefix.Gkr.E × Cryptix.CertiAkita.WideAirPrefix.Gkr.E
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.State

/--
info: @[reducible] def Cryptix.CertiAkita.WideAirPrefix.Gkr.Round : Type :=
Cryptix.CertiWHIR.TwoCursor ×
  Cryptix.CertiFRI.P3.V7.V7Challenger ×
    Cryptix.CertiAkita.WideAirPrefix.Gkr.E × Cryptix.CertiAkita.WideAirPrefix.Gkr.Values
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.Round

/--
info: @[reducible] def Cryptix.CertiAkita.WideAirPrefix.Gkr.Block : Type :=
Cryptix.CertiWHIR.TwoCursor × Cryptix.CertiAkita.WideAirPrefix.Gkr.Values
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.Block

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.readOne : ℕ →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Block → Option (ForInStep Cryptix.CertiAkita.WideAirPrefix.Gkr.Block) :=
fun x s => do
  let p ← s.1.readFrontExt5
  pure (ForInStep.yield (p.1, Array.push s.2 p.2))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.readOne

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.read : ℕ →
  Cryptix.CertiWHIR.TwoCursor → Option (Cryptix.CertiWHIR.TwoCursor × Array Cryptix.CertiAkita.WideAirPrefix.Gkr.E) :=
fun n c => forIn [:n] (c, Array.mkEmpty n) Cryptix.CertiAkita.WideAirPrefix.Gkr.readOne
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.read

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.advance : Cryptix.CertiWHIR.WhirHashOracle →
  ℕ → ℕ → Cryptix.CertiAkita.WideAirPrefix.Gkr.Round → Option (ForInStep Cryptix.CertiAkita.WideAirPrefix.Gkr.Round) :=
fun H deg x s => do
  let p ← Cryptix.CertiWHIR.Hop4Air.recvSumcheckPolyWith H deg s.2.2.1 s.1 s.2.1
  pure (ForInStep.yield (p.1, p.2.1, p.2.2.2, Array.push s.2.2.2 p.2.2.1))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.advance

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.start : Cryptix.CertiWHIR.Hop4Air.GkrLayerSpec →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.State →
    Cryptix.CertiFRI.P3.V7.V7Challenger →
      Cryptix.CertiAkita.WideAirPrefix.Gkr.E → Cryptix.CertiAkita.WideAirPrefix.Gkr.Round :=
fun sp s ch lam =>
  (s.1, ch, Cryptix.CertiFRI.P3.GoldilocksExt5.add s.2.2.2.1 (Cryptix.CertiFRI.P3.GoldilocksExt5.mul lam s.2.2.2.2),
    Array.mkEmpty sp.bitDepth)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.start

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.sumcheck : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiWHIR.Hop4Air.GkrLayerSpec →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.State →
      Cryptix.CertiFRI.P3.V7.V7Challenger →
        Cryptix.CertiAkita.WideAirPrefix.Gkr.E → Option Cryptix.CertiAkita.WideAirPrefix.Gkr.Round :=
fun H sp s ch lam =>
  forIn [:sp.bitDepth] (Cryptix.CertiAkita.WideAirPrefix.Gkr.start sp s ch lam)
    (Cryptix.CertiAkita.WideAirPrefix.Gkr.advance H sp.deg)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.sumcheck

/--
info: inductive Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads : ℕ →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Block → Cryptix.CertiAkita.WideAirPrefix.Gkr.Block → Prop
number of parameters: 0
constructors:
Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads.nil : ∀ (s : Cryptix.CertiAkita.WideAirPrefix.Gkr.Block),
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads 0 s s
Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads.cons : ∀ {n : ℕ} {s t : Cryptix.CertiAkita.WideAirPrefix.Gkr.Block}
  {c : Cryptix.CertiWHIR.TwoCursor} {x : Cryptix.CertiAkita.WideAirPrefix.Gkr.E},
  s.1.readFrontExt5 = some (c, x) →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads n (c, Array.push s.2 x) t →
      Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads (n + 1) s t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads

/--
info: inductive Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds : Cryptix.CertiWHIR.WhirHashOracle →
  ℕ → ℕ → Cryptix.CertiAkita.WideAirPrefix.Gkr.Round → Cryptix.CertiAkita.WideAirPrefix.Gkr.Round → Prop
number of parameters: 2
constructors:
Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds.nil : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {deg : ℕ}
  (s : Cryptix.CertiAkita.WideAirPrefix.Gkr.Round), Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds H deg 0 s s
Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds.cons : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {deg n : ℕ}
  {s t : Cryptix.CertiAkita.WideAirPrefix.Gkr.Round} {c : Cryptix.CertiWHIR.TwoCursor}
  {ch : Cryptix.CertiFRI.P3.V7.V7Challenger} {r claim : Cryptix.CertiAkita.WideAirPrefix.Gkr.E},
  Cryptix.CertiWHIR.Hop4Air.recvSumcheckPolyWith H deg s.2.2.1 s.1 s.2.1 = some (c, ch, r, claim) →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds H deg n (c, ch, claim, Array.push s.2.2.2 r) t →
      Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds H deg (n + 1) s t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.factor : Cryptix.CertiWHIR.Hop4Air.GkrLayerSpec →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.State →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.Round → Option Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun sp s t =>
  if (sp.bitDepth == 0) = true then some Cryptix.CertiFRI.P3.GoldilocksExt5.one
  else Cryptix.CertiWHIR.eqEval s.2.2.1 t.2.2.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.factor

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.binaryGate : Cryptix.CertiAkita.WideAirPrefix.Gkr.Block →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.E → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun q lam => Cryptix.CertiWHIR.Hop4Air.gate2Ary q.2[0]! q.2[1]! q.2[2]! q.2[3]! lam
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.binaryGate

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.quadGate : Cryptix.CertiAkita.WideAirPrefix.Gkr.Block →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.E → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun q lam => Cryptix.CertiWHIR.Ext5Air.gate4Ary q.2[0]! q.2[1]! q.2[2]! q.2[3]! q.2[4]! q.2[5]! q.2[6]! q.2[7]! lam
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.quadGate

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.binaryNext : Cryptix.CertiAkita.WideAirPrefix.Gkr.Round →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Block →
    Cryptix.CertiFRI.P3.V7.V7Challenger →
      Cryptix.CertiAkita.WideAirPrefix.Gkr.E → Cryptix.CertiAkita.WideAirPrefix.Gkr.State :=
fun t q ch b =>
  (q.1, ch, #[b] ++ t.2.2.2, Cryptix.CertiWHIR.foldPair b q.2[0]! q.2[1]!, Cryptix.CertiWHIR.foldPair b q.2[2]! q.2[3]!)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.binaryNext

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.quadNext : Cryptix.CertiAkita.WideAirPrefix.Gkr.Round →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Block →
    Cryptix.CertiFRI.P3.V7.V7Challenger →
      Cryptix.CertiAkita.WideAirPrefix.Gkr.E →
        Cryptix.CertiAkita.WideAirPrefix.Gkr.E → Cryptix.CertiAkita.WideAirPrefix.Gkr.State :=
fun t q ch a b =>
  (q.1, ch, #[a, b] ++ t.2.2.2, Cryptix.CertiWHIR.Ext5Air.foldQuad q.2[0]! q.2[1]! q.2[2]! q.2[3]! a b,
    Cryptix.CertiWHIR.Ext5Air.foldQuad q.2[4]! q.2[5]! q.2[6]! q.2[7]! a b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.quadNext

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.binary : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Round →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.E →
      Cryptix.CertiAkita.WideAirPrefix.Gkr.E → Option (ForInStep Cryptix.CertiAkita.WideAirPrefix.Gkr.State) :=
fun H t lam eqV => do
  let q ← Cryptix.CertiAkita.WideAirPrefix.Gkr.read 4 t.1
  have __do_jp : Unit → Option (ForInStep Cryptix.CertiAkita.WideAirPrefix.Gkr.State) := fun __r => do
    let b ← Cryptix.CertiWHIR.sampleChallengeExt5With H (Cryptix.CertiWHIR.Hop4Air.observeExt5SliceWith H t.2.1 q.2)
    pure (ForInStep.yield (Cryptix.CertiAkita.WideAirPrefix.Gkr.binaryNext t q b.1 b.2))
  if
        (Cryptix.CertiFRI.P3.GoldilocksExt5.mul eqV (Cryptix.CertiAkita.WideAirPrefix.Gkr.binaryGate q lam) !=
            t.2.2.1) =
          true then
      do
      let __r ← failure
      __do_jp __r
    else __do_jp ()
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.binary

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.quad : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Round →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.E →
      Cryptix.CertiAkita.WideAirPrefix.Gkr.E → Option (ForInStep Cryptix.CertiAkita.WideAirPrefix.Gkr.State) :=
fun H t lam eqV => do
  let q ← Cryptix.CertiAkita.WideAirPrefix.Gkr.read 8 t.1
  have __do_jp : Unit → Option (ForInStep Cryptix.CertiAkita.WideAirPrefix.Gkr.State) := fun __r => do
    let a ← Cryptix.CertiWHIR.sampleChallengeExt5With H (Cryptix.CertiWHIR.Hop4Air.observeExt5SliceWith H t.2.1 q.2)
    let b ← Cryptix.CertiWHIR.sampleChallengeExt5With H a.1
    pure (ForInStep.yield (Cryptix.CertiAkita.WideAirPrefix.Gkr.quadNext t q b.1 a.2 b.2))
  if
        (Cryptix.CertiFRI.P3.GoldilocksExt5.mul eqV (Cryptix.CertiAkita.WideAirPrefix.Gkr.quadGate q lam) != t.2.2.1) =
          true then
      do
      let __r ← failure
      __do_jp __r
    else __do_jp ()
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.quad

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.layer : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiWHIR.Hop4Air.GkrLayerSpec →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.State → Option (ForInStep Cryptix.CertiAkita.WideAirPrefix.Gkr.State) :=
fun H sp s => do
  let l ← Cryptix.CertiWHIR.sampleChallengeExt5With H s.2.1
  let t ← Cryptix.CertiAkita.WideAirPrefix.Gkr.sumcheck H sp s l.1 l.2
  have __do_jp : Cryptix.CertiFRI.P3.GoldilocksExt5 → Option (ForInStep Cryptix.CertiAkita.WideAirPrefix.Gkr.State) :=
    fun eqV =>
    if (sp.arity == 1) = true then Cryptix.CertiAkita.WideAirPrefix.Gkr.binary H t l.2 eqV
    else Cryptix.CertiAkita.WideAirPrefix.Gkr.quad H t l.2 eqV
  if (sp.bitDepth == 0) = true then do
      let eqV ← some Cryptix.CertiFRI.P3.GoldilocksExt5.one
      __do_jp eqV
    else do
      let eqV ← Cryptix.CertiWHIR.eqEval s.2.2.1 t.2.2.2
      __do_jp eqV
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.layer

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.Binary : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Round →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.E →
      Cryptix.CertiAkita.WideAirPrefix.Gkr.E → Cryptix.CertiAkita.WideAirPrefix.Gkr.State → Prop :=
fun H t lam eqV out =>
  ∃ q ch b,
    Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads 4 (t.1, Array.mkEmpty 4) q ∧
      Array.size q.2 = 4 ∧
        Cryptix.CertiFRI.P3.GoldilocksExt5.mul eqV (Cryptix.CertiAkita.WideAirPrefix.Gkr.binaryGate q lam) = t.2.2.1 ∧
          Cryptix.CertiWHIR.sampleChallengeExt5With H (Cryptix.CertiWHIR.Hop4Air.observeExt5SliceWith H t.2.1 q.2) =
              some (ch, b) ∧
            out = Cryptix.CertiAkita.WideAirPrefix.Gkr.binaryNext t q ch b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.Binary

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.Quad : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Round →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.E →
      Cryptix.CertiAkita.WideAirPrefix.Gkr.E → Cryptix.CertiAkita.WideAirPrefix.Gkr.State → Prop :=
fun H t lam eqV out =>
  ∃ q ch₁ ch₂ a b,
    Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads 8 (t.1, Array.mkEmpty 8) q ∧
      Array.size q.2 = 8 ∧
        Cryptix.CertiFRI.P3.GoldilocksExt5.mul eqV (Cryptix.CertiAkita.WideAirPrefix.Gkr.quadGate q lam) = t.2.2.1 ∧
          Cryptix.CertiWHIR.sampleChallengeExt5With H (Cryptix.CertiWHIR.Hop4Air.observeExt5SliceWith H t.2.1 q.2) =
              some (ch₁, a) ∧
            Cryptix.CertiWHIR.sampleChallengeExt5With H ch₁ = some (ch₂, b) ∧
              out = Cryptix.CertiAkita.WideAirPrefix.Gkr.quadNext t q ch₂ a b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.Quad

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.Layer : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiWHIR.Hop4Air.GkrLayerSpec →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.State → Cryptix.CertiAkita.WideAirPrefix.Gkr.State → Prop :=
fun H sp s out =>
  ∃ ch lam t eqV,
    Cryptix.CertiWHIR.sampleChallengeExt5With H s.2.1 = some (ch, lam) ∧
      Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds H sp.deg sp.bitDepth
          (Cryptix.CertiAkita.WideAirPrefix.Gkr.start sp s ch lam) t ∧
        Array.size t.2.2.2 = sp.bitDepth ∧
          Cryptix.CertiAkita.WideAirPrefix.Gkr.factor sp s t = some eqV ∧
            (sp.arity = 1 ∧ Cryptix.CertiAkita.WideAirPrefix.Gkr.Binary H t lam eqV out ∨
              sp.arity ≠ 1 ∧ Cryptix.CertiAkita.WideAirPrefix.Gkr.Quad H t lam eqV out)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.Layer

/--
info: inductive Cryptix.CertiAkita.WideAirPrefix.Gkr.Run : Cryptix.CertiWHIR.WhirHashOracle →
  List Cryptix.CertiWHIR.Hop4Air.GkrLayerSpec →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.State → Cryptix.CertiAkita.WideAirPrefix.Gkr.State → Prop
number of parameters: 1
constructors:
Cryptix.CertiAkita.WideAirPrefix.Gkr.Run.nil : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  (s : Cryptix.CertiAkita.WideAirPrefix.Gkr.State), Cryptix.CertiAkita.WideAirPrefix.Gkr.Run H [] s s
Cryptix.CertiAkita.WideAirPrefix.Gkr.Run.cons : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {sp : Cryptix.CertiWHIR.Hop4Air.GkrLayerSpec} {rest : List Cryptix.CertiWHIR.Hop4Air.GkrLayerSpec}
  {a b c : Cryptix.CertiAkita.WideAirPrefix.Gkr.State},
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Layer H sp a b →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.Run H rest b c → Cryptix.CertiAkita.WideAirPrefix.Gkr.Run H (sp :: rest) a c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.Run

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.boundary : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.E →
    Cryptix.CertiWHIR.TwoCursor →
      Cryptix.CertiFRI.P3.V7.V7Challenger →
        Cryptix.CertiAkita.WideAirPrefix.Gkr.E → Cryptix.CertiAkita.WideAirPrefix.Gkr.State :=
fun H pubRat c ch den =>
  (c,
    Cryptix.CertiWHIR.observeTaggedWith H ch Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck
      (Cryptix.CertiFRI.P3.GoldilocksExt5.pushBytes ByteArray.empty den),
    #[], Cryptix.CertiFRI.P3.GoldilocksExt5.mul pubRat den, den)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.boundary

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Gkr.Execution : Cryptix.CertiWHIR.WhirHashOracle →
  ℕ →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.E →
      Cryptix.CertiWHIR.TwoCursor →
        Cryptix.CertiFRI.P3.V7.V7Challenger → Cryptix.CertiAkita.WideAirPrefix.Gkr.State → Prop :=
fun H bits pubRat cur ch out =>
  ∃ c den,
    cur.readFrontExt5 = some (c, den) ∧
      den ≠ Cryptix.CertiFRI.P3.GoldilocksExt5.zero ∧
        Cryptix.CertiAkita.WideAirPrefix.Gkr.Run H (Cryptix.CertiWHIR.Hop4Air.gkrLayerSchedule bits).toList
          (Cryptix.CertiAkita.WideAirPrefix.Gkr.boundary H pubRat c ch den) out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Gkr.Execution

/--
info: def Cryptix.CertiAkita.WideAirPrefix.Layers : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAir.Public →
    ByteArray →
      ByteArray →
        Cryptix.CertiAkita.WideAir.Shape →
          Cryptix.CertiFRI.P3.Digest64 →
            Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.GoldilocksExt5 → Prop :=
fun H x ctx air s root α β =>
  ∃ c₀ c₁ ch₂ ch₃ rat out,
    Cryptix.CertiWHIR.TwoCursor.init air = some (Cryptix.CertiWHIR.WhirMode.transparent, c₀) ∧
      c₀.readFrontDigest64 = some (c₁, root) ∧
        Cryptix.CertiWHIR.sampleChallengeExt5With H
              ((Cryptix.CertiWHIR.Hop4Air.initAirChallengerWith H s.params ctx).observeDigest64 root) =
            some (ch₂, α) ∧
          Cryptix.CertiWHIR.sampleChallengeExt5With H ch₂ = some (ch₃, β) ∧
            Cryptix.CertiWHIR.Hop4Air.computeSignedPubRat α β (Cryptix.CertiAkita.WideAir.entries x) = some rat ∧
              Cryptix.CertiWHIR.Hop4Air.verifyGkrLogupTransparentWith H (s.logN + 2) rat c₁ ch₃ = some out ∧
                Cryptix.CertiAkita.WideAirPrefix.Gkr.Execution H (s.logN + 2) rat c₁ ch₃ out ∧
                  Array.size out.2.2.1 = s.logN + 2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Layers

/--
info: @[reducible] def Cryptix.CertiAkita.WideAirPrefix.Tau : Type :=
Cryptix.CertiFRI.P3.V7.V7Challenger × Cryptix.CertiAkita.WideAirPrefix.Gkr.Values
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Tau

/--
info: @[reducible] def Cryptix.CertiAkita.WideAirPrefix.AirStep : Type :=
Cryptix.CertiFRI.P3.V7.V7Challenger ×
  Cryptix.CertiAkita.WideAirPrefix.Gkr.E × Cryptix.CertiWHIR.TwoCursor × Cryptix.CertiAkita.WideAirPrefix.Gkr.Values
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.AirStep

/--
info: @[reducible] def Cryptix.CertiAkita.WideAirPrefix.ShiftStep : Type :=
Cryptix.CertiFRI.P3.V7.V7Challenger ×
  Cryptix.CertiWHIR.TwoCursor × Cryptix.CertiAkita.WideAirPrefix.Gkr.E × Cryptix.CertiAkita.WideAirPrefix.Gkr.Values
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.ShiftStep

/--
info: def Cryptix.CertiAkita.WideAirPrefix.tauStep : Cryptix.CertiWHIR.WhirHashOracle →
  ℕ → Cryptix.CertiAkita.WideAirPrefix.Tau → Option (ForInStep Cryptix.CertiAkita.WideAirPrefix.Tau) :=
fun H x s => do
  let p ← Cryptix.CertiWHIR.sampleChallengeExt5With H s.1
  pure (ForInStep.yield (p.1, Array.push s.2 p.2))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.tauStep

/--
info: def Cryptix.CertiAkita.WideAirPrefix.airStep : Cryptix.CertiWHIR.WhirHashOracle →
  ℕ → Cryptix.CertiAkita.WideAirPrefix.AirStep → Option (ForInStep Cryptix.CertiAkita.WideAirPrefix.AirStep) :=
fun H x s => do
  let p ← Cryptix.CertiWHIR.Hop4Air.recvSumcheckPolyWith H 5 s.2.1 s.2.2.1 s.1
  pure (ForInStep.yield (p.2.1, p.2.2.2, p.1, Array.push s.2.2.2 p.2.2.1))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.airStep

/--
info: def Cryptix.CertiAkita.WideAirPrefix.shiftStep : Cryptix.CertiWHIR.WhirHashOracle →
  ℕ → Cryptix.CertiAkita.WideAirPrefix.ShiftStep → Option (ForInStep Cryptix.CertiAkita.WideAirPrefix.ShiftStep) :=
fun H x s => do
  let p ← Cryptix.CertiWHIR.Hop4Air.recvSumcheckPolyWith H 2 s.2.2.1 s.2.1 s.1
  pure (ForInStep.yield (p.2.1, p.1, p.2.2.2, Array.push s.2.2.2 p.2.2.1))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.shiftStep

/--
info: inductive Cryptix.CertiAkita.WideAirPrefix.Draws : Cryptix.CertiWHIR.WhirHashOracle →
  ℕ → Cryptix.CertiAkita.WideAirPrefix.Tau → Cryptix.CertiAkita.WideAirPrefix.Tau → Prop
number of parameters: 1
constructors:
Cryptix.CertiAkita.WideAirPrefix.Draws.nil : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  (s : Cryptix.CertiAkita.WideAirPrefix.Tau), Cryptix.CertiAkita.WideAirPrefix.Draws H 0 s s
Cryptix.CertiAkita.WideAirPrefix.Draws.cons : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {n : ℕ}
  {s t : Cryptix.CertiAkita.WideAirPrefix.Tau} {ch : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {x : Cryptix.CertiAkita.WideAirPrefix.Gkr.E},
  Cryptix.CertiWHIR.sampleChallengeExt5With H s.1 = some (ch, x) →
    Cryptix.CertiAkita.WideAirPrefix.Draws H n (ch, Array.push s.2 x) t →
      Cryptix.CertiAkita.WideAirPrefix.Draws H (n + 1) s t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Draws

/--
info: def Cryptix.CertiAkita.WideAirPrefix.fromAir : Cryptix.CertiAkita.WideAirPrefix.AirStep →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Round :=
fun s => (s.2.2.1, s.1, s.2.1, s.2.2.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.fromAir

/--
info: def Cryptix.CertiAkita.WideAirPrefix.fromShift : Cryptix.CertiAkita.WideAirPrefix.ShiftStep →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Round :=
fun s => (s.2.1, s.1, s.2.2.1, s.2.2.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.fromShift

/--
info: structure Cryptix.CertiAkita.WideAirPrefix.Evaluation : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.chTau : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.tau : Cryptix.CertiAkita.WideAirPrefix.Gkr.Values
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.chZ : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.zeta : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.chN : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.lamN : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.chD : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.lamD : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.chSc : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.claim : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.curSc : Cryptix.CertiWHIR.TwoCursor
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.zHi : Cryptix.CertiAkita.WideAirPrefix.Gkr.Values
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.cur : Cryptix.CertiWHIR.TwoCursor
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.fields : Cryptix.CertiAkita.WideAirPrefix.Gkr.Values
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.row : Cryptix.CertiWHIR.Ext5Air.MacroRow
      Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.shift : Cryptix.CertiWHIR.Blake2b512Air.ShiftIn
      Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.eqTau : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.eqLog : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.luNum : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.luDen : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
constructor:
  Cryptix.CertiAkita.WideAirPrefix.Evaluation.mk (chTau : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (tau : Cryptix.CertiAkita.WideAirPrefix.Gkr.Values) (chZ : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (zeta : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) (chN : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (lamN : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) (chD : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (lamD : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) (chSc : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (claim : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) (curSc : Cryptix.CertiWHIR.TwoCursor)
    (zHi : Cryptix.CertiAkita.WideAirPrefix.Gkr.Values) (cur : Cryptix.CertiWHIR.TwoCursor)
    (fields : Cryptix.CertiAkita.WideAirPrefix.Gkr.Values)
    (row : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAirPrefix.Gkr.E)
    (shift : Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiAkita.WideAirPrefix.Gkr.E)
    (eqTau eqLog luNum luDen : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) : Cryptix.CertiAkita.WideAirPrefix.Evaluation
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Evaluation

/--
info: def Cryptix.CertiAkita.WideAirPrefix.initialAir : Cryptix.CertiAkita.WideAirPrefix.Evaluation →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.State → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun a g =>
  (Cryptix.CertiFRI.P3.GoldilocksExt5.mul a.lamN g.2.2.2.1).add
    (Cryptix.CertiFRI.P3.GoldilocksExt5.mul a.lamD g.2.2.2.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.initialAir

/--
info: def Cryptix.CertiAkita.WideAirPrefix.expectedAir : Cryptix.CertiAkita.WideAirPrefix.Evaluation →
  Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun a =>
  (Cryptix.CertiFRI.P3.GoldilocksExt5.mul a.eqTau (Cryptix.CertiAkita.WideAir.evalAir a.zHi a.row a.shift a.zeta)).add
    (Cryptix.CertiFRI.P3.GoldilocksExt5.mul a.eqLog
      ((Cryptix.CertiFRI.P3.GoldilocksExt5.mul a.lamN a.luNum).add
        (Cryptix.CertiFRI.P3.GoldilocksExt5.mul a.lamD a.luDen)))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.expectedAir

/--
info: structure Cryptix.CertiAkita.WideAirPrefix.AirChecks (H : Cryptix.CertiWHIR.WhirHashOracle) (m : ℕ)
  (α β : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) (g : Cryptix.CertiAkita.WideAirPrefix.Gkr.State)
  (a : Cryptix.CertiAkita.WideAirPrefix.Evaluation) : Prop
number of parameters: 6
fields:
  Cryptix.CertiAkita.WideAirPrefix.AirChecks.tau : Cryptix.CertiAkita.WideAirPrefix.Draws H (m - 2)
      (g.2.1, Array.mkEmpty (m - 2)) (a.chTau, a.tau)
  Cryptix.CertiAkita.WideAirPrefix.AirChecks.zeta : Cryptix.CertiWHIR.sampleChallengeExt5With H a.chTau =
      some (a.chZ, a.zeta)
  Cryptix.CertiAkita.WideAirPrefix.AirChecks.numerator : Cryptix.CertiWHIR.sampleChallengeExt5With H a.chZ =
      some (a.chN, a.lamN)
  Cryptix.CertiAkita.WideAirPrefix.AirChecks.denominator : Cryptix.CertiWHIR.sampleChallengeExt5With H a.chN =
      some (a.chD, a.lamD)
  Cryptix.CertiAkita.WideAirPrefix.AirChecks.rounds : Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds H 5 (m - 2)
      (g.1, a.chD, Cryptix.CertiAkita.WideAirPrefix.initialAir a g, Array.mkEmpty (m - 2))
      (a.curSc, a.chSc, a.claim, a.zHi)
  Cryptix.CertiAkita.WideAirPrefix.AirChecks.read : Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads 120
      (a.curSc, Array.mkEmpty 120) (a.cur, a.fields)
  Cryptix.CertiAkita.WideAirPrefix.AirChecks.current : Cryptix.CertiWHIR.Ext5Air.macroRowOfArray
        (Array.extract a.fields 0 80) =
      some a.row
  Cryptix.CertiAkita.WideAirPrefix.AirChecks.shifted : Cryptix.CertiWHIR.Blake2b512Air.shiftInOfArray
        (Array.extract a.fields 80 120) =
      some a.shift
  Cryptix.CertiAkita.WideAirPrefix.AirChecks.weightAir : Cryptix.CertiWHIR.eqEval a.tau a.zHi = some a.eqTau
  Cryptix.CertiAkita.WideAirPrefix.AirChecks.weightLog : Cryptix.CertiWHIR.eqEval (Array.extract g.2.2.1 4) a.zHi =
      some a.eqLog
  Cryptix.CertiAkita.WideAirPrefix.AirChecks.leaves : Cryptix.CertiAkita.WideAir.evalLeaves α β a.zHi
        (Array.extract g.2.2.1 0 4) a.row a.shift =
      some (a.luNum, a.luDen)
  Cryptix.CertiAkita.WideAirPrefix.AirChecks.gate : Cryptix.CertiAkita.WideAirPrefix.expectedAir a = a.claim
constructor:
  Cryptix.CertiAkita.WideAirPrefix.AirChecks.mk {H : Cryptix.CertiWHIR.WhirHashOracle} {m : ℕ}
    {α β : Cryptix.CertiAkita.WideAirPrefix.Gkr.E} {g : Cryptix.CertiAkita.WideAirPrefix.Gkr.State}
    {a : Cryptix.CertiAkita.WideAirPrefix.Evaluation}
    (tau : Cryptix.CertiAkita.WideAirPrefix.Draws H (m - 2) (g.2.1, Array.mkEmpty (m - 2)) (a.chTau, a.tau))
    (zeta : Cryptix.CertiWHIR.sampleChallengeExt5With H a.chTau = some (a.chZ, a.zeta))
    (numerator : Cryptix.CertiWHIR.sampleChallengeExt5With H a.chZ = some (a.chN, a.lamN))
    (denominator : Cryptix.CertiWHIR.sampleChallengeExt5With H a.chN = some (a.chD, a.lamD))
    (rounds :
      Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds H 5 (m - 2)
        (g.1, a.chD, Cryptix.CertiAkita.WideAirPrefix.initialAir a g, Array.mkEmpty (m - 2))
        (a.curSc, a.chSc, a.claim, a.zHi))
    (read : Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads 120 (a.curSc, Array.mkEmpty 120) (a.cur, a.fields))
    (current : Cryptix.CertiWHIR.Ext5Air.macroRowOfArray (Array.extract a.fields 0 80) = some a.row)
    (shifted : Cryptix.CertiWHIR.Blake2b512Air.shiftInOfArray (Array.extract a.fields 80 120) = some a.shift)
    (weightAir : Cryptix.CertiWHIR.eqEval a.tau a.zHi = some a.eqTau)
    (weightLog : Cryptix.CertiWHIR.eqEval (Array.extract g.2.2.1 4) a.zHi = some a.eqLog)
    (leaves :
      Cryptix.CertiAkita.WideAir.evalLeaves α β a.zHi (Array.extract g.2.2.1 0 4) a.row a.shift =
        some (a.luNum, a.luDen))
    (gate : Cryptix.CertiAkita.WideAirPrefix.expectedAir a = a.claim) :
    Cryptix.CertiAkita.WideAirPrefix.AirChecks H m α β g a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.AirChecks

/--
info: structure Cryptix.CertiAkita.WideAirPrefix.Shift : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.WideAirPrefix.Shift.ch₀ : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Shift.z₀ : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Shift.ch₁ : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Shift.z₁ : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Shift.chA : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Shift.muA : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Shift.chB : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Shift.muB : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Shift.chC : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Shift.muC : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Shift.chD : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Shift.muD : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Shift.chG : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Shift.gamma : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Shift.chSc : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Shift.curSc : Cryptix.CertiWHIR.TwoCursor
  Cryptix.CertiAkita.WideAirPrefix.Shift.claim : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Shift.cur : Cryptix.CertiWHIR.TwoCursor
  Cryptix.CertiAkita.WideAirPrefix.Shift.wA : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Shift.wB : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Shift.wS : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Shift.wC : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
constructor:
  Cryptix.CertiAkita.WideAirPrefix.Shift.mk (ch₀ : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (z₀ : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) (ch₁ : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (z₁ : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) (chA : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (muA : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) (chB : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (muB : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) (chC : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (muC : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) (chD : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (muD : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) (chG : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (gamma : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) (chSc : Cryptix.CertiFRI.P3.V7.V7Challenger)
    (curSc : Cryptix.CertiWHIR.TwoCursor) (claim : Cryptix.CertiAkita.WideAirPrefix.Gkr.E)
    (cur : Cryptix.CertiWHIR.TwoCursor) (wA wB wS wC : Cryptix.CertiAkita.WideAirPrefix.Gkr.E) :
    Cryptix.CertiAkita.WideAirPrefix.Shift
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Shift

/--
info: def Cryptix.CertiAkita.WideAirPrefix.initialShift : Cryptix.CertiAkita.WideAirPrefix.Evaluation →
  Cryptix.CertiAkita.WideAirPrefix.Shift → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun a b => Cryptix.CertiWHIR.Hop4Air.shiftBatchInitialClaim a.row a.shift b.z₀ b.z₁ b.muA b.muB b.muC b.muD b.gamma
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.initialShift

/--
info: structure Cryptix.CertiAkita.WideAirPrefix.ShiftChecks (H : Cryptix.CertiWHIR.WhirHashOracle) (m : ℕ)
  (a : Cryptix.CertiAkita.WideAirPrefix.Evaluation) (b : Cryptix.CertiAkita.WideAirPrefix.Shift)
  (point targets : Cryptix.CertiAkita.WideAirPrefix.Gkr.Values) : Prop
number of parameters: 6
fields:
  Cryptix.CertiAkita.WideAirPrefix.ShiftChecks.first : Cryptix.CertiWHIR.sampleChallengeExt5With H
        (Cryptix.CertiWHIR.Hop4Air.observeExt5SliceWith H a.chSc a.fields) =
      some (b.ch₀, b.z₀)
  Cryptix.CertiAkita.WideAirPrefix.ShiftChecks.second : Cryptix.CertiWHIR.sampleChallengeExt5With H b.ch₀ =
      some (b.ch₁, b.z₁)
  Cryptix.CertiAkita.WideAirPrefix.ShiftChecks.mixA : Cryptix.CertiWHIR.sampleChallengeExt5With H b.ch₁ =
      some (b.chA, b.muA)
  Cryptix.CertiAkita.WideAirPrefix.ShiftChecks.mixB : Cryptix.CertiWHIR.sampleChallengeExt5With H b.chA =
      some (b.chB, b.muB)
  Cryptix.CertiAkita.WideAirPrefix.ShiftChecks.mixC : Cryptix.CertiWHIR.sampleChallengeExt5With H b.chB =
      some (b.chC, b.muC)
  Cryptix.CertiAkita.WideAirPrefix.ShiftChecks.mixD : Cryptix.CertiWHIR.sampleChallengeExt5With H b.chC =
      some (b.chD, b.muD)
  Cryptix.CertiAkita.WideAirPrefix.ShiftChecks.gamma : Cryptix.CertiWHIR.sampleChallengeExt5With H b.chD =
      some (b.chG, b.gamma)
  Cryptix.CertiAkita.WideAirPrefix.ShiftChecks.rounds : Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds H 2 m
      (a.cur, b.chG, Cryptix.CertiAkita.WideAirPrefix.initialShift a b, Array.mkEmpty m)
      (b.curSc, b.chSc, b.claim, point)
  Cryptix.CertiAkita.WideAirPrefix.ShiftChecks.read : Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads 20
      (b.curSc, Array.mkEmpty 20) (b.cur, targets)
  Cryptix.CertiAkita.WideAirPrefix.ShiftChecks.finish : b.cur.finish = true
  Cryptix.CertiAkita.WideAirPrefix.ShiftChecks.weights : Cryptix.CertiWHIR.Hop4Air.evalShiftBatchWeights b.z₀ b.z₁ b.muA
        b.muB b.muC b.muD a.zHi point =
      some (b.wA, b.wB, b.wS, b.wC)
  Cryptix.CertiAkita.WideAirPrefix.ShiftChecks.target : Cryptix.CertiWHIR.Hop4Air.evalShiftBatchTarget b.wA b.wB b.wS
        b.wC b.gamma targets =
      some b.claim
constructor:
  Cryptix.CertiAkita.WideAirPrefix.ShiftChecks.mk {H : Cryptix.CertiWHIR.WhirHashOracle} {m : ℕ}
    {a : Cryptix.CertiAkita.WideAirPrefix.Evaluation} {b : Cryptix.CertiAkita.WideAirPrefix.Shift}
    {point targets : Cryptix.CertiAkita.WideAirPrefix.Gkr.Values}
    (first :
      Cryptix.CertiWHIR.sampleChallengeExt5With H (Cryptix.CertiWHIR.Hop4Air.observeExt5SliceWith H a.chSc a.fields) =
        some (b.ch₀, b.z₀))
    (second : Cryptix.CertiWHIR.sampleChallengeExt5With H b.ch₀ = some (b.ch₁, b.z₁))
    (mixA : Cryptix.CertiWHIR.sampleChallengeExt5With H b.ch₁ = some (b.chA, b.muA))
    (mixB : Cryptix.CertiWHIR.sampleChallengeExt5With H b.chA = some (b.chB, b.muB))
    (mixC : Cryptix.CertiWHIR.sampleChallengeExt5With H b.chB = some (b.chC, b.muC))
    (mixD : Cryptix.CertiWHIR.sampleChallengeExt5With H b.chC = some (b.chD, b.muD))
    (gamma : Cryptix.CertiWHIR.sampleChallengeExt5With H b.chD = some (b.chG, b.gamma))
    (rounds :
      Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds H 2 m
        (a.cur, b.chG, Cryptix.CertiAkita.WideAirPrefix.initialShift a b, Array.mkEmpty m)
        (b.curSc, b.chSc, b.claim, point))
    (read : Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads 20 (b.curSc, Array.mkEmpty 20) (b.cur, targets))
    (finish : b.cur.finish = true)
    (weights :
      Cryptix.CertiWHIR.Hop4Air.evalShiftBatchWeights b.z₀ b.z₁ b.muA b.muB b.muC b.muD a.zHi point =
        some (b.wA, b.wB, b.wS, b.wC))
    (target : Cryptix.CertiWHIR.Hop4Air.evalShiftBatchTarget b.wA b.wB b.wS b.wC b.gamma targets = some b.claim) :
    Cryptix.CertiAkita.WideAirPrefix.ShiftChecks H m a b point targets
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.ShiftChecks

/--
info: structure Cryptix.CertiAkita.WideAirPrefix.Trace : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.WideAirPrefix.Trace.start : Cryptix.CertiWHIR.TwoCursor
  Cryptix.CertiAkita.WideAirPrefix.Trace.cur : Cryptix.CertiWHIR.TwoCursor
  Cryptix.CertiAkita.WideAirPrefix.Trace.ch₂ : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Trace.alpha : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Trace.ch₃ : Cryptix.CertiFRI.P3.V7.V7Challenger
  Cryptix.CertiAkita.WideAirPrefix.Trace.beta : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Trace.rat : Cryptix.CertiAkita.WideAirPrefix.Gkr.E
  Cryptix.CertiAkita.WideAirPrefix.Trace.gkr : Cryptix.CertiAkita.WideAirPrefix.Gkr.State
  Cryptix.CertiAkita.WideAirPrefix.Trace.eval : Cryptix.CertiAkita.WideAirPrefix.Evaluation
  Cryptix.CertiAkita.WideAirPrefix.Trace.shift : Cryptix.CertiAkita.WideAirPrefix.Shift
constructor:
  Cryptix.CertiAkita.WideAirPrefix.Trace.mk (start cur : Cryptix.CertiWHIR.TwoCursor)
    (ch₂ : Cryptix.CertiFRI.P3.V7.V7Challenger) (alpha : Cryptix.CertiAkita.WideAirPrefix.Gkr.E)
    (ch₃ : Cryptix.CertiFRI.P3.V7.V7Challenger) (beta rat : Cryptix.CertiAkita.WideAirPrefix.Gkr.E)
    (gkr : Cryptix.CertiAkita.WideAirPrefix.Gkr.State) (eval : Cryptix.CertiAkita.WideAirPrefix.Evaluation)
    (shift : Cryptix.CertiAkita.WideAirPrefix.Shift) : Cryptix.CertiAkita.WideAirPrefix.Trace
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Trace

/--
info: structure Cryptix.CertiAkita.WideAirPrefix.Linked (H : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (ctx air : ByteArray) (s : Cryptix.CertiAkita.WideAir.Shape)
  (out : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) (t : Cryptix.CertiAkita.WideAirPrefix.Trace) : Prop
number of parameters: 7
fields:
  Cryptix.CertiAkita.WideAirPrefix.Linked.init : Cryptix.CertiWHIR.TwoCursor.init air =
      some (Cryptix.CertiWHIR.WhirMode.transparent, t.start)
  Cryptix.CertiAkita.WideAirPrefix.Linked.root : t.start.readFrontDigest64 = some (t.cur, out.root0)
  Cryptix.CertiAkita.WideAirPrefix.Linked.first : Cryptix.CertiWHIR.sampleChallengeExt5With H
        ((Cryptix.CertiWHIR.Hop4Air.initAirChallengerWith H s.params ctx).observeDigest64 out.root0) =
      some (t.ch₂, t.alpha)
  Cryptix.CertiAkita.WideAirPrefix.Linked.second : Cryptix.CertiWHIR.sampleChallengeExt5With H t.ch₂ =
      some (t.ch₃, t.beta)
  Cryptix.CertiAkita.WideAirPrefix.Linked.signed : Cryptix.CertiWHIR.Hop4Air.computeSignedPubRat t.alpha t.beta
        (Cryptix.CertiAkita.WideAir.entries x) =
      some t.rat
  Cryptix.CertiAkita.WideAirPrefix.Linked.gkr : Cryptix.CertiWHIR.Hop4Air.verifyGkrLogupTransparentWith H (s.logN + 2)
        t.rat t.cur t.ch₃ =
      some t.gkr
  Cryptix.CertiAkita.WideAirPrefix.Linked.layers : Cryptix.CertiAkita.WideAirPrefix.Gkr.Execution H (s.logN + 2) t.rat
      t.cur t.ch₃ t.gkr
  Cryptix.CertiAkita.WideAirPrefix.Linked.width : Array.size t.gkr.2.2.1 = s.logN + 2
  Cryptix.CertiAkita.WideAirPrefix.Linked.airChecks : Cryptix.CertiAkita.WideAirPrefix.AirChecks H s.logN t.alpha t.beta
      t.gkr t.eval
  Cryptix.CertiAkita.WideAirPrefix.Linked.shiftChecks : Cryptix.CertiAkita.WideAirPrefix.ShiftChecks H s.logN t.eval
      t.shift out.zWhir out.targets
constructor:
  Cryptix.CertiAkita.WideAirPrefix.Linked.mk {H : Cryptix.CertiWHIR.WhirHashOracle}
    {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
    {out : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {t : Cryptix.CertiAkita.WideAirPrefix.Trace}
    (init : Cryptix.CertiWHIR.TwoCursor.init air = some (Cryptix.CertiWHIR.WhirMode.transparent, t.start))
    (root : t.start.readFrontDigest64 = some (t.cur, out.root0))
    (first :
      Cryptix.CertiWHIR.sampleChallengeExt5With H
          ((Cryptix.CertiWHIR.Hop4Air.initAirChallengerWith H s.params ctx).observeDigest64 out.root0) =
        some (t.ch₂, t.alpha))
    (second : Cryptix.CertiWHIR.sampleChallengeExt5With H t.ch₂ = some (t.ch₃, t.beta))
    (signed :
      Cryptix.CertiWHIR.Hop4Air.computeSignedPubRat t.alpha t.beta (Cryptix.CertiAkita.WideAir.entries x) = some t.rat)
    (gkr : Cryptix.CertiWHIR.Hop4Air.verifyGkrLogupTransparentWith H (s.logN + 2) t.rat t.cur t.ch₃ = some t.gkr)
    (layers : Cryptix.CertiAkita.WideAirPrefix.Gkr.Execution H (s.logN + 2) t.rat t.cur t.ch₃ t.gkr)
    (width : Array.size t.gkr.2.2.1 = s.logN + 2)
    (airChecks : Cryptix.CertiAkita.WideAirPrefix.AirChecks H s.logN t.alpha t.beta t.gkr t.eval)
    (shiftChecks : Cryptix.CertiAkita.WideAirPrefix.ShiftChecks H s.logN t.eval t.shift out.zWhir out.targets) :
    Cryptix.CertiAkita.WideAirPrefix.Linked H x ctx air s out t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.Linked

/--
info: def Cryptix.CertiAkita.WideAirPrefix.item : Cryptix.CertiWHIR.Hop4Air.SignedPubEntry →
  Cryptix.CertiFRI.P3.Fp5Model × List Cryptix.CertiFRI.P3.Fp5Model :=
fun e => (↑e.mult, ↑e.tag :: List.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel e.vals)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.item

/--
info: def Cryptix.CertiAkita.WideAirPrefix.positive : Array Cryptix.CertiWHIR.Hop4Air.SignedPubEntry →
  Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model :=
fun es => List.map Cryptix.CertiAkita.WideAirPrefix.item es.toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.positive

/--
info: def Cryptix.CertiAkita.WideAirPrefix.negative : Array Cryptix.CertiWHIR.Hop4Air.SignedPubEntry →
  Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model :=
fun es => List.map (fun it => (-it.1, it.2)) (Cryptix.CertiAkita.WideAirPrefix.positive es)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.negative

/--
info: def Cryptix.CertiAkita.WideAirPrefix.denominator : Cryptix.CertiAkita.WideAirPrefix.Gkr.E →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.E → Cryptix.CertiWHIR.Hop4Air.SignedPubEntry → Cryptix.CertiFRI.P3.Fp5Model :=
fun α β e =>
  Cryptix.CertiFRI.P3.GoldilocksExt5.toModel α -
    Polynomial.eval (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β)
      (Cryptix.CertiFRI.Stark.Model.fpPoly (Cryptix.CertiAkita.WideAirPrefix.item e).2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.denominator

/--
info: def Cryptix.CertiAkita.WideAirPrefix.divisor : Cryptix.CertiAkita.WideAirPrefix.Gkr.E →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.E →
    Cryptix.CertiWHIR.Hop4Air.SignedPubEntry → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun α β e => Cryptix.CertiFRI.P3.GoldilocksExt5.sub α (Cryptix.CertiWHIR.Ext5Air.busFingerprint β e.tag e.vals)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.divisor

/--
info: def Cryptix.CertiAkita.WideAirPrefix.accumulate : Cryptix.CertiAkita.WideAirPrefix.Gkr.E →
  Cryptix.CertiAkita.WideAirPrefix.Gkr.E →
    Cryptix.CertiWHIR.Hop4Air.SignedPubEntry →
      Cryptix.CertiAkita.WideAirPrefix.Gkr.E → Option (ForInStep Cryptix.CertiAkita.WideAirPrefix.Gkr.E) :=
fun α β e acc =>
  if (e.mult != 0) = true then
    have d := Cryptix.CertiAkita.WideAirPrefix.divisor α β e;
    have __do_jp := fun __r =>
      pure
        (ForInStep.yield
          (Cryptix.CertiFRI.P3.GoldilocksExt5.add acc ((Cryptix.CertiWHIR.Hop4Air.ext5OfInt e.mult).mul d.inv)));
    if (d == Cryptix.CertiFRI.P3.GoldilocksExt5.zero) = true then do
      let __r ← failure
      __do_jp __r
    else __do_jp ()
  else pure (ForInStep.yield acc)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAirPrefix.accumulate

/--
info: @Cryptix.CertiAkita.WideAirPrefix.spec : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {evalAir :
    Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiFRI.P3.GoldilocksExt5 →
        Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiFRI.P3.GoldilocksExt5 →
          Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.GoldilocksExt5}
  {evalLeaves :
    Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Cryptix.CertiFRI.P3.GoldilocksExt5 →
        Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
          Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
            Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiFRI.P3.GoldilocksExt5 →
              Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiFRI.P3.GoldilocksExt5 →
                Option (Cryptix.CertiFRI.P3.GoldilocksExt5 × Cryptix.CertiFRI.P3.GoldilocksExt5)}
  {p : Cryptix.CertiWHIR.WhirParams} {ctx air : ByteArray}
  {publicTerms : Array Cryptix.CertiWHIR.Hop4Air.SignedPubEntry}
  {out : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult},
  Cryptix.CertiWHIR.Hop4Air.verifyAirSectionTransparentWithSpec H evalAir evalLeaves p ctx publicTerms air = some out →
    ∃ α β, Cryptix.CertiAkita.WideAirPrefix.Prefix H p ctx publicTerms air out.root0 α β
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.spec

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Receipt.rootRead : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {root : Cryptix.CertiFRI.P3.Digest64} {α β : Cryptix.CertiFRI.P3.GoldilocksExt5},
  Cryptix.CertiAkita.WideAirPrefix.Receipt H x ctx air s root α β →
    ∃ c₀ c₁,
      Cryptix.CertiWHIR.TwoCursor.init air = some (Cryptix.CertiWHIR.WhirMode.transparent, c₀) ∧
        c₀.readFrontDigest64 = some (c₁, root)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Receipt.rootRead

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Receipt.draws : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {root : Cryptix.CertiFRI.P3.Digest64} {α β : Cryptix.CertiFRI.P3.GoldilocksExt5},
  Cryptix.CertiAkita.WideAirPrefix.Receipt H x ctx air s root α β →
    ∃ ch₂ ch₃,
      Cryptix.CertiWHIR.sampleChallengeExt5With H
            ((Cryptix.CertiWHIR.Hop4Air.initAirChallengerWith H s.params ctx).observeDigest64 root) =
          some (ch₂, α) ∧
        Cryptix.CertiWHIR.sampleChallengeExt5With H ch₂ = some (ch₃, β)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Receipt.draws

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Receipt.signed : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {root : Cryptix.CertiFRI.P3.Digest64} {α β : Cryptix.CertiFRI.P3.GoldilocksExt5},
  Cryptix.CertiAkita.WideAirPrefix.Receipt H x ctx air s root α β →
    ∃ rat, Cryptix.CertiWHIR.Hop4Air.computeSignedPubRat α β (Cryptix.CertiAkita.WideAir.entries x) = some rat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Receipt.signed

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Receipt.unique : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {root : Cryptix.CertiFRI.P3.Digest64} {α β : Cryptix.CertiFRI.P3.GoldilocksExt5},
  Cryptix.CertiAkita.WideAirPrefix.Receipt H x ctx air s root α β →
    ∀ {a b : Cryptix.CertiFRI.P3.GoldilocksExt5},
      Cryptix.CertiAkita.WideAirPrefix.Receipt H x ctx air s root a b → α = a ∧ β = b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Receipt.unique

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Receipt.rootBytes : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {root : Cryptix.CertiFRI.P3.Digest64} {α β : Cryptix.CertiFRI.P3.GoldilocksExt5},
  Cryptix.CertiAkita.WideAirPrefix.Receipt H x ctx air s root α β →
    68 ≤ air.size ∧
      air[0]! = 249 ∧
        air[1]! = 4 ∧ air[2]! = 0 ∧ air[3]! = 6 ∧ Cryptix.CertiFRI.P3.Digest64.ofBytes? (air.extract 4 68) = some root
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Receipt.rootBytes

/--
info: @Cryptix.CertiAkita.WideAirPrefix.replay : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {out : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult},
  Cryptix.CertiAkita.WideAir.replay H x s air = some out →
    ∃ α β, Cryptix.CertiAkita.WideAirPrefix.Receipt H x (Cryptix.CertiAkita.WideAir.context x s) air s out.root0 α β
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.replay

/--
info: @Cryptix.CertiAkita.WideAirPrefix.prepared : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx pcs air : ByteArray} {o : Cryptix.CertiAkita.WideAir.Obligations},
  Cryptix.CertiAkita.WideAir.prepareWith H x ctx pcs air = some o →
    ∃ α β, Cryptix.CertiAkita.WideAirPrefix.Receipt H x ctx air o.shape o.pcs.root α β
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.prepared

/--
info: @Cryptix.CertiAkita.WideAirPrefix.prepared_full : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx pcs air : ByteArray} {o : Cryptix.CertiAkita.WideAir.Obligations},
  Cryptix.CertiAkita.WideAir.prepareWith H x ctx pcs air = some o →
    o.shape.valid = true ∧
      Cryptix.CertiAkita.WideAir.context x o.shape = ctx ∧
        Cryptix.CertiAkita.WideAir.readFrame? o.shape ctx pcs = some o.pcs ∧
          Cryptix.CertiAkita.WideAir.replay H x o.shape air = some o.air ∧
            o.air.root0 = o.pcs.root ∧
              o.air.zWhir.size = o.shape.logN ∧
                o.air.targets.size = 20 ∧
                  ∃ α β, Cryptix.CertiAkita.WideAirPrefix.Receipt H x ctx air o.shape o.pcs.root α β
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.prepared_full

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Gkr.read_trace : ∀ {n : ℕ} {c : Cryptix.CertiWHIR.TwoCursor}
  {out : Cryptix.CertiAkita.WideAirPrefix.Gkr.Block},
  Cryptix.CertiAkita.WideAirPrefix.Gkr.read n c = some out →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads n (c, Array.mkEmpty n) out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Gkr.read_trace

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Gkr.sumcheck_trace : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {sp : Cryptix.CertiWHIR.Hop4Air.GkrLayerSpec} {s : Cryptix.CertiAkita.WideAirPrefix.Gkr.State}
  {ch : Cryptix.CertiFRI.P3.V7.V7Challenger} {lam : Cryptix.CertiAkita.WideAirPrefix.Gkr.E}
  {out : Cryptix.CertiAkita.WideAirPrefix.Gkr.Round},
  Cryptix.CertiAkita.WideAirPrefix.Gkr.sumcheck H sp s ch lam = some out →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds H sp.deg sp.bitDepth
      (Cryptix.CertiAkita.WideAirPrefix.Gkr.start sp s ch lam) out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Gkr.sumcheck_trace

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads.size : ∀ {n : ℕ} {s t : Cryptix.CertiAkita.WideAirPrefix.Gkr.Block},
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads n s t → Array.size t.2 = Array.size s.2 + n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads.size

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds.size : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {deg n : ℕ}
  {s t : Cryptix.CertiAkita.WideAirPrefix.Gkr.Round},
  Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds H deg n s t → Array.size t.2.2.2 = Array.size s.2.2.2 + n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds.size

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Gkr.binary_checked : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {lam eqV : Cryptix.CertiAkita.WideAirPrefix.Gkr.E} {t : Cryptix.CertiAkita.WideAirPrefix.Gkr.Round}
  {next : ForInStep Cryptix.CertiAkita.WideAirPrefix.Gkr.State},
  Cryptix.CertiAkita.WideAirPrefix.Gkr.binary H t lam eqV = some next →
    ∃ out, next = ForInStep.yield out ∧ Cryptix.CertiAkita.WideAirPrefix.Gkr.Binary H t lam eqV out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Gkr.binary_checked

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Gkr.quad_checked : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {lam eqV : Cryptix.CertiAkita.WideAirPrefix.Gkr.E} {t : Cryptix.CertiAkita.WideAirPrefix.Gkr.Round}
  {next : ForInStep Cryptix.CertiAkita.WideAirPrefix.Gkr.State},
  Cryptix.CertiAkita.WideAirPrefix.Gkr.quad H t lam eqV = some next →
    ∃ out, next = ForInStep.yield out ∧ Cryptix.CertiAkita.WideAirPrefix.Gkr.Quad H t lam eqV out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Gkr.quad_checked

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Gkr.layer_checked : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {next : ForInStep Cryptix.CertiAkita.WideAirPrefix.Gkr.State} {s : Cryptix.CertiAkita.WideAirPrefix.Gkr.State}
  {sp : Cryptix.CertiWHIR.Hop4Air.GkrLayerSpec},
  Cryptix.CertiAkita.WideAirPrefix.Gkr.layer H sp s = some next →
    ∃ out, next = ForInStep.yield out ∧ Cryptix.CertiAkita.WideAirPrefix.Gkr.Layer H sp s out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Gkr.layer_checked

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Gkr.sequence : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {s out : Cryptix.CertiAkita.WideAirPrefix.Gkr.State} {specs : List Cryptix.CertiWHIR.Hop4Air.GkrLayerSpec},
  forIn specs s (Cryptix.CertiAkita.WideAirPrefix.Gkr.layer H) = some out →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.Run H specs s out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Gkr.sequence

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Gkr.accepted : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {bits : ℕ}
  {rat : Cryptix.CertiAkita.WideAirPrefix.Gkr.E} {c : Cryptix.CertiWHIR.TwoCursor}
  {ch : Cryptix.CertiFRI.P3.V7.V7Challenger} {out : Cryptix.CertiAkita.WideAirPrefix.Gkr.State},
  Cryptix.CertiWHIR.Hop4Air.verifyGkrLogupTransparentWith H bits rat c ch = some out →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.Execution H bits rat c ch out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Gkr.accepted

/--
info: Cryptix.CertiAkita.WideAirPrefix.Gkr.schedule : ∀ (bits : ℕ),
  ∀ sp ∈ (Cryptix.CertiWHIR.Hop4Air.gkrLayerSchedule bits).toList, sp.arity = 1 ∧ sp.deg = 3 ∨ sp.arity = 2 ∧ sp.deg = 5
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Gkr.schedule

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Receipt.layers : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {root : Cryptix.CertiFRI.P3.Digest64} {α β : Cryptix.CertiFRI.P3.GoldilocksExt5},
  Cryptix.CertiAkita.WideAirPrefix.Receipt H x ctx air s root α β →
    Cryptix.CertiAkita.WideAirPrefix.Layers H x ctx air s root α β
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Receipt.layers

/--
info: @Cryptix.CertiAkita.WideAirPrefix.prepared_layers : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx pcs air : ByteArray} {o : Cryptix.CertiAkita.WideAir.Obligations},
  Cryptix.CertiAkita.WideAir.prepareWith H x ctx pcs air = some o →
    o.air.root0 = o.pcs.root ∧
      ∃ α β,
        Cryptix.CertiAkita.WideAirPrefix.Receipt H x ctx air o.shape o.pcs.root α β ∧
          Cryptix.CertiAkita.WideAirPrefix.Layers H x ctx air o.shape o.pcs.root α β
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.prepared_layers

/--
info: @Cryptix.CertiAkita.WideAirPrefix.tau_trace : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {n : ℕ}
  {s t : Cryptix.CertiAkita.WideAirPrefix.Tau},
  forIn [:n] s (Cryptix.CertiAkita.WideAirPrefix.tauStep H) = some t → Cryptix.CertiAkita.WideAirPrefix.Draws H n s t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.tau_trace

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Draws.size : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {n : ℕ}
  {s t : Cryptix.CertiAkita.WideAirPrefix.Tau},
  Cryptix.CertiAkita.WideAirPrefix.Draws H n s t → Array.size t.2 = Array.size s.2 + n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Draws.size

/--
info: @Cryptix.CertiAkita.WideAirPrefix.air_trace : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {n : ℕ}
  {s t : Cryptix.CertiAkita.WideAirPrefix.AirStep},
  forIn [:n] s (Cryptix.CertiAkita.WideAirPrefix.airStep H) = some t →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds H 5 n (Cryptix.CertiAkita.WideAirPrefix.fromAir s)
      (Cryptix.CertiAkita.WideAirPrefix.fromAir t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.air_trace

/--
info: @Cryptix.CertiAkita.WideAirPrefix.shift_trace : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {n : ℕ}
  {s t : Cryptix.CertiAkita.WideAirPrefix.ShiftStep},
  forIn [:n] s (Cryptix.CertiAkita.WideAirPrefix.shiftStep H) = some t →
    Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds H 2 n (Cryptix.CertiAkita.WideAirPrefix.fromShift s)
      (Cryptix.CertiAkita.WideAirPrefix.fromShift t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.shift_trace

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Linked.receipt : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {out : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {t : Cryptix.CertiAkita.WideAirPrefix.Trace},
  Cryptix.CertiAkita.WideAirPrefix.Linked H x ctx air s out t →
    Cryptix.CertiAkita.WideAirPrefix.Receipt H x ctx air s out.root0 t.alpha t.beta
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Linked.receipt

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Linked.sizes : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {out : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {t : Cryptix.CertiAkita.WideAirPrefix.Trace},
  Cryptix.CertiAkita.WideAirPrefix.Linked H x ctx air s out t →
    Array.size t.eval.tau = s.logN - 2 ∧
      Array.size t.eval.zHi = s.logN - 2 ∧
        Array.size t.eval.fields = 120 ∧ out.zWhir.size = s.logN ∧ out.targets.size = 20
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Linked.sizes

/--
info: @Cryptix.CertiAkita.WideAirPrefix.linked : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {out : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult},
  Cryptix.CertiWHIR.Hop4Air.verifyAirSectionTransparentWithSpec H Cryptix.CertiAkita.WideAir.evalAir
        Cryptix.CertiAkita.WideAir.evalLeaves s.params ctx (Cryptix.CertiAkita.WideAir.entries x) air =
      some out →
    ∃ t, Cryptix.CertiAkita.WideAirPrefix.Linked H x ctx air s out t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.linked

/--
info: @Cryptix.CertiAkita.WideAirPrefix.prepared_complete : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx pcs air : ByteArray} {o : Cryptix.CertiAkita.WideAir.Obligations},
  Cryptix.CertiAkita.WideAir.prepareWith H x ctx pcs air = some o →
    ∃ t,
      Cryptix.CertiAkita.WideAirPrefix.Linked H x ctx air o.shape o.air t ∧
        Cryptix.CertiAkita.WideAirPrefix.Receipt H x ctx air o.shape o.pcs.root t.alpha t.beta
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.prepared_complete

/--
info: Cryptix.CertiAkita.WideAirPrefix.signed_cast : ∀ (m : ℤ), (Cryptix.CertiWHIR.Hop4Air.ext5OfInt m).toModel = ↑m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.signed_cast

/--
info: Cryptix.CertiAkita.WideAirPrefix.divisor_eq : ∀ (α β : Cryptix.CertiAkita.WideAirPrefix.Gkr.E)
  (e : Cryptix.CertiWHIR.Hop4Air.SignedPubEntry),
  (Cryptix.CertiAkita.WideAirPrefix.divisor α β e).toModel = Cryptix.CertiAkita.WideAirPrefix.denominator α β e
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.divisor_eq

/--
info: Cryptix.CertiAkita.WideAirPrefix.contribution : ∀ (α β : Cryptix.CertiAkita.WideAirPrefix.Gkr.E)
  (e : Cryptix.CertiWHIR.Hop4Air.SignedPubEntry) (acc : Cryptix.CertiAkita.WideAirPrefix.Gkr.E),
  (Cryptix.CertiFRI.P3.GoldilocksExt5.add acc
        ((Cryptix.CertiWHIR.Hop4Air.ext5OfInt e.mult).mul
          (Cryptix.CertiAkita.WideAirPrefix.divisor α β e).inv)).toModel =
    Cryptix.CertiFRI.P3.GoldilocksExt5.toModel acc +
      (Cryptix.CertiAkita.WideAirPrefix.item e).1 / Cryptix.CertiAkita.WideAirPrefix.denominator α β e
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.contribution

/--
info: @Cryptix.CertiAkita.WideAirPrefix.accumulated : ∀ {α β : Cryptix.CertiAkita.WideAirPrefix.Gkr.E}
  {e : Cryptix.CertiWHIR.Hop4Air.SignedPubEntry} {a : Cryptix.CertiAkita.WideAirPrefix.Gkr.E}
  {next : ForInStep Cryptix.CertiAkita.WideAirPrefix.Gkr.E},
  Cryptix.CertiAkita.WideAirPrefix.accumulate α β e a = some next →
    ∃ v,
      next = ForInStep.yield v ∧
        Cryptix.CertiFRI.P3.GoldilocksExt5.toModel v =
            Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a +
              (Cryptix.CertiAkita.WideAirPrefix.item e).1 / Cryptix.CertiAkita.WideAirPrefix.denominator α β e ∧
          (e.mult ≠ 0 → Cryptix.CertiAkita.WideAirPrefix.denominator α β e ≠ 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.accumulated

/--
info: @Cryptix.CertiAkita.WideAirPrefix.sum : ∀ {α β : Cryptix.CertiAkita.WideAirPrefix.Gkr.E}
  {es : List Cryptix.CertiWHIR.Hop4Air.SignedPubEntry} {a r : Cryptix.CertiAkita.WideAirPrefix.Gkr.E},
  forIn es a (Cryptix.CertiAkita.WideAirPrefix.accumulate α β) = some r →
    Cryptix.CertiFRI.P3.GoldilocksExt5.toModel r =
        Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a +
          Cryptix.CertiAkita.WideBalance.rational (List.map Cryptix.CertiAkita.WideAirPrefix.item es)
            (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel α) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β) ∧
      ∀ e ∈ es, e.mult ≠ 0 → Cryptix.CertiAkita.WideAirPrefix.denominator α β e ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.sum

/--
info: @Cryptix.CertiAkita.WideAirPrefix.public_check : ∀ {α β : Cryptix.CertiAkita.WideAirPrefix.Gkr.E}
  {es : Array Cryptix.CertiWHIR.Hop4Air.SignedPubEntry} {r : Cryptix.CertiAkita.WideAirPrefix.Gkr.E},
  Cryptix.CertiWHIR.Hop4Air.computeSignedPubRat α β es = some r →
    Cryptix.CertiFRI.P3.GoldilocksExt5.toModel r =
        Cryptix.CertiAkita.WideBalance.rational (Cryptix.CertiAkita.WideAirPrefix.positive es)
          (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel α) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β) ∧
      ∀ e ∈ es.toList, e.mult ≠ 0 → Cryptix.CertiAkita.WideAirPrefix.denominator α β e ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.public_check

/--
info: @Cryptix.CertiAkita.WideAirPrefix.public_rat : ∀ {α β : Cryptix.CertiAkita.WideAirPrefix.Gkr.E}
  {es : Array Cryptix.CertiWHIR.Hop4Air.SignedPubEntry} {r : Cryptix.CertiAkita.WideAirPrefix.Gkr.E},
  Cryptix.CertiWHIR.Hop4Air.computeSignedPubRat α β es = some r →
    Cryptix.CertiFRI.P3.GoldilocksExt5.toModel r =
      Cryptix.CertiAkita.WideBalance.rational (Cryptix.CertiAkita.WideAirPrefix.positive es)
        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel α) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.public_rat

/--
info: Cryptix.CertiAkita.WideAirPrefix.negative_rat : ∀ (es : Array Cryptix.CertiWHIR.Hop4Air.SignedPubEntry)
  (a b : Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiAkita.WideBalance.rational (Cryptix.CertiAkita.WideAirPrefix.negative es) a b =
    -Cryptix.CertiAkita.WideBalance.rational (Cryptix.CertiAkita.WideAirPrefix.positive es) a b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.negative_rat

/--
info: Cryptix.CertiAkita.WideAirPrefix.append_rat : ∀
  (xs ys : Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model) (a b : Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiAkita.WideBalance.rational (xs ++ ys) a b =
    Cryptix.CertiAkita.WideBalance.rational xs a b + Cryptix.CertiAkita.WideBalance.rational ys a b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.append_rat

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Linked.public_rat : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {out : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {t : Cryptix.CertiAkita.WideAirPrefix.Trace},
  Cryptix.CertiAkita.WideAirPrefix.Linked H x ctx air s out t →
    Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.rat =
      Cryptix.CertiAkita.WideBalance.rational
        (Cryptix.CertiAkita.WideAirPrefix.positive (Cryptix.CertiAkita.WideAir.entries x))
        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.alpha) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.beta)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Linked.public_rat

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Linked.public_nonzero : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {out : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {t : Cryptix.CertiAkita.WideAirPrefix.Trace},
  Cryptix.CertiAkita.WideAirPrefix.Linked H x ctx air s out t →
    ∀ e ∈ (Cryptix.CertiAkita.WideAir.entries x).toList,
      e.mult ≠ 0 → Cryptix.CertiAkita.WideAirPrefix.denominator t.alpha t.beta e ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Linked.public_nonzero

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Linked.zero_iff : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {out : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {t : Cryptix.CertiAkita.WideAirPrefix.Trace},
  Cryptix.CertiAkita.WideAirPrefix.Linked H x ctx air s out t →
    ∀ (xs : Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model),
      Cryptix.CertiAkita.WideBalance.rational
            (xs ++ Cryptix.CertiAkita.WideAirPrefix.negative (Cryptix.CertiAkita.WideAir.entries x))
            (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.alpha) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.beta) =
          0 ↔
        Cryptix.CertiAkita.WideBalance.rational xs (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.alpha)
            (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.beta) =
          Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.rat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Linked.zero_iff

/--
info: @Cryptix.CertiAkita.WideAirPrefix.Linked.perm_zero_iff : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {ctx air : ByteArray} {s : Cryptix.CertiAkita.WideAir.Shape}
  {out : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {t : Cryptix.CertiAkita.WideAirPrefix.Trace},
  Cryptix.CertiAkita.WideAirPrefix.Linked H x ctx air s out t →
    ∀ {all xs : Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model},
      List.Perm all (xs ++ Cryptix.CertiAkita.WideAirPrefix.negative (Cryptix.CertiAkita.WideAir.entries x)) →
        (Cryptix.CertiAkita.WideBalance.rational all (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.alpha)
              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.beta) =
            0 ↔
          Cryptix.CertiAkita.WideBalance.rational xs (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.alpha)
              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.beta) =
            Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.rat)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAirPrefix.Linked.perm_zero_iff

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.spec

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Receipt.rootRead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Receipt.rootRead

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Receipt.draws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Receipt.draws

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Receipt.signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Receipt.signed

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Receipt.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Receipt.unique

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Receipt.rootBytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Receipt.rootBytes

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.replay

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.prepared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.prepared

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.prepared_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.prepared_full

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Gkr.read_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Gkr.read_trace

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Gkr.sumcheck_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Gkr.sumcheck_trace

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads.size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Gkr.Reads.size

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds.size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Gkr.Rounds.size

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Gkr.binary_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Gkr.binary_checked

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Gkr.quad_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Gkr.quad_checked

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Gkr.layer_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Gkr.layer_checked

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Gkr.sequence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Gkr.sequence

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Gkr.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Gkr.accepted

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Gkr.schedule' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Gkr.schedule

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Receipt.layers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Receipt.layers

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.prepared_layers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.prepared_layers

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.tau_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.tau_trace

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Draws.size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Draws.size

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.air_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.air_trace

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.shift_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.shift_trace

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Linked.receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Linked.receipt

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Linked.sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Linked.sizes

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.linked

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.prepared_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.prepared_complete

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.signed_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.signed_cast

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.divisor_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.divisor_eq

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.contribution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.contribution

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.accumulated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.accumulated

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.sum

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.public_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.public_check

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.public_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.public_rat

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.negative_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.negative_rat

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.append_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.append_rat

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Linked.public_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Linked.public_rat

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Linked.public_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Linked.public_nonzero

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Linked.zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Linked.zero_iff

/--
info: 'Cryptix.CertiAkita.WideAirPrefix.Linked.perm_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAirPrefix.Linked.perm_zero_iff
