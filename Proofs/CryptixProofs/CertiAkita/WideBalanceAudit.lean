import CryptixProofs.CertiAkita.WideResult

/-! Signed lookup rates, the three recorded keys and their exact quantum price. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.WideBalance.Bus : Type → Type :=
fun K => List (K × List K)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.Bus

/--
info: def Cryptix.CertiAkita.WideBalance.rational : {K : Type} →
  [Field K] → Cryptix.CertiAkita.WideBalance.Bus K → K → K → K :=
fun {K} [Field K] xs α β =>
  (List.map (fun it => it.1 / (α - Polynomial.eval β (Cryptix.CertiFRI.Stark.Model.fpPoly it.2))) xs).sum
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.rational

/--
info: def Cryptix.CertiAkita.WideBalance.first : {K : Type} → [Field K] → Cryptix.CertiAkita.WideBalance.Bus K → K → Prop :=
fun {K} [Field K] xs α =>
  ¬Cryptix.CertiFRI.Stark.Model.Balanced xs ∧
    Polynomial.eval (Polynomial.C (-α)) (Cryptix.CertiFRI.Stark.Model.balPoly xs) = 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.first

/--
info: def Cryptix.CertiAkita.WideBalance.second : {K : Type} →
  [Field K] → Cryptix.CertiAkita.WideBalance.Bus K → K → K → Prop :=
fun {K} [Field K] xs α β =>
  Polynomial.eval (Polynomial.C (-α)) (Cryptix.CertiFRI.Stark.Model.balPoly xs) ≠ 0 ∧
    Polynomial.eval β (Polynomial.eval (Polynomial.C (-α)) (Cryptix.CertiFRI.Stark.Model.balPoly xs)) = 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.second

/--
info: def Cryptix.CertiAkita.WideBalance.price : ℝ :=
1 / 2 ^ 279
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.price

/--
info: structure Cryptix.CertiAkita.WideBalance.Fits (xs : Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model) :
  Prop
number of parameters: 1
fields:
  Cryptix.CertiAkita.WideBalance.Fits.count : List.length xs ≤ 2 ^ 32
  Cryptix.CertiAkita.WideBalance.Fits.width : ∀ it ∈ xs, it.2.length ≤ 128
constructor:
  Cryptix.CertiAkita.WideBalance.Fits.mk {xs : Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model}
    (count : List.length xs ≤ 2 ^ 32) (width : ∀ it ∈ xs, it.2.length ≤ 128) : Cryptix.CertiAkita.WideBalance.Fits xs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.Fits

/--
info: def Cryptix.CertiAkita.WideBalance.words : Cryptix.CertiWHIR.Qrom.WhirQromY → Fin 192 → UInt64 :=
fun y => Cryptix.CertiWHIR.Qrom.xofWords fun i => y i.succ
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.words

/--
info: def Cryptix.CertiAkita.WideBalance.miss : Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model →
  Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun xs y =>
  match Cryptix.CertiWHIR.Qrom.xofScanTwoExt5 (Cryptix.CertiAkita.WideBalance.words y) 0 with
  | none => True
  | some (fst, α, β) =>
    Cryptix.CertiAkita.WideBalance.first xs α.toModel ∨ Cryptix.CertiAkita.WideBalance.second xs α.toModel β.toModel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.miss

/--
info: structure Cryptix.CertiAkita.WideBalance.Policy : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.WideBalance.Policy.items : Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model
  Cryptix.CertiAkita.WideBalance.Policy.fits : ∀ (root : Cryptix.CertiFRI.P3.Digest64),
      Cryptix.CertiAkita.WideBalance.Fits (self.items root)
constructor:
  Cryptix.CertiAkita.WideBalance.Policy.mk
    (items : Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model)
    (fits : ∀ (root : Cryptix.CertiFRI.P3.Digest64), Cryptix.CertiAkita.WideBalance.Fits (items root)) :
    Cryptix.CertiAkita.WideBalance.Policy
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.Policy

/--
info: def Cryptix.CertiAkita.WideBalance.mark : Cryptix.CertiAkita.WideBalance.Policy →
  Cryptix.CertiAkita.BlindedHop.Weighted.Test :=
fun p x k y =>
  ∃ state root,
    k = Cryptix.CertiWHIR.Qrom.absorb1Key 1 state root ∧ Cryptix.CertiAkita.WideBalance.miss (p.items root) y
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.mark

/--
info: def Cryptix.CertiAkita.WideBalance.db : Cryptix.CertiAkita.BlindedHop.Weighted.Table →
  Cryptix.CertiWHIR.WhirHashOracle :=
fun D => Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.db

/--
info: def Cryptix.CertiAkita.WideBalance.beginRecord : ByteArray →
  (Cryptix.CertiFRI.P3.Digest64 → ByteArray) → Cryptix.CertiWHIR.Qrom.WhirComp Cryptix.CertiFRI.P3.Digest64 :=
fun msg next =>
  Cryptix.CertiFRI.Oracle.OracleComp.bind
    (Cryptix.CertiWHIR.Qrom.qHashDigest Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirTranscriptInit msg) fun seed =>
    Cryptix.CertiWHIR.Qrom.qHashDigest Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirAbsorb (next seed)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.beginRecord

/--
info: def Cryptix.CertiAkita.WideBalance.headMsg : Cryptix.CertiFRI.P3.Digest64 → ByteArray :=
fun seed =>
  Cryptix.CertiFRI.P3.V7.absorbMsg 0 Cryptix.CertiFRI.P3.V7.V7Challenger.zeroDigest
    (Cryptix.CertiFRI.P3.V7.pushDigest64 ByteArray.empty seed)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.headMsg

/--
info: def Cryptix.CertiAkita.WideBalance.initRecord : ByteArray →
  Cryptix.CertiWHIR.Qrom.WhirComp Cryptix.CertiFRI.P3.Digest64 :=
fun msg => Cryptix.CertiAkita.WideBalance.beginRecord msg Cryptix.CertiAkita.WideBalance.headMsg
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.initRecord

/--
info: def Cryptix.CertiAkita.WideBalance.rootRecord : Cryptix.CertiFRI.P3.Digest64 →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiWHIR.Qrom.WhirComp Unit :=
fun root st =>
  Cryptix.CertiFRI.Oracle.OracleComp.queryBind (Cryptix.CertiWHIR.Qrom.absorb1Key 1 st root) fun x =>
    Cryptix.CertiFRI.Oracle.OracleComp.pure ()
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.rootRecord

/--
info: def Cryptix.CertiAkita.WideBalance.record : Cryptix.CertiAkita.WideAir.Shape →
  ByteArray → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiWHIR.Qrom.WhirComp Unit :=
fun s ctx root =>
  Cryptix.CertiFRI.Oracle.OracleComp.bind (Cryptix.CertiAkita.WideBalance.initRecord (s.params.encodeSeedHeader ++ ctx))
    (Cryptix.CertiAkita.WideBalance.rootRecord root)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.record

/--
info: def Cryptix.CertiAkita.WideBalance.state : Cryptix.CertiAkita.BlindedHop.Weighted.Table →
  Cryptix.CertiAkita.WideAir.Shape → ByteArray → Cryptix.CertiFRI.P3.Digest64 :=
fun D s ctx =>
  (Cryptix.CertiWHIR.Hop4Air.initAirChallengerWith (Cryptix.CertiAkita.WideBalance.db D) s.params ctx).state
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.state

/--
info: def Cryptix.CertiAkita.WideBalance.charge : ℕ → ℝ :=
fun n => 65 / 64 * 8 * ↑n ^ 2 * (1 / 2 ^ 277) + 65 * 180 * ↑n ^ 3 / ↑(Fintype.card Cryptix.CertiFRI.P3.Digest64)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.charge

/--
info: def Cryptix.CertiAkita.WideBalance.budget : ℕ → ℝ :=
fun n => 1 / 65536 * (↑n / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.budget

/--
info: structure Cryptix.CertiAkita.WideBalance.Packet : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.WideBalance.Packet.ctx : ByteArray
  Cryptix.CertiAkita.WideBalance.Packet.pcs : ByteArray
  Cryptix.CertiAkita.WideBalance.Packet.air : ByteArray
constructor:
  Cryptix.CertiAkita.WideBalance.Packet.mk (ctx pcs air : ByteArray) : Cryptix.CertiAkita.WideBalance.Packet
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.Packet

/--
info: def Cryptix.CertiAkita.WideBalance.Packet.recorder : Cryptix.CertiAkita.WideBalance.Packet →
  Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiWHIR.Qrom.WhirComp Unit :=
fun b x =>
  match Cryptix.CertiAkita.WideAir.shape? x b.ctx with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
  | some s =>
    match Cryptix.CertiAkita.WideAir.readFrame? s b.ctx b.pcs with
    | none => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
    | some p => Cryptix.CertiAkita.WideBalance.record s b.ctx p.root
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.Packet.recorder

/--
info: def Cryptix.CertiAkita.WideBalance.Packet.run : Cryptix.CertiAkita.WideBalance.Packet →
  Cryptix.CertiAkita.WideAir.Public →
    Cryptix.CertiAkita.BlindedHop.Weighted.Table → Option Cryptix.CertiAkita.WideAir.Obligations :=
fun b x D => Cryptix.CertiAkita.WideAir.prepareWith (Cryptix.CertiAkita.WideBalance.db D) x b.ctx b.pcs b.air
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.Packet.run

/--
info: def Cryptix.CertiAkita.WideBalance.Accurate : Cryptix.CertiAkita.WideBalance.Policy →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.WideBalance.Packet → Cryptix.CertiAkita.WideAir.Obligations → Prop :=
fun p D x b o =>
  ∃ α β,
    Cryptix.CertiAkita.WideAirPrefix.Receipt (Cryptix.CertiAkita.WideBalance.db D) x b.ctx b.air o.shape o.pcs.root α
        β ∧
      ¬Cryptix.CertiAkita.WideBalance.first (p.items o.pcs.root) α.toModel ∧
        ¬Cryptix.CertiAkita.WideBalance.second (p.items o.pcs.root) α.toModel β.toModel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.Accurate

/--
info: def Cryptix.CertiAkita.WideBalance.comp.{u_1} : {W : Type u_1} →
  Cryptix.CertiAkita.WideAir.Public →
    (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.WideBalance.Packet) →
      Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiWHIR.Qrom.WhirComp Unit :=
fun {W} x input a => (input a).recorder x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.comp

/--
info: def Cryptix.CertiAkita.WideBalance.Error.{u_1} : {W : Type u_1} →
  Cryptix.CertiAkita.WideBalance.Policy →
    Cryptix.CertiAkita.WideAir.Public →
      (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.WideBalance.Packet) →
        (nv : ℕ) → Cryptix.CertiAkita.BlindedHop.Weighted.Outcome W nv → Prop :=
fun {W} p x input nv st =>
  have bytes := input (Cryptix.CertiFRI.Qrom.verSavedAdv st.1);
  ∃ out, bytes.run x st.2 = some out ∧ ¬Cryptix.CertiAkita.WideBalance.Accurate p st.2 x bytes out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.Error

/--
info: def Cryptix.CertiAkita.WideBalance.LeafValues : Cryptix.CertiAkita.WideAirPrefix.Trace → Prop :=
fun t =>
  have r := Array.extract t.gkr.2.2.1 0 4;
  have a := t.eval;
  ∃ (size : r.size = 4),
    ∃ n d,
      ∃ (hn : n.size = 2 ^ 4) (hd : d.size = 2 ^ 4),
        Cryptix.CertiAkita.WideSlotsMle.represents t.alpha t.beta a.zHi a.row a.shift n d ∧
          have z := Cryptix.CertiAkita.WideSlotsMle.point (Cryptix.CertiAkita.WideSlotsMle.asPoint r size);
          Cryptix.CertiAkita.WideSlotsMle.model (a.luNum, a.luDen) =
            (Cryptix.CertiWHIR.Multilinear.mleEval
                (fun i =>
                  Cryptix.CertiWHIR.Exec.Refines.arrayTableExt5 n hn i +
                    Cryptix.CertiAkita.WideSlotsMle.num t.alpha t.beta a.row i)
                z,
              Cryptix.CertiWHIR.Multilinear.mleEval
                (fun i =>
                  Cryptix.CertiWHIR.Exec.Refines.arrayTableExt5 d hd i +
                    Cryptix.CertiAkita.WideSlotsMle.den t.alpha t.beta a.row i)
                z)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.LeafValues

/--
info: structure Cryptix.CertiAkita.WideBalance.Decoded (H : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (b : Cryptix.CertiAkita.WideBalance.Packet)
  (o : Cryptix.CertiAkita.WideAir.Obligations) (t : Cryptix.CertiAkita.WideAirPrefix.Trace) : Prop
number of parameters: 5
fields:
  Cryptix.CertiAkita.WideBalance.Decoded.linked : Cryptix.CertiAkita.WideAirPrefix.Linked H x b.ctx b.air o.shape o.air
      t
  Cryptix.CertiAkita.WideBalance.Decoded.receipt : Cryptix.CertiAkita.WideAirPrefix.Receipt H x b.ctx b.air o.shape
      o.pcs.root t.alpha t.beta
  Cryptix.CertiAkita.WideBalance.Decoded.leaves : Cryptix.CertiAkita.WideBalance.LeafValues t
  Cryptix.CertiAkita.WideBalance.Decoded.publicSum : Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.rat =
      Cryptix.CertiAkita.WideBalance.rational
        (Cryptix.CertiAkita.WideAirPrefix.positive (Cryptix.CertiAkita.WideAir.entries x))
        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.alpha) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.beta)
constructor:
  Cryptix.CertiAkita.WideBalance.Decoded.mk {H : Cryptix.CertiWHIR.WhirHashOracle}
    {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.WideBalance.Packet}
    {o : Cryptix.CertiAkita.WideAir.Obligations} {t : Cryptix.CertiAkita.WideAirPrefix.Trace}
    (linked : Cryptix.CertiAkita.WideAirPrefix.Linked H x b.ctx b.air o.shape o.air t)
    (receipt : Cryptix.CertiAkita.WideAirPrefix.Receipt H x b.ctx b.air o.shape o.pcs.root t.alpha t.beta)
    (leaves : Cryptix.CertiAkita.WideBalance.LeafValues t)
    (publicSum :
      Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.rat =
        Cryptix.CertiAkita.WideBalance.rational
          (Cryptix.CertiAkita.WideAirPrefix.positive (Cryptix.CertiAkita.WideAir.entries x))
          (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.alpha) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.beta)) :
    Cryptix.CertiAkita.WideBalance.Decoded H x b o t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.Decoded

/--
info: def Cryptix.CertiAkita.WideBalance.Memory : Cryptix.CertiAkita.WideBalance.Policy →
  Cryptix.CertiAkita.WideAir.Public →
    Cryptix.CertiAkita.WideAir.Obligations → Cryptix.CertiAkita.WideAirPrefix.Trace → Prop :=
fun p x o t =>
  ∀ (xs : Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model)
    (trace : List Cryptix.CertiAkita.WideMemory.Row) (other : List Cryptix.CertiAkita.WideSupply.Triple)
    (rest : List Cryptix.CertiAkita.WideMemory.Item),
    List.Perm (p.items o.pcs.root)
        (xs ++ Cryptix.CertiAkita.WideAirPrefix.negative (Cryptix.CertiAkita.WideAir.entries x)) →
      Cryptix.CertiAkita.WideMemory.Layout trace Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize other rest
          (p.items o.pcs.root) →
        trace.length = 2 ^ (o.shape.logN - 2) →
          other.length ≤ 32 * trace.length →
            Cryptix.CertiAkita.WideBalance.rational xs (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.alpha)
                  (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.beta) =
                Cryptix.CertiFRI.P3.GoldilocksExt5.toModel t.rat →
              Cryptix.CertiAkita.WideMemory.Sound trace Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig.memSize
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.Memory

/--
info: def Cryptix.CertiAkita.WideBalance.Failure.{u_1} : {W : Type u_1} →
  Cryptix.CertiAkita.WideBalance.Policy →
    Cryptix.CertiAkita.WideAir.Public →
      (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.WideBalance.Packet) →
        Cryptix.CertiAkita.BlindedHop.Weighted.Outcome W 3 → Prop :=
fun {W} p x input st =>
  have b := input (Cryptix.CertiFRI.Qrom.verSavedAdv st.1);
  ∃ o,
    b.run x st.2 = some o ∧
      ¬∃ t,
          Cryptix.CertiAkita.WideBalance.Decoded (Cryptix.CertiAkita.WideBalance.db st.2) x b o t ∧
            Cryptix.CertiAkita.WideBalance.Memory p x o t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideBalance.Failure

/--
info: @Cryptix.CertiAkita.WideBalance.sign : ∀ {K : Type} [inst : Field K] (xs : Cryptix.CertiAkita.WideBalance.Bus K)
  (α β : K), Cryptix.CertiFRI.Stark.Model.lookupSum (-α) β xs = -Cryptix.CertiAkita.WideBalance.rational xs α β
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.sign

/--
info: @Cryptix.CertiAkita.WideBalance.detect : ∀ {K : Type} [inst : Field K] {xs : Cryptix.CertiAkita.WideBalance.Bus K}
  {α β : K},
  ¬Cryptix.CertiFRI.Stark.Model.Balanced xs →
    ¬Cryptix.CertiAkita.WideBalance.first xs α →
      ¬Cryptix.CertiAkita.WideBalance.second xs α β →
        (∀ it ∈ xs, α - Polynomial.eval β (Cryptix.CertiFRI.Stark.Model.fpPoly it.2) ≠ 0) ∧
          Cryptix.CertiAkita.WideBalance.rational xs α β ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.detect

/--
info: @Cryptix.CertiAkita.WideBalance.balanced : ∀ {K : Type} [inst : Field K] {xs : Cryptix.CertiAkita.WideBalance.Bus K}
  {α β : K},
  ¬Cryptix.CertiAkita.WideBalance.first xs α →
    ¬Cryptix.CertiAkita.WideBalance.second xs α β →
      ((∀ it ∈ xs, α - Polynomial.eval β (Cryptix.CertiFRI.Stark.Model.fpPoly it.2) ≠ 0) →
          Cryptix.CertiAkita.WideBalance.rational xs α β = 0) →
        Cryptix.CertiFRI.Stark.Model.Balanced xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.balanced

/--
info: @Cryptix.CertiAkita.WideBalance.first_fraction : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K]
  (xs : Cryptix.CertiAkita.WideBalance.Bus K),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.WideBalance.first xs)
    (↑(2 * List.length xs) / ↑(Fintype.card K))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.first_fraction

/--
info: @Cryptix.CertiAkita.WideBalance.second_fraction : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K]
  {xs : Cryptix.CertiAkita.WideBalance.Bus K} {width : ℕ},
  (∀ it ∈ xs, it.2.length ≤ width) →
    ∀ (α : K),
      Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.WideBalance.second xs α)
        (↑(2 * List.length xs * width) / ↑(Fintype.card K))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.second_fraction

/--
info: @Cryptix.CertiAkita.WideBalance.fraction_budget : ∀ {n : ℕ},
  n ≤ 2 ^ 40 → ↑n / ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model) ≤ Cryptix.CertiAkita.WideBalance.price
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.fraction_budget

/--
info: @Cryptix.CertiAkita.WideBalance.rates : ∀ {xs : Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.WideBalance.Fits xs →
    Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.WideBalance.first xs) Cryptix.CertiAkita.WideBalance.price ∧
      ∀ (α : Cryptix.CertiFRI.P3.Fp5Model),
        Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.WideBalance.second xs α)
          Cryptix.CertiAkita.WideBalance.price
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.rates

/--
info: @Cryptix.CertiAkita.WideBalance.sound : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {other : List Cryptix.CertiAkita.WideSupply.Triple} {rest all : List Cryptix.CertiAkita.WideMemory.Item}
  {α β : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.WideMemory.Layout trace size other rest all →
    trace.length ≤ 2 ^ 32 →
      other.length ≤ 32 * trace.length →
        size ≤ 2 ^ 24 →
          ¬Cryptix.CertiAkita.WideBalance.first all α →
            ¬Cryptix.CertiAkita.WideBalance.second all α β →
              ((∀ it ∈ all, α - Polynomial.eval β (Cryptix.CertiFRI.Stark.Model.fpPoly it.2) ≠ 0) →
                  Cryptix.CertiAkita.WideBalance.rational all α β = 0) →
                Cryptix.CertiAkita.WideMemory.Sound trace size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.sound

/--
info: @Cryptix.CertiAkita.WideBalance.miss_rate : ∀ {xs : Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.WideBalance.Fits xs →
    Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.WideBalance.miss xs) (1 / 2 ^ 277)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.miss_rate

/--
info: @Cryptix.CertiAkita.WideBalance.clean : ∀ {xs : Cryptix.CertiAkita.WideBalance.Bus Cryptix.CertiFRI.P3.Fp5Model}
  {y : Cryptix.CertiWHIR.Qrom.WhirQromY} {H : Cryptix.CertiWHIR.WhirHashOracle}
  {c t u : Cryptix.CertiFRI.P3.V7.V7Challenger} {α β : Cryptix.CertiFRI.P3.GoldilocksExt5},
  Cryptix.CertiWHIR.Qrom.XofStreamAligned H (Cryptix.CertiAkita.WideBalance.words y) (Cryptix.CertiWHIR.chFlushWith H c)
      0 →
    Cryptix.CertiWHIR.sampleChallengeExt5With H c = some (t, α) →
      Cryptix.CertiWHIR.sampleChallengeExt5With H t = some (u, β) →
        ¬Cryptix.CertiAkita.WideBalance.miss xs y →
          ¬Cryptix.CertiAkita.WideBalance.first xs α.toModel ∧
            ¬Cryptix.CertiAkita.WideBalance.second xs α.toModel β.toModel
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.clean

/--
info: Cryptix.CertiAkita.WideBalance.stable : ∀ (p : Cryptix.CertiAkita.WideBalance.Policy),
  Cryptix.CertiAkita.BlindedHop.Weighted.Stable (Cryptix.CertiAkita.WideBalance.mark p)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.stable

/--
info: Cryptix.CertiAkita.WideBalance.rate : ∀ (p : Cryptix.CertiAkita.WideBalance.Policy)
  (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (k : Cryptix.CertiWHIR.Qrom.WhirQromX),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.WideBalance.mark p D k) (1 / 2 ^ 277)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.rate

/--
info: Cryptix.CertiAkita.WideBalance.init_calls : ∀ (msg : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Cryptix.CertiAkita.WideBalance.initRecord msg) 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.init_calls

/--
info: Cryptix.CertiAkita.WideBalance.root_calls : ∀ (root st : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Cryptix.CertiAkita.WideBalance.rootRecord root st) 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.root_calls

/--
info: Cryptix.CertiAkita.WideBalance.calls : ∀ (s : Cryptix.CertiAkita.WideAir.Shape) (ctx : ByteArray)
  (root : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Cryptix.CertiAkita.WideBalance.record s ctx root) 3
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.calls

/--
info: @Cryptix.CertiAkita.WideBalance.init_run : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {H : Cryptix.CertiAkita.BlindedHop.Weighted.Answers} {msg : ByteArray} {f : Cryptix.CertiFRI.P3.Digest64 → ByteArray},
  Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D (Cryptix.CertiAkita.WideBalance.beginRecord msg f) →
    Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiAkita.WideBalance.beginRecord msg f) =
      (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D).hashBytes Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirAbsorb
        (f
          ((Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D).hashBytes
            Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirTranscriptInit msg))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.init_run

/--
info: Cryptix.CertiAkita.WideBalance.state_eq : ∀ (O : Cryptix.CertiWHIR.WhirHashOracle) (p : Cryptix.CertiWHIR.WhirParams)
  (bs : ByteArray),
  (Cryptix.CertiWHIR.Hop4Air.initAirChallengerWith O p bs).state =
    O.hashBytes Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirAbsorb
      (Cryptix.CertiAkita.WideBalance.headMsg
        (O.hashBytes Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirTranscriptInit (p.encodeSeedHeader ++ bs)))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.state_eq

/--
info: @Cryptix.CertiAkita.WideBalance.getState : ∀ {s : Cryptix.CertiAkita.WideAir.Shape} {ctx : ByteArray}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {H : Cryptix.CertiAkita.BlindedHop.Weighted.Answers},
  Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D
      (Cryptix.CertiAkita.WideBalance.initRecord (s.params.encodeSeedHeader ++ ctx)) →
    Cryptix.CertiFRI.Oracle.OracleComp.run H
        (Cryptix.CertiAkita.WideBalance.initRecord (s.params.encodeSeedHeader ++ ctx)) =
      Cryptix.CertiAkita.WideBalance.state D s ctx
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.getState

/--
info: @Cryptix.CertiAkita.WideBalance.root_stored : ∀ {root : Cryptix.CertiFRI.P3.Digest64}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {H : Cryptix.CertiAkita.BlindedHop.Weighted.Answers}
  {st : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D (Cryptix.CertiAkita.WideBalance.rootRecord root st) →
    ∃ y, D (Cryptix.CertiWHIR.Qrom.absorb1Key 1 st root) = some y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.root_stored

/--
info: @Cryptix.CertiAkita.WideBalance.stored : ∀ {s : Cryptix.CertiAkita.WideAir.Shape} {ctx : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {H : Cryptix.CertiAkita.BlindedHop.Weighted.Answers},
  Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D (Cryptix.CertiAkita.WideBalance.record s ctx root) →
    ∃ y, D (Cryptix.CertiWHIR.Qrom.absorb1Key 1 (Cryptix.CertiAkita.WideBalance.state D s ctx) root) = some y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.stored

/--
info: @Cryptix.CertiAkita.WideBalance.aligned : ∀ {s : Cryptix.CertiAkita.WideAir.Shape} {ctx : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {y : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D (Cryptix.CertiWHIR.Qrom.absorb1Key 1 (Cryptix.CertiAkita.WideBalance.state D s ctx) root) = some y →
      Cryptix.CertiWHIR.Qrom.XofStreamAligned (Cryptix.CertiAkita.WideBalance.db D)
        (Cryptix.CertiAkita.WideBalance.words y)
        (Cryptix.CertiWHIR.chFlushWith (Cryptix.CertiAkita.WideBalance.db D)
          ((Cryptix.CertiWHIR.Hop4Air.initAirChallengerWith (Cryptix.CertiAkita.WideBalance.db D) s.params
                ctx).observeDigest64
            root))
        0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.aligned

/--
info: @Cryptix.CertiAkita.WideBalance.good_draws : ∀ {s : Cryptix.CertiAkita.WideAir.Shape} {ctx air : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {H : Cryptix.CertiAkita.BlindedHop.Weighted.Answers} {x : Cryptix.CertiAkita.WideAir.Public}
  {α β : Cryptix.CertiFRI.P3.GoldilocksExt5} {p : Cryptix.CertiAkita.WideBalance.Policy},
  Cryptix.CertiAkita.WideAirPrefix.Receipt (Cryptix.CertiAkita.WideBalance.db D) x ctx air s root α β →
    Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D (Cryptix.CertiAkita.WideBalance.record s ctx root) →
      ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (Cryptix.CertiAkita.WideBalance.mark p) D →
        ¬Cryptix.CertiAkita.WideBalance.first (p.items root) α.toModel ∧
          ¬Cryptix.CertiAkita.WideBalance.second (p.items root) α.toModel β.toModel
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.good_draws

/--
info: Cryptix.CertiAkita.WideBalance.fits : ∀ (q : ℕ),
  q + 3 ≤ 2 ^ 64 →
    Cryptix.CertiAkita.WideBalance.charge (q + 3) + 2 * 3 / ↑(Fintype.card Cryptix.CertiWHIR.Qrom.WhirQromY) ≤
      Cryptix.CertiAkita.WideBalance.budget (q + 3)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.fits

/--
info: @Cryptix.CertiAkita.WideBalance.trouble_le : ∀ {W : Type u_1} [inst : Fintype W]
  (p : Cryptix.CertiAkita.WideBalance.Policy)
  (comp : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiWHIR.Qrom.WhirComp Unit)
  {advU :
    ℕ →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W) →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k))
  {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (q nv : ℕ),
  Cryptix.CertiFRI.Qrom.measProb
      (fun st => Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (Cryptix.CertiAkita.WideBalance.mark p) st.2)
      (Cryptix.CertiAkita.BlindedHop.Weighted.experiment comp hAdvU hψ q nv) ≤
    Cryptix.CertiAkita.WideBalance.charge (q + nv)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.trouble_le

/--
info: @Cryptix.CertiAkita.WideBalance.outcome_le : ∀ {W : Type u_1} [inst : Fintype W]
  (p : Cryptix.CertiAkita.WideBalance.Policy)
  (comp : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiWHIR.Qrom.WhirComp Unit)
  {advU :
    ℕ →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W) →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k))
  {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (q nv : ℕ)
  (E : Cryptix.CertiAkita.BlindedHop.Weighted.Outcome W nv → Prop) [inst_1 : DecidablePred E],
  (∀ (a : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (comp a) nv) →
    (∀ (st : Cryptix.CertiAkita.BlindedHop.Weighted.Outcome W nv),
        E st →
          Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (Cryptix.CertiAkita.WideBalance.mark p) st.2 ∨
            Cryptix.CertiAkita.BlindedHop.Weighted.Missing comp nv st) →
      Cryptix.CertiFRI.Qrom.measProb E (Cryptix.CertiAkita.BlindedHop.Weighted.experiment comp hAdvU hψ q nv) ≤
        Cryptix.CertiAkita.WideBalance.charge (q + nv) + 2 * ↑nv / ↑(Fintype.card Cryptix.CertiWHIR.Qrom.WhirQromY)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.outcome_le

/--
info: Cryptix.CertiAkita.WideBalance.Packet.bound : ∀ (b : Cryptix.CertiAkita.WideBalance.Packet)
  (x : Cryptix.CertiAkita.WideAir.Public), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (b.recorder x) 3
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.Packet.bound

/--
info: @Cryptix.CertiAkita.WideBalance.Packet.addresses : ∀ {b : Cryptix.CertiAkita.WideBalance.Packet}
  {x : Cryptix.CertiAkita.WideAir.Public} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {o : Cryptix.CertiAkita.WideAir.Obligations},
  b.run x D = some o → b.recorder x = Cryptix.CertiAkita.WideBalance.record o.shape b.ctx o.pcs.root
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.Packet.addresses

/--
info: @Cryptix.CertiAkita.WideBalance.accurate : ∀ {b : Cryptix.CertiAkita.WideBalance.Packet}
  {x : Cryptix.CertiAkita.WideAir.Public} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {o : Cryptix.CertiAkita.WideAir.Obligations} {p : Cryptix.CertiAkita.WideBalance.Policy}
  {H : Cryptix.CertiAkita.BlindedHop.Weighted.Answers},
  b.run x D = some o →
    Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D (b.recorder x) →
      ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (Cryptix.CertiAkita.WideBalance.mark p) D →
        Cryptix.CertiAkita.WideBalance.Accurate p D x b o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.accurate

/--
info: @Cryptix.CertiAkita.WideBalance.Accurate.memory : ∀ {b : Cryptix.CertiAkita.WideBalance.Packet}
  {x : Cryptix.CertiAkita.WideAir.Public} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {o : Cryptix.CertiAkita.WideAir.Obligations} {p : Cryptix.CertiAkita.WideBalance.Policy},
  Cryptix.CertiAkita.WideBalance.Accurate p D x b o →
    ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ} {other : List Cryptix.CertiAkita.WideSupply.Triple}
      {rest : List Cryptix.CertiAkita.WideMemory.Item},
      Cryptix.CertiAkita.WideMemory.Layout trace size other rest (p.items o.pcs.root) →
        trace.length ≤ 2 ^ 32 →
          other.length ≤ 32 * trace.length →
            size ≤ 2 ^ 24 →
              (∀ (α β : Cryptix.CertiFRI.P3.GoldilocksExt5),
                  Cryptix.CertiAkita.WideAirPrefix.Receipt (Cryptix.CertiAkita.WideBalance.db D) x b.ctx b.air o.shape
                      o.pcs.root α β →
                    Cryptix.CertiAkita.WideBalance.rational (p.items o.pcs.root) α.toModel β.toModel = 0) →
                Cryptix.CertiAkita.WideMemory.Sound trace size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.Accurate.memory

/--
info: @Cryptix.CertiAkita.WideBalance.split_error : ∀ {W : Type u_1} (p : Cryptix.CertiAkita.WideBalance.Policy)
  (x : Cryptix.CertiAkita.WideAir.Public)
  (input : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.WideBalance.Packet) (nv : ℕ)
  (st : Cryptix.CertiAkita.BlindedHop.Weighted.Outcome W nv),
  Cryptix.CertiAkita.WideBalance.Error p x input nv st →
    Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (Cryptix.CertiAkita.WideBalance.mark p) st.2 ∨
      Cryptix.CertiAkita.BlindedHop.Weighted.Missing (Cryptix.CertiAkita.WideBalance.comp x input) nv st
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.split_error

/--
info: @Cryptix.CertiAkita.WideBalance.error_bound : ∀ {W : Type u_1} (p : Cryptix.CertiAkita.WideBalance.Policy)
  (x : Cryptix.CertiAkita.WideAir.Public)
  (input : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.WideBalance.Packet) [inst : Fintype W]
  {advU :
    ℕ →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W) →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k))
  {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (q nv : ℕ),
  3 ≤ nv →
    Cryptix.CertiFRI.Qrom.measProb (Cryptix.CertiAkita.WideBalance.Error p x input nv)
        (Cryptix.CertiAkita.BlindedHop.Weighted.experiment (Cryptix.CertiAkita.WideBalance.comp x input) hAdvU hψ q
          nv) ≤
      Cryptix.CertiAkita.WideBalance.charge (q + nv) + 2 * ↑nv / ↑(Fintype.card Cryptix.CertiWHIR.Qrom.WhirQromY)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.error_bound

/--
info: @Cryptix.CertiAkita.WideBalance.prefix_bound : ∀ {W : Type u_1} (p : Cryptix.CertiAkita.WideBalance.Policy)
  (x : Cryptix.CertiAkita.WideAir.Public)
  (input : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.WideBalance.Packet) [inst : Fintype W]
  {advU :
    ℕ →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W) →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k))
  {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (q : ℕ),
  q + 3 ≤ 2 ^ 64 →
    Cryptix.CertiFRI.Qrom.measProb (Cryptix.CertiAkita.WideBalance.Error p x input 3)
        (Cryptix.CertiAkita.BlindedHop.Weighted.experiment (Cryptix.CertiAkita.WideBalance.comp x input) hAdvU hψ q 3) ≤
      Cryptix.CertiAkita.WideBalance.budget (q + 3)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.prefix_bound

/--
info: @Cryptix.CertiAkita.WideBalance.decode : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.WideBalance.Packet}
  {o : Cryptix.CertiAkita.WideAir.Obligations},
  Cryptix.CertiAkita.WideAir.prepareWith H x b.ctx b.pcs b.air = some o →
    ∃ t, Cryptix.CertiAkita.WideBalance.Decoded H x b o t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.decode

/--
info: Cryptix.CertiAkita.WideBalance.height : ∀ (s : Cryptix.CertiAkita.WideAir.Shape), 2 ^ (s.logN - 2) ≤ 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.height

/--
info: @Cryptix.CertiAkita.WideBalance.consequence : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {p : Cryptix.CertiAkita.WideBalance.Policy} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.WideBalance.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.WideAirPrefix.Trace},
  Cryptix.CertiAkita.WideBalance.Accurate p D x b o →
    Cryptix.CertiAkita.WideBalance.Decoded (Cryptix.CertiAkita.WideBalance.db D) x b o t →
      Cryptix.CertiAkita.WideBalance.Memory p x o t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.consequence

/--
info: @Cryptix.CertiAkita.WideBalance.failure_cases : ∀ {W : Type u_1} (p : Cryptix.CertiAkita.WideBalance.Policy)
  (x : Cryptix.CertiAkita.WideAir.Public)
  (input : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.WideBalance.Packet)
  (st : Cryptix.CertiAkita.BlindedHop.Weighted.Outcome W 3),
  Cryptix.CertiAkita.WideBalance.Failure p x input st → Cryptix.CertiAkita.WideBalance.Error p x input 3 st
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.failure_cases

/--
info: @Cryptix.CertiAkita.WideBalance.memory_bound : ∀ {W : Type u_1} (p : Cryptix.CertiAkita.WideBalance.Policy)
  (x : Cryptix.CertiAkita.WideAir.Public)
  (input : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.WideBalance.Packet) [inst : Fintype W]
  {advU :
    ℕ →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W) →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (unitary : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k))
  {ψ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (init : Cryptix.CertiFRI.Qrom.IsUnitState ψ) (q : ℕ),
  q + 3 ≤ 2 ^ 64 →
    Cryptix.CertiFRI.Qrom.measProb (Cryptix.CertiAkita.WideBalance.Failure p x input)
        (Cryptix.CertiAkita.BlindedHop.Weighted.experiment (Cryptix.CertiAkita.WideBalance.comp x input) unitary init q
          3) ≤
      Cryptix.CertiAkita.WideBalance.budget (q + 3)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideBalance.memory_bound

/--
info: 'Cryptix.CertiAkita.WideBalance.sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.sign

/--
info: 'Cryptix.CertiAkita.WideBalance.detect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.detect

/--
info: 'Cryptix.CertiAkita.WideBalance.balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.balanced

/--
info: 'Cryptix.CertiAkita.WideBalance.first_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.first_fraction

/--
info: 'Cryptix.CertiAkita.WideBalance.second_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.second_fraction

/--
info: 'Cryptix.CertiAkita.WideBalance.fraction_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.fraction_budget

/--
info: 'Cryptix.CertiAkita.WideBalance.rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.rates

/--
info: 'Cryptix.CertiAkita.WideBalance.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.sound

/--
info: 'Cryptix.CertiAkita.WideBalance.miss_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.miss_rate

/--
info: 'Cryptix.CertiAkita.WideBalance.clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.clean

/--
info: 'Cryptix.CertiAkita.WideBalance.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.stable

/--
info: 'Cryptix.CertiAkita.WideBalance.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.rate

/--
info: 'Cryptix.CertiAkita.WideBalance.init_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.init_calls

/--
info: 'Cryptix.CertiAkita.WideBalance.root_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.root_calls

/--
info: 'Cryptix.CertiAkita.WideBalance.calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.calls

/--
info: 'Cryptix.CertiAkita.WideBalance.init_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.init_run

/--
info: 'Cryptix.CertiAkita.WideBalance.state_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.state_eq

/--
info: 'Cryptix.CertiAkita.WideBalance.getState' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.getState

/--
info: 'Cryptix.CertiAkita.WideBalance.root_stored' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.root_stored

/--
info: 'Cryptix.CertiAkita.WideBalance.stored' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.stored

/--
info: 'Cryptix.CertiAkita.WideBalance.aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.aligned

/--
info: 'Cryptix.CertiAkita.WideBalance.good_draws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.good_draws

/--
info: 'Cryptix.CertiAkita.WideBalance.fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.fits

/--
info: 'Cryptix.CertiAkita.WideBalance.trouble_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.trouble_le

/--
info: 'Cryptix.CertiAkita.WideBalance.outcome_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.outcome_le

/--
info: 'Cryptix.CertiAkita.WideBalance.Packet.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.Packet.bound

/--
info: 'Cryptix.CertiAkita.WideBalance.Packet.addresses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.Packet.addresses

/--
info: 'Cryptix.CertiAkita.WideBalance.accurate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.accurate

/--
info: 'Cryptix.CertiAkita.WideBalance.Accurate.memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.Accurate.memory

/--
info: 'Cryptix.CertiAkita.WideBalance.split_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.split_error

/--
info: 'Cryptix.CertiAkita.WideBalance.error_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.error_bound

/--
info: 'Cryptix.CertiAkita.WideBalance.prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.prefix_bound

/--
info: 'Cryptix.CertiAkita.WideBalance.decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.decode

/--
info: 'Cryptix.CertiAkita.WideBalance.height' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.height

/--
info: 'Cryptix.CertiAkita.WideBalance.consequence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.consequence

/--
info: 'Cryptix.CertiAkita.WideBalance.failure_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.failure_cases

/--
info: 'Cryptix.CertiAkita.WideBalance.memory_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideBalance.memory_bound
