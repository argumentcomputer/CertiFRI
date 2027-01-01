import CryptixProofs.CertiAkita.WideResult

/-! Executable wide verifier gates, PCS frame and opening obligation. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.WideAir.deltaSlot : ℕ :=
5 + 6 + 8 + 2 + 10 + 2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.deltaSlot

/--
info: def Cryptix.CertiAkita.WideAir.residuals : {F : Type} →
  [Cryptix.CertiFRI.FieldOps F] →
    F → F → F → Array F → Cryptix.CertiWHIR.Ext5Air.MacroRow F → Cryptix.CertiWHIR.Blake2b512Air.ShiftIn F → List F :=
fun {F} [Cryptix.CertiFRI.FieldOps F] inv32 inv2 inv256 point w prev =>
  Cryptix.CertiWHIR.Blake2b512Air.coreBlake2bAirResiduals inv32 point w prev ++ [0] ++
                  Cryptix.CertiWHIR.Hop4Air.cpuAluResiduals w ++
                (Cryptix.CertiWHIR.Hop4Air.cpuMemExtResiduals w).set Cryptix.CertiAkita.WideAir.deltaSlot 0 ++
              Cryptix.CertiWHIR.Hop4Air.cpuIoResiduals w ++
            Cryptix.CertiWHIR.Hop4Air.sRomResiduals w ++
          [0, 0] ++
        Cryptix.CertiWHIR.Hop4Air.dMerkleResiduals w ++
      Cryptix.CertiWHIR.Hop4Air.dPackResiduals inv2 inv256 w ++
    Cryptix.CertiWHIR.Hop4Air.dChainResiduals w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.residuals

/--
info: def Cryptix.CertiAkita.WideAir.evalAir : Array Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
    Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiAkita.WideAir.E →
      Cryptix.CertiAkita.WideAir.E → Cryptix.CertiAkita.WideAir.E :=
fun point w prev zeta =>
  Cryptix.CertiWHIR.Ext5Air.foldResiduals zeta
    (Cryptix.CertiAkita.WideAir.residuals Cryptix.CertiWHIR.Blake2b512Air.inv2_32Ext5
      Cryptix.CertiWHIR.Blake2b512Air.inv2Ext5 Cryptix.CertiWHIR.Blake2b512Air.inv256Ext5 point w prev)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.evalAir

/--
info: def Cryptix.CertiAkita.WideAir.address : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E :=
fun w =>
  (w 0 0 - (w 0 1 + Cryptix.CertiWHIR.Ext5Air.ext5OfNat 256 * w 0 2)) *
    Cryptix.CertiWHIR.Ext5Air.ext5OfNat 18446462594437939201
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.address

/--
info: def Cryptix.CertiAkita.WideAir.upper : Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E →
    Cryptix.CertiAkita.WideAir.E → Cryptix.CertiAkita.WideAir.E → Cryptix.CertiAkita.WideAir.E :=
fun x b₀ b₁ b₂ =>
  (x - (b₀ + Cryptix.CertiWHIR.Ext5Air.ext5OfNat 256 * b₁ + Cryptix.CertiWHIR.Ext5Air.ext5OfNat 65536 * b₂)) *
    Cryptix.CertiWHIR.Ext5Air.ext5OfNat 18446742969902956801
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.upper

/--
info: def Cryptix.CertiAkita.WideAir.step : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E :=
fun w => Cryptix.CertiAkita.WideAir.upper (w 1 0) (w 1 12) (w 1 13) (w 1 14)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.step

/--
info: def Cryptix.CertiAkita.WideAir.delta : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E :=
fun w => Cryptix.CertiAkita.WideAir.upper (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.delta

/--
info: def Cryptix.CertiAkita.WideAir.finalTime : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E :=
fun w => Cryptix.CertiAkita.WideAir.upper (w 0 3) (w 0 4) (w 0 5) (w 0 6)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.finalTime

/--
info: def Cryptix.CertiAkita.WideAir.cpu : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E :=
fun w =>
  Cryptix.CertiWHIR.Hop4Air.selCpuAlu w + Cryptix.CertiWHIR.Hop4Air.selCpuMemExt w +
    Cryptix.CertiWHIR.Hop4Air.selCpuIo w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.cpu

/--
info: def Cryptix.CertiAkita.WideAir.enabled : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E :=
fun w => w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.enabled

/--
info: def Cryptix.CertiAkita.WideAir.correction : Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E →
    Cryptix.CertiAkita.WideAir.E →
      Cryptix.CertiAkita.WideAir.E → Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E :=
fun α β gate high =>
  (gate, gate * (α - Cryptix.CertiWHIR.Ext5Air.busFingerprint β Cryptix.CertiWHIR.Ext5Air.tagXor [high, 0, high] - 1))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.correction

/--
info: def Cryptix.CertiAkita.WideAir.addPair : Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E →
    Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E :=
fun a b => (a.1 + b.1, a.2 + b.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.addPair

/--
info: def Cryptix.CertiAkita.WideAir.scale : Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E →
    Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E :=
fun s x => (s * x.1, s * x.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.scale

/--
info: def Cryptix.CertiAkita.WideAir.slot14 : Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E →
    Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
      Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E :=
fun α β w =>
  Cryptix.CertiAkita.WideAir.addPair
    (Cryptix.CertiAkita.WideAir.correction α β
      (Cryptix.CertiWHIR.Hop4Air.selCpuMemExt w * Cryptix.CertiAkita.WideAir.enabled w)
      (Cryptix.CertiAkita.WideAir.delta w))
    (Cryptix.CertiAkita.WideAir.correction α β (Cryptix.CertiWHIR.Hop4Air.selMem w)
      (Cryptix.CertiAkita.WideAir.address w))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.slot14

/--
info: def Cryptix.CertiAkita.WideAir.slot15 : Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E →
    Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
      Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E :=
fun α β w =>
  Cryptix.CertiAkita.WideAir.addPair
    (Cryptix.CertiAkita.WideAir.correction α β (Cryptix.CertiAkita.WideAir.cpu w) (Cryptix.CertiAkita.WideAir.step w))
    (Cryptix.CertiAkita.WideAir.correction α β (Cryptix.CertiWHIR.Hop4Air.selMem w)
      (Cryptix.CertiAkita.WideAir.finalTime w))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.slot15

/--
info: def Cryptix.CertiAkita.WideAir.foldedCorrection : Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E →
    Cryptix.CertiAkita.WideAir.E →
      Cryptix.CertiAkita.WideAir.E →
        Cryptix.CertiAkita.WideAir.E →
          Cryptix.CertiAkita.WideAir.E →
            Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
              Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E :=
fun α β r₀ r₁ r₂ r₃ w =>
  have both := r₁ * r₂ * r₃;
  Cryptix.CertiAkita.WideAir.addPair
    (Cryptix.CertiAkita.WideAir.scale ((1 - r₀) * both) (Cryptix.CertiAkita.WideAir.slot14 α β w))
    (Cryptix.CertiAkita.WideAir.scale (r₀ * both) (Cryptix.CertiAkita.WideAir.slot15 α β w))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.foldedCorrection

/--
info: def Cryptix.CertiAkita.WideAir.evalLeaves : Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E →
    Array Cryptix.CertiAkita.WideAir.E →
      Array Cryptix.CertiAkita.WideAir.E →
        Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
          Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiAkita.WideAir.E →
            Option (Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E) :=
fun α β point r w prev =>
  if h : r.size = 4 then do
    let old ← Cryptix.CertiWHIR.Hop4Air.evalCore16LogupLeaves α β point r w prev
    pure
        (Cryptix.CertiAkita.WideAir.addPair old (Cryptix.CertiAkita.WideAir.foldedCorrection α β r[0] r[1] r[2] r[3] w))
  else failure
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.evalLeaves

/--
info: structure Cryptix.CertiAkita.WideAir.Public : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.WideAir.Public.key : Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.WideAir.Public.claim : Cryptix.CertiFRI.P3.Digest64
constructor:
  Cryptix.CertiAkita.WideAir.Public.mk (key claim : Cryptix.CertiFRI.P3.Digest64) : Cryptix.CertiAkita.WideAir.Public
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.Public

/--
info: structure Cryptix.CertiAkita.WideAir.Shape : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.WideAir.Shape.tier : Cryptix.CertiWHIR.Hop4Air.Hop3Tier
  Cryptix.CertiAkita.WideAir.Shape.macros : ℕ
  Cryptix.CertiAkita.WideAir.Shape.steps : ℕ
  Cryptix.CertiAkita.WideAir.Shape.scalarWords : ℕ
  Cryptix.CertiAkita.WideAir.Shape.extensionWords : ℕ
constructor:
  Cryptix.CertiAkita.WideAir.Shape.mk (tier : Cryptix.CertiWHIR.Hop4Air.Hop3Tier)
    (macros steps scalarWords extensionWords : ℕ) : Cryptix.CertiAkita.WideAir.Shape
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.Shape

/--
info: def Cryptix.CertiAkita.WideAir.Shape.params : Cryptix.CertiAkita.WideAir.Shape → Cryptix.CertiWHIR.WhirParams :=
fun s => Cryptix.CertiWHIR.Hop4Air.hop3TierParams s.tier
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.Shape.params

/--
info: def Cryptix.CertiAkita.WideAir.Shape.logN : Cryptix.CertiAkita.WideAir.Shape → ℕ :=
fun s => s.params.logNumRows
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.Shape.logN

/--
info: def Cryptix.CertiAkita.WideAir.Shape.words : Cryptix.CertiAkita.WideAir.Shape → ℕ :=
fun s => (s.macros + 4096) * 40
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.Shape.words

/--
info: def Cryptix.CertiAkita.WideAir.Shape.nv? : Cryptix.CertiAkita.WideAir.Shape → Option ℕ :=
fun s => List.find? (fun n => decide (s.words ≤ 2 ^ n)) [24, 26, 28, 30]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.Shape.nv?

/--
info: def Cryptix.CertiAkita.WideAir.Shape.valid : Cryptix.CertiAkita.WideAir.Shape → Bool :=
fun s =>
  have rows := (s.macros + 4096) * 4;
  decide (0 < s.steps) && decide (s.steps ≤ s.macros) && decide (s.scalarWords + s.extensionWords ≤ s.steps) &&
        decide (2 ^ (s.logN - 1) < rows) &&
      decide (rows ≤ 2 ^ s.logN) &&
    s.nv?.isSome
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.Shape.valid

/--
info: def Cryptix.CertiAkita.WideAir.context : Cryptix.CertiAkita.WideAir.Public →
  Cryptix.CertiAkita.WideAir.Shape → ByteArray :=
fun x s =>
  have p := Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig;
  have bs := "ix/akita/wide/v1".toUTF8 ++ x.key.toBytes ++ x.claim.toBytes ++ p.progRomDigest64.toBytes;
  List.foldl (fun acc n => Cryptix.CertiFRI.P3.V7.pushU64LE acc n.toUInt64) bs
    [p.romLen, p.memSize, s.logN, s.macros, s.steps, s.scalarWords, s.extensionWords]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.context

/--
info: def Cryptix.CertiAkita.WideAir.layout? : ByteArray → Option Cryptix.CertiAkita.WideAir.Shape :=
fun ctx => do
  guard ((ctx.size == 264) = true)
  have word : ℕ → ℕ := fun i => (Cryptix.CertiWHIR.TwoCursor.getU64LE ctx (208 + 8 * i)).toNat
  have __do_jp : Cryptix.CertiWHIR.Hop4Air.Hop3Tier → Option Cryptix.CertiAkita.WideAir.Shape := fun tier =>
    have s := { tier := tier, macros := word 3, steps := word 4, scalarWords := word 5, extensionWords := word 6 };
    pure s
  match word 2 with
    | 24 => do
      let tier ← some Cryptix.CertiWHIR.Hop4Air.Hop3Tier.s1
      __do_jp tier
    | 26 => do
      let tier ← some Cryptix.CertiWHIR.Hop4Air.Hop3Tier.s5
      __do_jp tier
    | 27 => do
      let tier ← some Cryptix.CertiWHIR.Hop4Air.Hop3Tier.s8
      __do_jp tier
    | x => do
      let tier ← none
      __do_jp tier
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.layout?

/--
info: def Cryptix.CertiAkita.WideAir.shape? : Cryptix.CertiAkita.WideAir.Public →
  ByteArray → Option Cryptix.CertiAkita.WideAir.Shape :=
fun x ctx =>
  Option.filter (fun s => s.valid && decide (Cryptix.CertiAkita.WideAir.context x s = ctx))
    (Cryptix.CertiAkita.WideAir.layout? ctx)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.shape?

/--
info: def Cryptix.CertiAkita.WideAir.entries : Cryptix.CertiAkita.WideAir.Public →
  Array Cryptix.CertiWHIR.Hop4Air.SignedPubEntry :=
fun x => Cryptix.CertiWHIR.Hop3Air.hop3SignedPubEntries Cryptix.CertiWHIR.Hop3Air.hop3Cdhz25ProdConfig x.key x.claim
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.entries

/--
info: def Cryptix.CertiAkita.WideAir.replay : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAir.Public →
    Cryptix.CertiAkita.WideAir.Shape → ByteArray → Option Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult :=
fun H x s air =>
  Cryptix.CertiWHIR.Hop4Air.verifyAirSectionTransparentWithSpec H Cryptix.CertiAkita.WideAir.evalAir
    Cryptix.CertiAkita.WideAir.evalLeaves s.params (Cryptix.CertiAkita.WideAir.context x s)
    (Cryptix.CertiAkita.WideAir.entries x) air
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.replay

/--
info: def Cryptix.CertiAkita.WideAir.bound : Cryptix.CertiAkita.WideAir.Shape →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → Bool :=
fun s root o => decide (o.root0 = root ∧ o.zWhir.size = s.logN ∧ o.targets.size = 20)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.bound

/--
info: def Cryptix.CertiAkita.WideAir.requestWith : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAir.Public →
    ByteArray → Cryptix.CertiFRI.P3.Digest64 → ByteArray → Option Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult :=
fun H x ctx root air => do
  let s ← Cryptix.CertiAkita.WideAir.shape? x ctx
  Option.filter (Cryptix.CertiAkita.WideAir.bound s root) (Cryptix.CertiAkita.WideAir.replay H x s air)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.requestWith

/--
info: def Cryptix.CertiAkita.WideAir.encode : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → ByteArray :=
fun o => Array.foldl Cryptix.CertiFRI.P3.GoldilocksExt5.pushBytes ByteArray.empty (o.zWhir ++ o.targets)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.encode

/--
info: structure Cryptix.CertiAkita.WideAir.Frame : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.WideAir.Frame.nv : ℕ
  Cryptix.CertiAkita.WideAir.Frame.root : Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.WideAir.Frame.group : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.WideAir.Frame.value : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.WideAir.Frame.proof : ByteArray
constructor:
  Cryptix.CertiAkita.WideAir.Frame.mk (nv : ℕ) (root : Cryptix.CertiFRI.P3.Digest64)
    (group : Array Cryptix.CertiAkita.Fp128.F) (value : Cryptix.CertiAkita.Fp128.F) (proof : ByteArray) :
    Cryptix.CertiAkita.WideAir.Frame
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.Frame

/--
info: def Cryptix.CertiAkita.WideAir.hashParts : String → List ByteArray → Cryptix.CertiFRI.P3.Digest64 :=
fun personal parts =>
  Cryptix.CertiFRI.P3.Blake2b.hashWithPersonal personal.toUTF8
    (List.foldl (fun acc p => Cryptix.CertiFRI.P3.V7.pushU64LE acc p.size.toUInt64 ++ p) ByteArray.empty parts)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.hashParts

/--
info: def Cryptix.CertiAkita.WideAir.groupRoot : ByteArray → ByteArray → Cryptix.CertiFRI.P3.Digest64 :=
fun ctx prefixBytes => Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.Root.v1" [ctx, prefixBytes]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.groupRoot

/--
info: def Cryptix.CertiAkita.WideAir.Frame.session : Cryptix.CertiAkita.WideAir.Frame → Cryptix.CertiFRI.P3.Digest64 :=
fun p => Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.Open.v1" [p.root.toBytes]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.Frame.session

/--
info: def Cryptix.CertiAkita.WideAir.draw? : Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → Option Cryptix.CertiAkita.Fp128.F :=
fun root axis fuel =>
  (do
      let __s ←
        forIn [:fuel] (none, ()) fun i __s =>
            have d :=
              Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.Draw.v1"
                [root.toBytes, Cryptix.CertiAkita.Fp128.le 4 axis, Cryptix.CertiAkita.Fp128.le 4 i];
            match Cryptix.CertiAkita.Fp128.readScalar? d.toBytes 0 with
            | some x => pure (ForInStep.done (some (some x), ()))
            | x => pure (ForInStep.yield (none, ()))
      have __r : Option (Option Cryptix.CertiAkita.Fp128.F) × Unit := __s
      match __r.1 with
        | some r => pure r
        | none => pure none).run
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.draw?

/--
info: def Cryptix.CertiAkita.WideAir.Frame.point? : Cryptix.CertiAkita.WideAir.Frame →
  Option (Array Cryptix.CertiAkita.Fp128.F) :=
fun p =>
  have xs := #[];
  do
  let __s ←
    forIn [:p.nv] xs fun i __s =>
        have xs := __s;
        do
        let x ← Cryptix.CertiAkita.WideAir.draw? p.root i (2 ^ 32)
        have xs : Array Cryptix.CertiAkita.Fp128.F := xs.push x
        pure (ForInStep.yield xs)
  have xs : Array Cryptix.CertiAkita.Fp128.F := __s
  pure xs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.Frame.point?

/--
info: def Cryptix.CertiAkita.WideAir.header : Cryptix.CertiAkita.WideAir.Shape → ℕ → ByteArray → ByteArray :=
fun s n profile => "IxAkPCS1".toUTF8.push n.toUInt8 ++ Cryptix.CertiAkita.Fp128.le 8 s.words ++ profile
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.header

/--
info: def Cryptix.CertiAkita.WideAir.readFrame? : Cryptix.CertiAkita.WideAir.Shape →
  ByteArray → ByteArray → Option Cryptix.CertiAkita.WideAir.Frame :=
fun s ctx bs => do
  let nv ← s.nv?
  let profile ← Cryptix.CertiAkita.WideAir.profile? nv
  guard ((decide (bs.size > 576) && decide (bs.size ≤ 2 ^ 20)) = true)
  guard (decide (bs.extract 0 300 = Cryptix.CertiAkita.WideAir.header s nv profile) = true)
  guard (decide (bs.extract 572 576 = Cryptix.CertiAkita.Fp128.le 4 (bs.size - 576)) = true)
  have group : Array Cryptix.CertiAkita.Fp128.F := #[]
  let __s ←
    forIn [:16] group fun i __s =>
        have group := __s;
        do
        let x ← Cryptix.CertiAkita.Fp128.readScalar? bs (300 + 16 * i)
        have group : Array Cryptix.CertiAkita.Fp128.F := group.push x
        pure (ForInStep.yield group)
  have group : Array Cryptix.CertiAkita.Fp128.F := __s
  let value ← Cryptix.CertiAkita.Fp128.readScalar? bs 556
  pure
      { nv := nv, root := Cryptix.CertiAkita.WideAir.groupRoot ctx (bs.extract 0 556), group := group, value := value,
        proof := bs.extract 576 bs.size }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.readFrame?

/--
info: structure Cryptix.CertiAkita.WideAir.Obligations : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.WideAir.Obligations.shape : Cryptix.CertiAkita.WideAir.Shape
  Cryptix.CertiAkita.WideAir.Obligations.pcs : Cryptix.CertiAkita.WideAir.Frame
  Cryptix.CertiAkita.WideAir.Obligations.air : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult
constructor:
  Cryptix.CertiAkita.WideAir.Obligations.mk (shape : Cryptix.CertiAkita.WideAir.Shape)
    (pcs : Cryptix.CertiAkita.WideAir.Frame) (air : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) :
    Cryptix.CertiAkita.WideAir.Obligations
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.Obligations

/--
info: def Cryptix.CertiAkita.WideAir.prepareWith : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAir.Public →
    ByteArray → ByteArray → ByteArray → Option Cryptix.CertiAkita.WideAir.Obligations :=
fun H x ctx pcs air => do
  let s ← Cryptix.CertiAkita.WideAir.shape? x ctx
  let p ← Cryptix.CertiAkita.WideAir.readFrame? s ctx pcs
  let a ← Option.filter (Cryptix.CertiAkita.WideAir.bound s p.root) (Cryptix.CertiAkita.WideAir.replay H x s air)
  pure { shape := s, pcs := p, air := a }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideAir.prepareWith

/--
info: @Cryptix.CertiAkita.WideAir.shape_valid : ∀ {x : Cryptix.CertiAkita.WideAir.Public} {ctx : ByteArray}
  {s : Cryptix.CertiAkita.WideAir.Shape},
  Cryptix.CertiAkita.WideAir.shape? x ctx = some s → s.valid = true ∧ Cryptix.CertiAkita.WideAir.context x s = ctx
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAir.shape_valid

/--
info: Cryptix.CertiAkita.WideAir.request_iff : ∀ (H : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (ctx : ByteArray) (root : Cryptix.CertiFRI.P3.Digest64) (air : ByteArray)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult),
  Cryptix.CertiAkita.WideAir.requestWith H x ctx root air = some o ↔
    ∃ s,
      Cryptix.CertiAkita.WideAir.shape? x ctx = some s ∧
        Cryptix.CertiAkita.WideAir.replay H x s air = some o ∧
          o.root0 = root ∧ o.zWhir.size = s.logN ∧ o.targets.size = 20
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAir.request_iff

/--
info: Cryptix.CertiAkita.WideAir.prepare_iff : ∀ (H : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (ctx pcs air : ByteArray) (s : Cryptix.CertiAkita.WideAir.Shape)
  (p : Cryptix.CertiAkita.WideAir.Frame) (a : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult),
  Cryptix.CertiAkita.WideAir.prepareWith H x ctx pcs air = some { shape := s, pcs := p, air := a } ↔
    Cryptix.CertiAkita.WideAir.shape? x ctx = some s ∧
      Cryptix.CertiAkita.WideAir.readFrame? s ctx pcs = some p ∧
        Cryptix.CertiAkita.WideAir.replay H x s air = some a ∧
          a.root0 = p.root ∧ a.zWhir.size = s.logN ∧ a.targets.size = 20
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAir.prepare_iff

/--
info: @Cryptix.CertiAkita.WideAir.prepared : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {ctx pcs air : ByteArray} {o : Cryptix.CertiAkita.WideAir.Obligations},
  Cryptix.CertiAkita.WideAir.prepareWith H x ctx pcs air = some o →
    o.shape.valid = true ∧
      Cryptix.CertiAkita.WideAir.context x o.shape = ctx ∧
        Cryptix.CertiAkita.WideAir.readFrame? o.shape ctx pcs = some o.pcs ∧
          Cryptix.CertiAkita.WideAir.requestWith H x ctx o.pcs.root air = some o.air
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideAir.prepared

/--
info: 'Cryptix.CertiAkita.WideAir.shape_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAir.shape_valid

/--
info: 'Cryptix.CertiAkita.WideAir.request_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAir.request_iff

/--
info: 'Cryptix.CertiAkita.WideAir.prepare_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAir.prepare_iff

/--
info: 'Cryptix.CertiAkita.WideAir.prepared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideAir.prepared
