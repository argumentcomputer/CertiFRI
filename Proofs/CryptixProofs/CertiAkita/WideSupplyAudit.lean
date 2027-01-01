import CryptixProofs.CertiAkita.WideSupplySlots
import CryptixProofs.CertiAkita.WideSupplyMemory

/-! XOR supply and selector coefficients for the new byte slots. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.WideSupply.Row : Type :=
Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiFRI.P3.Goldilocks
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.Row

/--
info: @[reducible] def Cryptix.CertiAkita.WideSupply.Triple : Type :=
Cryptix.CertiFRI.P3.Goldilocks × Cryptix.CertiFRI.P3.Goldilocks × Cryptix.CertiFRI.P3.Goldilocks
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.Triple

/--
info: @[reducible] def Cryptix.CertiAkita.WideSupply.Item : Type :=
Cryptix.CertiFRI.P3.Fp5Model × List Cryptix.CertiFRI.P3.Fp5Model
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.Item

/--
info: def Cryptix.CertiAkita.WideSupply.embed : Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Fp5Model :=
fun x => Cryptix.CertiFRI.P3.Fp5Model.embed x.toZMod
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.embed

/--
info: def Cryptix.CertiAkita.WideSupply.encode : Cryptix.CertiAkita.WideSupply.Triple → List Cryptix.CertiFRI.P3.Fp5Model :=
fun x =>
  [↑Cryptix.CertiWHIR.Ext5Air.tagXor, Cryptix.CertiAkita.WideSupply.embed x.1,
    Cryptix.CertiAkita.WideSupply.embed x.2.1, Cryptix.CertiAkita.WideSupply.embed x.2.2]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.encode

/--
info: def Cryptix.CertiAkita.WideSupply.byte : Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiAkita.WideSupply.Triple :=
fun x => (x, 0, x)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.byte

/--
info: structure Cryptix.CertiAkita.WideSupply.Slot : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.WideSupply.Slot.index : ℕ
  Cryptix.CertiAkita.WideSupply.Slot.slot : Fin 16
  Cryptix.CertiAkita.WideSupply.Slot.mult : Cryptix.CertiFRI.P3.Goldilocks
constructor:
  Cryptix.CertiAkita.WideSupply.Slot.mk (index : ℕ) (slot : Fin 16) (mult : Cryptix.CertiFRI.P3.Goldilocks) :
    Cryptix.CertiAkita.WideSupply.Slot
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.Slot

/--
info: def Cryptix.CertiAkita.WideSupply.Slot.triple : Cryptix.CertiAkita.WideSupply.Slot →
  Cryptix.CertiAkita.WideSupply.Triple :=
fun s => Cryptix.CertiWHIR.Blake2b512Air.xorLutTriple (Cryptix.CertiAkita.WideLimb.rowBits s.index) s.slot
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.Slot.triple

/--
info: def Cryptix.CertiAkita.WideSupply.Slot.item : Cryptix.CertiAkita.WideSupply.Slot → Cryptix.CertiAkita.WideSupply.Item :=
fun s => (-Cryptix.CertiAkita.WideSupply.embed s.mult, Cryptix.CertiAkita.WideSupply.encode s.triple)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.Slot.item

/--
info: def Cryptix.CertiAkita.WideSupply.items : List Cryptix.CertiAkita.WideSupply.Triple →
  List Cryptix.CertiAkita.WideSupply.Slot → List Cryptix.CertiAkita.WideSupply.Item :=
fun demands table =>
  List.map (fun x => (1, Cryptix.CertiAkita.WideSupply.encode x)) demands ++
    List.map Cryptix.CertiAkita.WideSupply.Slot.item table
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.items

/--
info: def Cryptix.CertiAkita.WideSupply.cpuOn : Cryptix.CertiAkita.WideSupply.Row → Prop :=
fun w =>
  Cryptix.CertiWHIR.Hop4Air.selCpuAlu w = 1 ∨
    Cryptix.CertiWHIR.Hop4Air.selCpuMemExt w = 1 ∨ Cryptix.CertiWHIR.Hop4Air.selCpuIo w = 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.cpuOn

/--
info: def Cryptix.CertiAkita.WideSupply.enabled : Cryptix.CertiAkita.WideSupply.Row → Prop :=
fun w => Cryptix.CertiWHIR.Hop4Air.selCpuMemExt w = 1 ∧ w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.enabled

/--
info: def Cryptix.CertiAkita.WideSupply.cell : Cryptix.CertiAkita.WideSupply.Row → Prop :=
fun w => Cryptix.CertiWHIR.Hop4Air.selMem w = 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.cell

/--
info: def Cryptix.CertiAkita.WideSupply.limbs24 : Cryptix.CertiFRI.P3.Goldilocks →
  Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks → List Cryptix.CertiFRI.P3.Goldilocks :=
fun x a b => [a, b, Cryptix.CertiAkita.WideLimb.addressHigh x a b]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.limbs24

/--
info: def Cryptix.CertiAkita.WideSupply.limbs32 : Cryptix.CertiFRI.P3.Goldilocks →
  Cryptix.CertiFRI.P3.Goldilocks →
    Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiFRI.P3.Goldilocks → List Cryptix.CertiFRI.P3.Goldilocks :=
fun x a b c => [a, b, c, Cryptix.CertiAkita.WideLimb.upperByte32 x a b c]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.limbs32

/--
info: def Cryptix.CertiAkita.WideSupply.requests : Cryptix.CertiAkita.WideSupply.Row → List Cryptix.CertiFRI.P3.Goldilocks :=
fun w =>
  (if Cryptix.CertiAkita.WideSupply.cpuOn w then
      Cryptix.CertiAkita.WideSupply.limbs32 (w 1 0) (w 1 12) (w 1 13) (w 1 14)
    else []) ++
    ((if Cryptix.CertiAkita.WideSupply.enabled w then
        Cryptix.CertiAkita.WideSupply.limbs32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8)
      else []) ++
      if Cryptix.CertiAkita.WideSupply.cell w then
        Cryptix.CertiAkita.WideSupply.limbs24 (w 0 0) (w 0 1) (w 0 2) ++
          Cryptix.CertiAkita.WideSupply.limbs32 (w 0 3) (w 0 4) (w 0 5) (w 0 6)
      else [])
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.requests

/--
info: def Cryptix.CertiAkita.WideSupply.slotsAt : Cryptix.CertiAkita.WideSupply.Row × ℕ →
  List Cryptix.CertiAkita.WideSupply.Slot :=
fun p =>
  if Cryptix.CertiWHIR.Ext5Air.selTCore p.1 * Cryptix.CertiWHIR.Ext5Air.selSubLut p.1 = 1 then
    List.map
      (fun j => { index := p.2, slot := j, mult := p.1 0 ⟨↑j, Cryptix.CertiAkita.WideSupply.slotsAt._proof_2 j⟩ })
      (List.finRange 16)
  else []
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.slotsAt

/--
info: def Cryptix.CertiAkita.WideSupply.bus : List Cryptix.CertiAkita.WideSupply.Row →
  List Cryptix.CertiAkita.WideSupply.Triple → List Cryptix.CertiAkita.WideSupply.Item :=
fun trace other =>
  Cryptix.CertiAkita.WideSupply.items
    (List.map Cryptix.CertiAkita.WideSupply.byte (List.flatMap Cryptix.CertiAkita.WideSupply.requests trace) ++ other)
    (List.flatMap Cryptix.CertiAkita.WideSupply.slotsAt trace.zipIdx)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.bus

/--
info: structure Cryptix.CertiAkita.WideSupply.Exact (trace : List Cryptix.CertiAkita.WideSupply.Row)
  (other : List Cryptix.CertiAkita.WideSupply.Triple) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.WideSupply.Exact.balanced : Cryptix.CertiFRI.Stark.Model.Balanced
      (Cryptix.CertiAkita.WideSupply.bus trace other)
  Cryptix.CertiAkita.WideSupply.Exact.short : (Cryptix.CertiAkita.WideSupply.bus trace other).length <
      Cryptix.CertiFRI.P3.Goldilocks.order
constructor:
  Cryptix.CertiAkita.WideSupply.Exact.mk {trace : List Cryptix.CertiAkita.WideSupply.Row}
    {other : List Cryptix.CertiAkita.WideSupply.Triple}
    (balanced : Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideSupply.bus trace other))
    (short : (Cryptix.CertiAkita.WideSupply.bus trace other).length < Cryptix.CertiFRI.P3.Goldilocks.order) :
    Cryptix.CertiAkita.WideSupply.Exact trace other
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.Exact

/--
info: structure Cryptix.CertiAkita.WideSupply.Selectors (w : Cryptix.CertiAkita.WideSupply.Row) : Prop
number of parameters: 1
fields:
  Cryptix.CertiAkita.WideSupply.Selectors.top : ∀ r ∈ Cryptix.CertiWHIR.Ext5Air.coreGlobalSelectorResiduals w,
      r = Cryptix.CertiFRI.P3.Goldilocks.zero
  Cryptix.CertiAkita.WideSupply.Selectors.sub : ∀ r ∈ Cryptix.CertiWHIR.Blake2b512Air.coreSTSubSelectorResiduals w,
      r = Cryptix.CertiFRI.P3.Goldilocks.zero
  Cryptix.CertiAkita.WideSupply.Selectors.mem : ∀
      r ∈ (Cryptix.CertiWHIR.Hop4Air.cpuMemExtResiduals w).set Cryptix.CertiAkita.WideAir.deltaSlot 0,
      r = Cryptix.CertiFRI.P3.Goldilocks.zero
constructor:
  Cryptix.CertiAkita.WideSupply.Selectors.mk {w : Cryptix.CertiAkita.WideSupply.Row}
    (top : ∀ r ∈ Cryptix.CertiWHIR.Ext5Air.coreGlobalSelectorResiduals w, r = Cryptix.CertiFRI.P3.Goldilocks.zero)
    (sub : ∀ r ∈ Cryptix.CertiWHIR.Blake2b512Air.coreSTSubSelectorResiduals w, r = Cryptix.CertiFRI.P3.Goldilocks.zero)
    (mem :
      ∀ r ∈ (Cryptix.CertiWHIR.Hop4Air.cpuMemExtResiduals w).set Cryptix.CertiAkita.WideAir.deltaSlot 0,
        r = Cryptix.CertiFRI.P3.Goldilocks.zero) :
    Cryptix.CertiAkita.WideSupply.Selectors w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.Selectors

/--
info: def Cryptix.CertiAkita.WideSupply.mode : Cryptix.CertiAkita.WideSupply.Row → Fin 13 → Cryptix.CertiFRI.P3.Goldilocks :=
fun w j => Cryptix.CertiWHIR.Ext5Air.selTCore w * Cryptix.CertiWHIR.Ext5Air.selTSub w j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.mode

/--
info: def Cryptix.CertiAkita.WideSupply.lut : Cryptix.CertiAkita.WideSupply.Row → Cryptix.CertiFRI.P3.Goldilocks :=
fun w => Cryptix.CertiWHIR.Ext5Air.selTCore w * Cryptix.CertiWHIR.Ext5Air.selSubLut w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.lut

/--
info: def Cryptix.CertiAkita.WideSupply.stepGate : Cryptix.CertiAkita.WideSupply.Row → Cryptix.CertiFRI.P3.Goldilocks :=
fun w =>
  Cryptix.CertiWHIR.Hop4Air.selCpuAlu w + Cryptix.CertiWHIR.Hop4Air.selCpuMemExt w +
    Cryptix.CertiWHIR.Hop4Air.selCpuIo w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.stepGate

/--
info: def Cryptix.CertiAkita.WideSupply.memFlag : Cryptix.CertiAkita.WideSupply.Row → Cryptix.CertiFRI.P3.Goldilocks :=
fun w => w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.memFlag

/--
info: def Cryptix.CertiAkita.WideSupply.deltaGate : Cryptix.CertiAkita.WideSupply.Row → Cryptix.CertiFRI.P3.Goldilocks :=
fun w => Cryptix.CertiWHIR.Hop4Air.selCpuMemExt w * Cryptix.CertiAkita.WideSupply.memFlag w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.deltaGate

/--
info: def Cryptix.CertiAkita.WideSupply.Gate : Cryptix.CertiFRI.P3.Goldilocks → Prop → Prop :=
fun x on => (on → x = 1) ∧ (¬on → x = 0)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.Gate

/--
info: def Cryptix.CertiAkita.WideSupply.flag : Cryptix.CertiAkita.WideSupply.Row → Fin 8 → Cryptix.CertiFRI.P3.Goldilocks :=
fun w i => w 2 ⟨9 + ↑i, Cryptix.CertiAkita.WideSupply.flag._proof_3 i⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.flag

/--
info: def Cryptix.CertiAkita.WideSupply.sum8 : (Fin 8 → Cryptix.CertiFRI.P3.Goldilocks) → Cryptix.CertiFRI.P3.Goldilocks :=
fun v => v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.sum8

/--
info: def Cryptix.CertiAkita.WideSupply.op8 : (Fin 8 → Cryptix.CertiFRI.P3.Goldilocks) → Cryptix.CertiFRI.P3.Goldilocks :=
fun v =>
  Cryptix.CertiFRI.fieldOfNat 10 + v 1 + Cryptix.CertiFRI.fieldOfNat 2 * v 2 + Cryptix.CertiFRI.fieldOfNat 3 * v 3 +
          Cryptix.CertiFRI.fieldOfNat 4 * v 4 +
        Cryptix.CertiFRI.fieldOfNat 5 * v 5 +
      Cryptix.CertiFRI.fieldOfNat 6 * v 6 +
    Cryptix.CertiFRI.fieldOfNat 7 * v 7
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.op8

/--
info: def Cryptix.CertiAkita.WideSupply.opcodeTerms : Cryptix.CertiAkita.WideSupply.Row →
  List Cryptix.CertiFRI.P3.Goldilocks :=
fun w =>
  List.map
      (fun k =>
        Cryptix.CertiWHIR.Hop4Air.selCpuMemExt w * Cryptix.CertiAkita.WideSupply.flag w k *
          (Cryptix.CertiAkita.WideSupply.flag w k - 1))
      (List.finRange 8) ++
    [Cryptix.CertiWHIR.Hop4Air.selCpuMemExt w *
        (Cryptix.CertiAkita.WideSupply.sum8 (Cryptix.CertiAkita.WideSupply.flag w) - 1),
      Cryptix.CertiWHIR.Hop4Air.selCpuMemExt w *
        (w 1 15 - Cryptix.CertiAkita.WideSupply.op8 (Cryptix.CertiAkita.WideSupply.flag w))]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.opcodeTerms

/--
info: def Cryptix.CertiAkita.WideSupply.liftRow : Cryptix.CertiAkita.WideSupply.Row →
  Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun w i j => Cryptix.CertiFRI.P3.GoldilocksExt5.embed (w i j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.liftRow

/--
info: def Cryptix.CertiAkita.WideSupply.demand : Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E →
    Cryptix.CertiFRI.P3.Goldilocks → Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E :=
fun α β x =>
  (1,
    α -
        Cryptix.CertiWHIR.Ext5Air.busFingerprint β Cryptix.CertiWHIR.Ext5Air.tagXor
          [Cryptix.CertiFRI.P3.GoldilocksExt5.embed x, 0, Cryptix.CertiFRI.P3.GoldilocksExt5.embed x] -
      1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSupply.demand

/--
info: Cryptix.CertiAkita.WideSupply.embed_injective : Function.Injective Cryptix.CertiAkita.WideSupply.embed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.embed_injective

/--
info: Cryptix.CertiAkita.WideSupply.encode_injective : Function.Injective Cryptix.CertiAkita.WideSupply.encode
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.encode_injective

/--
info: @Cryptix.CertiAkita.WideSupply.Slot.supplied : ∀ {s : Cryptix.CertiAkita.WideSupply.Slot}
  {x : Cryptix.CertiFRI.P3.Goldilocks},
  s.triple = Cryptix.CertiAkita.WideSupply.byte x → Cryptix.CertiAkita.WideLimb.supplied x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Slot.supplied

/--
info: Cryptix.CertiAkita.WideSupply.encode_length : ∀ (x : Cryptix.CertiAkita.WideSupply.Triple),
  (Cryptix.CertiAkita.WideSupply.encode x).length = 4
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.encode_length

/--
info: @Cryptix.CertiAkita.WideSupply.present : ∀ {demands : List Cryptix.CertiAkita.WideSupply.Triple}
  {table : List Cryptix.CertiAkita.WideSupply.Slot} {x : Cryptix.CertiAkita.WideSupply.Triple},
  Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideSupply.items demands table) →
    (Cryptix.CertiAkita.WideSupply.items demands table).length < Cryptix.CertiFRI.P3.Goldilocks.order →
      x ∈ demands → ∃ s ∈ table, s.triple = x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.present

/--
info: @Cryptix.CertiAkita.WideSupply.checked_byte : ∀ {demands : List Cryptix.CertiAkita.WideSupply.Triple}
  {table : List Cryptix.CertiAkita.WideSupply.Slot} {v : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideSupply.items demands table) →
    (Cryptix.CertiAkita.WideSupply.items demands table).length < Cryptix.CertiFRI.P3.Goldilocks.order →
      Cryptix.CertiAkita.WideSupply.byte v ∈ demands → Cryptix.CertiAkita.WideLimb.supplied v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.checked_byte

/--
info: @Cryptix.CertiAkita.WideSupply.Exact.row : ∀ {trace : List Cryptix.CertiAkita.WideSupply.Row}
  {other : List Cryptix.CertiAkita.WideSupply.Triple} {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Exact trace other →
    w ∈ trace →
      ∀ {v : Cryptix.CertiFRI.P3.Goldilocks},
        v ∈ Cryptix.CertiAkita.WideSupply.requests w → Cryptix.CertiAkita.WideLimb.supplied v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Exact.row

/--
info: @Cryptix.CertiAkita.WideSupply.Exact.cpu : ∀ {trace : List Cryptix.CertiAkita.WideSupply.Row}
  {other : List Cryptix.CertiAkita.WideSupply.Triple} {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Exact trace other →
    w ∈ trace →
      Cryptix.CertiAkita.WideSupply.cpuOn w → Cryptix.CertiAkita.WideLimb.Checked32 (w 1 0) (w 1 12) (w 1 13) (w 1 14)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Exact.cpu

/--
info: @Cryptix.CertiAkita.WideSupply.Exact.delta : ∀ {trace : List Cryptix.CertiAkita.WideSupply.Row}
  {other : List Cryptix.CertiAkita.WideSupply.Triple} {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Exact trace other →
    w ∈ trace →
      Cryptix.CertiAkita.WideSupply.enabled w →
        Cryptix.CertiAkita.WideLimb.Checked32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Exact.delta

/--
info: @Cryptix.CertiAkita.WideSupply.Exact.access : ∀ {trace : List Cryptix.CertiAkita.WideSupply.Row}
  {other : List Cryptix.CertiAkita.WideSupply.Triple} {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Exact trace other →
    w ∈ trace →
      Cryptix.CertiAkita.WideSupply.enabled w →
        Cryptix.CertiAkita.WideLimb.Checked32 (w 1 0) (w 1 12) (w 1 13) (w 1 14) ∧
          Cryptix.CertiAkita.WideLimb.Checked32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Exact.access

/--
info: @Cryptix.CertiAkita.WideSupply.Exact.memory : ∀ {trace : List Cryptix.CertiAkita.WideSupply.Row}
  {other : List Cryptix.CertiAkita.WideSupply.Triple} {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Exact trace other →
    w ∈ trace →
      Cryptix.CertiAkita.WideSupply.cell w →
        Cryptix.CertiAkita.WideLimb.Checked24 (w 0 0) (w 0 1) (w 0 2) ∧
          Cryptix.CertiAkita.WideLimb.Checked32 (w 0 3) (w 0 4) (w 0 5) (w 0 6)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Exact.memory

/--
info: Cryptix.CertiAkita.WideSupply.requests_length : ∀ (w : Cryptix.CertiAkita.WideSupply.Row),
  (Cryptix.CertiAkita.WideSupply.requests w).length ≤ 15
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.requests_length

/--
info: Cryptix.CertiAkita.WideSupply.slots_length : ∀ (p : Cryptix.CertiAkita.WideSupply.Row × ℕ),
  (Cryptix.CertiAkita.WideSupply.slotsAt p).length ≤ 16
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.slots_length

/--
info: Cryptix.CertiAkita.WideSupply.bus_length : ∀ (trace : List Cryptix.CertiAkita.WideSupply.Row)
  (other : List Cryptix.CertiAkita.WideSupply.Triple),
  (Cryptix.CertiAkita.WideSupply.bus trace other).length ≤ 31 * trace.length + other.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.bus_length

/--
info: @Cryptix.CertiAkita.WideSupply.small : ∀ {trace : List Cryptix.CertiAkita.WideSupply.Row}
  {other : List Cryptix.CertiAkita.WideSupply.Triple},
  trace.length ≤ 2 ^ 32 →
    other.length ≤ 32 * trace.length →
      (Cryptix.CertiAkita.WideSupply.bus trace other).length < Cryptix.CertiFRI.P3.Goldilocks.order
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.small

/--
info: @Cryptix.CertiAkita.WideSupply.of_balance : ∀ {trace : List Cryptix.CertiAkita.WideSupply.Row}
  {other : List Cryptix.CertiAkita.WideSupply.Triple},
  Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideSupply.bus trace other) →
    trace.length ≤ 2 ^ 32 → other.length ≤ 32 * trace.length → Cryptix.CertiAkita.WideSupply.Exact trace other
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.of_balance

/--
info: @Cryptix.CertiAkita.WideSupply.Exact.inputs : ∀ {trace : List Cryptix.CertiAkita.WideSupply.Row}
  {other : List Cryptix.CertiAkita.WideSupply.Triple},
  Cryptix.CertiAkita.WideSupply.Exact trace other → Cryptix.CertiAkita.WideMemory.Inputs trace
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Exact.inputs

/--
info: @Cryptix.CertiAkita.WideSupply.Exact.checked : ∀ {trace : List Cryptix.CertiAkita.WideSupply.Row}
  {other : List Cryptix.CertiAkita.WideSupply.Triple},
  Cryptix.CertiAkita.WideSupply.Exact trace other →
    Cryptix.CertiAkita.WideMemory.Exact trace → Cryptix.CertiAkita.WideMemory.Checked trace
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Exact.checked

/--
info: @Cryptix.CertiAkita.WideSupply.checked : ∀ {trace : List Cryptix.CertiAkita.WideSupply.Row}
  {other : List Cryptix.CertiAkita.WideSupply.Triple},
  Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideSupply.bus trace other) →
    trace.length ≤ 2 ^ 32 →
      other.length ≤ 32 * trace.length →
        Cryptix.CertiAkita.WideMemory.Exact trace → Cryptix.CertiAkita.WideMemory.Checked trace
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.checked

/--
info: @Cryptix.CertiAkita.WideSupply.selectors : ∀ {w : Cryptix.CertiAkita.WideSupply.Row}
  {inv32 inv2 inv256 : Cryptix.CertiFRI.P3.Goldilocks} {point : Array Cryptix.CertiFRI.P3.Goldilocks}
  {prev : Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiFRI.P3.Goldilocks},
  (∀ r ∈ Cryptix.CertiAkita.WideAir.residuals inv32 inv2 inv256 point w prev, r = Cryptix.CertiFRI.P3.Goldilocks.zero) →
    Cryptix.CertiAkita.WideSupply.Selectors w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.selectors

/--
info: @Cryptix.CertiAkita.WideSupply.Selectors.partition : ∀ {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Selectors w →
    ((Cryptix.CertiAkita.WideSupply.lut w = 0 ∨ Cryptix.CertiAkita.WideSupply.lut w = 1) ∧
        ∀ (j : Fin 13), Cryptix.CertiAkita.WideSupply.mode w j = 0) ∨
      Cryptix.CertiAkita.WideSupply.lut w = 0 ∧
        ∃ k,
          Cryptix.CertiAkita.WideSupply.mode w k = 1 ∧
            ∀ (j : Fin 13), j ≠ k → Cryptix.CertiAkita.WideSupply.mode w j = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Selectors.partition

/--
info: @Cryptix.CertiAkita.WideSupply.Selectors.binary : ∀ {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Selectors w →
    ∀ (k : Fin 13), Cryptix.CertiAkita.WideSupply.mode w k = 0 ∨ Cryptix.CertiAkita.WideSupply.mode w k = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Selectors.binary

/--
info: @Cryptix.CertiAkita.WideSupply.Selectors.apart : ∀ {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Selectors w →
    ∀ {k j : Fin 13}, Cryptix.CertiAkita.WideSupply.mode w k = 1 → j ≠ k → Cryptix.CertiAkita.WideSupply.mode w j = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Selectors.apart

/--
info: @Cryptix.CertiAkita.WideSupply.Selectors.cpu_gate : ∀ {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Selectors w →
    Cryptix.CertiAkita.WideSupply.Gate (Cryptix.CertiAkita.WideSupply.stepGate w)
      (Cryptix.CertiAkita.WideSupply.cpuOn w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Selectors.cpu_gate

/--
info: @Cryptix.CertiAkita.WideSupply.Selectors.cell_gate : ∀ {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Selectors w →
    Cryptix.CertiAkita.WideSupply.Gate (Cryptix.CertiWHIR.Hop4Air.selMem w) (Cryptix.CertiAkita.WideSupply.cell w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Selectors.cell_gate

/--
info: @Cryptix.CertiAkita.WideSupply.Selectors.exclusive : ∀ {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Selectors w →
    Cryptix.CertiAkita.WideSupply.cpuOn w → ¬Cryptix.CertiAkita.WideSupply.cell w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Selectors.exclusive

/--
info: Cryptix.CertiAkita.WideSupply.opcode_prefix : ∀ (w : Cryptix.CertiAkita.WideSupply.Row),
  List.take 10
      (List.drop 11 ((Cryptix.CertiWHIR.Hop4Air.cpuMemExtResiduals w).set Cryptix.CertiAkita.WideAir.deltaSlot 0)) =
    Cryptix.CertiAkita.WideSupply.opcodeTerms w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.opcode_prefix

/--
info: @Cryptix.CertiAkita.WideSupply.Selectors.opcode_terms : ∀ {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Selectors w →
    ∀ r ∈ Cryptix.CertiAkita.WideSupply.opcodeTerms w, r = Cryptix.CertiFRI.P3.Goldilocks.zero
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Selectors.opcode_terms

/--
info: @Cryptix.CertiAkita.WideSupply.Selectors.one_hot : ∀ {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Selectors w →
    Cryptix.CertiWHIR.Hop4Air.selCpuMemExt w = 1 →
      ∃ k, ∀ (j : Fin 8), Cryptix.CertiAkita.WideSupply.flag w j = if j = k then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Selectors.one_hot

/--
info: @Cryptix.CertiAkita.WideSupply.Selectors.opcode : ∀ {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Selectors w →
    Cryptix.CertiWHIR.Hop4Air.selCpuMemExt w = 1 →
      ∃ k,
        w 1 15 = Cryptix.CertiFRI.P3.Goldilocks.ofNat (10 + ↑k) ∧
          Cryptix.CertiAkita.WideSupply.memFlag w = if ↑k < 5 then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Selectors.opcode

/--
info: @Cryptix.CertiAkita.WideSupply.Selectors.delta_gate : ∀ {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Selectors w →
    Cryptix.CertiAkita.WideSupply.Gate (Cryptix.CertiAkita.WideSupply.deltaGate w)
      (Cryptix.CertiAkita.WideSupply.enabled w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Selectors.delta_gate

/--
info: Cryptix.CertiAkita.WideSupply.lift_core : ∀ (w : Cryptix.CertiAkita.WideSupply.Row),
  Cryptix.CertiWHIR.Ext5Air.selTCore (Cryptix.CertiAkita.WideSupply.liftRow w) =
    Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiWHIR.Ext5Air.selTCore w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.lift_core

/--
info: Cryptix.CertiAkita.WideSupply.lift_mode : ∀ (w : Cryptix.CertiAkita.WideSupply.Row) (j : Fin 13),
  Cryptix.CertiWHIR.Ext5Air.selTCore (Cryptix.CertiAkita.WideSupply.liftRow w) *
      Cryptix.CertiWHIR.Ext5Air.selTSub (Cryptix.CertiAkita.WideSupply.liftRow w) j =
    Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiAkita.WideSupply.mode w j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.lift_mode

/--
info: Cryptix.CertiAkita.WideSupply.lift_cpu : ∀ (w : Cryptix.CertiAkita.WideSupply.Row),
  Cryptix.CertiAkita.WideAir.cpu (Cryptix.CertiAkita.WideSupply.liftRow w) =
    Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiAkita.WideSupply.stepGate w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.lift_cpu

/--
info: Cryptix.CertiAkita.WideSupply.lift_flag : ∀ (w : Cryptix.CertiAkita.WideSupply.Row),
  Cryptix.CertiAkita.WideAir.enabled (Cryptix.CertiAkita.WideSupply.liftRow w) =
    Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiAkita.WideSupply.memFlag w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.lift_flag

/--
info: Cryptix.CertiAkita.WideSupply.lift_delta_gate : ∀ (w : Cryptix.CertiAkita.WideSupply.Row),
  Cryptix.CertiWHIR.Hop4Air.selCpuMemExt (Cryptix.CertiAkita.WideSupply.liftRow w) *
      Cryptix.CertiAkita.WideAir.enabled (Cryptix.CertiAkita.WideSupply.liftRow w) =
    Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiAkita.WideSupply.deltaGate w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.lift_delta_gate

/--
info: Cryptix.CertiAkita.WideSupply.lift_cell : ∀ (w : Cryptix.CertiAkita.WideSupply.Row),
  Cryptix.CertiWHIR.Hop4Air.selMem (Cryptix.CertiAkita.WideSupply.liftRow w) =
    Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiWHIR.Hop4Air.selMem w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.lift_cell

/--
info: Cryptix.CertiAkita.WideSupply.lift_upper : ∀ (x a b c : Cryptix.CertiFRI.P3.Goldilocks),
  Cryptix.CertiAkita.WideAir.upper (Cryptix.CertiFRI.P3.GoldilocksExt5.embed x)
      (Cryptix.CertiFRI.P3.GoldilocksExt5.embed a) (Cryptix.CertiFRI.P3.GoldilocksExt5.embed b)
      (Cryptix.CertiFRI.P3.GoldilocksExt5.embed c) =
    Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiAkita.WideLimb.upperByte32 x a b c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.lift_upper

/--
info: Cryptix.CertiAkita.WideSupply.lift_step : ∀ (w : Cryptix.CertiAkita.WideSupply.Row),
  Cryptix.CertiAkita.WideAir.step (Cryptix.CertiAkita.WideSupply.liftRow w) =
    Cryptix.CertiFRI.P3.GoldilocksExt5.embed
      (Cryptix.CertiAkita.WideLimb.upperByte32 (w 1 0) (w 1 12) (w 1 13) (w 1 14))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.lift_step

/--
info: Cryptix.CertiAkita.WideSupply.lift_delta : ∀ (w : Cryptix.CertiAkita.WideSupply.Row),
  Cryptix.CertiAkita.WideAir.delta (Cryptix.CertiAkita.WideSupply.liftRow w) =
    Cryptix.CertiFRI.P3.GoldilocksExt5.embed
      (Cryptix.CertiAkita.WideLimb.upperByte32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.lift_delta

/--
info: Cryptix.CertiAkita.WideSupply.lift_address : ∀ (w : Cryptix.CertiAkita.WideSupply.Row),
  Cryptix.CertiAkita.WideAir.address (Cryptix.CertiAkita.WideSupply.liftRow w) =
    Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiAkita.WideLimb.addressHigh (w 0 0) (w 0 1) (w 0 2))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.lift_address

/--
info: Cryptix.CertiAkita.WideSupply.lift_time : ∀ (w : Cryptix.CertiAkita.WideSupply.Row),
  Cryptix.CertiAkita.WideAir.finalTime (Cryptix.CertiAkita.WideSupply.liftRow w) =
    Cryptix.CertiFRI.P3.GoldilocksExt5.embed (Cryptix.CertiAkita.WideLimb.upperByte32 (w 0 3) (w 0 4) (w 0 5) (w 0 6))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.lift_time

/--
info: Cryptix.CertiAkita.WideSupply.fingerprint : ∀ (β : Cryptix.CertiFRI.P3.GoldilocksExt5)
  (x : Cryptix.CertiFRI.P3.Goldilocks),
  (Cryptix.CertiWHIR.Ext5Air.busFingerprint β Cryptix.CertiWHIR.Ext5Air.tagXor
        [Cryptix.CertiFRI.P3.GoldilocksExt5.embed x, 0, Cryptix.CertiFRI.P3.GoldilocksExt5.embed x]).toModel =
    Polynomial.eval β.toModel
      (Cryptix.CertiFRI.Stark.Model.fpPoly
        (Cryptix.CertiAkita.WideSupply.encode (Cryptix.CertiAkita.WideSupply.byte x)))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.fingerprint

/--
info: Cryptix.CertiAkita.WideSupply.inserted : ∀ (α β : Cryptix.CertiAkita.WideAir.E) (x : Cryptix.CertiFRI.P3.Goldilocks),
  have p := Cryptix.CertiAkita.WideAir.addPair (0, 1) (Cryptix.CertiAkita.WideSupply.demand α β x);
  Cryptix.CertiFRI.P3.GoldilocksExt5.toModel p.1 = 1 ∧
    Cryptix.CertiFRI.P3.GoldilocksExt5.toModel p.2 =
      Cryptix.CertiFRI.P3.GoldilocksExt5.toModel α -
        Polynomial.eval (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β)
          (Cryptix.CertiFRI.Stark.Model.fpPoly
            (Cryptix.CertiAkita.WideSupply.encode (Cryptix.CertiAkita.WideSupply.byte x)))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.inserted

/--
info: Cryptix.CertiAkita.WideSupply.gate_eq : ∀ (α β : Cryptix.CertiAkita.WideAir.E) {gate : Cryptix.CertiFRI.P3.Goldilocks}
  {P : Prop},
  Cryptix.CertiAkita.WideSupply.Gate gate P →
    ∀ (x : Cryptix.CertiFRI.P3.Goldilocks),
      Cryptix.CertiAkita.WideAir.correction α β (Cryptix.CertiFRI.P3.GoldilocksExt5.embed gate)
          (Cryptix.CertiFRI.P3.GoldilocksExt5.embed x) =
        if P then Cryptix.CertiAkita.WideSupply.demand α β x else (0, 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.gate_eq

/--
info: @Cryptix.CertiAkita.WideSupply.enabled_cpu : ∀ {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.enabled w → Cryptix.CertiAkita.WideSupply.cpuOn w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.enabled_cpu

/--
info: @Cryptix.CertiAkita.WideSupply.Selectors.slot14 : ∀ {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Selectors w →
    ∀ (α β : Cryptix.CertiAkita.WideAir.E),
      Cryptix.CertiAkita.WideAir.slot14 α β (Cryptix.CertiAkita.WideSupply.liftRow w) =
        if Cryptix.CertiAkita.WideSupply.enabled w then
          Cryptix.CertiAkita.WideSupply.demand α β
            (Cryptix.CertiAkita.WideLimb.upperByte32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8))
        else
          if Cryptix.CertiAkita.WideSupply.cell w then
            Cryptix.CertiAkita.WideSupply.demand α β (Cryptix.CertiAkita.WideLimb.addressHigh (w 0 0) (w 0 1) (w 0 2))
          else (0, 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Selectors.slot14

/--
info: @Cryptix.CertiAkita.WideSupply.Selectors.slot15 : ∀ {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Selectors w →
    ∀ (α β : Cryptix.CertiAkita.WideAir.E),
      Cryptix.CertiAkita.WideAir.slot15 α β (Cryptix.CertiAkita.WideSupply.liftRow w) =
        if Cryptix.CertiAkita.WideSupply.cpuOn w then
          Cryptix.CertiAkita.WideSupply.demand α β
            (Cryptix.CertiAkita.WideLimb.upperByte32 (w 1 0) (w 1 12) (w 1 13) (w 1 14))
        else
          if Cryptix.CertiAkita.WideSupply.cell w then
            Cryptix.CertiAkita.WideSupply.demand α β
              (Cryptix.CertiAkita.WideLimb.upperByte32 (w 0 3) (w 0 4) (w 0 5) (w 0 6))
          else (0, 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSupply.Selectors.slot15

/--
info: 'Cryptix.CertiAkita.WideSupply.embed_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.embed_injective

/--
info: 'Cryptix.CertiAkita.WideSupply.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.encode_injective

/--
info: 'Cryptix.CertiAkita.WideSupply.Slot.supplied' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Slot.supplied

/--
info: 'Cryptix.CertiAkita.WideSupply.encode_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.encode_length

/--
info: 'Cryptix.CertiAkita.WideSupply.present' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.present

/--
info: 'Cryptix.CertiAkita.WideSupply.checked_byte' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.checked_byte

/--
info: 'Cryptix.CertiAkita.WideSupply.Exact.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Exact.row

/--
info: 'Cryptix.CertiAkita.WideSupply.Exact.cpu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Exact.cpu

/--
info: 'Cryptix.CertiAkita.WideSupply.Exact.delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Exact.delta

/--
info: 'Cryptix.CertiAkita.WideSupply.Exact.access' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Exact.access

/--
info: 'Cryptix.CertiAkita.WideSupply.Exact.memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Exact.memory

/--
info: 'Cryptix.CertiAkita.WideSupply.requests_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.requests_length

/--
info: 'Cryptix.CertiAkita.WideSupply.slots_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.slots_length

/--
info: 'Cryptix.CertiAkita.WideSupply.bus_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.bus_length

/--
info: 'Cryptix.CertiAkita.WideSupply.small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.small

/--
info: 'Cryptix.CertiAkita.WideSupply.of_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.of_balance

/--
info: 'Cryptix.CertiAkita.WideSupply.Exact.inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Exact.inputs

/--
info: 'Cryptix.CertiAkita.WideSupply.Exact.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Exact.checked

/--
info: 'Cryptix.CertiAkita.WideSupply.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.checked

/--
info: 'Cryptix.CertiAkita.WideSupply.selectors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.selectors

/--
info: 'Cryptix.CertiAkita.WideSupply.Selectors.partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Selectors.partition

/--
info: 'Cryptix.CertiAkita.WideSupply.Selectors.binary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Selectors.binary

/--
info: 'Cryptix.CertiAkita.WideSupply.Selectors.apart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Selectors.apart

/--
info: 'Cryptix.CertiAkita.WideSupply.Selectors.cpu_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Selectors.cpu_gate

/--
info: 'Cryptix.CertiAkita.WideSupply.Selectors.cell_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Selectors.cell_gate

/--
info: 'Cryptix.CertiAkita.WideSupply.Selectors.exclusive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Selectors.exclusive

/--
info: 'Cryptix.CertiAkita.WideSupply.opcode_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.opcode_prefix

/--
info: 'Cryptix.CertiAkita.WideSupply.Selectors.opcode_terms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Selectors.opcode_terms

/--
info: 'Cryptix.CertiAkita.WideSupply.Selectors.one_hot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Selectors.one_hot

/--
info: 'Cryptix.CertiAkita.WideSupply.Selectors.opcode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Selectors.opcode

/--
info: 'Cryptix.CertiAkita.WideSupply.Selectors.delta_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Selectors.delta_gate

/--
info: 'Cryptix.CertiAkita.WideSupply.lift_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.lift_core

/--
info: 'Cryptix.CertiAkita.WideSupply.lift_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.lift_mode

/--
info: 'Cryptix.CertiAkita.WideSupply.lift_cpu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.lift_cpu

/--
info: 'Cryptix.CertiAkita.WideSupply.lift_flag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.lift_flag

/--
info: 'Cryptix.CertiAkita.WideSupply.lift_delta_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.lift_delta_gate

/--
info: 'Cryptix.CertiAkita.WideSupply.lift_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.lift_cell

/--
info: 'Cryptix.CertiAkita.WideSupply.lift_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.lift_upper

/--
info: 'Cryptix.CertiAkita.WideSupply.lift_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.lift_step

/--
info: 'Cryptix.CertiAkita.WideSupply.lift_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.lift_delta

/--
info: 'Cryptix.CertiAkita.WideSupply.lift_address' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.lift_address

/--
info: 'Cryptix.CertiAkita.WideSupply.lift_time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.lift_time

/--
info: 'Cryptix.CertiAkita.WideSupply.fingerprint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.fingerprint

/--
info: 'Cryptix.CertiAkita.WideSupply.inserted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.inserted

/--
info: 'Cryptix.CertiAkita.WideSupply.gate_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.gate_eq

/--
info: 'Cryptix.CertiAkita.WideSupply.enabled_cpu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.enabled_cpu

/--
info: 'Cryptix.CertiAkita.WideSupply.Selectors.slot14' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Selectors.slot14

/--
info: 'Cryptix.CertiAkita.WideSupply.Selectors.slot15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSupply.Selectors.slot15
