import CryptixProofs.CertiAkita.WideMemorySound

/-! Exact bus balance, RAM addresses, timestamps and latest-write semantics for the wide verifier. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.WideMemory.Row : Type :=
Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiFRI.P3.Goldilocks
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.Row

/--
info: @[reducible] def Cryptix.CertiAkita.WideMemory.cell : Cryptix.CertiAkita.WideMemory.Row → Prop :=
fun w => Cryptix.CertiWHIR.Hop4Air.selMem w = 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.cell

/--
info: @[reducible] def Cryptix.CertiAkita.WideMemory.enabled : Cryptix.CertiAkita.WideMemory.Row → Prop :=
fun w => Cryptix.CertiWHIR.Hop4Air.selCpuMemExt w = 1 ∧ w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.enabled

/--
info: def Cryptix.CertiAkita.WideMemory.cells : List Cryptix.CertiAkita.WideMemory.Row →
  List Cryptix.CertiAkita.WideMemory.Row :=
fun trace => List.filter (fun w => decide (Cryptix.CertiAkita.WideMemory.cell w)) trace
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.cells

/--
info: def Cryptix.CertiAkita.WideMemory.accesses : List Cryptix.CertiAkita.WideMemory.Row →
  List Cryptix.CertiAkita.WideMemory.Row :=
fun trace => List.filter (fun w => decide (Cryptix.CertiAkita.WideMemory.enabled w)) trace
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.accesses

/--
info: def Cryptix.CertiAkita.WideMemory.address : Cryptix.CertiAkita.WideMemory.Row → Cryptix.CertiFRI.P3.Goldilocks :=
fun w => w 1 3 + w 1 19
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.address

/--
info: def Cryptix.CertiAkita.WideMemory.step : Cryptix.CertiAkita.WideMemory.Row → Cryptix.CertiFRI.P3.Goldilocks :=
fun w => w 1 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.step

/--
info: def Cryptix.CertiAkita.WideMemory.memPrev : Cryptix.CertiAkita.WideMemory.Row → Cryptix.CertiFRI.P3.Goldilocks :=
fun w => w 2 5
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.memPrev

/--
info: def Cryptix.CertiAkita.WideMemory.tsNew : Cryptix.CertiAkita.WideMemory.Row → Cryptix.CertiFRI.P3.Goldilocks :=
fun w => Cryptix.CertiAkita.WideMemory.step w + 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.tsNew

/--
info: def Cryptix.CertiAkita.WideMemory.dt : Cryptix.CertiAkita.WideMemory.Row → Cryptix.CertiFRI.P3.Goldilocks :=
fun w => Cryptix.CertiAkita.WideMemory.step w - Cryptix.CertiAkita.WideMemory.memPrev w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.dt

/--
info: def Cryptix.CertiAkita.WideMemory.before : Cryptix.CertiAkita.WideMemory.Row → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun w => { c0 := w 0 5, c1 := w 0 6, c2 := w 0 7, c3 := w 0 8, c4 := w 0 9 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.before

/--
info: def Cryptix.CertiAkita.WideMemory.store : Cryptix.CertiAkita.WideMemory.Row → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun w => { c0 := w 2 0, c1 := w 2 1, c2 := w 2 2, c3 := w 2 3, c4 := w 2 4 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.store

/--
info: structure Cryptix.CertiAkita.WideMemory.Entry : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.WideMemory.Entry.addr : Cryptix.CertiFRI.P3.Goldilocks
  Cryptix.CertiAkita.WideMemory.Entry.time : Cryptix.CertiFRI.P3.Goldilocks
  Cryptix.CertiAkita.WideMemory.Entry.value : Cryptix.CertiFRI.P3.GoldilocksExt5
constructor:
  Cryptix.CertiAkita.WideMemory.Entry.mk (addr time : Cryptix.CertiFRI.P3.Goldilocks)
    (value : Cryptix.CertiFRI.P3.GoldilocksExt5) : Cryptix.CertiAkita.WideMemory.Entry
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.Entry

/--
info: def Cryptix.CertiAkita.WideMemory.Entry.tagged : Cryptix.CertiAkita.WideMemory.Entry →
  ℕ × List Cryptix.CertiFRI.P3.Goldilocks :=
fun e =>
  (Cryptix.CertiWHIR.Ext5Air.tagMem, [e.addr, e.time, e.value.c0, e.value.c1, e.value.c2, e.value.c3, e.value.c4])
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.Entry.tagged

/--
info: def Cryptix.CertiAkita.WideMemory.initial : Cryptix.CertiAkita.WideMemory.Row → Cryptix.CertiAkita.WideMemory.Entry :=
fun w => { addr := w 0 0, time := 0, value := 0 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.initial

/--
info: def Cryptix.CertiAkita.WideMemory.drain : Cryptix.CertiAkita.WideMemory.Row → Cryptix.CertiAkita.WideMemory.Entry :=
fun w =>
  { addr := w 0 0, time := w 0 3, value := { c0 := w 0 7, c1 := w 0 8, c2 := w 0 9, c3 := w 0 10, c4 := w 0 11 } }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.drain

/--
info: def Cryptix.CertiAkita.WideMemory.old : Cryptix.CertiAkita.WideMemory.Row → Cryptix.CertiAkita.WideMemory.Entry :=
fun w =>
  { addr := Cryptix.CertiAkita.WideMemory.address w, time := Cryptix.CertiAkita.WideMemory.memPrev w,
    value := Cryptix.CertiAkita.WideMemory.before w }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.old

/--
info: def Cryptix.CertiAkita.WideMemory.fresh : Cryptix.CertiAkita.WideMemory.Row → Cryptix.CertiAkita.WideMemory.Entry :=
fun w =>
  { addr := Cryptix.CertiAkita.WideMemory.address w, time := Cryptix.CertiAkita.WideMemory.tsNew w,
    value := if w 2 10 = 1 then Cryptix.CertiAkita.WideMemory.store w else Cryptix.CertiAkita.WideMemory.before w }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.fresh

/--
info: def Cryptix.CertiAkita.WideMemory.positive : List Cryptix.CertiAkita.WideMemory.Row →
  List Cryptix.CertiAkita.WideMemory.Entry :=
fun trace =>
  List.map Cryptix.CertiAkita.WideMemory.initial (Cryptix.CertiAkita.WideMemory.cells trace) ++
    List.map Cryptix.CertiAkita.WideMemory.fresh (Cryptix.CertiAkita.WideMemory.accesses trace)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.positive

/--
info: def Cryptix.CertiAkita.WideMemory.negative : List Cryptix.CertiAkita.WideMemory.Row →
  List Cryptix.CertiAkita.WideMemory.Entry :=
fun trace =>
  List.map Cryptix.CertiAkita.WideMemory.drain (Cryptix.CertiAkita.WideMemory.cells trace) ++
    List.map Cryptix.CertiAkita.WideMemory.old (Cryptix.CertiAkita.WideMemory.accesses trace)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.negative

/--
info: def Cryptix.CertiAkita.WideMemory.Exact : List Cryptix.CertiAkita.WideMemory.Row → Prop :=
fun trace =>
  (List.map Cryptix.CertiAkita.WideMemory.Entry.tagged (Cryptix.CertiAkita.WideMemory.positive trace)).Perm
    (List.map Cryptix.CertiAkita.WideMemory.Entry.tagged (Cryptix.CertiAkita.WideMemory.negative trace))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.Exact

/--
info: structure Cryptix.CertiAkita.WideMemory.Inputs (trace : List Cryptix.CertiAkita.WideMemory.Row) : Prop
number of parameters: 1
fields:
  Cryptix.CertiAkita.WideMemory.Inputs.memory : ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
      w ∈ trace →
        Cryptix.CertiAkita.WideMemory.cell w →
          Cryptix.CertiAkita.WideLimb.Checked24 (w 0 0) (w 0 1) (w 0 2) ∧
            Cryptix.CertiAkita.WideLimb.Checked32 (w 0 3) (w 0 4) (w 0 5) (w 0 6)
  Cryptix.CertiAkita.WideMemory.Inputs.access : ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
      w ∈ trace →
        Cryptix.CertiAkita.WideMemory.enabled w →
          Cryptix.CertiAkita.WideLimb.Checked32 (w 1 0) (w 1 12) (w 1 13) (w 1 14) ∧
            Cryptix.CertiAkita.WideLimb.Checked32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8)
constructor:
  Cryptix.CertiAkita.WideMemory.Inputs.mk {trace : List Cryptix.CertiAkita.WideMemory.Row}
    (memory :
      ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
        w ∈ trace →
          Cryptix.CertiAkita.WideMemory.cell w →
            Cryptix.CertiAkita.WideLimb.Checked24 (w 0 0) (w 0 1) (w 0 2) ∧
              Cryptix.CertiAkita.WideLimb.Checked32 (w 0 3) (w 0 4) (w 0 5) (w 0 6))
    (access :
      ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
        w ∈ trace →
          Cryptix.CertiAkita.WideMemory.enabled w →
            Cryptix.CertiAkita.WideLimb.Checked32 (w 1 0) (w 1 12) (w 1 13) (w 1 14) ∧
              Cryptix.CertiAkita.WideLimb.Checked32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8)) :
    Cryptix.CertiAkita.WideMemory.Inputs trace
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.Inputs

/--
info: structure Cryptix.CertiAkita.WideMemory.Checked (trace : List Cryptix.CertiAkita.WideMemory.Row) : Prop
number of parameters: 1
parents:
  Cryptix.CertiAkita.WideMemory.Checked.toInputs : Cryptix.CertiAkita.WideMemory.Inputs trace
fields:
  Cryptix.CertiAkita.WideMemory.Inputs.memory : ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
      w ∈ trace →
        Cryptix.CertiAkita.WideMemory.cell w →
          Cryptix.CertiAkita.WideLimb.Checked24 (w 0 0) (w 0 1) (w 0 2) ∧
            Cryptix.CertiAkita.WideLimb.Checked32 (w 0 3) (w 0 4) (w 0 5) (w 0 6)
  Cryptix.CertiAkita.WideMemory.Inputs.access : ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
      w ∈ trace →
        Cryptix.CertiAkita.WideMemory.enabled w →
          Cryptix.CertiAkita.WideLimb.Checked32 (w 1 0) (w 1 12) (w 1 13) (w 1 14) ∧
            Cryptix.CertiAkita.WideLimb.Checked32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8)
  Cryptix.CertiAkita.WideMemory.Checked.bus : Cryptix.CertiAkita.WideMemory.Exact trace
constructor:
  Cryptix.CertiAkita.WideMemory.Checked.mk {trace : List Cryptix.CertiAkita.WideMemory.Row}
    (toInputs : Cryptix.CertiAkita.WideMemory.Inputs trace) (bus : Cryptix.CertiAkita.WideMemory.Exact trace) :
    Cryptix.CertiAkita.WideMemory.Checked trace
field notation resolution order:
  Cryptix.CertiAkita.WideMemory.Checked, Cryptix.CertiAkita.WideMemory.Inputs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.Checked

/--
info: inductive Cryptix.CertiAkita.WideMemory.FromInit : List Cryptix.CertiAkita.WideMemory.Row →
  Cryptix.CertiAkita.WideMemory.Entry → Prop
number of parameters: 1
constructors:
Cryptix.CertiAkita.WideMemory.FromInit.start : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  w ∈ Cryptix.CertiAkita.WideMemory.cells trace →
    Cryptix.CertiAkita.WideMemory.FromInit trace (Cryptix.CertiAkita.WideMemory.initial w)
Cryptix.CertiAkita.WideMemory.FromInit.advance : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
    Cryptix.CertiAkita.WideMemory.FromInit trace (Cryptix.CertiAkita.WideMemory.old w) →
      Cryptix.CertiAkita.WideMemory.FromInit trace (Cryptix.CertiAkita.WideMemory.fresh w)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.FromInit

/--
info: inductive Cryptix.CertiAkita.WideMemory.ToFinal : List Cryptix.CertiAkita.WideMemory.Row →
  Cryptix.CertiAkita.WideMemory.Entry → Prop
number of parameters: 1
constructors:
Cryptix.CertiAkita.WideMemory.ToFinal.stop : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  w ∈ Cryptix.CertiAkita.WideMemory.cells trace →
    Cryptix.CertiAkita.WideMemory.ToFinal trace (Cryptix.CertiAkita.WideMemory.drain w)
Cryptix.CertiAkita.WideMemory.ToFinal.follow : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
    Cryptix.CertiAkita.WideMemory.ToFinal trace (Cryptix.CertiAkita.WideMemory.fresh w) →
      Cryptix.CertiAkita.WideMemory.ToFinal trace (Cryptix.CertiAkita.WideMemory.old w)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.ToFinal

/--
info: def Cryptix.CertiAkita.WideMemory.InitExact : List Cryptix.CertiAkita.WideMemory.Row → ℕ → Prop :=
fun trace size =>
  ((Cryptix.CertiWHIR.Ext5Air.tagMemInit, 0) ::
        List.map (fun m => (Cryptix.CertiWHIR.Ext5Air.tagMemInit, m 0 0 + 1))
          (Cryptix.CertiAkita.WideMemory.cells trace)).Perm
    ((Cryptix.CertiWHIR.Ext5Air.tagMemInit, Cryptix.CertiFRI.P3.Goldilocks.ofNat size) ::
      List.map (fun m => (Cryptix.CertiWHIR.Ext5Air.tagMemInit, m 0 0)) (Cryptix.CertiAkita.WideMemory.cells trace))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.InitExact

/--
info: def Cryptix.CertiAkita.WideMemory.addresses : List Cryptix.CertiAkita.WideMemory.Row → List ℕ :=
fun trace => List.map (fun m => (m 0 0).toNat) (Cryptix.CertiAkita.WideMemory.cells trace)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.addresses

/--
info: @[reducible] def Cryptix.CertiAkita.WideMemory.Item : Type :=
Cryptix.CertiFRI.P3.Fp5Model × List Cryptix.CertiFRI.P3.Fp5Model
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.Item

/--
info: def Cryptix.CertiAkita.WideMemory.matching : {K : Type} → [Field K] → List K → K × List K → Bool :=
fun {K} [Field K] args it =>
  decide (Cryptix.CertiFRI.Stark.Model.fpPoly it.2 = Cryptix.CertiFRI.Stark.Model.fpPoly args)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.matching

/--
info: def Cryptix.CertiAkita.WideMemory.signed : {A : Type} →
  (A → List Cryptix.CertiFRI.P3.Fp5Model) → List A → List A → List Cryptix.CertiAkita.WideMemory.Item :=
fun {A} encode pos neg => List.map (fun x => (1, encode x)) pos ++ List.map (fun x => (-1, encode x)) neg
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.signed

/--
info: def Cryptix.CertiAkita.WideMemory.Entry.encode : Cryptix.CertiAkita.WideMemory.Entry →
  List Cryptix.CertiFRI.P3.Fp5Model :=
fun e =>
  [↑Cryptix.CertiWHIR.Ext5Air.tagMem, Cryptix.CertiAkita.WideSupply.embed e.addr,
    Cryptix.CertiAkita.WideSupply.embed e.time, Cryptix.CertiAkita.WideSupply.embed e.value.c0,
    Cryptix.CertiAkita.WideSupply.embed e.value.c1, Cryptix.CertiAkita.WideSupply.embed e.value.c2,
    Cryptix.CertiAkita.WideSupply.embed e.value.c3, Cryptix.CertiAkita.WideSupply.embed e.value.c4]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.Entry.encode

/--
info: def Cryptix.CertiAkita.WideMemory.initCode : Cryptix.CertiFRI.P3.Goldilocks → List Cryptix.CertiFRI.P3.Fp5Model :=
fun addr => [↑Cryptix.CertiWHIR.Ext5Air.tagMemInit, Cryptix.CertiAkita.WideSupply.embed addr]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.initCode

/--
info: def Cryptix.CertiAkita.WideMemory.memoryItems : List Cryptix.CertiAkita.WideMemory.Row →
  List Cryptix.CertiAkita.WideMemory.Item :=
fun trace =>
  Cryptix.CertiAkita.WideMemory.signed Cryptix.CertiAkita.WideMemory.Entry.encode
    (Cryptix.CertiAkita.WideMemory.positive trace) (Cryptix.CertiAkita.WideMemory.negative trace)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.memoryItems

/--
info: def Cryptix.CertiAkita.WideMemory.initItems : List Cryptix.CertiAkita.WideMemory.Row →
  ℕ → List Cryptix.CertiAkita.WideMemory.Item :=
fun trace size =>
  Cryptix.CertiAkita.WideMemory.signed Cryptix.CertiAkita.WideMemory.initCode
    (0 :: List.map (fun w => w 0 0 + 1) (Cryptix.CertiAkita.WideMemory.cells trace))
    (Cryptix.CertiFRI.P3.Goldilocks.ofNat size :: List.map (fun w => w 0 0) (Cryptix.CertiAkita.WideMemory.cells trace))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.initItems

/--
info: def Cryptix.CertiAkita.WideMemory.first : Cryptix.CertiAkita.WideMemory.Item → Cryptix.CertiFRI.P3.Fp5Model :=
fun it => it.2.head?.getD 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.first

/--
info: def Cryptix.CertiAkita.WideMemory.Tagged : Cryptix.CertiFRI.P3.Fp5Model →
  List Cryptix.CertiAkita.WideMemory.Item → Prop :=
fun t xs => ∀ it ∈ xs, Cryptix.CertiAkita.WideMemory.first it = t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.Tagged

/--
info: def Cryptix.CertiAkita.WideMemory.Apart : Cryptix.CertiFRI.P3.Fp5Model →
  List Cryptix.CertiAkita.WideMemory.Item → Prop :=
fun t xs => ∀ it ∈ xs, Cryptix.CertiAkita.WideMemory.first it ≠ t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.Apart

/--
info: def Cryptix.CertiAkita.WideMemory.bucket : {K : Type} → [inst : Field K] → Polynomial K → K × List K → Bool :=
fun {K} [Field K] p it => decide (Cryptix.CertiFRI.Stark.Model.fpPoly it.2 = p)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.bucket

/--
info: def Cryptix.CertiAkita.WideMemory.mass : Polynomial Cryptix.CertiFRI.P3.Fp5Model →
  List Cryptix.CertiAkita.WideMemory.Item → Cryptix.CertiFRI.P3.Fp5Model :=
fun p xs => (List.map Prod.fst (List.filter (Cryptix.CertiAkita.WideMemory.bucket p) xs)).sum
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.mass

/--
info: structure Cryptix.CertiAkita.WideMemory.Layout (trace : List Cryptix.CertiAkita.WideMemory.Row) (size : ℕ)
  (other : List Cryptix.CertiAkita.WideSupply.Triple) (rest all : List Cryptix.CertiAkita.WideMemory.Item) : Prop
number of parameters: 5
fields:
  Cryptix.CertiAkita.WideMemory.Layout.order : all.Perm
      (Cryptix.CertiAkita.WideSupply.bus trace other ++
        (Cryptix.CertiAkita.WideMemory.memoryItems trace ++
          (Cryptix.CertiAkita.WideMemory.initItems trace size ++ rest)))
  Cryptix.CertiAkita.WideMemory.Layout.xorFree : Cryptix.CertiAkita.WideMemory.Apart (↑Cryptix.CertiWHIR.Ext5Air.tagXor)
      rest
  Cryptix.CertiAkita.WideMemory.Layout.memoryFree : Cryptix.CertiAkita.WideMemory.Apart
      (↑Cryptix.CertiWHIR.Ext5Air.tagMem) rest
  Cryptix.CertiAkita.WideMemory.Layout.initFree : Cryptix.CertiAkita.WideMemory.Apart
      (↑Cryptix.CertiWHIR.Ext5Air.tagMemInit) rest
constructor:
  Cryptix.CertiAkita.WideMemory.Layout.mk {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
    {other : List Cryptix.CertiAkita.WideSupply.Triple} {rest all : List Cryptix.CertiAkita.WideMemory.Item}
    (order :
      all.Perm
        (Cryptix.CertiAkita.WideSupply.bus trace other ++
          (Cryptix.CertiAkita.WideMemory.memoryItems trace ++
            (Cryptix.CertiAkita.WideMemory.initItems trace size ++ rest))))
    (xorFree : Cryptix.CertiAkita.WideMemory.Apart (↑Cryptix.CertiWHIR.Ext5Air.tagXor) rest)
    (memoryFree : Cryptix.CertiAkita.WideMemory.Apart (↑Cryptix.CertiWHIR.Ext5Air.tagMem) rest)
    (initFree : Cryptix.CertiAkita.WideMemory.Apart (↑Cryptix.CertiWHIR.Ext5Air.tagMemInit) rest) :
    Cryptix.CertiAkita.WideMemory.Layout trace size other rest all
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.Layout

/--
info: def Cryptix.CertiAkita.WideMemory.through : ℕ → ℕ → Cryptix.CertiAkita.WideMemory.Entry → Bool :=
fun a t e => e.addr.toNat == a && decide (e.time.toNat ≤ t)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.through

/--
info: def Cryptix.CertiAkita.WideMemory.crosses : ℕ → ℕ → Cryptix.CertiAkita.WideMemory.Row → Bool :=
fun a t w =>
  Cryptix.CertiAkita.WideMemory.through a t (Cryptix.CertiAkita.WideMemory.old w) &&
    !Cryptix.CertiAkita.WideMemory.through a t (Cryptix.CertiAkita.WideMemory.fresh w)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.crosses

/--
info: def Cryptix.CertiAkita.WideMemory.WroteBefore : List Cryptix.CertiAkita.WideMemory.Row →
  Cryptix.CertiFRI.P3.Goldilocks → ℕ → Cryptix.CertiAkita.WideMemory.Row → Prop :=
fun trace a t v =>
  v ∈ Cryptix.CertiAkita.WideMemory.accesses trace ∧
    v 2 10 = 1 ∧ Cryptix.CertiAkita.WideMemory.address v = a ∧ (Cryptix.CertiAkita.WideMemory.step v).toNat < t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.WroteBefore

/--
info: def Cryptix.CertiAkita.WideMemory.Latest : List Cryptix.CertiAkita.WideMemory.Row →
  Cryptix.CertiFRI.P3.Goldilocks → ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5 → Prop :=
fun trace a t value =>
  (value = 0 ∧ ∀ (v : Cryptix.CertiAkita.WideMemory.Row), ¬Cryptix.CertiAkita.WideMemory.WroteBefore trace a t v) ∨
    ∃ v,
      Cryptix.CertiAkita.WideMemory.WroteBefore trace a t v ∧
        value = Cryptix.CertiAkita.WideMemory.store v ∧
          ∀ (u : Cryptix.CertiAkita.WideMemory.Row),
            Cryptix.CertiAkita.WideMemory.WroteBefore trace a t u →
              (Cryptix.CertiAkita.WideMemory.step u).toNat ≤ (Cryptix.CertiAkita.WideMemory.step v).toNat
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.Latest

/--
info: structure Cryptix.CertiAkita.WideMemory.Sound (trace : List Cryptix.CertiAkita.WideMemory.Row) (size : ℕ) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.WideMemory.Sound.coverage : (Cryptix.CertiAkita.WideMemory.addresses trace).Perm (List.range size)
  Cryptix.CertiAkita.WideMemory.Sound.times : ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
      w ∈ trace →
        Cryptix.CertiAkita.WideMemory.enabled w →
          Cryptix.CertiAkita.WideLimb.Prior (Cryptix.CertiAkita.WideMemory.memPrev w) ∧
            (Cryptix.CertiAkita.WideMemory.dt w).toNat =
                (Cryptix.CertiAkita.WideMemory.step w).toNat - (Cryptix.CertiAkita.WideMemory.memPrev w).toNat ∧
              (Cryptix.CertiAkita.WideMemory.memPrev w).toNat ≤ (Cryptix.CertiAkita.WideMemory.step w).toNat ∧
                (Cryptix.CertiAkita.WideMemory.tsNew w).toNat = (Cryptix.CertiAkita.WideMemory.step w).toNat + 1 ∧
                  (Cryptix.CertiAkita.WideMemory.memPrev w).toNat < (Cryptix.CertiAkita.WideMemory.tsNew w).toNat ∧
                    (Cryptix.CertiAkita.WideMemory.tsNew w).toNat < 2 ^ 32 ∧
                      (Cryptix.CertiAkita.WideMemory.step w).toNat < 2 ^ 32 - 1
  Cryptix.CertiAkita.WideMemory.Sound.bounds : ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
      w ∈ trace → Cryptix.CertiAkita.WideMemory.enabled w → (Cryptix.CertiAkita.WideMemory.address w).toNat < size
  Cryptix.CertiAkita.WideMemory.Sound.separate : ∀ {v w : Cryptix.CertiAkita.WideMemory.Row},
      v ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
        w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
          Cryptix.CertiAkita.WideMemory.address v = Cryptix.CertiAkita.WideMemory.address w →
            v ≠ w →
              (Cryptix.CertiAkita.WideMemory.tsNew v).toNat ≤ (Cryptix.CertiAkita.WideMemory.memPrev w).toNat ∨
                (Cryptix.CertiAkita.WideMemory.tsNew w).toNat ≤ (Cryptix.CertiAkita.WideMemory.memPrev v).toNat
  Cryptix.CertiAkita.WideMemory.Sound.read : ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
      w ∈ trace →
        Cryptix.CertiAkita.WideMemory.enabled w →
          Cryptix.CertiAkita.WideMemory.Latest trace (Cryptix.CertiAkita.WideMemory.address w)
            (Cryptix.CertiAkita.WideMemory.step w).toNat (Cryptix.CertiAkita.WideMemory.before w)
  Cryptix.CertiAkita.WideMemory.Sound.final : ∀ {m : Cryptix.CertiAkita.WideMemory.Row},
      m ∈ trace →
        Cryptix.CertiAkita.WideMemory.cell m →
          Cryptix.CertiAkita.WideMemory.Latest trace (m 0 0) (2 ^ 32) (Cryptix.CertiAkita.WideMemory.drain m).value
  Cryptix.CertiAkita.WideMemory.Sound.unique : ∀ {addr : Cryptix.CertiFRI.P3.Goldilocks} {t : ℕ}
      {x y : Cryptix.CertiFRI.P3.GoldilocksExt5},
      Cryptix.CertiAkita.WideMemory.Latest trace addr t x → Cryptix.CertiAkita.WideMemory.Latest trace addr t y → x = y
constructor:
  Cryptix.CertiAkita.WideMemory.Sound.mk {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
    (coverage : (Cryptix.CertiAkita.WideMemory.addresses trace).Perm (List.range size))
    (times :
      ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
        w ∈ trace →
          Cryptix.CertiAkita.WideMemory.enabled w →
            Cryptix.CertiAkita.WideLimb.Prior (Cryptix.CertiAkita.WideMemory.memPrev w) ∧
              (Cryptix.CertiAkita.WideMemory.dt w).toNat =
                  (Cryptix.CertiAkita.WideMemory.step w).toNat - (Cryptix.CertiAkita.WideMemory.memPrev w).toNat ∧
                (Cryptix.CertiAkita.WideMemory.memPrev w).toNat ≤ (Cryptix.CertiAkita.WideMemory.step w).toNat ∧
                  (Cryptix.CertiAkita.WideMemory.tsNew w).toNat = (Cryptix.CertiAkita.WideMemory.step w).toNat + 1 ∧
                    (Cryptix.CertiAkita.WideMemory.memPrev w).toNat < (Cryptix.CertiAkita.WideMemory.tsNew w).toNat ∧
                      (Cryptix.CertiAkita.WideMemory.tsNew w).toNat < 2 ^ 32 ∧
                        (Cryptix.CertiAkita.WideMemory.step w).toNat < 2 ^ 32 - 1)
    (bounds :
      ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
        w ∈ trace → Cryptix.CertiAkita.WideMemory.enabled w → (Cryptix.CertiAkita.WideMemory.address w).toNat < size)
    (separate :
      ∀ {v w : Cryptix.CertiAkita.WideMemory.Row},
        v ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
          w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
            Cryptix.CertiAkita.WideMemory.address v = Cryptix.CertiAkita.WideMemory.address w →
              v ≠ w →
                (Cryptix.CertiAkita.WideMemory.tsNew v).toNat ≤ (Cryptix.CertiAkita.WideMemory.memPrev w).toNat ∨
                  (Cryptix.CertiAkita.WideMemory.tsNew w).toNat ≤ (Cryptix.CertiAkita.WideMemory.memPrev v).toNat)
    (read :
      ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
        w ∈ trace →
          Cryptix.CertiAkita.WideMemory.enabled w →
            Cryptix.CertiAkita.WideMemory.Latest trace (Cryptix.CertiAkita.WideMemory.address w)
              (Cryptix.CertiAkita.WideMemory.step w).toNat (Cryptix.CertiAkita.WideMemory.before w))
    (final :
      ∀ {m : Cryptix.CertiAkita.WideMemory.Row},
        m ∈ trace →
          Cryptix.CertiAkita.WideMemory.cell m →
            Cryptix.CertiAkita.WideMemory.Latest trace (m 0 0) (2 ^ 32) (Cryptix.CertiAkita.WideMemory.drain m).value)
    (unique :
      ∀ {addr : Cryptix.CertiFRI.P3.Goldilocks} {t : ℕ} {x y : Cryptix.CertiFRI.P3.GoldilocksExt5},
        Cryptix.CertiAkita.WideMemory.Latest trace addr t x →
          Cryptix.CertiAkita.WideMemory.Latest trace addr t y → x = y) :
    Cryptix.CertiAkita.WideMemory.Sound trace size
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideMemory.Sound

/--
info: Cryptix.CertiAkita.WideMemory.Entry.tagged_injective : Function.Injective Cryptix.CertiAkita.WideMemory.Entry.tagged
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Entry.tagged_injective

/--
info: @Cryptix.CertiAkita.WideMemory.exact_iff : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Exact trace ↔
    (Cryptix.CertiAkita.WideMemory.positive trace).Perm (Cryptix.CertiAkita.WideMemory.negative trace)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.exact_iff

/--
info: @Cryptix.CertiAkita.WideMemory.mem_cell : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  w ∈ Cryptix.CertiAkita.WideMemory.cells trace ↔ w ∈ trace ∧ Cryptix.CertiAkita.WideMemory.cell w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.mem_cell

/--
info: @Cryptix.CertiAkita.WideMemory.mem_access : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  w ∈ Cryptix.CertiAkita.WideMemory.accesses trace ↔ w ∈ trace ∧ Cryptix.CertiAkita.WideMemory.enabled w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.mem_access

/--
info: @Cryptix.CertiAkita.WideMemory.produced : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {e : Cryptix.CertiAkita.WideMemory.Entry},
  e ∈ Cryptix.CertiAkita.WideMemory.positive trace ↔
    (∃ w ∈ Cryptix.CertiAkita.WideMemory.cells trace, Cryptix.CertiAkita.WideMemory.initial w = e) ∨
      ∃ w ∈ Cryptix.CertiAkita.WideMemory.accesses trace, Cryptix.CertiAkita.WideMemory.fresh w = e
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.produced

/--
info: @Cryptix.CertiAkita.WideMemory.consumed : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {e : Cryptix.CertiAkita.WideMemory.Entry},
  e ∈ Cryptix.CertiAkita.WideMemory.negative trace ↔
    (∃ w ∈ Cryptix.CertiAkita.WideMemory.cells trace, Cryptix.CertiAkita.WideMemory.drain w = e) ∨
      ∃ w ∈ Cryptix.CertiAkita.WideMemory.accesses trace, Cryptix.CertiAkita.WideMemory.old w = e
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.consumed

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.matching : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {e : Cryptix.CertiAkita.WideMemory.Entry},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    (e ∈ Cryptix.CertiAkita.WideMemory.positive trace ↔ e ∈ Cryptix.CertiAkita.WideMemory.negative trace)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.matching

/--
info: @Cryptix.CertiAkita.WideMemory.Inputs.cell_bounds : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Inputs trace →
    w ∈ Cryptix.CertiAkita.WideMemory.cells trace → (w 0 0).toNat < 2 ^ 24 ∧ (w 0 3).toNat < 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Inputs.cell_bounds

/--
info: @Cryptix.CertiAkita.WideMemory.Inputs.access_clock : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Inputs trace →
    w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
      Cryptix.CertiAkita.WideLimb.Clock (Cryptix.CertiAkita.WideMemory.step w) ∧
        Cryptix.CertiAkita.WideLimb.Clock (Cryptix.CertiAkita.WideMemory.dt w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Inputs.access_clock

/--
info: @Cryptix.CertiAkita.WideMemory.Inputs.provenance : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {e : Cryptix.CertiAkita.WideMemory.Entry},
  Cryptix.CertiAkita.WideMemory.Inputs trace →
    e ∈ Cryptix.CertiAkita.WideMemory.positive trace → Cryptix.CertiAkita.WideLimb.Prior e.time
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Inputs.provenance

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.old_produced : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
      Cryptix.CertiAkita.WideMemory.old w ∈ Cryptix.CertiAkita.WideMemory.positive trace
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.old_produced

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.prior : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
      Cryptix.CertiAkita.WideLimb.Prior (Cryptix.CertiAkita.WideMemory.memPrev w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.prior

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.transition : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
      (Cryptix.CertiAkita.WideMemory.step w).toNat =
          (Cryptix.CertiAkita.WideMemory.memPrev w).toNat + (Cryptix.CertiAkita.WideMemory.dt w).toNat ∧
        (Cryptix.CertiAkita.WideMemory.memPrev w).toNat ≤ (Cryptix.CertiAkita.WideMemory.step w).toNat ∧
          (Cryptix.CertiAkita.WideMemory.tsNew w).toNat = (Cryptix.CertiAkita.WideMemory.step w).toNat + 1 ∧
            (Cryptix.CertiAkita.WideMemory.memPrev w).toNat < (Cryptix.CertiAkita.WideMemory.tsNew w).toNat ∧
              Cryptix.CertiAkita.WideLimb.Prior (Cryptix.CertiAkita.WideMemory.tsNew w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.transition

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.consumer_lt : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {e : Cryptix.CertiAkita.WideMemory.Entry},
  Cryptix.CertiAkita.WideMemory.Checked trace → e ∈ Cryptix.CertiAkita.WideMemory.negative trace → e.time.toNat < 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.consumer_lt

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.producer_lt : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {e : Cryptix.CertiAkita.WideMemory.Entry},
  Cryptix.CertiAkita.WideMemory.Checked trace → e ∈ Cryptix.CertiAkita.WideMemory.positive trace → e.time.toNat < 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.producer_lt

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.successor_lt : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    w ∈ Cryptix.CertiAkita.WideMemory.accesses trace → (Cryptix.CertiAkita.WideMemory.tsNew w).toNat < 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.successor_lt

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.ordered : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
      (Cryptix.CertiAkita.WideMemory.dt w).toNat =
          (Cryptix.CertiAkita.WideMemory.step w).toNat - (Cryptix.CertiAkita.WideMemory.memPrev w).toNat ∧
        (Cryptix.CertiAkita.WideMemory.memPrev w).toNat ≤ (Cryptix.CertiAkita.WideMemory.step w).toNat ∧
          (Cryptix.CertiAkita.WideMemory.tsNew w).toNat = (Cryptix.CertiAkita.WideMemory.step w).toNat + 1 ∧
            (Cryptix.CertiAkita.WideMemory.memPrev w).toNat < (Cryptix.CertiAkita.WideMemory.tsNew w).toNat ∧
              (Cryptix.CertiAkita.WideMemory.tsNew w).toNat < 2 ^ 32 ∧
                (Cryptix.CertiAkita.WideMemory.step w).toNat < 2 ^ 32 - 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.ordered

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.enabled_order : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    w ∈ trace →
      Cryptix.CertiAkita.WideMemory.enabled w →
        Cryptix.CertiAkita.WideLimb.Prior (w 2 5) ∧
          (w 1 0 - w 2 5).toNat = (w 1 0).toNat - (w 2 5).toNat ∧
            (w 2 5).toNat ≤ (w 1 0).toNat ∧
              (w 1 0 + 1).toNat = (w 1 0).toNat + 1 ∧
                (w 2 5).toNat < (w 1 0 + 1).toNat ∧ (w 1 0 + 1).toNat < 2 ^ 32 ∧ (w 1 0).toNat < 2 ^ 32 - 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.enabled_order

/--
info: @Cryptix.CertiAkita.WideMemory.FromInit.origin : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {e : Cryptix.CertiAkita.WideMemory.Entry},
  Cryptix.CertiAkita.WideMemory.FromInit trace e → ∃ m ∈ Cryptix.CertiAkita.WideMemory.cells trace, m 0 0 = e.addr
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.FromInit.origin

/--
info: @Cryptix.CertiAkita.WideMemory.ToFinal.destination : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {e : Cryptix.CertiAkita.WideMemory.Entry},
  Cryptix.CertiAkita.WideMemory.ToFinal trace e → ∃ m ∈ Cryptix.CertiAkita.WideMemory.cells trace, m 0 0 = e.addr
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.ToFinal.destination

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.backward : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {e : Cryptix.CertiAkita.WideMemory.Entry},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    e ∈ Cryptix.CertiAkita.WideMemory.positive trace → Cryptix.CertiAkita.WideMemory.FromInit trace e
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.backward

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.forward : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {e : Cryptix.CertiAkita.WideMemory.Entry},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    e ∈ Cryptix.CertiAkita.WideMemory.negative trace → Cryptix.CertiAkita.WideMemory.ToFinal trace e
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.forward

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.origin : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
      ∃ m ∈ Cryptix.CertiAkita.WideMemory.cells trace, m 0 0 = Cryptix.CertiAkita.WideMemory.address w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.origin

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.address_lt : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    w ∈ Cryptix.CertiAkita.WideMemory.accesses trace → (Cryptix.CertiAkita.WideMemory.address w).toNat < 2 ^ 24
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.address_lt

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.value_source : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {e : Cryptix.CertiAkita.WideMemory.Entry},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    Cryptix.CertiAkita.WideMemory.FromInit trace e →
      e.value = 0 ∨
        ∃ v ∈ Cryptix.CertiAkita.WideMemory.accesses trace,
          v 2 10 = 1 ∧
            Cryptix.CertiAkita.WideMemory.address v = e.addr ∧
              (Cryptix.CertiAkita.WideMemory.tsNew v).toNat ≤ e.time.toNat ∧
                Cryptix.CertiAkita.WideMemory.store v = e.value
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.value_source

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.old_source : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
      Cryptix.CertiAkita.WideMemory.before w = 0 ∨
        ∃ v ∈ Cryptix.CertiAkita.WideMemory.accesses trace,
          v 2 10 = 1 ∧
            Cryptix.CertiAkita.WideMemory.address v = Cryptix.CertiAkita.WideMemory.address w ∧
              (Cryptix.CertiAkita.WideMemory.step v).toNat < (Cryptix.CertiAkita.WideMemory.step w).toNat ∧
                Cryptix.CertiAkita.WideMemory.store v = Cryptix.CertiAkita.WideMemory.before w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.old_source

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.paths : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    w ∈ trace →
      Cryptix.CertiAkita.WideMemory.enabled w →
        Cryptix.CertiAkita.WideMemory.FromInit trace (Cryptix.CertiAkita.WideMemory.old w) ∧
          Cryptix.CertiAkita.WideMemory.ToFinal trace (Cryptix.CertiAkita.WideMemory.fresh w) ∧
            (w 1 3 + w 1 19).toNat < 2 ^ 24
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.paths

/--
info: @Cryptix.CertiAkita.WideMemory.range_of_flow : ∀ {xs : List ℕ} {size : ℕ},
  (0 :: List.map Nat.succ xs).Perm (size :: xs) → xs.Perm (List.range size)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.range_of_flow

/--
info: @Cryptix.CertiAkita.WideMemory.Inputs.addresses_perm : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ},
  Cryptix.CertiAkita.WideMemory.InitExact trace size →
    size ≤ 2 ^ 24 →
      Cryptix.CertiAkita.WideMemory.Inputs trace →
        (Cryptix.CertiAkita.WideMemory.addresses trace).Perm (List.range size)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Inputs.addresses_perm

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.size_eq : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ},
  Cryptix.CertiAkita.WideMemory.InitExact trace size →
    size ≤ 2 ^ 24 →
      Cryptix.CertiAkita.WideMemory.Checked trace → (Cryptix.CertiAkita.WideMemory.cells trace).length = size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.size_eq

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.distinct : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ},
  Cryptix.CertiAkita.WideMemory.InitExact trace size →
    size ≤ 2 ^ 24 → Cryptix.CertiAkita.WideMemory.Checked trace → (Cryptix.CertiAkita.WideMemory.addresses trace).Nodup
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.distinct

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.contains : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ},
  Cryptix.CertiAkita.WideMemory.InitExact trace size →
    size ≤ 2 ^ 24 →
      Cryptix.CertiAkita.WideMemory.Checked trace →
        ∀ (a : ℕ), (∃ m ∈ Cryptix.CertiAkita.WideMemory.cells trace, (m 0 0).toNat = a) ↔ a < size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.contains

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.in_bounds : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row} {size : ℕ},
  Cryptix.CertiAkita.WideMemory.InitExact trace size →
    size ≤ 2 ^ 24 →
      Cryptix.CertiAkita.WideMemory.Checked trace →
        w ∈ trace → Cryptix.CertiAkita.WideMemory.enabled w → (w 1 3 + w 1 19).toNat < size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.in_bounds

/--
info: @Cryptix.CertiAkita.WideMemory.matching_iff : ∀ {K : Type} [inst : Field K] (args : List K) (it : K × List K),
  Cryptix.CertiAkita.WideMemory.matching args it = true ↔
    Cryptix.CertiFRI.Stark.Model.fpPoly it.2 = Cryptix.CertiFRI.Stark.Model.fpPoly args
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.matching_iff

/--
info: @Cryptix.CertiAkita.WideMemory.weight : ∀ {A : Type} (encode : A → List Cryptix.CertiFRI.P3.Fp5Model)
  [inst : DecidableEq A],
  Function.Injective (Cryptix.CertiFRI.Stark.Model.fpPoly ∘ encode) →
    ∀ (x : A) (v : Cryptix.CertiFRI.P3.Fp5Model) (xs : List A),
      (List.map Prod.fst
            (List.filter (Cryptix.CertiAkita.WideMemory.matching (encode x))
              (List.map (fun y => (v, encode y)) xs))).sum =
        ↑(List.count x xs) * v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.weight

/--
info: @Cryptix.CertiAkita.WideMemory.perm_of_balance : ∀ {A : Type} (encode : A → List Cryptix.CertiFRI.P3.Fp5Model),
  Function.Injective encode →
    (∀ (x y : A), (encode x).length = (encode y).length) →
      ∀ {pos neg : List A},
        pos.length < Cryptix.CertiFRI.P3.Goldilocks.order →
          neg.length < Cryptix.CertiFRI.P3.Goldilocks.order →
            Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideMemory.signed encode pos neg) → pos.Perm neg
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.perm_of_balance

/--
info: Cryptix.CertiAkita.WideMemory.Entry.encode_injective : Function.Injective Cryptix.CertiAkita.WideMemory.Entry.encode
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Entry.encode_injective

/--
info: Cryptix.CertiAkita.WideMemory.initCode_injective : Function.Injective Cryptix.CertiAkita.WideMemory.initCode
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.initCode_injective

/--
info: @Cryptix.CertiAkita.WideMemory.short : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row},
  trace.length ≤ 2 ^ 32 →
    (Cryptix.CertiAkita.WideMemory.cells trace).length + (Cryptix.CertiAkita.WideMemory.accesses trace).length <
        Cryptix.CertiFRI.P3.Goldilocks.order ∧
      (Cryptix.CertiAkita.WideMemory.cells trace).length + 1 < Cryptix.CertiFRI.P3.Goldilocks.order
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.short

/--
info: @Cryptix.CertiAkita.WideMemory.memory_exact : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row},
  trace.length ≤ 2 ^ 32 →
    Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideMemory.memoryItems trace) →
      Cryptix.CertiAkita.WideMemory.Exact trace
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.memory_exact

/--
info: @Cryptix.CertiAkita.WideMemory.init_exact : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ},
  trace.length ≤ 2 ^ 32 →
    Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideMemory.initItems trace size) →
      Cryptix.CertiAkita.WideMemory.InitExact trace size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.init_exact

/--
info: @Cryptix.CertiAkita.WideMemory.checked_of_balance : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {other : List Cryptix.CertiAkita.WideSupply.Triple},
  trace.length ≤ 2 ^ 32 →
    other.length ≤ 32 * trace.length →
      Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideSupply.bus trace other) →
        Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideMemory.memoryItems trace) →
          Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideMemory.initItems trace size) →
            Cryptix.CertiAkita.WideMemory.Checked trace ∧ Cryptix.CertiAkita.WideMemory.InitExact trace size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.checked_of_balance

/--
info: @Cryptix.CertiAkita.WideMemory.access_of_balance : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {other : List Cryptix.CertiAkita.WideSupply.Triple},
  trace.length ≤ 2 ^ 32 →
    other.length ≤ 32 * trace.length →
      Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideSupply.bus trace other) →
        Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideMemory.memoryItems trace) →
          Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideMemory.initItems trace size) →
            size ≤ 2 ^ 24 →
              ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
                w ∈ trace →
                  Cryptix.CertiAkita.WideMemory.enabled w →
                    (w 1 3 + w 1 19).toNat < size ∧
                      (w 1 0 - w 2 5).toNat = (w 1 0).toNat - (w 2 5).toNat ∧
                        (w 2 5).toNat ≤ (w 1 0).toNat ∧
                          (w 1 0 + 1).toNat = (w 1 0).toNat + 1 ∧
                            (w 2 5).toNat < (w 1 0 + 1).toNat ∧ (w 1 0 + 1).toNat < 2 ^ 32 ∧ (w 1 0).toNat < 2 ^ 32 - 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.access_of_balance

/--
info: @Cryptix.CertiAkita.WideMemory.bucket_iff : ∀ {K : Type} [inst : Field K] (p : Polynomial K) (it : K × List K),
  Cryptix.CertiAkita.WideMemory.bucket p it = true ↔ Cryptix.CertiFRI.Stark.Model.fpPoly it.2 = p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.bucket_iff

/--
info: Cryptix.CertiAkita.WideMemory.first_eq : ∀ (it : Cryptix.CertiAkita.WideMemory.Item),
  Polynomial.eval 0 (Cryptix.CertiFRI.Stark.Model.fpPoly it.2) = Cryptix.CertiAkita.WideMemory.first it
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.first_eq

/--
info: Cryptix.CertiAkita.WideMemory.missing : ∀ (p : Polynomial Cryptix.CertiFRI.P3.Fp5Model)
  (xs : List Cryptix.CertiAkita.WideMemory.Item),
  (∀ it ∈ xs, Cryptix.CertiAkita.WideMemory.first it ≠ Polynomial.eval 0 p) →
    Cryptix.CertiAkita.WideMemory.mass p xs = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.missing

/--
info: @Cryptix.CertiAkita.WideMemory.permuted : ∀ {xs ys : List Cryptix.CertiAkita.WideMemory.Item},
  xs.Perm ys → Cryptix.CertiFRI.Stark.Model.Balanced xs → Cryptix.CertiFRI.Stark.Model.Balanced ys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.permuted

/--
info: @Cryptix.CertiAkita.WideMemory.split_balance : ∀ {xs ys : List Cryptix.CertiAkita.WideMemory.Item}
  {t : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.WideMemory.Tagged t xs →
    Cryptix.CertiAkita.WideMemory.Apart t ys →
      Cryptix.CertiFRI.Stark.Model.Balanced (xs ++ ys) →
        Cryptix.CertiFRI.Stark.Model.Balanced xs ∧ Cryptix.CertiFRI.Stark.Model.Balanced ys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.split_balance

/--
info: @Cryptix.CertiAkita.WideMemory.Tagged.apart : ∀ {xs : List Cryptix.CertiAkita.WideMemory.Item}
  {t u : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.WideMemory.Tagged t xs → t ≠ u → Cryptix.CertiAkita.WideMemory.Apart u xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Tagged.apart

/--
info: @Cryptix.CertiAkita.WideMemory.Apart.append : ∀ {xs ys : List Cryptix.CertiAkita.WideMemory.Item}
  {t : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiAkita.WideMemory.Apart t xs →
    Cryptix.CertiAkita.WideMemory.Apart t ys → Cryptix.CertiAkita.WideMemory.Apart t (xs ++ ys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Apart.append

/--
info: Cryptix.CertiAkita.WideMemory.xor_tag : ∀ (trace : List Cryptix.CertiAkita.WideMemory.Row)
  (other : List Cryptix.CertiAkita.WideSupply.Triple),
  Cryptix.CertiAkita.WideMemory.Tagged (↑Cryptix.CertiWHIR.Ext5Air.tagXor)
    (Cryptix.CertiAkita.WideSupply.bus trace other)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.xor_tag

/--
info: Cryptix.CertiAkita.WideMemory.memory_tag : ∀ (trace : List Cryptix.CertiAkita.WideMemory.Row),
  Cryptix.CertiAkita.WideMemory.Tagged (↑Cryptix.CertiWHIR.Ext5Air.tagMem)
    (Cryptix.CertiAkita.WideMemory.memoryItems trace)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.memory_tag

/--
info: Cryptix.CertiAkita.WideMemory.init_tag : ∀ (trace : List Cryptix.CertiAkita.WideMemory.Row) (size : ℕ),
  Cryptix.CertiAkita.WideMemory.Tagged (↑Cryptix.CertiWHIR.Ext5Air.tagMemInit)
    (Cryptix.CertiAkita.WideMemory.initItems trace size)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.init_tag

/--
info: Cryptix.CertiAkita.WideMemory.distinct_tags : ↑Cryptix.CertiWHIR.Ext5Air.tagMem ≠ ↑Cryptix.CertiWHIR.Ext5Air.tagXor ∧
  ↑Cryptix.CertiWHIR.Ext5Air.tagMemInit ≠ ↑Cryptix.CertiWHIR.Ext5Air.tagXor ∧
    ↑Cryptix.CertiWHIR.Ext5Air.tagMemInit ≠ ↑Cryptix.CertiWHIR.Ext5Air.tagMem
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.distinct_tags

/--
info: @Cryptix.CertiAkita.WideMemory.balances : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {other : List Cryptix.CertiAkita.WideSupply.Triple} {rest all : List Cryptix.CertiAkita.WideMemory.Item},
  Cryptix.CertiAkita.WideMemory.Layout trace size other rest all →
    Cryptix.CertiFRI.Stark.Model.Balanced all →
      Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideSupply.bus trace other) ∧
        Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideMemory.memoryItems trace) ∧
          Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiAkita.WideMemory.initItems trace size)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.balances

/--
info: @Cryptix.CertiAkita.WideMemory.checked_of_global : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {other : List Cryptix.CertiAkita.WideSupply.Triple} {rest all : List Cryptix.CertiAkita.WideMemory.Item},
  Cryptix.CertiAkita.WideMemory.Layout trace size other rest all →
    Cryptix.CertiFRI.Stark.Model.Balanced all →
      trace.length ≤ 2 ^ 32 →
        other.length ≤ 32 * trace.length →
          Cryptix.CertiAkita.WideMemory.Checked trace ∧ Cryptix.CertiAkita.WideMemory.InitExact trace size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.checked_of_global

/--
info: @Cryptix.CertiAkita.WideMemory.access_of_global : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {other : List Cryptix.CertiAkita.WideSupply.Triple} {rest all : List Cryptix.CertiAkita.WideMemory.Item},
  Cryptix.CertiAkita.WideMemory.Layout trace size other rest all →
    Cryptix.CertiFRI.Stark.Model.Balanced all →
      trace.length ≤ 2 ^ 32 →
        other.length ≤ 32 * trace.length →
          size ≤ 2 ^ 24 →
            ∀ {w : Cryptix.CertiAkita.WideMemory.Row},
              w ∈ trace →
                Cryptix.CertiAkita.WideMemory.enabled w →
                  (w 1 3 + w 1 19).toNat < size ∧
                    (w 1 0 - w 2 5).toNat = (w 1 0).toNat - (w 2 5).toNat ∧
                      (w 2 5).toNat ≤ (w 1 0).toNat ∧
                        (w 1 0 + 1).toNat = (w 1 0).toNat + 1 ∧
                          (w 2 5).toNat < (w 1 0 + 1).toNat ∧ (w 1 0 + 1).toNat < 2 ^ 32 ∧ (w 1 0).toNat < 2 ^ 32 - 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.access_of_global

/--
info: Cryptix.CertiAkita.WideMemory.through_iff : ∀ (a t : ℕ) (e : Cryptix.CertiAkita.WideMemory.Entry),
  Cryptix.CertiAkita.WideMemory.through a t e = true ↔ e.addr.toNat = a ∧ e.time.toNat ≤ t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.through_iff

/--
info: Cryptix.CertiAkita.WideMemory.crosses_iff : ∀ (a t : ℕ) (w : Cryptix.CertiAkita.WideMemory.Row),
  Cryptix.CertiAkita.WideMemory.crosses a t w = true ↔
    (Cryptix.CertiAkita.WideMemory.address w).toNat = a ∧
      (Cryptix.CertiAkita.WideMemory.memPrev w).toNat ≤ t ∧ t < (Cryptix.CertiAkita.WideMemory.tsNew w).toNat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.crosses_iff

/--
info: Cryptix.CertiAkita.WideMemory.initial_count : ∀ (trace : List Cryptix.CertiAkita.WideMemory.Row) (a t : ℕ),
  List.countP (Cryptix.CertiAkita.WideMemory.through a t)
      (List.map Cryptix.CertiAkita.WideMemory.initial (Cryptix.CertiAkita.WideMemory.cells trace)) =
    List.count a (Cryptix.CertiAkita.WideMemory.addresses trace)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.initial_count

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.edge_count : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    ∀ (a t : ℕ),
      List.countP (Cryptix.CertiAkita.WideMemory.through a t)
          (List.map Cryptix.CertiAkita.WideMemory.old (Cryptix.CertiAkita.WideMemory.accesses trace)) =
        List.countP (Cryptix.CertiAkita.WideMemory.through a t)
            (List.map Cryptix.CertiAkita.WideMemory.fresh (Cryptix.CertiAkita.WideMemory.accesses trace)) +
          List.countP (Cryptix.CertiAkita.WideMemory.crosses a t) (Cryptix.CertiAkita.WideMemory.accesses trace)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.edge_count

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.cut : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    ∀ (a t : ℕ),
      List.count a (Cryptix.CertiAkita.WideMemory.addresses trace) =
        List.countP (Cryptix.CertiAkita.WideMemory.through a t)
            (List.map Cryptix.CertiAkita.WideMemory.drain (Cryptix.CertiAkita.WideMemory.cells trace)) +
          List.countP (Cryptix.CertiAkita.WideMemory.crosses a t) (Cryptix.CertiAkita.WideMemory.accesses trace)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.cut

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.cut_le : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    ∀ {size : ℕ},
      Cryptix.CertiAkita.WideMemory.InitExact trace size →
        size ≤ 2 ^ 24 →
          ∀ (a t : ℕ),
            List.countP (Cryptix.CertiAkita.WideMemory.through a t)
                  (List.map Cryptix.CertiAkita.WideMemory.drain (Cryptix.CertiAkita.WideMemory.cells trace)) +
                List.countP (Cryptix.CertiAkita.WideMemory.crosses a t) (Cryptix.CertiAkita.WideMemory.accesses trace) ≤
              1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.cut_le

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.unique_crossing : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    ∀ {size : ℕ},
      Cryptix.CertiAkita.WideMemory.InitExact trace size →
        size ≤ 2 ^ 24 →
          ∀ {a t : ℕ} {v : Cryptix.CertiAkita.WideMemory.Row},
            v ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
              w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
                Cryptix.CertiAkita.WideMemory.crosses a t v = true →
                  Cryptix.CertiAkita.WideMemory.crosses a t w = true → v = w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.unique_crossing

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.overlap : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {v w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    Cryptix.CertiAkita.WideMemory.InitExact trace size →
      size ≤ 2 ^ 24 →
        v ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
          w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
            Cryptix.CertiAkita.WideMemory.address v = Cryptix.CertiAkita.WideMemory.address w →
              (Cryptix.CertiAkita.WideMemory.memPrev v).toNat < (Cryptix.CertiAkita.WideMemory.tsNew w).toNat →
                (Cryptix.CertiAkita.WideMemory.memPrev w).toNat < (Cryptix.CertiAkita.WideMemory.tsNew v).toNat → v = w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.overlap

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.no_overlap : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {v w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    Cryptix.CertiAkita.WideMemory.InitExact trace size →
      size ≤ 2 ^ 24 →
        v ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
          w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
            Cryptix.CertiAkita.WideMemory.address v = Cryptix.CertiAkita.WideMemory.address w →
              v ≠ w →
                (Cryptix.CertiAkita.WideMemory.tsNew v).toNat ≤ (Cryptix.CertiAkita.WideMemory.memPrev w).toNat ∨
                  (Cryptix.CertiAkita.WideMemory.tsNew w).toNat ≤ (Cryptix.CertiAkita.WideMemory.memPrev v).toNat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.no_overlap

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.unique_step : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {v w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    Cryptix.CertiAkita.WideMemory.InitExact trace size →
      size ≤ 2 ^ 24 →
        v ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
          w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
            Cryptix.CertiAkita.WideMemory.address v = Cryptix.CertiAkita.WideMemory.address w →
              (Cryptix.CertiAkita.WideMemory.step v).toNat = (Cryptix.CertiAkita.WideMemory.step w).toNat → v = w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.unique_step

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.before_le : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {v w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    Cryptix.CertiAkita.WideMemory.InitExact trace size →
      size ≤ 2 ^ 24 →
        v ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
          w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
            Cryptix.CertiAkita.WideMemory.address v = Cryptix.CertiAkita.WideMemory.address w →
              (Cryptix.CertiAkita.WideMemory.step v).toNat < (Cryptix.CertiAkita.WideMemory.step w).toNat →
                (Cryptix.CertiAkita.WideMemory.tsNew v).toNat ≤ (Cryptix.CertiAkita.WideMemory.memPrev w).toNat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.before_le

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.prior_step_iff : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {v w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    Cryptix.CertiAkita.WideMemory.InitExact trace size →
      size ≤ 2 ^ 24 →
        v ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
          w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
            Cryptix.CertiAkita.WideMemory.address v = Cryptix.CertiAkita.WideMemory.address w →
              ((Cryptix.CertiAkita.WideMemory.step v).toNat < (Cryptix.CertiAkita.WideMemory.step w).toNat ↔
                (Cryptix.CertiAkita.WideMemory.step v).toNat < (Cryptix.CertiAkita.WideMemory.memPrev w).toNat)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.prior_step_iff

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.drain_after : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {w m : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    Cryptix.CertiAkita.WideMemory.InitExact trace size →
      size ≤ 2 ^ 24 →
        w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
          m ∈ Cryptix.CertiAkita.WideMemory.cells trace →
            Cryptix.CertiAkita.WideMemory.address w = m 0 0 →
              (Cryptix.CertiAkita.WideMemory.tsNew w).toNat ≤ (m 0 3).toNat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.drain_after

/--
info: @Cryptix.CertiAkita.WideMemory.Latest.extend : ∀ {a : Cryptix.CertiFRI.P3.Goldilocks} {t t' : ℕ}
  {value : Cryptix.CertiFRI.P3.GoldilocksExt5} {trace : List Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Latest trace a t value →
    t ≤ t' →
      (∀ (v : Cryptix.CertiAkita.WideMemory.Row),
          Cryptix.CertiAkita.WideMemory.WroteBefore trace a t' v →
            Cryptix.CertiAkita.WideMemory.WroteBefore trace a t v) →
        Cryptix.CertiAkita.WideMemory.Latest trace a t' value
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Latest.extend

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.latest_unique : ∀ {a : Cryptix.CertiFRI.P3.Goldilocks} {t : ℕ}
  {value value' : Cryptix.CertiFRI.P3.GoldilocksExt5} {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    Cryptix.CertiAkita.WideMemory.InitExact trace size →
      size ≤ 2 ^ 24 →
        Cryptix.CertiAkita.WideMemory.Latest trace a t value →
          Cryptix.CertiAkita.WideMemory.Latest trace a t value' → value = value'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.latest_unique

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.load_visible : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {v w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    Cryptix.CertiAkita.WideMemory.InitExact trace size →
      size ≤ 2 ^ 24 →
        w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
          w 2 10 ≠ 1 →
            Cryptix.CertiAkita.WideMemory.WroteBefore trace (Cryptix.CertiAkita.WideMemory.address w)
                (Cryptix.CertiAkita.WideMemory.tsNew w).toNat v →
              Cryptix.CertiAkita.WideMemory.WroteBefore trace (Cryptix.CertiAkita.WideMemory.address w)
                (Cryptix.CertiAkita.WideMemory.memPrev w).toNat v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.load_visible

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.current : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {e : Cryptix.CertiAkita.WideMemory.Entry},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    Cryptix.CertiAkita.WideMemory.InitExact trace size →
      size ≤ 2 ^ 24 →
        Cryptix.CertiAkita.WideMemory.FromInit trace e →
          Cryptix.CertiAkita.WideMemory.Latest trace e.addr e.time.toNat e.value
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.current

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.latest_before : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {w : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    Cryptix.CertiAkita.WideMemory.InitExact trace size →
      size ≤ 2 ^ 24 →
        w ∈ Cryptix.CertiAkita.WideMemory.accesses trace →
          Cryptix.CertiAkita.WideMemory.Latest trace (Cryptix.CertiAkita.WideMemory.address w)
            (Cryptix.CertiAkita.WideMemory.step w).toNat (Cryptix.CertiAkita.WideMemory.before w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.latest_before

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.latest_final : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {m : Cryptix.CertiAkita.WideMemory.Row},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    Cryptix.CertiAkita.WideMemory.InitExact trace size →
      size ≤ 2 ^ 24 →
        m ∈ Cryptix.CertiAkita.WideMemory.cells trace →
          Cryptix.CertiAkita.WideMemory.Latest trace (m 0 0) (2 ^ 32) (Cryptix.CertiAkita.WideMemory.drain m).value
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.latest_final

/--
info: @Cryptix.CertiAkita.WideMemory.Checked.sound : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ},
  Cryptix.CertiAkita.WideMemory.Checked trace →
    Cryptix.CertiAkita.WideMemory.InitExact trace size → size ≤ 2 ^ 24 → Cryptix.CertiAkita.WideMemory.Sound trace size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.Checked.sound

/--
info: @Cryptix.CertiAkita.WideMemory.sound_of_exact : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ},
  Cryptix.CertiAkita.WideMemory.Inputs trace →
    Cryptix.CertiAkita.WideMemory.Exact trace →
      Cryptix.CertiAkita.WideMemory.InitExact trace size →
        size ≤ 2 ^ 24 → Cryptix.CertiAkita.WideMemory.Sound trace size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.sound_of_exact

/--
info: @Cryptix.CertiAkita.WideMemory.sound_of_global : ∀ {trace : List Cryptix.CertiAkita.WideMemory.Row} {size : ℕ}
  {other : List Cryptix.CertiAkita.WideSupply.Triple} {rest all : List Cryptix.CertiAkita.WideMemory.Item},
  Cryptix.CertiAkita.WideMemory.Layout trace size other rest all →
    Cryptix.CertiFRI.Stark.Model.Balanced all →
      trace.length ≤ 2 ^ 32 →
        other.length ≤ 32 * trace.length → size ≤ 2 ^ 24 → Cryptix.CertiAkita.WideMemory.Sound trace size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideMemory.sound_of_global

/--
info: 'Cryptix.CertiAkita.WideMemory.Entry.tagged_injective' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Entry.tagged_injective

/--
info: 'Cryptix.CertiAkita.WideMemory.exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.exact_iff

/--
info: 'Cryptix.CertiAkita.WideMemory.mem_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.mem_cell

/--
info: 'Cryptix.CertiAkita.WideMemory.mem_access' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.mem_access

/--
info: 'Cryptix.CertiAkita.WideMemory.produced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.produced

/--
info: 'Cryptix.CertiAkita.WideMemory.consumed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.consumed

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.matching' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.matching

/--
info: 'Cryptix.CertiAkita.WideMemory.Inputs.cell_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Inputs.cell_bounds

/--
info: 'Cryptix.CertiAkita.WideMemory.Inputs.access_clock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Inputs.access_clock

/--
info: 'Cryptix.CertiAkita.WideMemory.Inputs.provenance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Inputs.provenance

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.old_produced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.old_produced

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.prior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.prior

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.transition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.transition

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.consumer_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.consumer_lt

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.producer_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.producer_lt

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.successor_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.successor_lt

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.ordered

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.enabled_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.enabled_order

/--
info: 'Cryptix.CertiAkita.WideMemory.FromInit.origin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.FromInit.origin

/--
info: 'Cryptix.CertiAkita.WideMemory.ToFinal.destination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.ToFinal.destination

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.backward

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.forward

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.origin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.origin

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.address_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.address_lt

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.value_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.value_source

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.old_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.old_source

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.paths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.paths

/--
info: 'Cryptix.CertiAkita.WideMemory.range_of_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.range_of_flow

/--
info: 'Cryptix.CertiAkita.WideMemory.Inputs.addresses_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Inputs.addresses_perm

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.size_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.size_eq

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.distinct

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.contains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.contains

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.in_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.in_bounds

/--
info: 'Cryptix.CertiAkita.WideMemory.matching_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.matching_iff

/--
info: 'Cryptix.CertiAkita.WideMemory.weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.weight

/--
info: 'Cryptix.CertiAkita.WideMemory.perm_of_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.perm_of_balance

/--
info: 'Cryptix.CertiAkita.WideMemory.Entry.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Entry.encode_injective

/--
info: 'Cryptix.CertiAkita.WideMemory.initCode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.initCode_injective

/--
info: 'Cryptix.CertiAkita.WideMemory.short' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.short

/--
info: 'Cryptix.CertiAkita.WideMemory.memory_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.memory_exact

/--
info: 'Cryptix.CertiAkita.WideMemory.init_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.init_exact

/--
info: 'Cryptix.CertiAkita.WideMemory.checked_of_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.checked_of_balance

/--
info: 'Cryptix.CertiAkita.WideMemory.access_of_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.access_of_balance

/--
info: 'Cryptix.CertiAkita.WideMemory.bucket_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.bucket_iff

/--
info: 'Cryptix.CertiAkita.WideMemory.first_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.first_eq

/--
info: 'Cryptix.CertiAkita.WideMemory.missing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.missing

/--
info: 'Cryptix.CertiAkita.WideMemory.permuted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.permuted

/--
info: 'Cryptix.CertiAkita.WideMemory.split_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.split_balance

/--
info: 'Cryptix.CertiAkita.WideMemory.Tagged.apart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Tagged.apart

/--
info: 'Cryptix.CertiAkita.WideMemory.Apart.append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Apart.append

/--
info: 'Cryptix.CertiAkita.WideMemory.xor_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.xor_tag

/--
info: 'Cryptix.CertiAkita.WideMemory.memory_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.memory_tag

/--
info: 'Cryptix.CertiAkita.WideMemory.init_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.init_tag

/--
info: 'Cryptix.CertiAkita.WideMemory.distinct_tags' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.distinct_tags

/--
info: 'Cryptix.CertiAkita.WideMemory.balances' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.balances

/--
info: 'Cryptix.CertiAkita.WideMemory.checked_of_global' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.checked_of_global

/--
info: 'Cryptix.CertiAkita.WideMemory.access_of_global' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.access_of_global

/--
info: 'Cryptix.CertiAkita.WideMemory.through_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.through_iff

/--
info: 'Cryptix.CertiAkita.WideMemory.crosses_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.crosses_iff

/--
info: 'Cryptix.CertiAkita.WideMemory.initial_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.initial_count

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.edge_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.edge_count

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.cut

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.cut_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.cut_le

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.unique_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.unique_crossing

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.overlap

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.no_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.no_overlap

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.unique_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.unique_step

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.before_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.before_le

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.prior_step_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.prior_step_iff

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.drain_after' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.drain_after

/--
info: 'Cryptix.CertiAkita.WideMemory.Latest.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Latest.extend

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.latest_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.latest_unique

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.load_visible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.load_visible

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.current' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.current

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.latest_before' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.latest_before

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.latest_final' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.latest_final

/--
info: 'Cryptix.CertiAkita.WideMemory.Checked.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.Checked.sound

/--
info: 'Cryptix.CertiAkita.WideMemory.sound_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.sound_of_exact

/--
info: 'Cryptix.CertiAkita.WideMemory.sound_of_global' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideMemory.sound_of_global
