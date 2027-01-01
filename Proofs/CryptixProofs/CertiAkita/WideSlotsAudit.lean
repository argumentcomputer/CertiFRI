import CryptixProofs.CertiAkita.WideSlotsMleRows
import CryptixProofs.CertiAkita.WideSlotsMleArray

/-! Multilinear interpolation of the two modified slots on the live arrays. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.WideSlotsMle.Bits : Type :=
Fin 4 → Bool
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSlotsMle.Bits

/--
info: def Cryptix.CertiAkita.WideSlotsMle.address : Bool → Fin 4 → Bool :=
fun low i => if i = 0 then low else true
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSlotsMle.address

/--
info: def Cryptix.CertiAkita.WideSlotsMle.patch : {F : Type} →
  [CommRing F] → F → F → Cryptix.CertiAkita.WideSlotsMle.Bits → F :=
fun {F} [CommRing F] x y b =>
  (if Cryptix.CertiWHIR.Multilinear.natOfBits b = 14 then x else 0) +
    if Cryptix.CertiWHIR.Multilinear.natOfBits b = 15 then y else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSlotsMle.patch

/--
info: def Cryptix.CertiAkita.WideSlotsMle.model : Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiFRI.P3.Fp5Model × Cryptix.CertiFRI.P3.Fp5Model :=
fun p => (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel p.1, Cryptix.CertiFRI.P3.GoldilocksExt5.toModel p.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSlotsMle.model

/--
info: def Cryptix.CertiAkita.WideSlotsMle.point : (Fin 4 → Cryptix.CertiAkita.WideAir.E) →
  Fin 4 → Cryptix.CertiFRI.P3.Fp5Model :=
fun r i => Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (r i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSlotsMle.point

/--
info: def Cryptix.CertiAkita.WideSlotsMle.num : Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E →
    Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
      Cryptix.CertiAkita.WideSlotsMle.Bits → Cryptix.CertiFRI.P3.Fp5Model :=
fun α β w =>
  Cryptix.CertiAkita.WideSlotsMle.patch
    (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (Cryptix.CertiAkita.WideAir.slot14 α β w).1)
    (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (Cryptix.CertiAkita.WideAir.slot15 α β w).1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSlotsMle.num

/--
info: def Cryptix.CertiAkita.WideSlotsMle.den : Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E →
    Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
      Cryptix.CertiAkita.WideSlotsMle.Bits → Cryptix.CertiFRI.P3.Fp5Model :=
fun α β w =>
  Cryptix.CertiAkita.WideSlotsMle.patch
    (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (Cryptix.CertiAkita.WideAir.slot14 α β w).2)
    (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (Cryptix.CertiAkita.WideAir.slot15 α β w).2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSlotsMle.den

/--
info: def Cryptix.CertiAkita.WideSlotsMle.asPoint : (r : Array Cryptix.CertiAkita.WideAir.E) →
  r.size = 4 → Fin 4 → Cryptix.CertiAkita.WideAir.E :=
fun r size i => r[↑i]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSlotsMle.asPoint

/--
info: def Cryptix.CertiAkita.WideSlotsMle.bitPoint : Cryptix.CertiAkita.WideSlotsMle.Bits →
  Fin 4 → Cryptix.CertiAkita.WideAir.E :=
fun b i => if b i = true then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSlotsMle.bitPoint

/--
info: def Cryptix.CertiAkita.WideSlotsMle.atBits : Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E →
    Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
      Cryptix.CertiAkita.WideSlotsMle.Bits → Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E :=
fun α β w b =>
  have r := Cryptix.CertiAkita.WideSlotsMle.bitPoint b;
  Cryptix.CertiAkita.WideAir.foldedCorrection α β (r 0) (r 1) (r 2) (r 3) w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSlotsMle.atBits

/--
info: def Cryptix.CertiAkita.WideSlotsMle.Delivered : Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E →
    Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E → Cryptix.CertiFRI.P3.Goldilocks → Prop :=
fun α β correction x =>
  Cryptix.CertiAkita.WideLimb.supplied x ∧
    correction = Cryptix.CertiAkita.WideSupply.demand α β x ∧
      Cryptix.CertiAkita.WideSlotsMle.model (Cryptix.CertiAkita.WideAir.addPair (0, 1) correction) =
        (1,
          Cryptix.CertiFRI.P3.GoldilocksExt5.toModel α -
            Polynomial.eval (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β)
              (Cryptix.CertiFRI.Stark.Model.fpPoly
                (Cryptix.CertiAkita.WideSupply.encode (Cryptix.CertiAkita.WideSupply.byte x))))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSlotsMle.Delivered

/--
info: def Cryptix.CertiAkita.WideSlotsMle.pair : Array Cryptix.CertiAkita.WideAir.E →
  Array Cryptix.CertiAkita.WideAir.E →
    Array Cryptix.CertiAkita.WideAir.E → Option (Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E) :=
fun n d r => do
  let a ← Cryptix.CertiWHIR.mleEval n r
  let b ← Cryptix.CertiWHIR.mleEval d r
  pure (a, b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSlotsMle.pair

/--
info: def Cryptix.CertiAkita.WideSlotsMle.represents : Cryptix.CertiAkita.WideAir.E →
  Cryptix.CertiAkita.WideAir.E →
    Array Cryptix.CertiAkita.WideAir.E →
      Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E →
        Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiAkita.WideAir.E →
          Array Cryptix.CertiAkita.WideAir.E → Array Cryptix.CertiAkita.WideAir.E → Prop :=
fun α β x w prev n d =>
  ∀ (z : Array Cryptix.CertiAkita.WideAir.E),
    z.size = 4 →
      Cryptix.CertiWHIR.Hop4Air.evalCore16LogupLeaves α β x z w prev = Cryptix.CertiAkita.WideSlotsMle.pair n d z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.WideSlotsMle.represents

/--
info: Cryptix.CertiAkita.WideSlotsMle.index14 : Cryptix.CertiWHIR.Multilinear.natOfBits
    (Cryptix.CertiAkita.WideSlotsMle.address false) =
  14
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.index14

/--
info: Cryptix.CertiAkita.WideSlotsMle.index15 : Cryptix.CertiWHIR.Multilinear.natOfBits
    (Cryptix.CertiAkita.WideSlotsMle.address true) =
  15
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.index15

/--
info: @Cryptix.CertiAkita.WideSlotsMle.weight : ∀ {F : Type} [inst : CommRing F] (low : Bool) (r : Fin 4 → F),
  Cryptix.CertiWHIR.Multilinear.eqPoly
      (fun i => Cryptix.CertiWHIR.Multilinear.bitF (Cryptix.CertiAkita.WideSlotsMle.address low i)) r =
    (if low = true then r 0 else 1 - r 0) * (r 1 * r 2 * r 3)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.weight

/--
info: @Cryptix.CertiAkita.WideSlotsMle.interpolate : ∀ {F : Type} [inst : CommRing F] (x y : F) (r : Fin 4 → F),
  Cryptix.CertiWHIR.Multilinear.mleEval (Cryptix.CertiAkita.WideSlotsMle.patch x y) r =
    (1 - r 0) * (r 1 * r 2 * r 3) * x + r 0 * (r 1 * r 2 * r 3) * y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.interpolate

/--
info: @Cryptix.CertiAkita.WideSlotsMle.update : ∀ {F : Type} [inst : CommRing F]
  (base : Cryptix.CertiAkita.WideSlotsMle.Bits → F) (x y : F) (r : Fin 4 → F),
  Cryptix.CertiWHIR.Multilinear.mleEval (fun i => base i + Cryptix.CertiAkita.WideSlotsMle.patch x y i) r =
    Cryptix.CertiWHIR.Multilinear.mleEval base r + ((1 - r 0) * (r 1 * r 2 * r 3) * x + r 0 * (r 1 * r 2 * r 3) * y)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.update

/--
info: Cryptix.CertiAkita.WideSlotsMle.folded : ∀ (α β : Cryptix.CertiAkita.WideAir.E)
  (w : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E) (r : Fin 4 → Cryptix.CertiAkita.WideAir.E),
  Cryptix.CertiAkita.WideSlotsMle.model (Cryptix.CertiAkita.WideAir.foldedCorrection α β (r 0) (r 1) (r 2) (r 3) w) =
    (Cryptix.CertiWHIR.Multilinear.mleEval (Cryptix.CertiAkita.WideSlotsMle.num α β w)
        (Cryptix.CertiAkita.WideSlotsMle.point r),
      Cryptix.CertiWHIR.Multilinear.mleEval (Cryptix.CertiAkita.WideSlotsMle.den α β w)
        (Cryptix.CertiAkita.WideSlotsMle.point r))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.folded

/--
info: Cryptix.CertiAkita.WideSlotsMle.corrected : ∀ (α β : Cryptix.CertiAkita.WideAir.E)
  (w : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E) (r : Fin 4 → Cryptix.CertiAkita.WideAir.E)
  (old : Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E),
  Cryptix.CertiAkita.WideSlotsMle.model
      (Cryptix.CertiAkita.WideAir.addPair old
        (Cryptix.CertiAkita.WideAir.foldedCorrection α β (r 0) (r 1) (r 2) (r 3) w)) =
    (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel old.1 +
        Cryptix.CertiWHIR.Multilinear.mleEval (Cryptix.CertiAkita.WideSlotsMle.num α β w)
          (Cryptix.CertiAkita.WideSlotsMle.point r),
      Cryptix.CertiFRI.P3.GoldilocksExt5.toModel old.2 +
        Cryptix.CertiWHIR.Multilinear.mleEval (Cryptix.CertiAkita.WideSlotsMle.den α β w)
          (Cryptix.CertiAkita.WideSlotsMle.point r))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.corrected

/--
info: Cryptix.CertiAkita.WideSlotsMle.model_injective : Function.Injective Cryptix.CertiAkita.WideSlotsMle.model
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.model_injective

/--
info: @Cryptix.CertiAkita.WideSlotsMle.eval_of_old : ∀ {α β : Cryptix.CertiAkita.WideAir.E}
  {x r : Array Cryptix.CertiAkita.WideAir.E} {w : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E}
  {prev : Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiAkita.WideAir.E} (size : r.size = 4)
  {old : Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E},
  Cryptix.CertiWHIR.Hop4Air.evalCore16LogupLeaves α β x r w prev = some old →
    have z := Cryptix.CertiAkita.WideSlotsMle.asPoint r size;
    Cryptix.CertiAkita.WideAir.evalLeaves α β x r w prev =
      some
        (Cryptix.CertiAkita.WideAir.addPair old
          (Cryptix.CertiAkita.WideAir.foldedCorrection α β (z 0) (z 1) (z 2) (z 3) w))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.eval_of_old

/--
info: @Cryptix.CertiAkita.WideSlotsMle.eval : ∀ {α β : Cryptix.CertiAkita.WideAir.E}
  {x r : Array Cryptix.CertiAkita.WideAir.E} {w : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E}
  {prev : Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiAkita.WideAir.E}
  {result : Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E},
  Cryptix.CertiAkita.WideAir.evalLeaves α β x r w prev = some result →
    ∃ (size : r.size = 4),
      ∃ old,
        Cryptix.CertiWHIR.Hop4Air.evalCore16LogupLeaves α β x r w prev = some old ∧
          have z := Cryptix.CertiAkita.WideSlotsMle.point (Cryptix.CertiAkita.WideSlotsMle.asPoint r size);
          Cryptix.CertiAkita.WideSlotsMle.model result =
            (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel old.1 +
                Cryptix.CertiWHIR.Multilinear.mleEval (Cryptix.CertiAkita.WideSlotsMle.num α β w) z,
              Cryptix.CertiFRI.P3.GoldilocksExt5.toModel old.2 +
                Cryptix.CertiWHIR.Multilinear.mleEval (Cryptix.CertiAkita.WideSlotsMle.den α β w) z)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.eval

/--
info: @Cryptix.CertiAkita.WideSlotsMle.eval_iff : ∀ {α β : Cryptix.CertiAkita.WideAir.E}
  {x r : Array Cryptix.CertiAkita.WideAir.E} {w : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E}
  {prev : Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiAkita.WideAir.E}
  {result : Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E},
  Cryptix.CertiAkita.WideAir.evalLeaves α β x r w prev = some result ↔
    ∃ (size : r.size = 4),
      ∃ old,
        Cryptix.CertiWHIR.Hop4Air.evalCore16LogupLeaves α β x r w prev = some old ∧
          have z := Cryptix.CertiAkita.WideSlotsMle.point (Cryptix.CertiAkita.WideSlotsMle.asPoint r size);
          Cryptix.CertiAkita.WideSlotsMle.model result =
            (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel old.1 +
                Cryptix.CertiWHIR.Multilinear.mleEval (Cryptix.CertiAkita.WideSlotsMle.num α β w) z,
              Cryptix.CertiFRI.P3.GoldilocksExt5.toModel old.2 +
                Cryptix.CertiWHIR.Multilinear.mleEval (Cryptix.CertiAkita.WideSlotsMle.den α β w) z)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.eval_iff

/--
info: @Cryptix.CertiAkita.WideSlotsMle.eval_updated : ∀ {α β : Cryptix.CertiAkita.WideAir.E}
  {x r : Array Cryptix.CertiAkita.WideAir.E} {w : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E}
  {prev : Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiAkita.WideAir.E}
  {result : Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E},
  Cryptix.CertiAkita.WideAir.evalLeaves α β x r w prev = some result →
    ∃ (size : r.size = 4),
      ∃ old,
        Cryptix.CertiWHIR.Hop4Air.evalCore16LogupLeaves α β x r w prev = some old ∧
          have z := Cryptix.CertiAkita.WideSlotsMle.point (Cryptix.CertiAkita.WideSlotsMle.asPoint r size);
          ∀ (n d : Cryptix.CertiAkita.WideSlotsMle.Bits → Cryptix.CertiFRI.P3.Fp5Model),
            Cryptix.CertiAkita.WideSlotsMle.model old =
                (Cryptix.CertiWHIR.Multilinear.mleEval n z, Cryptix.CertiWHIR.Multilinear.mleEval d z) →
              Cryptix.CertiAkita.WideSlotsMle.model result =
                (Cryptix.CertiWHIR.Multilinear.mleEval (fun i => n i + Cryptix.CertiAkita.WideSlotsMle.num α β w i) z,
                  Cryptix.CertiWHIR.Multilinear.mleEval (fun i => d i + Cryptix.CertiAkita.WideSlotsMle.den α β w i) z)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.eval_updated

/--
info: Cryptix.CertiAkita.WideSlotsMle.point_bits : ∀ (b : Cryptix.CertiAkita.WideSlotsMle.Bits),
  Cryptix.CertiAkita.WideSlotsMle.point (Cryptix.CertiAkita.WideSlotsMle.bitPoint b) = fun i =>
    Cryptix.CertiWHIR.Multilinear.bitF (b i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.point_bits

/--
info: Cryptix.CertiAkita.WideSlotsMle.boolean : ∀ (α β : Cryptix.CertiAkita.WideAir.E)
  (w : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E) (b : Cryptix.CertiAkita.WideSlotsMle.Bits),
  Cryptix.CertiAkita.WideSlotsMle.atBits α β w b =
    if Cryptix.CertiWHIR.Multilinear.natOfBits b = 14 then Cryptix.CertiAkita.WideAir.slot14 α β w
    else if Cryptix.CertiWHIR.Multilinear.natOfBits b = 15 then Cryptix.CertiAkita.WideAir.slot15 α β w else (0, 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.boolean

/--
info: Cryptix.CertiAkita.WideSlotsMle.at14 : ∀ (α β : Cryptix.CertiAkita.WideAir.E)
  (w : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E),
  Cryptix.CertiAkita.WideSlotsMle.atBits α β w (Cryptix.CertiAkita.WideSlotsMle.address false) =
    Cryptix.CertiAkita.WideAir.slot14 α β w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.at14

/--
info: Cryptix.CertiAkita.WideSlotsMle.at15 : ∀ (α β : Cryptix.CertiAkita.WideAir.E)
  (w : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E),
  Cryptix.CertiAkita.WideSlotsMle.atBits α β w (Cryptix.CertiAkita.WideSlotsMle.address true) =
    Cryptix.CertiAkita.WideAir.slot15 α β w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.at15

/--
info: @Cryptix.CertiAkita.WideSlotsMle.on_cube : ∀ {α β : Cryptix.CertiAkita.WideAir.E}
  {x : Array Cryptix.CertiAkita.WideAir.E} {w : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E}
  {prev : Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiAkita.WideAir.E}
  {old : Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E} (b : Cryptix.CertiAkita.WideSlotsMle.Bits),
  Cryptix.CertiWHIR.Hop4Air.evalCore16LogupLeaves α β x (Array.ofFn (Cryptix.CertiAkita.WideSlotsMle.bitPoint b)) w
        prev =
      some old →
    Cryptix.CertiAkita.WideAir.evalLeaves α β x (Array.ofFn (Cryptix.CertiAkita.WideSlotsMle.bitPoint b)) w prev =
      some (Cryptix.CertiAkita.WideAir.addPair old (Cryptix.CertiAkita.WideSlotsMle.atBits α β w b))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.on_cube

/--
info: Cryptix.CertiAkita.WideSlotsMle.cpu : ∀ (α β : Cryptix.CertiAkita.WideAir.E)
  {trace : List Cryptix.CertiAkita.WideSupply.Row} {other : List Cryptix.CertiAkita.WideSupply.Triple}
  {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Exact trace other →
    w ∈ trace →
      Cryptix.CertiAkita.WideSupply.Selectors w →
        Cryptix.CertiAkita.WideSupply.cpuOn w →
          Cryptix.CertiAkita.WideSlotsMle.Delivered α β
            (Cryptix.CertiAkita.WideSlotsMle.atBits α β (Cryptix.CertiAkita.WideSupply.liftRow w)
              (Cryptix.CertiAkita.WideSlotsMle.address true))
            (Cryptix.CertiAkita.WideLimb.upperByte32 (w 1 0) (w 1 12) (w 1 13) (w 1 14))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.cpu

/--
info: Cryptix.CertiAkita.WideSlotsMle.delta : ∀ (α β : Cryptix.CertiAkita.WideAir.E)
  {trace : List Cryptix.CertiAkita.WideSupply.Row} {other : List Cryptix.CertiAkita.WideSupply.Triple}
  {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Exact trace other →
    w ∈ trace →
      Cryptix.CertiAkita.WideSupply.Selectors w →
        Cryptix.CertiAkita.WideSupply.enabled w →
          Cryptix.CertiAkita.WideSlotsMle.Delivered α β
            (Cryptix.CertiAkita.WideSlotsMle.atBits α β (Cryptix.CertiAkita.WideSupply.liftRow w)
              (Cryptix.CertiAkita.WideSlotsMle.address false))
            (Cryptix.CertiAkita.WideLimb.upperByte32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.delta

/--
info: Cryptix.CertiAkita.WideSlotsMle.memory : ∀ (α β : Cryptix.CertiAkita.WideAir.E)
  {trace : List Cryptix.CertiAkita.WideSupply.Row} {other : List Cryptix.CertiAkita.WideSupply.Triple}
  {w : Cryptix.CertiAkita.WideSupply.Row},
  Cryptix.CertiAkita.WideSupply.Exact trace other →
    w ∈ trace →
      Cryptix.CertiAkita.WideSupply.Selectors w →
        Cryptix.CertiAkita.WideSupply.cell w →
          Cryptix.CertiAkita.WideSlotsMle.Delivered α β
              (Cryptix.CertiAkita.WideSlotsMle.atBits α β (Cryptix.CertiAkita.WideSupply.liftRow w)
                (Cryptix.CertiAkita.WideSlotsMle.address false))
              (Cryptix.CertiAkita.WideLimb.addressHigh (w 0 0) (w 0 1) (w 0 2)) ∧
            Cryptix.CertiAkita.WideSlotsMle.Delivered α β
              (Cryptix.CertiAkita.WideSlotsMle.atBits α β (Cryptix.CertiAkita.WideSupply.liftRow w)
                (Cryptix.CertiAkita.WideSlotsMle.address true))
              (Cryptix.CertiAkita.WideLimb.upperByte32 (w 0 3) (w 0 4) (w 0 5) (w 0 6))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.memory

/--
info: @Cryptix.CertiAkita.WideSlotsMle.core_arrays : ∀ {α β : Cryptix.CertiAkita.WideAir.E}
  {x r : Array Cryptix.CertiAkita.WideAir.E} {w : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E}
  {prev : Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiAkita.WideAir.E}
  {result : Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E},
  r.size = 4 →
    Cryptix.CertiWHIR.Hop4Air.evalCore16LogupLeaves α β x r w prev = some result →
      ∃ n d, Cryptix.CertiAkita.WideSlotsMle.represents α β x w prev n d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.core_arrays

/--
info: @Cryptix.CertiAkita.WideSlotsMle.arrays : ∀ {α β : Cryptix.CertiAkita.WideAir.E}
  {x r : Array Cryptix.CertiAkita.WideAir.E} {w : Cryptix.CertiWHIR.Ext5Air.MacroRow Cryptix.CertiAkita.WideAir.E}
  {prev : Cryptix.CertiWHIR.Blake2b512Air.ShiftIn Cryptix.CertiAkita.WideAir.E}
  {result : Cryptix.CertiAkita.WideAir.E × Cryptix.CertiAkita.WideAir.E},
  Cryptix.CertiAkita.WideAir.evalLeaves α β x r w prev = some result →
    ∃ (size : r.size = 4),
      ∃ n d,
        ∃ (hn : n.size = 2 ^ 4) (hd : d.size = 2 ^ 4),
          Cryptix.CertiAkita.WideSlotsMle.represents α β x w prev n d ∧
            have z := Cryptix.CertiAkita.WideSlotsMle.point (Cryptix.CertiAkita.WideSlotsMle.asPoint r size);
            Cryptix.CertiAkita.WideSlotsMle.model result =
              (Cryptix.CertiWHIR.Multilinear.mleEval
                  (fun i =>
                    Cryptix.CertiWHIR.Exec.Refines.arrayTableExt5 n hn i + Cryptix.CertiAkita.WideSlotsMle.num α β w i)
                  z,
                Cryptix.CertiWHIR.Multilinear.mleEval
                  (fun i =>
                    Cryptix.CertiWHIR.Exec.Refines.arrayTableExt5 d hd i + Cryptix.CertiAkita.WideSlotsMle.den α β w i)
                  z)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.WideSlotsMle.arrays

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.index14' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.index14

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.index15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.index15

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.weight

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.interpolate

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.update

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.folded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.folded

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.corrected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.corrected

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.model_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.model_injective

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.eval_of_old' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.eval_of_old

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.eval

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.eval_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.eval_iff

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.eval_updated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.eval_updated

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.point_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.point_bits

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.boolean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.boolean

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.at14' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.at14

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.at15' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.at15

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.on_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.on_cube

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.cpu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.cpu

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.delta

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.memory

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.core_arrays' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.core_arrays

/--
info: 'Cryptix.CertiAkita.WideSlotsMle.arrays' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.WideSlotsMle.arrays
