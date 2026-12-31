import CryptixProofs.CertiAkita.V7BusTest

/-! Extended address layout, successful command traces and charges. -/

set_option pp.proofs true

/--
info: structure Cryptix.CertiAkita.Meter.V7Bus.Extension {X Z Y W V α : Type} [Fintype X] [Fintype Z] [Fintype Y] [Fintype W]
  [Fintype V] (F : Cryptix.CertiAkita.Meter.Format X Y W α) (G : Cryptix.CertiAkita.Meter.Format (X ⊕ Z) Y V α)
  (j : ℕ) : Prop
number of parameters: 14
fields:
  Cryptix.CertiAkita.Meter.V7Bus.Extension.width : G.keyWidth = F.keyWidth + j
  Cryptix.CertiAkita.Meter.V7Bus.Extension.key : ∀ (x : X) (i : Fin F.keyWidth),
      G.key (Sum.inl x) (Fin.cast ⋯ (Fin.castAdd j i)) = F.key x i
  Cryptix.CertiAkita.Meter.V7Bus.Extension.pad : ∀ (x : X) (i : Fin j),
      G.key (Sum.inl x) (Fin.cast ⋯ (Fin.natAdd F.keyWidth i)) = false
  Cryptix.CertiAkita.Meter.V7Bus.Extension.answer : G.answer = F.answer
constructor:
  Cryptix.CertiAkita.Meter.V7Bus.Extension.mk {X Z Y W V α : Type} [Fintype X] [Fintype Z] [Fintype Y] [Fintype W]
    [Fintype V] {F : Cryptix.CertiAkita.Meter.Format X Y W α} {G : Cryptix.CertiAkita.Meter.Format (X ⊕ Z) Y V α}
    {j : ℕ} (width : G.keyWidth = F.keyWidth + j)
    (key : ∀ (x : X) (i : Fin F.keyWidth), G.key (Sum.inl x) (Fin.cast ⋯ (Fin.castAdd j i)) = F.key x i)
    (pad : ∀ (x : X) (i : Fin j), G.key (Sum.inl x) (Fin.cast ⋯ (Fin.natAdd F.keyWidth i)) = false)
    (answer : G.answer = F.answer) : Cryptix.CertiAkita.Meter.V7Bus.Extension F G j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.Extension

/--
info: def Cryptix.CertiAkita.Meter.V7Bus.wires : {n : ℕ} → {I : Type} → (j : ℕ) → (I ↪ Fin n) → I ↪ Fin (n + j) :=
fun {n} {I} j out => out.trans (Fin.castAddEmb j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.wires

/--
info: def Cryptix.CertiAkita.Meter.V7Bus.low : {n j : ℕ} →
  Cryptix.CertiAkita.Meter.Word (n + j) → Cryptix.CertiAkita.Meter.Word n :=
fun {n j} u i => u (Fin.castAdd j i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.low

/--
info: def Cryptix.CertiAkita.Meter.V7Bus.high : {n j : ℕ} →
  Cryptix.CertiAkita.Meter.Word (n + j) → Cryptix.CertiAkita.Meter.Word j :=
fun {n j} u i => u (Fin.natAdd n i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.high

/--
info: def Cryptix.CertiAkita.Meter.V7Bus.Extension.bus : {n j : ℕ} →
  {X Z Y W V α : Type} →
    [inst : Fintype X] →
      [inst_1 : Fintype Z] →
        [inst_2 : Fintype Y] →
          [inst_3 : Fintype W] →
            [inst_4 : Fintype V] →
              {F : Cryptix.CertiAkita.Meter.Format X Y W α} →
                {G : Cryptix.CertiAkita.Meter.Format (X ⊕ Z) Y V α} →
                  Cryptix.CertiAkita.Meter.V7Bus.Extension F G j →
                    Cryptix.CertiAkita.Meter.Bus F.keyWidth Y n → Cryptix.CertiAkita.Meter.Bus G.keyWidth Y (n + j) :=
fun {n j} {X Z Y W V α} [Fintype X] [Fintype Z] [Fintype Y] [Fintype W] [Fintype V] {F} {G} e io =>
  { key := (finCongr e.width).toEmbedding.trans (Cryptix.CertiAkita.Meter.V7Bus.widenKey✝ j io.key),
    answer := Cryptix.CertiAkita.Meter.V7Bus.wires j io.answer }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.Extension.bus

/--
info: def Cryptix.CertiAkita.Meter.V7Bus.bit : {n : ℕ} →
  (j : ℕ) → Cryptix.CertiAkita.Meter.BitOp n → Cryptix.CertiAkita.Meter.BitOp (n + j) :=
fun {n} j x =>
  match x with
  | Cryptix.CertiAkita.Meter.BitOp.lit i v => Cryptix.CertiAkita.Meter.BitOp.lit (Fin.castAdd j i) v
  | Cryptix.CertiAkita.Meter.BitOp.nand i a b =>
    Cryptix.CertiAkita.Meter.BitOp.nand (Fin.castAdd j i) (Fin.castAdd j a) (Fin.castAdd j b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.bit

/--
info: def Cryptix.CertiAkita.Meter.V7Bus.prepare : {n : ℕ} →
  (j : ℕ) → List (Cryptix.CertiAkita.Meter.BitOp n) → List (Cryptix.CertiAkita.Meter.BitOp (n + j)) :=
fun {n} j ops => List.map (Cryptix.CertiAkita.Meter.V7Bus.bit j) ops
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.prepare

/--
info: def Cryptix.CertiAkita.Meter.V7Bus.command : {n : ℕ} →
  (j : ℕ) → Cryptix.CertiAkita.Meter.Command n → Cryptix.CertiAkita.Meter.Command (n + j) :=
fun {n} j x =>
  match x with
  | Cryptix.CertiAkita.Meter.Command.bit op =>
    Cryptix.CertiAkita.Meter.Command.bit (Cryptix.CertiAkita.Meter.V7Bus.bit j op)
  | Cryptix.CertiAkita.Meter.Command.ask i => Cryptix.CertiAkita.Meter.Command.ask (Fin.castAdd j i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.command

/--
info: def Cryptix.CertiAkita.Meter.V7Bus.code : {n : ℕ} →
  (j : ℕ) → List (Cryptix.CertiAkita.Meter.Command n) → List (Cryptix.CertiAkita.Meter.Command (n + j)) :=
fun {n} j ops => List.map (Cryptix.CertiAkita.Meter.V7Bus.command j) ops
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.code

/--
info: def Cryptix.CertiAkita.Meter.V7Bus.Regression.old : Cryptix.CertiAkita.Meter.Format Bool Bool Unit Unit :=
{ keyWidth := 1, key := { toFun := fun x x_1 => x, inj' := Cryptix.CertiAkita.Meter.V7Bus.Regression.old._proof_1 },
  answer := Cryptix.CertiAkita.Meter.V7Bus.Regression.answer, work := Cryptix.CertiAkita.Meter.V7Bus.Regression.work,
  result := Cryptix.CertiAkita.Meter.V7Bus.Regression.out }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.Regression.old

/--
info: def Cryptix.CertiAkita.Meter.V7Bus.Regression.tagged : Cryptix.CertiAkita.Meter.Format (Bool ⊕ Bool) Bool Unit Unit :=
{ keyWidth := 2,
  key :=
    { toFun := Cryptix.CertiAkita.Meter.V7Bus.Regression.address,
      inj' := Cryptix.CertiAkita.Meter.V7Bus.Regression.tagged._proof_1 },
  answer := Cryptix.CertiAkita.Meter.V7Bus.Regression.answer, work := Cryptix.CertiAkita.Meter.V7Bus.Regression.work,
  result := Cryptix.CertiAkita.Meter.V7Bus.Regression.out }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.Regression.tagged

/--
info: def Cryptix.CertiAkita.Meter.V7Bus.Regression.address : Bool ⊕ Bool → Cryptix.CertiAkita.Meter.Word 2 :=
fun x =>
  match x with
  | Sum.inl x => fun i => if i = 0 then x else false
  | Sum.inr z => fun i => if i = 0 then z else true
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.Regression.address

/--
info: def Cryptix.CertiAkita.Meter.V7Bus.Regression.ops : List (Cryptix.CertiAkita.Meter.Command 2) :=
[Cryptix.CertiAkita.Meter.Command.ask 1, Cryptix.CertiAkita.Meter.Command.ask 1,
  Cryptix.CertiAkita.Meter.Command.bit (Cryptix.CertiAkita.Meter.BitOp.nand 1 1 1),
  Cryptix.CertiAkita.Meter.Command.ask 1]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.Regression.ops

/--
info: def Cryptix.CertiAkita.Meter.V7Bus.Regression.H : Bool ⊕ Bool → Bool :=
Sum.elim (fun x => !x) id
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Meter.V7Bus.Regression.H

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.wires_apply : ∀ {n j : ℕ} {I : Type} (out : I ↪ Fin n) (i : I),
  (Cryptix.CertiAkita.Meter.V7Bus.wires j out) i = Fin.castAdd j (out i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.wires_apply

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.Extension.bus_key : ∀ {n j : ℕ} {X Z Y W V α : Type} [inst : Fintype X]
  [inst_1 : Fintype Z] [inst_2 : Fintype Y] [inst_3 : Fintype W] [inst_4 : Fintype V]
  {F : Cryptix.CertiAkita.Meter.Format X Y W α} {G : Cryptix.CertiAkita.Meter.Format (X ⊕ Z) Y V α}
  (e : Cryptix.CertiAkita.Meter.V7Bus.Extension F G j) (io : Cryptix.CertiAkita.Meter.Bus F.keyWidth Y n)
  (i : Fin F.keyWidth), (e.bus io).key (Fin.cast (Eq.symm e.width) (Fin.castAdd j i)) = Fin.castAdd j (io.key i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.Extension.bus_key

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.Extension.bus_pad : ∀ {n j : ℕ} {X Z Y W V α : Type} [inst : Fintype X]
  [inst_1 : Fintype Z] [inst_2 : Fintype Y] [inst_3 : Fintype W] [inst_4 : Fintype V]
  {F : Cryptix.CertiAkita.Meter.Format X Y W α} {G : Cryptix.CertiAkita.Meter.Format (X ⊕ Z) Y V α}
  (e : Cryptix.CertiAkita.Meter.V7Bus.Extension F G j) (io : Cryptix.CertiAkita.Meter.Bus F.keyWidth Y n) (i : Fin j),
  (e.bus io).key (Fin.cast (Eq.symm e.width) (Fin.natAdd F.keyWidth i)) = Fin.natAdd n i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.Extension.bus_pad

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.Extension.bus_answer : ∀ {n j : ℕ} {X Z Y W V α : Type} [inst : Fintype X]
  [inst_1 : Fintype Z] [inst_2 : Fintype Y] [inst_3 : Fintype W] [inst_4 : Fintype V]
  {F : Cryptix.CertiAkita.Meter.Format X Y W α} {G : Cryptix.CertiAkita.Meter.Format (X ⊕ Z) Y V α}
  (e : Cryptix.CertiAkita.Meter.V7Bus.Extension F G j) (io : Cryptix.CertiAkita.Meter.Bus F.keyWidth Y n),
  (e.bus io).answer = Cryptix.CertiAkita.Meter.V7Bus.wires j io.answer
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.Extension.bus_answer

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.low_load : ∀ {n j : ℕ} {I : Type} (out : I ↪ Fin n) (v : I → Bool)
  (u : Cryptix.CertiAkita.Meter.Word (n + j)),
  Cryptix.CertiAkita.Meter.V7Bus.low (Cryptix.CertiAkita.Meter.load (Cryptix.CertiAkita.Meter.V7Bus.wires j out) v u) =
    Cryptix.CertiAkita.Meter.load out v (Cryptix.CertiAkita.Meter.V7Bus.low u)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.low_load

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.high_load : ∀ {n j : ℕ} {I : Type} (out : I ↪ Fin n) (v : I → Bool)
  (u : Cryptix.CertiAkita.Meter.Word (n + j)),
  Cryptix.CertiAkita.Meter.V7Bus.high (Cryptix.CertiAkita.Meter.load (Cryptix.CertiAkita.Meter.V7Bus.wires j out) v u) =
    Cryptix.CertiAkita.Meter.V7Bus.high u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.high_load

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.load_low : ∀ {n : ℕ} {I : Type} (j : ℕ) (out : I ↪ Fin n) (v : I → Bool) (i : Fin n),
  Cryptix.CertiAkita.Meter.load (Cryptix.CertiAkita.Meter.V7Bus.wires j out) v (fun x => false) (Fin.castAdd j i) =
    Cryptix.CertiAkita.Meter.load out v (fun x => false) i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.load_low

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.load_high : ∀ {n : ℕ} {I : Type} (j : ℕ) (out : I ↪ Fin n) (v : I → Bool) (r : Fin j),
  Cryptix.CertiAkita.Meter.load (Cryptix.CertiAkita.Meter.V7Bus.wires j out) v (fun x => false) (Fin.natAdd n r) = false
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.load_high

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.low_bit : ∀ {n j : ℕ} (g : Cryptix.CertiAkita.Meter.BitOp n)
  (u : Cryptix.CertiAkita.Meter.Word (n + j)),
  Cryptix.CertiAkita.Meter.V7Bus.low ((Cryptix.CertiAkita.Meter.V7Bus.bit j g).step u) =
    g.step (Cryptix.CertiAkita.Meter.V7Bus.low u)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.low_bit

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.high_bit : ∀ {n j : ℕ} (g : Cryptix.CertiAkita.Meter.BitOp n)
  (u : Cryptix.CertiAkita.Meter.Word (n + j)),
  Cryptix.CertiAkita.Meter.V7Bus.high ((Cryptix.CertiAkita.Meter.V7Bus.bit j g).step u) =
    Cryptix.CertiAkita.Meter.V7Bus.high u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.high_bit

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.low_prepare : ∀ {n j : ℕ} (ops : List (Cryptix.CertiAkita.Meter.BitOp n))
  (u : Cryptix.CertiAkita.Meter.Word (n + j)),
  Cryptix.CertiAkita.Meter.V7Bus.low
      (Cryptix.CertiAkita.Meter.BitOp.run (Cryptix.CertiAkita.Meter.V7Bus.prepare j ops) u) =
    Cryptix.CertiAkita.Meter.BitOp.run ops (Cryptix.CertiAkita.Meter.V7Bus.low u)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.low_prepare

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.high_prepare : ∀ {n j : ℕ} (ops : List (Cryptix.CertiAkita.Meter.BitOp n))
  (u : Cryptix.CertiAkita.Meter.Word (n + j)),
  Cryptix.CertiAkita.Meter.V7Bus.high
      (Cryptix.CertiAkita.Meter.BitOp.run (Cryptix.CertiAkita.Meter.V7Bus.prepare j ops) u) =
    Cryptix.CertiAkita.Meter.V7Bus.high u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.high_prepare

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.prepare_length : ∀ {n : ℕ} (j : ℕ) (ops : List (Cryptix.CertiAkita.Meter.BitOp n)),
  (Cryptix.CertiAkita.Meter.V7Bus.prepare j ops).length = ops.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.prepare_length

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.code_length : ∀ {n : ℕ} (j : ℕ) (ops : List (Cryptix.CertiAkita.Meter.Command n)),
  (Cryptix.CertiAkita.Meter.V7Bus.code j ops).length = ops.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.code_length

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.Extension.address : ∀ {n j : ℕ} {X Z Y W V α : Type} [inst : Fintype X]
  [inst_1 : Fintype Z] [inst_2 : Fintype Y] [inst_3 : Fintype W] [inst_4 : Fintype V]
  {F : Cryptix.CertiAkita.Meter.Format X Y W α} {G : Cryptix.CertiAkita.Meter.Format (X ⊕ Z) Y V α}
  (e : Cryptix.CertiAkita.Meter.V7Bus.Extension F G j) (io : Cryptix.CertiAkita.Meter.Bus F.keyWidth Y n)
  {u : Cryptix.CertiAkita.Meter.Word (n + j)} {x : X},
  Cryptix.CertiAkita.Meter.V7Bus.low u ∘ ⇑io.key = F.key x →
    (Cryptix.CertiAkita.Meter.V7Bus.high u = fun x => false) → u ∘ ⇑(e.bus io).key = G.key (Sum.inl x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.Extension.address

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.Extension.step : ∀ {n j : ℕ} {X Z Y W V α : Type} [inst : Fintype X]
  [inst_1 : Fintype Z] [inst_2 : Fintype Y] [inst_3 : Fintype W] [inst_4 : Fintype V]
  {F : Cryptix.CertiAkita.Meter.Format X Y W α} {G : Cryptix.CertiAkita.Meter.Format (X ⊕ Z) Y V α}
  (e : Cryptix.CertiAkita.Meter.V7Bus.Extension F G j) (io : Cryptix.CertiAkita.Meter.Bus F.keyWidth Y n)
  (H : X ⊕ Z → Y) {g : Cryptix.CertiAkita.Meter.Command n} {u : Cryptix.CertiAkita.Meter.Word (n + j)}
  {s : Cryptix.CertiAkita.Meter.Word n} {entry : Option (X × Y)},
  Cryptix.CertiAkita.Meter.Command.step F io (H ∘ Sum.inl) g (Cryptix.CertiAkita.Meter.V7Bus.low u) = some (s, entry) →
    (Cryptix.CertiAkita.Meter.V7Bus.high u = fun x => false) →
      ∃ v,
        Cryptix.CertiAkita.Meter.Command.step G (e.bus io) H (Cryptix.CertiAkita.Meter.V7Bus.command j g) u =
            some (v, Option.map (fun a => (Sum.inl a.1, a.2)) entry) ∧
          Cryptix.CertiAkita.Meter.V7Bus.low v = s ∧ Cryptix.CertiAkita.Meter.V7Bus.high v = fun x => false
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.Extension.step

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.Extension.loop : ∀ {n j : ℕ} {X Z Y W V α : Type} [inst : Fintype X]
  [inst_1 : Fintype Z] [inst_2 : Fintype Y] [inst_3 : Fintype W] [inst_4 : Fintype V]
  {F : Cryptix.CertiAkita.Meter.Format X Y W α} {G : Cryptix.CertiAkita.Meter.Format (X ⊕ Z) Y V α}
  (e : Cryptix.CertiAkita.Meter.V7Bus.Extension F G j) (io : Cryptix.CertiAkita.Meter.Bus F.keyWidth Y n)
  (H : X ⊕ Z → Y) {ops : List (Cryptix.CertiAkita.Meter.Command n)} {u : Cryptix.CertiAkita.Meter.Word (n + j)}
  {t : Cryptix.CertiAkita.Meter.Trail X Y n},
  Cryptix.CertiAkita.Meter.Command.run F io (H ∘ Sum.inl) ops (Cryptix.CertiAkita.Meter.V7Bus.low u) = some t →
    (Cryptix.CertiAkita.Meter.V7Bus.high u = fun x => false) →
      ∃ v,
        Cryptix.CertiAkita.Meter.Command.run G (e.bus io) H (Cryptix.CertiAkita.Meter.V7Bus.code j ops) u = some v ∧
          Cryptix.CertiAkita.Meter.V7Bus.low v.memory = t.memory ∧
            (Cryptix.CertiAkita.Meter.V7Bus.high v.memory = fun x => false) ∧
              v.log = List.map (fun a => (Sum.inl a.1, a.2)) t.log
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.Extension.loop

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.Extension.charge : ∀ {n j : ℕ} {X Z Y W V α : Type} [inst : Fintype X]
  [inst_1 : Fintype Z] [inst_2 : Fintype Y] [inst_3 : Fintype W] [inst_4 : Fintype V]
  {F : Cryptix.CertiAkita.Meter.Format X Y W α} {G : Cryptix.CertiAkita.Meter.Format (X ⊕ Z) Y V α}
  (e : Cryptix.CertiAkita.Meter.V7Bus.Extension F G j) (io : Cryptix.CertiAkita.Meter.Bus F.keyWidth Y n)
  (H : X ⊕ Z → Y) {ops : List (Cryptix.CertiAkita.Meter.Command n)} {u : Cryptix.CertiAkita.Meter.Word (n + j)}
  {s : Cryptix.CertiAkita.Meter.Word n} {t : Cryptix.CertiAkita.Meter.Trail X Y n}
  {v : Cryptix.CertiAkita.Meter.Trail (X ⊕ Z) Y (n + j)},
  Cryptix.CertiAkita.Meter.Command.run F io (H ∘ Sum.inl) ops s = some t →
    Cryptix.CertiAkita.Meter.Command.run G (e.bus io) H (Cryptix.CertiAkita.Meter.V7Bus.code j ops) u = some v →
      v.log = List.map (fun a => (Sum.inl a.1, a.2)) t.log → v.ticks = t.ticks + 2 * j * t.log.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.Extension.charge

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.Extension.run : ∀ {n j : ℕ} {X Z Y W V α : Type} [inst : Fintype X] [inst_1 : Fintype Z]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] [inst_4 : Fintype V] {F : Cryptix.CertiAkita.Meter.Format X Y W α}
  {G : Cryptix.CertiAkita.Meter.Format (X ⊕ Z) Y V α} (e : Cryptix.CertiAkita.Meter.V7Bus.Extension F G j)
  (io : Cryptix.CertiAkita.Meter.Bus F.keyWidth Y n) (H : X ⊕ Z → Y) {ops : List (Cryptix.CertiAkita.Meter.Command n)}
  {s : Cryptix.CertiAkita.Meter.Word n} {t : Cryptix.CertiAkita.Meter.Trail X Y n}
  {u : Cryptix.CertiAkita.Meter.Word (n + j)},
  Cryptix.CertiAkita.Meter.Command.run F io (H ∘ Sum.inl) ops s = some t →
    (∀ (i : Fin n), u (Fin.castAdd j i) = s i) →
      (∀ (i : Fin j), u (Fin.natAdd n i) = false) →
        ∃ v,
          Cryptix.CertiAkita.Meter.Command.run G (e.bus io) H (Cryptix.CertiAkita.Meter.V7Bus.code j ops) u = some v ∧
            (∀ (i : Fin n), v.memory (Fin.castAdd j i) = t.memory i) ∧
              (∀ (i : Fin j), v.memory (Fin.natAdd n i) = false) ∧
                v.log = List.map (fun a => (Sum.inl a.1, a.2)) t.log ∧ v.ticks = t.ticks + 2 * j * t.log.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.Extension.run

/--
info: @Cryptix.CertiAkita.Meter.V7Bus.Extension.run_load : ∀ {n j : ℕ} {X Z Y W V α I : Type} [inst : Fintype X]
  [inst_1 : Fintype Z] [inst_2 : Fintype Y] [inst_3 : Fintype W] [inst_4 : Fintype V]
  {F : Cryptix.CertiAkita.Meter.Format X Y W α} {G : Cryptix.CertiAkita.Meter.Format (X ⊕ Z) Y V α}
  (e : Cryptix.CertiAkita.Meter.V7Bus.Extension F G j) (io : Cryptix.CertiAkita.Meter.Bus F.keyWidth Y n)
  (H : X ⊕ Z → Y) (out : I ↪ Fin n) (p : I → Bool) {ops : List (Cryptix.CertiAkita.Meter.Command n)}
  {t : Cryptix.CertiAkita.Meter.Trail X Y n},
  Cryptix.CertiAkita.Meter.Command.run F io (H ∘ Sum.inl) ops (Cryptix.CertiAkita.Meter.load out p fun x => false) =
      some t →
    ∃ v,
      Cryptix.CertiAkita.Meter.Command.run G (e.bus io) H (Cryptix.CertiAkita.Meter.V7Bus.code j ops)
            (Cryptix.CertiAkita.Meter.load (Cryptix.CertiAkita.Meter.V7Bus.wires j out) p fun x => false) =
          some v ∧
        (∀ (i : Fin n), v.memory (Fin.castAdd j i) = t.memory i) ∧
          (∀ (i : Fin j), v.memory (Fin.natAdd n i) = false) ∧
            v.log = List.map (fun a => (Sum.inl a.1, a.2)) t.log ∧ v.ticks = t.ticks + 2 * j * t.log.length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.Extension.run_load

/--
info: Cryptix.CertiAkita.Meter.V7Bus.Regression.original : ∃ t,
  Cryptix.CertiAkita.Meter.Command.run Cryptix.CertiAkita.Meter.V7Bus.Regression.old
        Cryptix.CertiAkita.Meter.V7Bus.Regression.io (Cryptix.CertiAkita.Meter.V7Bus.Regression.H ∘ Sum.inl)
        Cryptix.CertiAkita.Meter.V7Bus.Regression.ops Cryptix.CertiAkita.Meter.V7Bus.Regression.start =
      some t ∧
    t.log = [(false, true), (true, false)] ∧ t.memory 0 = false ∧ t.memory 1 = false
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.Regression.original

/--
info: Cryptix.CertiAkita.Meter.V7Bus.Regression.lifted : ∃ t,
  Cryptix.CertiAkita.Meter.Command.run Cryptix.CertiAkita.Meter.V7Bus.Regression.tagged
        (Cryptix.CertiAkita.Meter.V7Bus.Regression.widen.bus Cryptix.CertiAkita.Meter.V7Bus.Regression.io)
        Cryptix.CertiAkita.Meter.V7Bus.Regression.H
        (Cryptix.CertiAkita.Meter.V7Bus.code 1 Cryptix.CertiAkita.Meter.V7Bus.Regression.ops)
        (Cryptix.CertiAkita.Meter.load (Cryptix.CertiAkita.Meter.V7Bus.wires 1 (Function.Embedding.refl (Fin 2)))
          Cryptix.CertiAkita.Meter.V7Bus.Regression.start fun x => false) =
      some t ∧
    t.log = [(Sum.inl false, true), (Sum.inl true, false)] ∧
      t.ticks = 18 ∧ t.memory 0 = false ∧ t.memory 1 = false ∧ t.memory 2 = false
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.Regression.lifted

/--
info: Cryptix.CertiAkita.Meter.V7Bus.Regression.set_tag : have u := fun i => decide (i ≠ 0);
Cryptix.CertiAkita.Meter.Command.step Cryptix.CertiAkita.Meter.V7Bus.Regression.tagged
    (Cryptix.CertiAkita.Meter.V7Bus.Regression.widen.bus Cryptix.CertiAkita.Meter.V7Bus.Regression.io)
    Cryptix.CertiAkita.Meter.V7Bus.Regression.H (Cryptix.CertiAkita.Meter.Command.ask 1) u =
  some
    (Cryptix.CertiAkita.Meter.load
        (Cryptix.CertiAkita.Meter.V7Bus.Regression.widen.bus Cryptix.CertiAkita.Meter.V7Bus.Regression.io).answer
        (Cryptix.CertiAkita.Meter.V7Bus.Regression.tagged.answer false) u,
      some (Sum.inr false, false))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Meter.V7Bus.Regression.set_tag

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.wires_apply' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.wires_apply

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.Extension.bus_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.Extension.bus_key

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.Extension.bus_pad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.Extension.bus_pad

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.Extension.bus_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.Extension.bus_answer

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.low_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.low_load

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.high_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.high_load

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.load_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.load_low

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.load_high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.load_high

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.low_bit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.low_bit

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.high_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.high_bit

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.low_prepare' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.low_prepare

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.high_prepare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.high_prepare

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.prepare_length' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.prepare_length

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.code_length' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.code_length

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.Extension.address' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.Extension.address

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.Extension.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.Extension.step

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.Extension.loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.Extension.loop

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.Extension.charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.Extension.charge

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.Extension.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.Extension.run

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.Extension.run_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.Extension.run_load

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.Regression.original' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.Regression.original

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.Regression.lifted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.Regression.lifted

/--
info: 'Cryptix.CertiAkita.Meter.V7Bus.Regression.set_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Meter.V7Bus.Regression.set_tag
