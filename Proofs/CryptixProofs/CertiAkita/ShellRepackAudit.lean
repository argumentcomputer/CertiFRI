import Cryptix.CertiAkita.ShellRepack

/-!
# Balanced transitions between public shell tables

These declarations pin the digit checks, coefficient layout, two folded
outputs and generated successor. Equality of the new tables is exactly
equality of the previous folded outputs.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.Shallow Cryptix.CertiAkita.Fp128.UnitShell

/--
info: structure Cryptix.CertiAkita.Shallow.ShellRepack.Step : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Shallow.ShellRepack.Step.radius : Nat
  Cryptix.CertiAkita.Shallow.ShellRepack.Step.depth : Nat
  Cryptix.CertiAkita.Shallow.ShellRepack.Step.count : Nat
  Cryptix.CertiAkita.Shallow.ShellRepack.Step.stride : Nat
  Cryptix.CertiAkita.Shallow.ShellRepack.Step.width : Nat
constructor:
  Cryptix.CertiAkita.Shallow.ShellRepack.Step.mk (radius depth count stride width : Nat) : ShellRepack.Step
-/
#guard_msgs (whitespace := lax) in
#print ShellRepack.Step

/--
info: def Cryptix.CertiAkita.Shallow.ShellRepack.Step.Valid : ShellRepack.Step → Prop :=
fun j => 0 < j.radius ∧ 2 * j.radius < Fp128.q ∧ 0 < j.depth ∧ Fp128.q ≤ (2 * j.radius) ^ j.depth
-/
#guard_msgs (whitespace := lax) in
#print ShellRepack.Step.Valid

/--
info: def Cryptix.CertiAkita.Shallow.ShellRepack.Step.check : ShellRepack.Step → Bool :=
fun j => decide (0 < j.radius ∧ 2 * j.radius < Fp128.q ∧ 0 < j.depth ∧ Fp128.q ≤ (2 * j.radius) ^ min j.depth 128)
-/
#guard_msgs (whitespace := lax) in
#print ShellRepack.Step.check

/--
info: def Cryptix.CertiAkita.Shallow.ShellRepack.group : {α : Type} →
  {rows cols : Nat} → Vector α (rows * cols) → Vector (Vector α cols) rows :=
fun {α} {rows cols} x => Vector.ofFn fun i => Vector.ofFn fun j => x[cols * ↑i + ↑j]
-/
#guard_msgs (whitespace := lax) in
#print ShellRepack.group

/--
info: def Cryptix.CertiAkita.Shallow.ShellRepack.digits : {d n : Nat} →
  (j : ShellRepack.Step) → Bind.Packed d n → Vector Fp128.F (j.depth * n * d) :=
fun {d n} j x => Vector.flatten (Bind.encode j.radius j.depth x)
-/
#guard_msgs (whitespace := lax) in
#print ShellRepack.digits

/--
info: def Cryptix.CertiAkita.Shallow.ShellRepack.stream : {d w k : Nat} →
  Vector (Bind.Packed d w) k → Vector Fp128.F (k * w * d) :=
fun {d w k} x => x.flatten.flatten
-/
#guard_msgs (whitespace := lax) in
#print ShellRepack.stream

/--
info: def Cryptix.CertiAkita.Shallow.ShellRepack.pack : {d n : Nat} →
  (b : Profile) →
    (j : ShellRepack.Step) →
      Bind.Packed d n →
        j.depth * n * d = j.count * j.width * (j.stride * b.d) → Vector (Recover.Columns b j.stride j.width) j.count :=
fun {d n} b j x size => ShellRepack.group (ShellRepack.group (Vector.cast size (ShellRepack.digits j x)))
-/
#guard_msgs (whitespace := lax) in
#print ShellRepack.pack

/--
info: def Cryptix.CertiAkita.Shallow.ShellRepack.Ready : {a : Profile} →
  Profile → ShellRepack.Step → ShellMessageMatrix.Batch a → Prop :=
fun {a} b j A =>
  j.check = true ∧
    j.count ≤ 2 ^ 64 ∧ 0 < j.stride ∧ j.depth * A.width * (A.stride * a.d) = j.count * j.width * (j.stride * b.d)
-/
#guard_msgs (whitespace := lax) in
#print ShellRepack.Ready

/--
info: def Cryptix.CertiAkita.Shallow.ShellRepack.link : {a b : Profile} →
  ShellRepack.Step → (A : ShellMessageMatrix.Batch a) → Recover.Digests A.count → ShellMessageMatrix.Batch b → Bool :=
fun {a b} j A ds B =>
  if ShellRepack.Ready b j A ∧ B.count = j.count ∧ B.stride = j.stride ∧ B.width = j.width then
    (ShellRepack.stream B.lhs).toArray == (ShellRepack.digits j (Recover.fold a A.stride ds A.lhs)).toArray &&
      (ShellRepack.stream B.rhs).toArray == (ShellRepack.digits j (Recover.fold a A.stride ds A.rhs)).toArray
  else false
-/
#guard_msgs (whitespace := lax) in
#print ShellRepack.link

/--
info: def Cryptix.CertiAkita.Shallow.ShellRepack.make : {a : Profile} →
  (b : Profile) →
    (j : ShellRepack.Step) →
      (A : ShellMessageMatrix.Batch a) →
        Recover.Digests A.count → ShellRepack.Ready b j A → ShellMessageMatrix.Batch b :=
fun {a} b j A ds ok =>
  { count := j.count, stride := j.stride, width := j.width, fits := ⋯, positive := ⋯,
    lhs := ShellRepack.pack b j (Recover.fold a A.stride ds A.lhs) ⋯,
    rhs := ShellRepack.pack b j (Recover.fold a A.stride ds A.rhs) ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print ShellRepack.make

/--
info: def Cryptix.CertiAkita.Shallow.ShellRepack.generate? : {a : Profile} →
  (b : Profile) →
    ShellRepack.Step →
      (A : ShellMessageMatrix.Batch a) → Recover.Digests A.count → Option (ShellMessageMatrix.Batch b) :=
fun {a} b j A ds => if ok : ShellRepack.Ready b j A then some (ShellRepack.make b j A ds ok) else none
-/
#guard_msgs (whitespace := lax) in
#print ShellRepack.generate?

/--
info: ShellRepack.Step.check_iff : ∀ (j : ShellRepack.Step), j.check = true ↔ j.Valid
-/
#guard_msgs (whitespace := lax) in
#check @ShellRepack.Step.check_iff

/--
info: @ShellRepack.flatten_group : ∀ {α : Type} {rows cols : Nat} (x : Vector α (rows * cols)),
  (ShellRepack.group x).flatten = x
-/
#guard_msgs (whitespace := lax) in
#check @ShellRepack.flatten_group

/--
info: @ShellRepack.group_flatten : ∀ {α : Type} {rows cols : Nat} (x : Vector (Vector α cols) rows),
  ShellRepack.group x.flatten = x
-/
#guard_msgs (whitespace := lax) in
#check @ShellRepack.group_flatten

/--
info: @ShellRepack.flatten_injective : ∀ {α : Type} {rows cols : Nat} {x y : Vector (Vector α cols) rows},
  x.flatten = y.flatten → x = y
-/
#guard_msgs (whitespace := lax) in
#check @ShellRepack.flatten_injective

/--
info: @ShellRepack.digits_injective : ∀ {d n : Nat} {j : ShellRepack.Step},
  j.Valid → ∀ {x y : Bind.Packed d n}, (ShellRepack.digits j x).toArray = (ShellRepack.digits j y).toArray → x = y
-/
#guard_msgs (whitespace := lax) in
#check @ShellRepack.digits_injective

/--
info: @ShellRepack.stream_injective : ∀ {d w k : Nat} {x y : Vector (Bind.Packed d w) k},
  (ShellRepack.stream x).toArray = (ShellRepack.stream y).toArray → x = y
-/
#guard_msgs (whitespace := lax) in
#check @ShellRepack.stream_injective

/--
info: @ShellRepack.stream_pack : ∀ {d n : Nat} (b : Profile) (j : ShellRepack.Step) (x : Bind.Packed d n)
  (size : j.depth * n * d = j.count * j.width * (j.stride * b.d)),
  (ShellRepack.stream (ShellRepack.pack b j x size)).toArray = (ShellRepack.digits j x).toArray
-/
#guard_msgs (whitespace := lax) in
#check @ShellRepack.stream_pack

/--
info: @ShellRepack.link_iff : ∀ {a b : Profile} (j : ShellRepack.Step) (A : ShellMessageMatrix.Batch a)
  (ds : Recover.Digests A.count) (B : ShellMessageMatrix.Batch b),
  ShellRepack.link j A ds B = true ↔
    (ShellRepack.Ready b j A ∧ B.count = j.count ∧ B.stride = j.stride ∧ B.width = j.width) ∧
      (ShellRepack.stream B.lhs).toArray = (ShellRepack.digits j (Recover.fold a A.stride ds A.lhs)).toArray ∧
        (ShellRepack.stream B.rhs).toArray = (ShellRepack.digits j (Recover.fold a A.stride ds A.rhs)).toArray
-/
#guard_msgs (whitespace := lax) in
#check @ShellRepack.link_iff

/--
info: @ShellRepack.honest : ∀ {a b : Profile} (j : ShellRepack.Step) (A : ShellMessageMatrix.Batch a)
  (ds : Recover.Digests A.count) (ok : ShellRepack.Ready b j A),
  ShellRepack.link j A ds (ShellRepack.make b j A ds ok) = true
-/
#guard_msgs (whitespace := lax) in
#check @ShellRepack.honest

/--
info: @ShellRepack.generate_iff : ∀ {a : Profile} (b : Profile) (j : ShellRepack.Step) (A : ShellMessageMatrix.Batch a)
  (ds : Recover.Digests A.count) (B : ShellMessageMatrix.Batch b),
  ShellRepack.generate? b j A ds = some B ↔ ShellRepack.link j A ds B = true
-/
#guard_msgs (whitespace := lax) in
#check @ShellRepack.generate_iff

/--
info: @ShellRepack.reflects : ∀ {a b : Profile} {j : ShellRepack.Step} {A : ShellMessageMatrix.Batch a}
  {ds : Recover.Digests A.count} {B : ShellMessageMatrix.Batch b},
  ShellRepack.link j A ds B = true → B.lhs = B.rhs → Recover.fold a A.stride ds A.lhs = Recover.fold a A.stride ds A.rhs
-/
#guard_msgs (whitespace := lax) in
#check @ShellRepack.reflects

/--
info: @ShellRepack.preserves : ∀ {a b : Profile} {j : ShellRepack.Step} {A : ShellMessageMatrix.Batch a}
  {ds : Recover.Digests A.count} {B : ShellMessageMatrix.Batch b},
  ShellRepack.link j A ds B = true → Recover.fold a A.stride ds A.lhs = Recover.fold a A.stride ds A.rhs → B.lhs = B.rhs
-/
#guard_msgs (whitespace := lax) in
#check @ShellRepack.preserves

/--
info: @ShellRepack.equal_iff : ∀ {a b : Profile} {j : ShellRepack.Step} {A : ShellMessageMatrix.Batch a}
  {ds : Recover.Digests A.count} {B : ShellMessageMatrix.Batch b},
  ShellRepack.link j A ds B = true →
    (B.lhs = B.rhs ↔ Recover.fold a A.stride ds A.lhs = Recover.fold a A.stride ds A.rhs)
-/
#guard_msgs (whitespace := lax) in
#check @ShellRepack.equal_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellRepack.Step.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellRepack.Step.check_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellRepack.flatten_group' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellRepack.flatten_group

/--
info: 'Cryptix.CertiAkita.Shallow.ShellRepack.group_flatten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellRepack.group_flatten

/--
info: 'Cryptix.CertiAkita.Shallow.ShellRepack.flatten_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellRepack.flatten_injective

/--
info: 'Cryptix.CertiAkita.Shallow.ShellRepack.digits_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellRepack.digits_injective

/--
info: 'Cryptix.CertiAkita.Shallow.ShellRepack.stream_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellRepack.stream_injective

/--
info: 'Cryptix.CertiAkita.Shallow.ShellRepack.stream_pack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellRepack.stream_pack

/--
info: 'Cryptix.CertiAkita.Shallow.ShellRepack.link_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellRepack.link_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellRepack.honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellRepack.honest

/--
info: 'Cryptix.CertiAkita.Shallow.ShellRepack.generate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellRepack.generate_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellRepack.reflects' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellRepack.reflects

/--
info: 'Cryptix.CertiAkita.Shallow.ShellRepack.preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellRepack.preserves

/--
info: 'Cryptix.CertiAkita.Shallow.ShellRepack.equal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellRepack.equal_iff
