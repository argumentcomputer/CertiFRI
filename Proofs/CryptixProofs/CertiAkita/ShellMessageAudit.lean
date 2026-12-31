import CryptixProofs.CertiAkita.ShellMatrixClient

/-!
# Message bytes used for BLAKE2b parent and child lanes
-/

open Cryptix.CertiAkita.Shallow.ShellMessage

set_option pp.proofs true

/--
info: structure Cryptix.CertiAkita.Shallow.ShellMessage.Codec (p : Cryptix.CertiAkita.Shallow.Plan) (M : Type) : Type
number of parameters: 2
fields:
  Cryptix.CertiAkita.Shallow.ShellMessage.Codec.level : M → Level p
  Cryptix.CertiAkita.Shallow.ShellMessage.Codec.statement : M → Cryptix.CertiAkita.OuterAir.Paired.Public.Statement
  Cryptix.CertiAkita.Shallow.ShellMessage.Codec.prefixBytes : M → ByteArray
  Cryptix.CertiAkita.Shallow.ShellMessage.Codec.unique : ∀ (m n : M),
      self.level m = self.level n →
        self.statement m = self.statement n → self.prefixBytes m = self.prefixBytes n → m = n
constructor:
  Cryptix.CertiAkita.Shallow.ShellMessage.Codec.mk {p : Cryptix.CertiAkita.Shallow.Plan} {M : Type}
    (level : M → Level p) (statement : M → Cryptix.CertiAkita.OuterAir.Paired.Public.Statement)
    (prefixBytes : M → ByteArray)
    (unique : ∀ (m n : M), level m = level n → statement m = statement n → prefixBytes m = prefixBytes n → m = n) :
    Codec p M
-/
#guard_msgs (whitespace := lax) in
#print Codec

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessage.ofInjective : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (M → Level p) →
      (M → Cryptix.CertiAkita.OuterAir.Paired.Public.Statement) →
        (encode : M → ByteArray) → (∀ (m n : M), encode m = encode n → m = n) → Codec p M :=
fun {M} p level statement encode inj =>
  { level := level, statement := statement, prefixBytes := encode, unique := fun m n x x_1 => inj m n }
-/
#guard_msgs (whitespace := lax) in
#print ofInjective

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessage.personal : ByteArray :=
"Ix-Akita-Q2-SP01".toUTF8
-/
#guard_msgs (whitespace := lax) in
#print personal

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessage.parentInput : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) → Codec p M → M → Index → ByteArray :=
fun {M} p codec m j =>
  (Cryptix.CertiAkita.Shallow.header p (codec.level m, j, Cryptix.CertiBlake2b.Digest64.zero)).toBytes ++
    (Cryptix.CertiAkita.OuterAir.Paired.Public.scopeBytes (codec.statement m) ++ codec.prefixBytes m)
-/
#guard_msgs (whitespace := lax) in
#print parentInput

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessage.framed : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) → Codec p M → Scalar p M → ByteArray × ByteArray :=
fun {M} p codec x =>
  match x with
  | (Sum.inl m, j) => (personal, parentInput p codec m j)
  | (Sum.inr v, j) => (Cryptix.CertiAkita.Shallow.personal, Cryptix.CertiAkita.Shallow.input p (v.1, j, v.2))
-/
#guard_msgs (whitespace := lax) in
#print framed

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessage.concrete : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) → Codec p M → Scalar p M → Cryptix.CertiBlake2b.Digest64 :=
fun {M} p codec k => Cryptix.CertiBlake2b.hashWithPersonal (framed p codec k).1 (framed p codec k).2
-/
#guard_msgs (whitespace := lax) in
#print concrete

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessage.link : {M : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) → Codec p M → M → Cryptix.CertiBlake2b.Digest64 :=
fun {M} p codec m => concrete p codec (Sum.inl m, 0)
-/
#guard_msgs (whitespace := lax) in
#print link

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellMessage.Prefix : ℕ → Type :=
fun cap => (n : Fin (cap + 1)) × (Fin ↑n → Fin 256)
-/
#guard_msgs (whitespace := lax) in
#print Prefix

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessage.Prefix.bytes : {cap : ℕ} → Prefix cap → ByteArray :=
fun {cap} x => { data := Array.ofFn fun i => UInt8.ofFin (x.snd i) }
-/
#guard_msgs (whitespace := lax) in
#print Prefix.bytes

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessage.prefix? : (cap : ℕ) → ByteArray → Option (Prefix cap) :=
fun cap b => if h : b.size ≤ cap then some ⟨⟨b.size, prefix?._proof_2 cap b h⟩, fun i => b[↑i].toFin⟩ else none
-/
#guard_msgs (whitespace := lax) in
#print prefix?

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellMessage.Message : Cryptix.CertiAkita.Shallow.Plan → ℕ → Type :=
fun p cap => Level p × Cryptix.CertiAkita.OuterAir.Paired.Public.Statement × Prefix cap
-/
#guard_msgs (whitespace := lax) in
#print Message

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessage.bounded : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) → Codec p (Message p cap) :=
fun p cap =>
  { level := Prod.fst, statement := fun m => m.2.1, prefixBytes := fun m => m.2.2.bytes,
    unique := bounded._proof_1 p cap }
-/
#guard_msgs (whitespace := lax) in
#print bounded

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessage.message? : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) → Level p → Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → ByteArray → Option (Message p cap) :=
fun p cap level st bs => Option.map (fun x => (level, st, x)) (prefix? cap bs)
-/
#guard_msgs (whitespace := lax) in
#print message?

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessage.read? : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (cap : ℕ) → Level p → Index → ByteArray → Option (Message p cap) :=
fun p cap level j b =>
  if b.size > 384 + cap then none
  else
    if
        (b.extract 0 64 !=
            (Cryptix.CertiAkita.Shallow.header p (level, j, Cryptix.CertiBlake2b.Digest64.zero)).toBytes) =
          true then
      none
    else
      have rest := b.extract 64 b.size;
      do
      let st ← Cryptix.CertiAkita.OuterAir.Paired.Public.readScope? (rest.extract 0 320)
      message? p cap level st (rest.extract 320 rest.size)
-/
#guard_msgs (whitespace := lax) in
#print read?

/--
info: domains : personal.size = 16 ∧
  [personal, Cryptix.CertiAkita.Shallow.personal, Cryptix.CertiAkita.OuterAir.Paired.Public.freshDomain,
      Cryptix.CertiAkita.OuterAir.Paired.personal, Cryptix.CertiAkita.OuterAir.FirstFold.personal,
      Cryptix.CertiAkita.OuterAir.Work.freshPersonal, Cryptix.CertiAkita.OuterAir.personal,
      Cryptix.CertiAkita.OuterGkr.V2.personal, Cryptix.CertiAkita.OuterAir.commitDomain,
      Cryptix.CertiAkita.OuterRound.personal, Cryptix.CertiAkita.OuterGkr.rootDomain,
      Cryptix.CertiAkita.OuterGkr.mixDomain, Cryptix.CertiAkita.OuterGkr.lowDomain,
      Cryptix.CertiAkita.OuterGkr.highDomain].Nodup
-/
#guard_msgs (whitespace := lax) in
#check @domains

/--
info: separate : personal ≠ Cryptix.CertiAkita.Shallow.personal
-/
#guard_msgs (whitespace := lax) in
#check @separate

/--
info: @parent_size : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (codec : Codec p M) (m : M) (j : Index),
  (parentInput p codec m j).size = 384 + (codec.prefixBytes m).size
-/
#guard_msgs (whitespace := lax) in
#check @parent_size

/--
info: @parent_plan : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (codec : Codec p M) {N : Type}
  {r : Cryptix.CertiAkita.Shallow.Plan} {other : Codec r N} {m : M} {n : N} {i j : Index},
  parentInput p codec m i = parentInput r other n j → p = r
-/
#guard_msgs (whitespace := lax) in
#check @parent_plan

/--
info: @parent_injective : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (codec : Codec p M) {m n : M} {i j : Index},
  parentInput p codec m i = parentInput p codec n j → m = n ∧ i = j
-/
#guard_msgs (whitespace := lax) in
#check @parent_injective

/--
info: @domain_size : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (codec : Codec p M) (k : Scalar p M),
  (framed p codec k).1.size = 16
-/
#guard_msgs (whitespace := lax) in
#check @domain_size

/--
info: @framed_injective : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (codec : Codec p M) {x y : Scalar p M},
  framed p codec x = framed p codec y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @framed_injective

/--
info: @bytes_injective : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (codec : Codec p M) {x y : Scalar p M},
  (framed p codec x).1 ++ (framed p codec x).2 = (framed p codec y).1 ++ (framed p codec y).2 → x = y
-/
#guard_msgs (whitespace := lax) in
#check @bytes_injective

/--
info: @concrete_parent : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (codec : Codec p M) (m : M) (j : Index),
  concrete p codec (Sum.inl m, j) = Cryptix.CertiBlake2b.hashWithPersonal personal (parentInput p codec m j)
-/
#guard_msgs (whitespace := lax) in
#check @concrete_parent

/--
info: @concrete_child : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (codec : Codec p M) (v : Site p) (j : Index),
  concrete p codec (Sum.inr v, j) = Cryptix.CertiAkita.Shallow.blake p (v.1, j, v.2)
-/
#guard_msgs (whitespace := lax) in
#check @concrete_child

/--
info: @link_eq : ∀ {M : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (codec : Codec p M) (m : M),
  link p codec m = Cryptix.CertiBlake2b.hashWithPersonal personal (parentInput p codec m 0)
-/
#guard_msgs (whitespace := lax) in
#check @link_eq

/--
info: @Prefix.size : ∀ {cap : ℕ} (x : Prefix cap), x.bytes.size = ↑x.fst
-/
#guard_msgs (whitespace := lax) in
#check @Prefix.size

/--
info: @Prefix.bound : ∀ {cap : ℕ} (x : Prefix cap), x.bytes.size ≤ cap
-/
#guard_msgs (whitespace := lax) in
#check @Prefix.bound

/--
info: @Prefix.injective : ∀ {cap : ℕ} {x y : Prefix cap}, x.bytes = y.bytes → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Prefix.injective

/--
info: @decoded : ∀ {cap : ℕ} {b : ByteArray} {x : Prefix cap}, prefix? cap b = some x → x.bytes = b
-/
#guard_msgs (whitespace := lax) in
#check @decoded

/--
info: prefix_iff : ∀ (cap : ℕ) (b : ByteArray) (x : Prefix cap), prefix? cap b = some x ↔ x.bytes = b
-/
#guard_msgs (whitespace := lax) in
#check @prefix_iff

/--
info: message_iff : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ) (level : Level p)
  (st : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement) (b : ByteArray) (m : Message p cap),
  message? p cap level st b = some m ↔ m.1 = level ∧ m.2.1 = st ∧ m.2.2.bytes = b
-/
#guard_msgs (whitespace := lax) in
#check @message_iff

/--
info: @payload : ∀ {cap : ℕ} (p : Cryptix.CertiAkita.Shallow.Plan) (m : Message p cap) (j : Index),
  parentInput p (bounded p cap) m j =
    (Cryptix.CertiAkita.Shallow.header p (m.1, j, Cryptix.CertiBlake2b.Digest64.zero)).toBytes ++
      (Cryptix.CertiAkita.OuterAir.Paired.Public.scopeBytes m.2.1 ++ m.2.2.bytes)
-/
#guard_msgs (whitespace := lax) in
#check @payload

/--
info: @parent_bound : ∀ {cap : ℕ} (p : Cryptix.CertiAkita.Shallow.Plan) (m : Message p cap) (j : Index),
  (parentInput p (bounded p cap) m j).size ≤ 384 + cap
-/
#guard_msgs (whitespace := lax) in
#check @parent_bound

/--
info: read_iff : ∀ (p : Cryptix.CertiAkita.Shallow.Plan) (cap : ℕ) (level : Level p) (j : Index) (b : ByteArray)
  (m : Message p cap), read? p cap level j b = some m ↔ m.1 = level ∧ parentInput p (bounded p cap) m j = b
-/
#guard_msgs (whitespace := lax) in
#check @read_iff

/--
info: @read_parent : ∀ {cap : ℕ} (p : Cryptix.CertiAkita.Shallow.Plan) (m : Message p cap) (j : Index),
  read? p cap m.1 j (parentInput p (bounded p cap) m j) = some m
-/
#guard_msgs (whitespace := lax) in
#check @read_parent

/--
info: @framed_plan : ∀ {M N : Type} {p r : Cryptix.CertiAkita.Shallow.Plan} {codec : Codec p M} {other : Codec r N}
  {x : Scalar p M} {y : Scalar r N}, framed p codec x = framed r other y → p = r
-/
#guard_msgs (whitespace := lax) in
#check @framed_plan

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.domains' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms domains

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.separate' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms separate

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.parent_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms parent_size

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.parent_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms parent_plan

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.parent_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms parent_injective

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.domain_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms domain_size

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.framed_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms framed_injective

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.bytes_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bytes_injective

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.concrete_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms concrete_parent

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.concrete_child' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms concrete_child

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.link_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms link_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.Prefix.size' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Prefix.size

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.Prefix.bound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Prefix.bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.Prefix.injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Prefix.injective

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.decoded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decoded

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.prefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prefix_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.message_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms message_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.payload' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms payload

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.parent_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms parent_bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.read_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.read_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_parent

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessage.framed_plan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms framed_plan
