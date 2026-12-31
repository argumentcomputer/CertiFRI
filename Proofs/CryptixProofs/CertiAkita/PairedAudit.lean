import CryptixProofs.CertiAkita.PairedClaim

/-!
# Locks for the direct and paired first-fold verifiers

The compact specialization uses the public periodic table.
It explicitly exposes the remaining computational term. The standard
oracle simulation and the two-domain estimate have different costs.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir

/--
info: def Cryptix.CertiAkita.OuterAir.FirstFold.checkRows : FirstFold.Setup →
  Commitment → Request → Fp128.QuadraticRoot.Point → FirstFold.Opening → Fp128.QuadraticResponse.Challenges → Bool :=
fun s cm r p o c =>
  have ds := Fp128.QuadraticRoot.digits o.partials;
  Fp128.QuadraticResponse.check o.z && r.point == p.coords && Fp128.QuadraticRoot.scalar p ds == r.value &&
            FirstFold.same (FirstFold.project o.z p Fp128.QuadraticRoot.Side.real)
              (FirstFold.foldPartials o.partials c Fp128.QuadraticRoot.Side.real) &&
          FirstFold.same (FirstFold.project o.z p Fp128.QuadraticRoot.Side.imag)
            (FirstFold.foldPartials o.partials c Fp128.QuadraticRoot.Side.imag) &&
        FirstFold.same (Fp128.image s (FirstFold.zCols o.z) FirstFold.checkRows._proof_1)
          (FirstFold.foldImages o.inputs c) &&
      FirstFold.same (Fp128.QuadraticRoot.message s ds) o.msg &&
    FirstFold.same (FirstFold.inputPayload s o.inputs) cm
-/
#guard_msgs (whitespace := lax) in
#print FirstFold.checkRows

/--
info: def Cryptix.CertiAkita.OuterAir.FirstFold.Equations : FirstFold.Setup →
  Commitment → Request → Fp128.QuadraticRoot.Point → FirstFold.Opening → Fp128.QuadraticResponse.Challenges → Prop :=
fun s cm r p o c =>
  Fp128.QuadraticResponse.Bounded o.z ∧
    Fp128.QuadraticRoot.Rows (Poly.read (Vector.get s)) cm r (Fp128.QuadraticRoot.encode o.msg)
      (Fp128.QuadraticResponse.polys c) p (FirstFold.slices o.inputs) (Fp128.QuadraticRoot.digits o.partials)
      (FirstFold.zCols o.z)
-/
#guard_msgs (whitespace := lax) in
#print FirstFold.Equations

/--
info: def Cryptix.CertiAkita.OuterAir.FirstFold.Canonical : Oracle 9 →
  FirstFold.Coins → FirstFold.Setup → OuterGkr.Context → Commitment → ByteArray → Prop :=
fun H G s ctx cm b =>
  b.size < 100000 ∧
    ∃ t o req p,
      b = FirstFold.frame t.encode o ∧
        parse? 9 (FirstFold.air b) = some t ∧
          FirstFold.decode? (FirstFold.opening b) = some o ∧
            requestWith H ctx cm (FirstFold.air b) = some req ∧
              req.point = p.coords ∧ FirstFold.Equations s cm req p o (FirstFold.draws G cm req p o.msg)
-/
#guard_msgs (whitespace := lax) in
#print FirstFold.Canonical

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.work : Cryptix.CertiBlake2b.Digest64 → Bool :=
fun d => decide (↑(Qrom.unpack d).2.2.2 < 2 ^ 110)
-/
#guard_msgs (whitespace := lax) in
#print Paired.work

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.input : Paired.Ticket × Fin 17 → ByteArray :=
fun k => Paired.lane k.1.1 k.2 ++ ↑k.1.2
-/
#guard_msgs (whitespace := lax) in
#print Paired.input

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Fits : Paired.Proof → Prop :=
fun p =>
  p.pre.size = byteSize 9 ∧
    Fp128.QuadraticResponse.Bounded p.first.z ∧
      Fp128.QuadraticResponse.Bounded p.second ∧ (Paired.encode p).size < 100000
-/
#guard_msgs (whitespace := lax) in
#print Paired.Fits

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Separates : Fp128.QuadraticRoot.Partials → Fp128.QuadraticRoot.Partials → Prop :=
fun a b => ∃ side i, Function.Injective fun u => Poly.mul (Fp128.Sparse.candidate ↑u).get (Paired.gap a b side i)
-/
#guard_msgs (whitespace := lax) in
#print Paired.Separates

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.hit : Grid → Paired.Ticket → Paired.Answers → Prop :=
fun g t h =>
  Paired.Separates (Paired.expected g t) t.1.es ∧
    Paired.work (h 16) = true ∧
      (Paired.Agrees (Paired.expected g t) t.1.es fun j => h ⟨↑j, ⋯⟩) ∧
        Paired.Agrees (Paired.expected g t) t.1.es fun j => h ⟨8 + ↑j, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Paired.hit

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Consistent : FirstFold.Setup →
  OuterGkr.Context → Grid → ByteArray → Oracle 9 → Paired.Coins → Prop :=
fun s ctx g b H G =>
  ∃ o r p,
    Paired.decode? b = some o ∧
      requestWith H ctx (Fp128.commit s g) o.pre = some r ∧
        r.point = p.coords ∧
          o.first.inputs = Fp128.CommitBinding.blocks s g ∧
            o.first.partials = Fp128.QuadraticRoot.partials g p ∧
              o.first.msg = Fp128.QuadraticRoot.opening s g p ∧
                r.value = eval r.point (packed 9 (asTrace g)) ∧
                  Valid 9 ctx (Fp128.commit s g) (asTrace g) o.pre ∧
                    have h := Paired.answers G (Paired.ticket (Fp128.commit s g) r p o);
                    o.first.z = Fp128.QuadraticResponse.response g (Paired.left h) ∧
                      o.second = Fp128.QuadraticResponse.response g (Paired.right h)
-/
#guard_msgs (whitespace := lax) in
#print Paired.Consistent

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Matrix : FirstFold.Setup →
  OuterGkr.Context → Grid → ByteArray → Oracle 9 → Paired.Coins → Prop :=
fun s ctx g b H G =>
  ∃ o r p,
    Paired.decode? b = some o ∧
      requestWith H ctx (Fp128.commit s g) o.pre = some r ∧
        r.point = p.coords ∧
          have h := Paired.answers G (Paired.ticket (Fp128.commit s g) r p o);
          FirstFold.BindingResidual s g o.first (Paired.left h) ∨
            FirstFold.BindingResidual s g (Paired.again o.first o.second) (Paired.right h)
-/
#guard_msgs (whitespace := lax) in
#print Paired.Matrix

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Exceptional : Grid → Paired.Ticket → Prop :=
fun g x => x.1.es ≠ Paired.expected g x ∧ ¬Paired.Separates (Paired.expected g x) x.1.es
-/
#guard_msgs (whitespace := lax) in
#print Paired.Exceptional

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.residual : {W : Type} →
  FirstFold.Setup → OuterGkr.Context → Grid → (W → ByteArray) → W → Oracle 9 → Paired.Coins → Prop :=
fun {W} s ctx g packet w H G =>
  Paired.pass s ctx g packet w H G ∧
    (Paired.Matrix s ctx g (packet w) (Work.coins H) G ∨
      Paired.Exceptional g (Paired.selected (Work.coins H) ctx (Fp128.commit s g) (packet w)))
-/
#guard_msgs (whitespace := lax) in
#print Paired.residual

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.compactInput : ByteArray → Bool :=
fun b => if b.size ≥ 100000 then false else Option.any (fun o => FirstFold.compact o.first.partials) (Paired.decode? b)
-/
#guard_msgs (whitespace := lax) in
#print Paired.Pinned.compactInput

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.verify : ByteArray → Bool :=
fun b => Paired.Pinned.compactInput b && Paired.verify b
-/
#guard_msgs (whitespace := lax) in
#print Paired.Pinned.verify

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.Canonical : ByteArray → Prop :=
fun b =>
  b.size < 100000 ∧
    ∃ s o r p,
      Fp128.setup? Fp128.seed = some s ∧
        Paired.Fits o ∧
          Paired.encode o = b ∧
            FirstFold.compact o.first.partials = true ∧
              Work.request? 9 Example.context Example.commitment o.pre = some r ∧
                r.point = p.coords ∧
                  have h := Paired.answers Paired.blake (Paired.ticket Example.commitment r p o);
                  Paired.work (h 16) = true ∧
                    FirstFold.Equations s Example.commitment r p o.first (Paired.left h) ∧
                      FirstFold.Equations s Example.commitment r p (Paired.again o.first o.second) (Paired.right h)
-/
#guard_msgs (whitespace := lax) in
#print Paired.Pinned.Canonical

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.bad : {W : Type} →
  (W → ByteArray) → FirstFold.Setup → W → Paired.Pinned.Hash → Prop :=
fun {W} packet s w H =>
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Paired.Pinned.program (packet w)) = true ∧
    ¬Paired.Consistent s Example.context (grid Example.rows) (packet w) (Work.coins (H ∘ Sum.inl)) (H ∘ Sum.inr)
-/
#guard_msgs (whitespace := lax) in
#print Paired.Pinned.bad

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.binding : {W : Type} →
  (W → ByteArray) → FirstFold.Setup → W → Paired.Pinned.Hash → Prop :=
fun {W} packet s w H =>
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Paired.Pinned.program (packet w)) = true ∧
    Paired.Matrix s Example.context (grid Example.rows) (packet w) (Work.coins (H ∘ Sum.inl)) (H ∘ Sum.inr)
-/
#guard_msgs (whitespace := lax) in
#print Paired.Pinned.binding

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.target : ℕ → ℝ :=
fun Q => (↑(Q + 101) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#print Paired.Pinned.target

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.Security : Prop :=
∀ (W : Type) [inst : Fintype W] (packet : W → ByteArray)
  (A : Qrom.Prover Paired.Pinned.Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (s : FirstFold.Setup),
  Example.pin? = some s →
    Qrom.probability A Qrom.xor Q (Paired.Pinned.bad packet s) ≤
        Qrom.probability A Qrom.xor Q (Paired.Pinned.binding packet s) + 21 / 256 * Paired.Pinned.target Q ∧
      (Q + 101 ≤ 2 ^ 64 →
        Qrom.probability A Qrom.xor Q (Paired.Pinned.binding packet s) ≤ 235 / 256 * Paired.Pinned.target Q →
          Qrom.probability A Qrom.xor Q (Paired.Pinned.bad packet s) ≤ Paired.Pinned.target Q ∧
            Paired.Pinned.target Q ≤ 1 / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#print Paired.Pinned.Security

/--
info: Fp128.QuadraticResponse.word_eq : ∀ (b : ByteArray) (start n : ℕ),
  Fp128.QuadraticResponse.word b start n = Fp128.Sparse.word b start n
-/
#guard_msgs (whitespace := lax) in
#check @Fp128.QuadraticResponse.word_eq

/--
info: FirstFold.input_eq : ∀ (s : FirstFold.Setup) (xs : FirstFold.Blocks),
  FirstFold.inputPayload s xs =
    Fp128.CommitBinding.last s (Fp128.CommitBinding.first s (Fp128.CommitBinding.stack s xs))
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.input_eq

/--
info: FirstFold.input_correct : ∀ (s : FirstFold.Setup) (x : FirstFold.Blocks),
  FirstFold.inputPayload s x = Fp128.QuadraticRoot.originalPayload (Poly.read (Vector.get s)) (FirstFold.slices x)
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.input_correct

/--
info: FirstFold.fold_images : ∀ (xs : FirstFold.Blocks) (c : Fp128.QuadraticResponse.Challenges),
  FirstFold.foldImages xs c =
    Vector.ofFn
      (Poly.addRows 8 fun i =>
        (Poly.embed 8 (Poly.column (Fp128.QuadraticResponse.polys c) i)).mul
          (if hi : i < 8 then Fp128.decodedInner (FirstFold.slices xs ⟨i, hi⟩) else fun x => 0))
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.fold_images

/--
info: FirstFold.fold_partials : ∀ (es : Fp128.QuadraticRoot.Partials) (c : Fp128.QuadraticResponse.Challenges)
  (side : Fp128.QuadraticRoot.Side),
  FirstFold.foldPartials es c side =
    Vector.ofFn
      (Poly.addRows 8 fun i =>
        (Poly.column (Fp128.QuadraticResponse.polys c) i).mul fun k =>
          side.pick (Fp128.QuadraticRoot.decoded (Fp128.QuadraticRoot.digits es) i ↑k))
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.fold_partials

/--
info: FirstFold.rows_iff : ∀ (s : FirstFold.Setup) (cm : Commitment) (r : Request) (p : Fp128.QuadraticRoot.Point)
  (o : FirstFold.Opening) (c : Fp128.QuadraticResponse.Challenges),
  FirstFold.checkRows s cm r p o c = true ↔
    Fp128.QuadraticResponse.Bounded o.z ∧
      Fp128.QuadraticRoot.Rows (Poly.read (Vector.get s)) cm r (Fp128.QuadraticRoot.encode o.msg)
        (Fp128.QuadraticResponse.polys c) p (FirstFold.slices o.inputs) (Fp128.QuadraticRoot.digits o.partials)
        (FirstFold.zCols o.z)
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.rows_iff

/--
info: @FirstFold.words_iff : ∀ {n : ℕ} (b : ByteArray) (x : Vector Fp128.Ext n),
  FirstFold.readWords? n b = some x ↔ b = FirstFold.words x
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.words_iff

/--
info: FirstFold.images_iff : ∀ (b : ByteArray) (x : FirstFold.Blocks),
  FirstFold.readImages? b = some x ↔ b = FirstFold.images x
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.images_iff

/--
info: FirstFold.partial_iff : ∀ (short : Bool) (b : ByteArray) (x : Fp128.QuadraticRoot.Partials),
  FirstFold.readPartials? short b = some x ↔ short = FirstFold.compact x ∧ b = FirstFold.partialBytes x
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.partial_iff

/--
info: @FirstFold.FoldKey.injective : ∀ {x y : FirstFold.FoldKey}, x.input = y.input → x = y
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.FoldKey.injective

/--
info: FirstFold.FoldKey.size : ∀ (k : FirstFold.FoldKey), k.input.size = 1313
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.FoldKey.size

/--
info: FirstFold.valid : ∀ (G : FirstFold.Coins) (cm : Commitment) (r : Request) (p : Fp128.QuadraticRoot.Point)
  (m : Fp128.QuadraticRoot.Message) (i : Fin 8), Fp128.Sparse.Valid (Vector.get (FirstFold.draws G cm r p m) i)
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.valid

/--
info: FirstFold.sampled_word : ∀ (d : Cryptix.CertiBlake2b.Digest64),
  Fp128.Sparse.encodeCandidate (FirstFold.sample d) = ↑(Qrom.unpack d).1
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.sampled_word

/--
info: FirstFold.decode_iff : ∀ (b : ByteArray) (o : FirstFold.Opening),
  FirstFold.decode? b = some o ↔ Fp128.QuadraticResponse.Bounded o.z ∧ FirstFold.encode o = b
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.decode_iff

/--
info: FirstFold.split_frame : ∀ (b : ByteArray),
  FirstFold.admitted b = true →
    ∀ (o : FirstFold.Opening),
      FirstFold.decode? (FirstFold.opening b) = some o → b = FirstFold.frame (FirstFold.air b) o
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.split_frame

/--
info: FirstFold.fits : ∀ (p : ByteArray),
  p.size = byteSize 9 →
    ∀ (o : FirstFold.Opening),
      (FirstFold.frame p o).size < 100000 ↔
        Fp128.QuadraticResponse.active o.z ≤ if FirstFold.compact o.partials = true then 18 else 5
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.fits

/--
info: @FirstFold.at_request : ∀ {H : Oracle 9} {G : FirstFold.Coins} {s : FirstFold.Setup} {cm : Commitment}
  {ctx : OuterGkr.Context} {pre : ByteArray} {r : Request} (run : requestWith H ctx cm pre = some r)
  (o : FirstFold.Opening),
  FirstFold.checkWith G s cm r o = true ↔
    have p := { coords := r.point, size := ⋯ };
    FirstFold.Equations s cm r p o (FirstFold.draws G cm r p o.msg)
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.at_request

/--
info: FirstFold.accepts : ∀ (b : ByteArray),
  FirstFold.verify b = true →
    ∃ s,
      Fp128.setup? Fp128.seed = some s ∧
        FirstFold.Canonical Work.challenge FirstFold.blake s Example.context Example.commitment b
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.accepts

/--
info: @FirstFold.open_passes : ∀ {H : Oracle 9} {G : FirstFold.Coins} {s : FirstFold.Setup} {ctx : OuterGkr.Context}
  {pre : ByteArray} {r : Request} (g : Grid) (run : requestWith H ctx (Fp128.commit s g) pre = some r),
  r.value = eval r.point (packed 9 (asTrace g)) →
    have p := { coords := r.point, size := ⋯ };
    have o := FirstFold.openAt G s g (Fp128.commit s g) r p;
    Fp128.QuadraticResponse.Bounded o.z ∧ FirstFold.checkWith G s (Fp128.commit s g) r o = true
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.open_passes

/--
info: @FirstFold.finish_checked : ∀ {s : FirstFold.Setup} {ctx : OuterGkr.Context} {pre : ByteArray} {r : Request}
  {b : ByteArray} {tries : ℕ} {g : Grid},
  Work.generate? 9 tries ctx (Fp128.commit s g) (asTrace g) = some (pre, r) →
    FirstFold.finish? s (Fp128.commit s g) g pre r = some b →
      FirstFold.verifyWith Work.challenge FirstFold.blake s ctx (Fp128.commit s g) b = true
-/
#guard_msgs (whitespace := lax) in
#check @FirstFold.finish_checked

/--
info: Paired.domains : Paired.personal.size = 16 ∧
  [Paired.personal, FirstFold.personal, Work.freshPersonal, personal, OuterGkr.V2.personal, commitDomain,
      Shallow.personal, OuterRound.personal].Nodup
-/
#guard_msgs (whitespace := lax) in
#check @Paired.domains

/--
info: @Paired.input_injective : ∀ {x y : Paired.Ticket × Fin 17}, Paired.input x = Paired.input y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Paired.input_injective

/--
info: Paired.input_size : ∀ (k : Paired.Ticket × Fin 17), (Paired.input k).size = 17701
-/
#guard_msgs (whitespace := lax) in
#check @Paired.input_size

/--
info: Paired.valid : ∀ (vs : Fin 8 → Cryptix.CertiBlake2b.Digest64) (i : Fin 8),
  Fp128.Sparse.Valid (Vector.get (Paired.batch vs) i)
-/
#guard_msgs (whitespace := lax) in
#check @Paired.valid

/--
info: Paired.decode_iff : ∀ (b : ByteArray) (p : Paired.Proof),
  Paired.decode? b = some p ↔ Paired.Fits p ∧ Paired.encode p = b
-/
#guard_msgs (whitespace := lax) in
#check @Paired.decode_iff

/--
info: Paired.tail_iff : ∀ (b : ByteArray) (o : FirstFold.Opening) (z : Fp128.QuadraticResponse.Response),
  Paired.decodeTail? b = some (o, z) ↔
    Fp128.QuadraticResponse.Bounded o.z ∧ Fp128.QuadraticResponse.Bounded z ∧ b = Paired.tail o z
-/
#guard_msgs (whitespace := lax) in
#check @Paired.tail_iff

/--
info: Paired.at_iff : ∀ (G : Paired.Coins) (s : FirstFold.Setup) (cm : Commitment) (r : Request)
  (p : Fp128.QuadraticRoot.Point) (o : Paired.Proof),
  Paired.checkAt G s cm r p o = true ↔
    have h := Paired.answers G (Paired.ticket cm r p o);
    Paired.work (h 16) = true ∧
      FirstFold.checkRows s cm r p o.first (Paired.left h) = true ∧
        FirstFold.checkRows s cm r p (Paired.again o.first o.second) (Paired.right h) = true
-/
#guard_msgs (whitespace := lax) in
#check @Paired.at_iff

/--
info: Paired.accepts : ∀ (b : ByteArray),
  Paired.verify b = true →
    b.size < 100000 ∧
      ∃ s o r p,
        Fp128.setup? Fp128.seed = some s ∧
          Paired.Fits o ∧
            Paired.encode o = b ∧
              Work.request? 9 Example.context Example.commitment o.pre = some r ∧
                r.point = p.coords ∧
                  have h := Paired.answers Paired.blake (Paired.ticket Example.commitment r p o);
                  Paired.work (h 16) = true ∧
                    FirstFold.Equations s Example.commitment r p o.first (Paired.left h) ∧
                      FirstFold.Equations s Example.commitment r p (Paired.again o.first o.second) (Paired.right h)
-/
#guard_msgs (whitespace := lax) in
#check @Paired.accepts

/--
info: @Paired.found : ∀ {x : Paired.Statement} {limit : ℕ} {n : OuterGkr.V2.Nonce},
  Paired.find? x limit = some n → Paired.work (Paired.answers Paired.blake (x, n) 16) = true
-/
#guard_msgs (whitespace := lax) in
#check @Paired.found

/--
info: Paired.size : ∀ (o : Paired.Proof),
  o.pre.size = byteSize 9 →
    (Paired.encode o).size =
      77503 + FirstFold.partialSize (FirstFold.compact o.first.partials) +
        (Fp128.QuadraticResponse.active o.first.z + Fp128.QuadraticResponse.active o.second) * 1216
-/
#guard_msgs (whitespace := lax) in
#check @Paired.size

/--
info: Paired.size_iff : ∀ (o : Paired.Proof),
  o.pre.size = byteSize 9 →
    ((Paired.encode o).size < 100000 ↔
      Fp128.QuadraticResponse.active o.first.z + Fp128.QuadraticResponse.active o.second ≤
        if FirstFold.compact o.first.partials = true then 18 else 5)
-/
#guard_msgs (whitespace := lax) in
#check @Paired.size_iff

/--
info: @Paired.accepted_size : ∀ {H : Oracle 9} {G : Paired.Coins} {s : FirstFold.Setup} {ctx : OuterGkr.Context}
  {cm : Commitment} {b : ByteArray},
  Paired.verifyWith H G s ctx cm b = true →
    ∃ o,
      Paired.decode? b = some o ∧
        b.size =
            77503 + FirstFold.partialSize (FirstFold.compact o.first.partials) +
              (Fp128.QuadraticResponse.active o.first.z + Fp128.QuadraticResponse.active o.second) * 1216 ∧
          Fp128.QuadraticResponse.active o.first.z + Fp128.QuadraticResponse.active o.second ≤
            if FirstFold.compact o.first.partials = true then 18 else 5
-/
#guard_msgs (whitespace := lax) in
#check @Paired.accepted_size

/--
info: @Paired.honest_size : ∀ {g : Grid} {pre : ByteArray} (s : FirstFold.Setup) (r : Request) (p : Fp128.QuadraticRoot.Point)
  (n : OuterGkr.V2.Nonce),
  pre.size = byteSize 9 →
    Disclosure.Small g →
      FirstFold.compact (Fp128.QuadraticRoot.partials g p) = true →
        (Paired.encode (Paired.honestPacket s g pre r p n)).size ≤ 97215
-/
#guard_msgs (whitespace := lax) in
#check @Paired.honest_size

/--
info: @Paired.reference_size : ∀ {pre : ByteArray} (s : FirstFold.Setup) (r : Request) (p : Fp128.QuadraticRoot.Point)
  (n : OuterGkr.V2.Nonce),
  pre.size = byteSize 9 → (Paired.encode (Paired.honestPacket s (grid Example.rows) pre r p n)).size ≤ 97215
-/
#guard_msgs (whitespace := lax) in
#check @Paired.reference_size

/--
info: @Paired.finish_checked : ∀ {s : FirstFold.Setup} {g : Grid} {pre b : ByteArray} {r : Request} {ctx : OuterGkr.Context}
  {limit tries : ℕ},
  Work.generate? 9 tries ctx (Fp128.commit s g) (asTrace g) = some (pre, r) →
    Paired.finish? s (Fp128.commit s g) g pre r limit = some b →
      Paired.verifyWith Work.challenge Paired.blake s ctx (Fp128.commit s g) b = true
-/
#guard_msgs (whitespace := lax) in
#check @Paired.finish_checked

/--
info: @Paired.finish_small : ∀ {s : FirstFold.Setup} {g : Grid} {pre : ByteArray} {r : Request} {ctx : OuterGkr.Context}
  {limit tries : ℕ},
  Disclosure.Small g →
    ∀ (gen : Work.generate? 9 tries ctx (Fp128.commit s g) (asTrace g) = some (pre, r)) (n : OuterGkr.V2.Nonce),
      have p := { coords := r.point, size := ⋯ };
      FirstFold.compact (Fp128.QuadraticRoot.partials g p) = true →
        Paired.find? (Paired.honestStatement s g r p) limit = some n →
          ∃ bs,
            Paired.finish? s (Fp128.commit s g) g pre r limit = some bs ∧
              bs.size ≤ 97215 ∧ Paired.verifyWith Work.challenge Paired.blake s ctx (Fp128.commit s g) bs = true
-/
#guard_msgs (whitespace := lax) in
#check @Paired.finish_small

/--
info: @Paired.reference_complete : ∀ {s : FirstFold.Setup} {pre : ByteArray} {r : Request} {limit tries : ℕ},
  Fp128.setup? Fp128.seed = some s →
    Fp128.commit s (grid Example.rows) = Example.commitment →
      ∀ (gen : Work.generate? 9 tries Example.context Example.commitment (asTrace (grid Example.rows)) = some (pre, r))
        (n : OuterGkr.V2.Nonce),
        have p := { coords := r.point, size := ⋯ };
        Paired.find? (Paired.honestStatement s (grid Example.rows) r p) limit = some n →
          ∃ bs,
            Paired.finish? s Example.commitment (grid Example.rows) pre r limit = some bs ∧
              bs.size ≤ 97215 ∧ Paired.verify bs = true
-/
#guard_msgs (whitespace := lax) in
#check @Paired.reference_complete

/--
info: Paired.hit_rate : ∀ (g : Grid) (t : Paired.Ticket), Cryptix.CertiFRI.Oracle.FractionLE (Paired.hit g t) (1 / 2 ^ 274)
-/
#guard_msgs (whitespace := lax) in
#check @Paired.hit_rate

/--
info: @Paired.reduce : ∀ {H : Oracle 9} {G : Paired.Coins} {ctx : OuterGkr.Context} {b : ByteArray} {s : FirstFold.Setup}
  {g : Grid},
  Paired.verifyWith H G s ctx (Fp128.commit s g) b = true →
    ¬Paired.Consistent s ctx g b H G →
      Paired.Matrix s ctx g b H G ∨
        Paired.Exceptional g (Paired.selected H ctx (Fp128.commit s g) b) ∨
          Paired.CollisionEvent g (Paired.selected H ctx (Fp128.commit s g) b) G ∨
            Miss 9 ctx (Fp128.commit s g) (asTrace g) (Paired.airBytes b) H
-/
#guard_msgs (whitespace := lax) in
#check @Paired.reduce

/--
info: Paired.compact_separates : ∀ (g : Grid) (p : Fp128.QuadraticRoot.Point) (es : Fp128.QuadraticRoot.Partials),
  FirstFold.compact (Fp128.QuadraticRoot.partials g p) = true →
    FirstFold.compact es = true →
      Fp128.QuadraticRoot.partials g p ≠ es → Paired.Separates (Fp128.QuadraticRoot.partials g p) es
-/
#guard_msgs (whitespace := lax) in
#check @Paired.compact_separates

/--
info: Paired.reference_compact : ∀ (p : Fp128.QuadraticRoot.Point),
  FirstFold.compact (Fp128.QuadraticRoot.partials (grid Example.rows) p) = true
-/
#guard_msgs (whitespace := lax) in
#check @Paired.reference_compact

/--
info: Paired.budget : ∀ (Q : ℕ), Paired.foldCost Q + Paired.airCost Q ≤ 6 / 256 * Paired.curve Q
-/
#guard_msgs (whitespace := lax) in
#check @Paired.budget

/--
info: @Paired.fold_bound : ∀ {W : Type} [inst : Fintype W] (s : FirstFold.Setup) (ctx : OuterGkr.Context) (g : Grid)
  (packet : W → ByteArray) (A : Paired.Adversary W) (Q : ℕ),
  Qrom.Joint.probability₂ A Qrom.xor Q (Paired.foldHit s ctx g packet) ≤ Paired.foldCost Q
-/
#guard_msgs (whitespace := lax) in
#check @Paired.fold_bound

/--
info: @Paired.air_bound : ∀ {W : Type} [inst : Fintype W] (s : FirstFold.Setup) (ctx : OuterGkr.Context) (g : Grid)
  (packet : W → ByteArray) (A : Paired.Adversary W) (Q : ℕ),
  Qrom.Joint.probability₂ A Qrom.xor Q (Paired.airMiss s ctx g packet) ≤ Paired.airCost Q
-/
#guard_msgs (whitespace := lax) in
#check @Paired.air_bound

/--
info: @Paired.reduction : ∀ {W : Type} [inst : Fintype W] (s : FirstFold.Setup) (ctx : OuterGkr.Context) (g : Grid)
  (packet : W → ByteArray) (A : Paired.Adversary W) (Q : ℕ),
  Qrom.Joint.probability₂ A Qrom.xor Q (Paired.failed s ctx g packet) ≤
    Qrom.Joint.probability₂ A Qrom.xor Q (Paired.residual s ctx g packet) + 6 / 256 * Paired.curve Q
-/
#guard_msgs (whitespace := lax) in
#check @Paired.reduction

/--
info: Paired.Pinned.compact_iff : ∀ (b : ByteArray),
  Paired.Pinned.compactInput b = true ↔ ∃ o, Paired.decode? b = some o ∧ FirstFold.compact o.first.partials = true
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.compact_iff

/--
info: Paired.Pinned.accepts : ∀ (b : ByteArray),
  Paired.Pinned.verify b = true →
    b.size < 100000 ∧
      ∃ s o r p,
        Fp128.setup? Fp128.seed = some s ∧
          Paired.Fits o ∧
            Paired.encode o = b ∧
              FirstFold.compact o.first.partials = true ∧
                Work.request? 9 Example.context Example.commitment o.pre = some r ∧
                  r.point = p.coords ∧ Paired.checkAt Paired.blake s Example.commitment r p o = true
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.accepts

/--
info: Paired.Pinned.modeled_blake : ∀ (b : ByteArray), Paired.Pinned.modeled Work.raw Paired.blake b = Paired.Pinned.verify b
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.modeled_blake

/--
info: @Paired.Pinned.separates_at : ∀ {s : FirstFold.Setup} {b : ByteArray} {H : Oracle 9} {G : Paired.Coins},
  Paired.Pinned.compactInput b = true →
    Paired.verifyWith H G s Example.context (Fp128.commit s (grid Example.rows)) b = true →
      ¬Paired.Exceptional (grid Example.rows) (Paired.selected H Example.context (Fp128.commit s (grid Example.rows)) b)
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.separates_at

/--
info: @Paired.Pinned.reduction : ∀ {s : FirstFold.Setup} {W : Type} [inst : Fintype W] (packet : W → ByteArray)
  (A : Paired.Adversary W) (Q : ℕ),
  Example.pin? = some s →
    Qrom.Joint.probability₂ A Qrom.xor Q (Paired.Pinned.failure packet s) ≤
      Qrom.Joint.probability₂ A Qrom.xor Q (Paired.Pinned.matrixEvent packet s) + 6 / 256 * Paired.curve Q
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.reduction

/--
info: @Paired.Pinned.at_64 : ∀ {s : FirstFold.Setup} {W : Type} [inst : Fintype W] (packet : W → ByteArray)
  (A : Paired.Adversary W) (Q : ℕ),
  Example.pin? = some s →
    Paired.count Q ≤ 2 ^ 64 →
      Qrom.Joint.probability₂ A Qrom.xor Q (Paired.Pinned.failure packet s) ≤
        Qrom.Joint.probability₂ A Qrom.xor Q (Paired.Pinned.matrixEvent packet s) + 6 / 2 ^ 136
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.at_64

/--
info: @Paired.Pinned.conditional_bound : ∀ {s : FirstFold.Setup} {W : Type} [inst : Fintype W] (packet : W → ByteArray)
  (A : Paired.Adversary W) (Q : ℕ),
  Example.pin? = some s →
    Paired.count Q ≤ 2 ^ 64 →
      Qrom.Joint.probability₂ A Qrom.xor Q (Paired.Pinned.matrixEvent packet s) ≤ 250 / 256 * Paired.curve Q →
        Qrom.Joint.probability₂ A Qrom.xor Q (Paired.Pinned.failure packet s) ≤ Paired.curve Q ∧
          Paired.curve Q ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.conditional_bound

/--
info: Paired.Pinned.domain_size : ∀ (k : Paired.Pinned.Domain), (Paired.Pinned.framed k).1.size = 16
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.domain_size

/--
info: Paired.Pinned.framed_injective : Function.Injective Paired.Pinned.framed
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.framed_injective

/--
info: Paired.Pinned.collect_run : ∀ (G : Paired.Coins) (n : ℕ) (f : Fin n → Paired.Pinned.Lane),
  Cryptix.CertiFRI.Oracle.OracleComp.run G (Paired.Pinned.collect n f) = fun i => G (f i)
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.collect_run

/--
info: Paired.Pinned.program_cost : ∀ (b : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Paired.Pinned.program b) 100
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.program_cost

/--
info: Paired.Pinned.program_run : ∀ (b : ByteArray) (H : Paired.Pinned.Hash),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Paired.Pinned.program b) =
    Paired.Pinned.modeled (H ∘ Sum.inl) (H ∘ Sum.inr) b
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.program_run

/--
info: Paired.Pinned.executable : ∀ (b : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.run Paired.Pinned.concrete (Paired.Pinned.program b) = Paired.Pinned.verify b
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.executable

/--
info: @Qrom.JointSum.pointwise : ∀ {X Z Y W : Type} [inst : Fintype X] [inst_1 : Fintype Z] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] (A : Qrom.Prover (X ⊕ Z) Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (z₀ : Z) (y₀ : Y),
  (∀ (u : Y), (op u) y₀ = u) →
    (∀ (u : Y), Function.Involutive ⇑(op u)) →
      ∀ (Q : ℕ) (H : X → Y) (G : Z → Y) (P : W → Prop),
        have M := (Qrom.JointSum.simulator A op x₀ z₀ y₀ Q).left op G;
        Cryptix.CertiFRI.Qrom.measProb (fun a => P a.2.2)
            (A.step Q
              (Cryptix.CertiFRI.Qrom.runWithOracle (Sum.elim H G) A.step (Cryptix.CertiFRI.Qrom.permOracleV op) A.init
                Q)) =
          Cryptix.CertiFRI.Qrom.measProb (fun s => P s.2.2.2.2.2.2)
            (M.step (2 * Q)
              (Cryptix.CertiFRI.Qrom.runWithOracle H M.step (Cryptix.CertiFRI.Qrom.permOracleV op) M.init (2 * Q)))
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.JointSum.pointwise

/--
info: @Qrom.JointSum.probability_eq : ∀ {X Z Y W : Type} [inst : Fintype X] [inst_1 : Fintype Z] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] (A : Qrom.Prover (X ⊕ Z) Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (z₀ : Z) (y₀ : Y),
  (∀ (u : Y), (op u) y₀ = u) →
    (∀ (u : Y), Function.Involutive ⇑(op u)) →
      ∀ [inst_4 : DecidableEq X] [inst_5 : DecidableEq Z] (Q : ℕ) (P : W → (X ⊕ Z → Y) → Prop),
        Qrom.probability A op Q P =
          (Qrom.JointSum.simulator A op x₀ z₀ y₀ Q).probability₂ op (2 * Q) fun w H G => P w.2.2 (Sum.elim H G)
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.JointSum.probability_eq

/--
info: Paired.Pinned.standard_budget : ∀ (Q : ℕ),
  Paired.foldCost (2 * Q) + Paired.airCost (2 * Q) ≤ 21 / 256 * Paired.Pinned.target Q
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.standard_budget

/--
info: @Paired.Pinned.standard_reduction : ∀ {W : Type} [inst : Fintype W] (packet : W → ByteArray)
  (A : Qrom.Prover Paired.Pinned.Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) {s : FirstFold.Setup},
  Example.pin? = some s →
    Qrom.probability A Qrom.xor Q (Paired.Pinned.bad packet s) ≤
      Qrom.probability A Qrom.xor Q (Paired.Pinned.binding packet s) + 21 / 256 * Paired.Pinned.target Q
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.standard_reduction

/--
info: @Paired.Pinned.standard_at_64 : ∀ {W : Type} [inst : Fintype W] (packet : W → ByteArray)
  (A : Qrom.Prover Paired.Pinned.Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) {s : FirstFold.Setup},
  Example.pin? = some s →
    Q + 101 ≤ 2 ^ 64 →
      Qrom.probability A Qrom.xor Q (Paired.Pinned.bad packet s) ≤
        Qrom.probability A Qrom.xor Q (Paired.Pinned.binding packet s) + 21 / 2 ^ 136
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.standard_at_64

/--
info: @Paired.Pinned.standard_conditional : ∀ {W : Type} [inst : Fintype W] (packet : W → ByteArray)
  (A : Qrom.Prover Paired.Pinned.Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) {s : FirstFold.Setup},
  Example.pin? = some s →
    Q + 101 ≤ 2 ^ 64 →
      Qrom.probability A Qrom.xor Q (Paired.Pinned.binding packet s) ≤ 235 / 256 * Paired.Pinned.target Q →
        Qrom.probability A Qrom.xor Q (Paired.Pinned.bad packet s) ≤ Paired.Pinned.target Q ∧
          Paired.Pinned.target Q ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.standard_conditional

/--
info: @Paired.Pinned.finish_compact : ∀ {s : FirstFold.Setup} {pre b : ByteArray} {r : Request} {limit tries : ℕ},
  Example.pin? = some s →
    Work.generate? 9 tries Example.context Example.commitment (asTrace (grid Example.rows)) = some (pre, r) →
      Paired.finish? s Example.commitment (grid Example.rows) pre r limit = some b →
        Paired.Pinned.verify b = true ∧ b.size ≤ 97215
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.finish_compact

/--
info: Paired.Pinned.canonical : ∀ (b : ByteArray), Paired.Pinned.verify b = true → Paired.Pinned.Canonical b
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.canonical

/--
info: Paired.Pinned.security : Paired.Pinned.Security
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.security

/--
info: Paired.Pinned.accepts_and_bound : ∀ (b : ByteArray),
  Paired.Pinned.verify b = true →
    Paired.Pinned.Canonical b ∧
      Cryptix.CertiFRI.Oracle.OracleComp.run Paired.Pinned.concrete (Paired.Pinned.program b) = true ∧
        Paired.Pinned.Security
-/
#guard_msgs (whitespace := lax) in
#check @Paired.Pinned.accepts_and_bound

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticResponse.word_eq' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fp128.QuadraticResponse.word_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.input_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.input_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.input_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.input_correct

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.fold_images' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.fold_images

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.fold_partials' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.fold_partials

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.rows_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.rows_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.words_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.words_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.images_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.images_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.partial_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.partial_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.FoldKey.injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.FoldKey.injective

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.FoldKey.size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.FoldKey.size

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.valid

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.sampled_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.sampled_word

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.decode_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.decode_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.split_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.split_frame

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.fits

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.at_request' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.at_request

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.accepts

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.open_passes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.open_passes

/--
info: 'Cryptix.CertiAkita.OuterAir.FirstFold.finish_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FirstFold.finish_checked

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.domains' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.domains

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.input_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.input_injective

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.input_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.input_size

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.valid

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.decode_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.decode_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.tail_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.tail_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.at_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.at_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.accepts

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.found' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.found

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.size

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.size_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.size_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.accepted_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.accepted_size

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.honest_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.honest_size

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.reference_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.reference_size

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.finish_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.finish_checked

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.finish_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.finish_small

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.reference_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.reference_complete

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.hit_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.hit_rate

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.reduce

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.compact_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.compact_separates

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.reference_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.reference_compact

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.budget

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.fold_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.fold_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.air_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.air_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.compact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.compact_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.accepts

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.modeled_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.modeled_blake

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.separates_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.separates_at

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.at_64

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.conditional_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.conditional_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.domain_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.domain_size

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.framed_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.framed_injective

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.collect_run' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.collect_run

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.program_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.program_cost

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.program_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.program_run

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.executable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.executable

/--
info: 'Cryptix.CertiAkita.Qrom.JointSum.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.JointSum.pointwise

/--
info: 'Cryptix.CertiAkita.Qrom.JointSum.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.JointSum.probability_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.standard_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.standard_budget

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.standard_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.standard_reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.standard_at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.standard_at_64

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.standard_conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.standard_conditional

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.finish_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.finish_compact

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.canonical

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.security' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.security

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.accepts_and_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Paired.Pinned.accepts_and_bound
