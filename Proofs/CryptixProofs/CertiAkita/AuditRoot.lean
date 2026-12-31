import CryptixProofs.CertiAkita.RootExample
import CryptixProofs.CertiAkita.RootHonest
import CryptixProofs.CertiAkita.AdaptiveRoot
import Cryptix.CertiAkita.RootGrid

/-!
# Statement locks for root recovery

Keep original-verifier residuals separate from the public certificate.
Pin the recovered payloads, evaluation and the exact adaptive events.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OracleReplay

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.missingSource : {q : ℕ} →
  [NeZero q] →
    (p : Params q) → (tries : ℕ) → ℕ → Qrom.Frame q → Opening q → (Tagged.Key p tries → Tagged.Word) → Prop :=
fun {q} [NeZero q] p tries cap f a x => ¬Tagged.sourceExists p (Tagged.rootStatement cap f a)
-/
#guard_msgs (whitespace := lax) in
#print Tagged.missingSource

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.rootResidual : {q : ℕ} →
  [NeZero q] →
    (p : Params q) → (tries : ℕ) → ℕ → ℝ → Qrom.Frame q → Opening q → (Tagged.Key p tries → Tagged.Word) → Prop :=
fun {q} [NeZero q] p tries cap δ f a H =>
  have st := Tagged.rootStatement cap f a;
  Tagged.branchSuccess p tries cap f a H ∧
    ¬Tagged.sourceExists p st ∧ (RootBatch.pathConflict p st ∨ ¬Tagged.rootSupport p st δ)
-/
#guard_msgs (whitespace := lax) in
#print Tagged.rootResidual

/--
info: @Tagged.source_bound : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries cap : ℕ) {W : Type} (frame : W → Qrom.Frame q)
  [inst_1 : Fintype W] (A : Qrom.Prover (Tagged.Key p tries) Tagged.Word W) (op : Tagged.Word → Equiv.Perm Tagged.Word),
  (∀ (u : Tagged.Word), (op u) (0, 0) = u) →
    ∀ (x₀ : Tagged.Key p tries) (Q : ℕ),
      2 < q →
        ∀ (half third : Fin q),
          half + half = 1 →
            third + third + third = 1 →
              Nat.Prime q →
                ∀ (δ : ℝ),
                  0 ≤ δ →
                    Qrom.probability A op Q (Tagged.onAccept p tries frame (Tagged.missingSource p tries cap)) ≤
                      Qrom.probability A op Q (Tagged.onAccept p tries frame (Tagged.branchResidual p tries cap)) +
                          Tagged.algebraicError p Q +
                        (Qrom.probability A op Q (Tagged.onAccept p tries frame (Tagged.rootResidual p tries cap δ)) +
                          Tagged.rootError Q δ)
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.source_bound

/--
info: @Tagged.source_half_bound : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries cap : ℕ) {W : Type}
  (frame : W → Qrom.Frame q) [inst_1 : Fintype W] (A : Qrom.Prover (Tagged.Key p tries) Tagged.Word W)
  (op : Tagged.Word → Equiv.Perm Tagged.Word),
  (∀ (u : Tagged.Word), (op u) (0, 0) = u) →
    ∀ (x₀ : Tagged.Key p tries) (Q : ℕ),
      2 < q →
        ∀ (half third : Fin q),
          half + half = 1 →
            third + third + third = 1 →
              Nat.Prime q →
                Qrom.probability A op Q (Tagged.onAccept p tries frame (Tagged.missingSource p tries cap)) ≤
                  Qrom.probability A op Q (Tagged.onAccept p tries frame (Tagged.branchResidual p tries cap)) +
                      Tagged.algebraicError p Q +
                    (Qrom.probability A op Q (Tagged.onAccept p tries frame (Tagged.conflictGap p tries cap)) +
                      if Q = 0 then 1 / 2 else Tagged.rootError Q (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.source_half_bound

/--
info: def Cryptix.CertiAkita.RootBatch.Covered : {q : ℕ} →
  (p : Params q) → {k : ℕ} → (Fin k → FoldExtract.Challenge p) → Prop :=
fun {q} p {k} cs => ∀ (i : Fin p.count), ∃ a b, cs b = FoldExtract.change p (cs a) i
-/
#guard_msgs (whitespace := lax) in
#print RootBatch.Covered

/--
info: def Cryptix.CertiAkita.RootBatch.admissible : {q : ℕ} →
  [NeZero q] →
    {σ : Type} → (p : Params q) → R q → Point q → Fin q → ℕ → Oracle q σ → Opening q → FoldRows.Table p → Prop :=
fun {q} [NeZero q] {σ} p cm r v cap o a w =>
  p.count ≤ 256 ∧
    RootBatch.half q + RootBatch.half q = 1 ∧
      FoldRows.Canonical p w ∧
        FoldExtract.PathOK p (RootBatch.statement cm r v cap a) (FoldRows.paths p w) ∧
          RootBatch.relation p (RootBatch.statement cm r v cap a) (FoldRows.paths p w)
            (o.start cm r v a.proof.opening).1 (FoldRows.response p w)
-/
#guard_msgs (whitespace := lax) in
#print RootBatch.admissible

/--
info: def Cryptix.CertiAkita.RootBatch.request : {q : ℕ} →
  [NeZero q] →
    {σ : Type} →
      (p : Params q) → R q → Point q → Fin q → (o : Oracle q σ) → RootBatch.Base p → RootBatch.Key p o.tries :=
fun {q} [NeZero q] {σ} p cm r v o b =>
  (TerminalBatch.key p o.tries cm r v b.opening b.point, RootBatch.pathKey p (FoldRows.paths p b.table))
-/
#guard_msgs (whitespace := lax) in
#print RootBatch.request

/--
info: def Cryptix.CertiAkita.RootBatch.checkAll : {q : ℕ} →
  [NeZero q] →
    (p : Params q) →
      R q →
        Point q →
          Fin q →
            ℕ →
              RootBatch.Base p →
                {k : ℕ} → (Fin k → FoldExtract.Challenge p) → (Fin k → FoldExtract.Response p) → Bool :=
fun {q} [NeZero q] p cm r v cap b {k} cs zs =>
  (List.finRange k).all fun i =>
    decide
      (RootBatch.relation p (RootBatch.statement cm r v cap b.opening) (FoldRows.paths p b.table)
        (FoldExtract.coeff p (cs i)) (zs i))
-/
#guard_msgs (whitespace := lax) in
#print RootBatch.checkAll

/--
info: def Cryptix.CertiAkita.RootBatch.verifyPacket : {q : ℕ} →
  [NeZero q] →
    {σ : Type} →
      (p : Params q) →
        (o : Oracle q σ) → R q → Point q → Fin q → ℕ → (k : ℕ) → RootBatch.Draw p o.tries k → ByteArray → Bool :=
fun {q} [NeZero q] {σ} p o cm r v cap k G bytes =>
  Option.any (fun d => RootBatch.checkAll p cm r v cap d.1 (RootBatch.coins p o cm r v k G d.1) d.2)
    (RootBatch.read? p o cm r v cap k bytes)
-/
#guard_msgs (whitespace := lax) in
#print RootBatch.verifyPacket

/--
info: def Cryptix.CertiAkita.RootBatch.extract? : {q : ℕ} →
  [NeZero q] →
    {σ : Type} →
      (p : Params q) →
        (o : Oracle q σ) →
          R q → Point q → Fin q → ℕ → (k : ℕ) → RootBatch.Draw p o.tries k → ByteArray → Option (RootBatch.Result p) :=
fun {q} [NeZero q] {σ} p o cm r v cap k G bytes => do
  let d ← RootBatch.read? p o cm r v cap k bytes
  have cs : Fin k → FoldExtract.Challenge p := RootBatch.coins p o cm r v k G d.1
  if RootBatch.checkAll p cm r v cap d.1 cs d.2 = true then do
      let out ← RootBatch.recover? p (RootBatch.half q) cs d.2
      pure { original := d.1.opening, paths := FoldRows.paths p d.1.table, source := out }
    else none
-/
#guard_msgs (whitespace := lax) in
#print RootBatch.extract?

/--
info: structure Cryptix.CertiAkita.RootBatch.Valid {q : ℕ} [NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ) (cm : R q)
  (r : Point q) (v : Fin q) (cap k : ℕ) (G : RootBatch.Draw p o.tries k) (bytes : ByteArray)
  (out : RootBatch.Result p) : Prop
number of parameters: 13
fields:
  Cryptix.CertiAkita.RootBatch.Valid.size : bytes.size = RootPacket.byteSize p o.tries k
  Cryptix.CertiAkita.RootBatch.Valid.packet : RootBatch.verifyPacket p o cm r v cap k G bytes = true
  Cryptix.CertiAkita.RootBatch.Valid.encoded : Wire.encodeOpening p o out.original =
      some (RootPacket.prefix p o.tries bytes)
  Cryptix.CertiAkita.RootBatch.Valid.accepted : Wire.verifyOpeningBytes p o cm r v (RootPacket.prefix p o.tries bytes) =
      true
  Cryptix.CertiAkita.RootBatch.Valid.weak : FoldExtract.WeakOpening p (RootBatch.statement cm r v cap out.original)
      out.paths out.source
  Cryptix.CertiAkita.RootBatch.Valid.commitment : (p.payload fun i =>
        R.dot p.width (R.pair p.setup) (out.source.block i)) =
      cm
  Cryptix.CertiAkita.RootBatch.Valid.payload : (p.payload fun i => Source.project p.n r.pos (out.source.block i)) =
      out.original.proof.opening
  Cryptix.CertiAkita.RootBatch.Valid.evaluation : Params.value out.source.table r = v
constructor:
  Cryptix.CertiAkita.RootBatch.Valid.mk {q : ℕ} [NeZero q] {σ : Type} {p : Params q} {o : Oracle q σ} {cm : R q}
    {r : Point q} {v : Fin q} {cap k : ℕ} {G : RootBatch.Draw p o.tries k} {bytes : ByteArray}
    {out : RootBatch.Result p} (size : bytes.size = RootPacket.byteSize p o.tries k)
    (packet : RootBatch.verifyPacket p o cm r v cap k G bytes = true)
    (encoded : Wire.encodeOpening p o out.original = some (RootPacket.prefix p o.tries bytes))
    (accepted : Wire.verifyOpeningBytes p o cm r v (RootPacket.prefix p o.tries bytes) = true)
    (weak : FoldExtract.WeakOpening p (RootBatch.statement cm r v cap out.original) out.paths out.source)
    (commitment : (p.payload fun i => R.dot p.width (R.pair p.setup) (out.source.block i)) = cm)
    (payload : (p.payload fun i => Source.project p.n r.pos (out.source.block i)) = out.original.proof.opening)
    (evaluation : Params.value out.source.table r = v) : RootBatch.Valid p o cm r v cap k G bytes out
-/
#guard_msgs (whitespace := lax) in
#print RootBatch.Valid

/--
info: def Cryptix.CertiAkita.RootBatch.admitted : {q : ℕ} →
  [NeZero q] →
    (p : Params q) → ℕ → {σ : Type} → (o : Oracle q σ) → (k : ℕ) → Qrom.Frame q → RootBatch.Draw p o.tries k → Prop :=
fun {q} [NeZero q] p cap {σ} o k f G => RootBatch.verifyPacket p o f.commitment f.point f.value cap k G f.bytes = true
-/
#guard_msgs (whitespace := lax) in
#print RootBatch.admitted

/--
info: def Cryptix.CertiAkita.RootBatch.hasSource : {q : ℕ} →
  [NeZero q] → Params q → ℕ → {σ : Type} → Oracle q σ → ℕ → Qrom.Frame q → Prop :=
fun {q} [NeZero q] p cap {σ} o k f =>
  ∃ d,
    RootBatch.read? p o f.commitment f.point f.value cap k f.bytes = some d ∧
      ∃ out,
        FoldExtract.WeakOpening p (RootBatch.statement f.commitment f.point f.value cap d.1.opening)
          (FoldRows.paths p d.1.table) out
-/
#guard_msgs (whitespace := lax) in
#print RootBatch.hasSource

/--
info: def Cryptix.CertiAkita.RootBatch.recovered : {q : ℕ} →
  [NeZero q] →
    (p : Params q) → ℕ → {σ : Type} → (o : Oracle q σ) → (k : ℕ) → Qrom.Frame q → RootBatch.Draw p o.tries k → Prop :=
fun {q} [NeZero q] p cap {σ} o k f G =>
  ∃ out,
    RootBatch.extract? p o f.commitment f.point f.value cap k G f.bytes = some out ∧
      RootBatch.Valid p o f.commitment f.point f.value cap k G f.bytes out
-/
#guard_msgs (whitespace := lax) in
#print RootBatch.recovered

/--
info: def Cryptix.CertiAkita.RootBatch.missing : {q : ℕ} →
  [NeZero q] →
    (p : Params q) →
      (tries : ℕ) →
        ℕ →
          (k : ℕ) →
            {W : Type} →
              (W → Qrom.Frame q) → W → (Tagged.Key p tries → Tagged.Word) → RootBatch.Draw p tries k → Prop :=
fun {q} [NeZero q] p tries cap k {W} frame w H G =>
  let o := (Tagged.plan p tries).oracle H;
  RootBatch.admitted p cap o k (frame w) G ∧ ¬RootBatch.hasSource p cap o k (frame w)
-/
#guard_msgs (whitespace := lax) in
#print RootBatch.missing

/--
info: def Cryptix.CertiAkita.RootBatch.failedExtraction : {q : ℕ} →
  [NeZero q] →
    (p : Params q) →
      (tries : ℕ) →
        ℕ →
          (k : ℕ) →
            {W : Type} →
              (W → Qrom.Frame q) → W → (Tagged.Key p tries → Tagged.Word) → RootBatch.Draw p tries k → Prop :=
fun {q} [NeZero q] p tries cap k {W} frame w H G =>
  let o := (Tagged.plan p tries).oracle H;
  RootBatch.admitted p cap o k (frame w) G ∧ ¬RootBatch.recovered p cap o k (frame w) G
-/
#guard_msgs (whitespace := lax) in
#print RootBatch.failedExtraction

/--
info: def Cryptix.CertiAkita.RootBatch.recoverySlots : {q : ℕ} → Params q → ℕ :=
fun {q} p => 264 + p.vars + 4 ^ p.count / 2
-/
#guard_msgs (whitespace := lax) in
#print RootBatch.recoverySlots

/--
info: @RootBatch.extract_sound : ∀ {q : ℕ} [inst : NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ) (cm : R q)
  (r : Point q) (v : Fin q) (cap k : ℕ) (G : RootBatch.Draw p o.tries k) (bytes : ByteArray) {out : RootBatch.Result p},
  RootBatch.extract? p o cm r v cap k G bytes = some out → RootBatch.Valid p o cm r v cap k G bytes out
-/
#guard_msgs (whitespace := lax) in
#check @RootBatch.extract_sound

/--
info: @RootBatch.covered_iff : ∀ {q : ℕ} [inst : NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ) (cm : R q) (r : Point q)
  (v : Fin q) (cap k : ℕ) (G : RootBatch.Draw p o.tries k) (bytes : ByteArray),
  RootBatch.verifyCovered p o cm r v cap k G bytes = true ↔
    ∃ out, RootBatch.extract? p o cm r v cap k G bytes = some out ∧ RootBatch.Valid p o cm r v cap k G bytes out
-/
#guard_msgs (whitespace := lax) in
#check @RootBatch.covered_iff

/--
info: @RootBatch.original_table : ∀ {q : ℕ} [inst : NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ) (f : ℕ → Fin q)
  (r : Point q) (cap k : ℕ) (G : RootBatch.Draw p o.tries k) (bytes out : ByteArray) (res : RootBatch.Result p),
  RootBatch.augment? p o f r cap k G bytes = some out →
    RootBatch.extract? p o (p.commit f) r (Params.value f r) cap k G out = some res →
      ∀ i < 2 ^ (p.vars + 2), res.source.table i = f i
-/
#guard_msgs (whitespace := lax) in
#check @RootBatch.original_table

/--
info: @RootBatch.augment_complete : ∀ {q : ℕ} [inst : NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ) (f : ℕ → Fin q)
  (r : Point q) (cap k : ℕ) (G : RootBatch.Draw p o.tries k) (bytes : ByteArray),
  Wire.openBytes? p o f r = some bytes →
    2 < q →
      (∃ c, (o.start (p.commit f) r (Params.value f r) (p.opening f r)).1 = FoldExtract.coeff p c) →
        p.count ≤ 256 →
          k ≠ 0 →
            2 * p.count ≤ cap →
              TerminalBatch.verifySolved p o (p.commit f) r (Params.value f r) bytes = true →
                ∃ out,
                  RootBatch.augment? p o f r cap k G bytes = some out ∧
                    RootBatch.verifyPacket p o (p.commit f) r (Params.value f r) cap k G out = true ∧
                      RootPacket.prefix p o.tries out = bytes ∧ RootBatch.prove? p o f r cap k G = some out
-/
#guard_msgs (whitespace := lax) in
#check @RootBatch.augment_complete

/--
info: @RootBatch.coverage_rate : ∀ {q : ℕ} [NeZero q] (p : Params q),
  p.count ≤ 256 →
    ∀ (k : ℕ),
      Cryptix.CertiFRI.Oracle.FractionLE
        (fun answers => ¬RootBatch.Covered p fun j => RootBatch.challenge p (answers j))
        (↑p.count * 2 ^ (4 ^ p.count / 2) / 2 ^ k)
-/
#guard_msgs (whitespace := lax) in
#check @RootBatch.coverage_rate

/--
info: @RootBatch.existence_128 : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries cap k : ℕ) {W : Type}
  (frame : W → Qrom.Frame q) [inst_1 : Fintype W]
  (A : Qrom.Joint (Tagged.Key p tries) (RootBatch.Key p tries × Fin k) TerminalBatch.Word W)
  (op : TerminalBatch.Word → Equiv.Perm TerminalBatch.Word),
  (∀ (u : TerminalBatch.Word), (op u) (0, 0) = u) →
    (∀ (u : TerminalBatch.Word), Function.Involutive ⇑(op u)) →
      ∀ (Q : ℕ),
        p.count ≤ 256 →
          RootBatch.half q + RootBatch.half q = 1 →
            264 ≤ k → A.probability₂ op Q (RootBatch.missing p tries cap k frame) ≤ (↑(Q + 1) / 2 ^ 128) ^ 2 / 2
-/
#guard_msgs (whitespace := lax) in
#check @RootBatch.existence_128

/--
info: @RootBatch.extraction_128 : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries cap k : ℕ) {W : Type}
  (frame : W → Qrom.Frame q) [inst_1 : Fintype W]
  (A : Qrom.Joint (Tagged.Key p tries) (RootBatch.Key p tries × Fin k) TerminalBatch.Word W)
  (op : TerminalBatch.Word → Equiv.Perm TerminalBatch.Word),
  (∀ (u : TerminalBatch.Word), (op u) (0, 0) = u) →
    (∀ (u : TerminalBatch.Word), Function.Involutive ⇑(op u)) →
      ∀ (Q : ℕ),
        p.count ≤ 256 →
          RootBatch.recoverySlots p ≤ k →
            A.probability₂ op Q (RootBatch.failedExtraction p tries cap k frame) ≤ (↑(Q + 1) / 2 ^ 128) ^ 2 / 2
-/
#guard_msgs (whitespace := lax) in
#check @RootBatch.extraction_128

/--
info: @RootBatch.extraction_at_64 : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries cap k : ℕ) {W : Type}
  (frame : W → Qrom.Frame q) [inst_1 : Fintype W]
  (A : Qrom.Joint (Tagged.Key p tries) (RootBatch.Key p tries × Fin k) TerminalBatch.Word W)
  (op : TerminalBatch.Word → Equiv.Perm TerminalBatch.Word),
  (∀ (u : TerminalBatch.Word), (op u) (0, 0) = u) →
    (∀ (u : TerminalBatch.Word), Function.Involutive ⇑(op u)) →
      ∀ (Q : ℕ),
        p.count ≤ 256 →
          RootBatch.recoverySlots p ≤ k →
            Q + 1 ≤ 2 ^ 64 → A.probability₂ op Q (RootBatch.failedExtraction p tries cap k frame) ≤ 1 / 2 ^ 129
-/
#guard_msgs (whitespace := lax) in
#check @RootBatch.extraction_at_64

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.Example.verifyDisclosure : ByteArray → Bool :=
fun bs =>
  RootBatch.verifyCovered Tagged.Example.params Tagged.Example.oracle 0 Tagged.Example.point 0 4 273
    Tagged.Example.rootDraw bs
-/
#guard_msgs (whitespace := lax) in
#print Tagged.Example.verifyDisclosure

/--
info: Tagged.Example.verifyDisclosure_sound : ∀ (bs : ByteArray),
  Tagged.Example.verifyDisclosure bs = true →
    bs.size = 32735 ∧
      ∃ out,
        RootBatch.extract? Tagged.Example.params Tagged.Example.oracle 0 Tagged.Example.point 0 4 273
              Tagged.Example.rootDraw bs =
            some out ∧
          RootBatch.Valid Tagged.Example.params Tagged.Example.oracle 0 Tagged.Example.point 0 4 273
              Tagged.Example.rootDraw bs out ∧
            Params.value out.source.table Tagged.Example.point = 0
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.Example.verifyDisclosure_sound

/--
info: Tagged.Example.verifyDisclosure_nonempty : Tagged.Example.verifyDisclosure Tagged.Example.rootPacket = true
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.Example.verifyDisclosure_nonempty

/--
info: Tagged.Example.root_geometry : Tagged.Example.params.count = 2 ∧
  Tagged.Example.params.width = 18 ∧
    RootBatch.recoverySlots Tagged.Example.params = 273 ∧
      RootPacket.byteSize Tagged.Example.params 1 264 = 31763 ∧ RootPacket.byteSize Tagged.Example.params 1 273 = 32735
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.Example.root_geometry

/--
info: @Tagged.Example.root_extraction_128 : ∀ {W : Type} [inst : Fintype W] (frame : W → Qrom.Frame Tagged.Example.modulus)
  (A : Qrom.Joint (Tagged.Key Tagged.Example.params 1) (RootBatch.Key Tagged.Example.params 1 × Fin 273) Tagged.Word W)
  (Q : ℕ),
  A.probability₂ Tagged.Example.op Q (RootBatch.failedExtraction Tagged.Example.params 1 4 273 frame) ≤
    (↑(Q + 1) / 2 ^ 128) ^ 2 / 2
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.Example.root_extraction_128

/--
info: @Tagged.Example.root_extraction_at_64 : ∀ {W : Type} [inst : Fintype W] (frame : W → Qrom.Frame Tagged.Example.modulus)
  (A : Qrom.Joint (Tagged.Key Tagged.Example.params 1) (RootBatch.Key Tagged.Example.params 1 × Fin 273) Tagged.Word W)
  (Q : ℕ),
  Q + 1 ≤ 2 ^ 64 →
    A.probability₂ Tagged.Example.op Q (RootBatch.failedExtraction Tagged.Example.params 1 4 273 frame) ≤ 1 / 2 ^ 129
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.Example.root_extraction_at_64

/-! ## Kernel dependencies -/

/--
info: 'Cryptix.CertiAkita.RootBatch.recover_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.recover_sound

/--
info: 'Cryptix.CertiAkita.RootBatch.recover_isSome' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.recover_isSome

/--
info: 'Cryptix.CertiAkita.RootBatch.recover_honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.recover_honest

/--
info: 'Cryptix.CertiAkita.RootBatch.request_nonce' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.request_nonce

/--
info: 'Cryptix.CertiAkita.RootBatch.pathKey_injective' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.pathKey_injective

/--
info: 'Cryptix.CertiAkita.RootPacket.encode_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootPacket.encode_decode

/--
info: 'Cryptix.CertiAkita.RootPacket.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootPacket.decode_encode

/--
info: 'Cryptix.CertiAkita.RootPacket.decode_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootPacket.decode_prefix

/--
info: 'Cryptix.CertiAkita.RootBatch.extract_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.extract_sound

/--
info: 'Cryptix.CertiAkita.RootBatch.covered_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.covered_iff

/--
info: 'Cryptix.CertiAkita.RootBatch.augment_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.augment_complete

/--
info: 'Cryptix.CertiAkita.RootBatch.original_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.original_table

/--
info: 'Cryptix.CertiAkita.RootBatch.any_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.any_rate

/--
info: 'Cryptix.CertiAkita.RootBatch.coverage_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.coverage_rate

/--
info: 'Cryptix.CertiAkita.RootBatch.existence_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.existence_128

/--
info: 'Cryptix.CertiAkita.RootBatch.extraction_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.extraction_128

/--
info: 'Cryptix.CertiAkita.RootBatch.extraction_at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RootBatch.extraction_at_64

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.root_half_vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.root_half_vacuous

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.root_half_no_queries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.root_half_no_queries

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.source_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.source_bound

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.source_half_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.source_half_bound

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.root_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.root_nonvacuous

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.root_existence_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.root_existence_128

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.root_extraction_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.root_extraction_128

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.root_extraction_at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.root_extraction_at_64

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.verifyDisclosure_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.verifyDisclosure_sound
