import CryptixProofs.CertiAkita.AdaptiveTerminal
import CryptixProofs.CertiAkita.RepeatedExample

/-!
# Statement locks for terminal extraction and repetition

Check the two oracle domains, measured events, indexed access,
canonical bytes and the conditions remaining in each theorem.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OracleReplay

/--
info: @Tagged.adaptive_missing_bound : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries : ℕ) {W : Type}
  (frame : W → Qrom.Frame q) [inst_1 : Fintype W] (A : Qrom.Prover (Tagged.Key p tries) Tagged.Word W)
  (op : Tagged.Word → Equiv.Perm Tagged.Word),
  (∀ (u : Tagged.Word), (op u) (0, 0) = u) →
    ∀ (x₀ : Tagged.Key p tries) (Q : ℕ) (half : Fin q),
      half + half = 1 →
        Tagged.fits p = true →
          Qrom.probability A op Q (Tagged.onAccept p tries frame fun f a H => ¬∃ w, Tagged.authentic p tries f a H w) ≤
            Tagged.terminalError p (1 / 2) Q
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.adaptive_missing_bound

/--
info: @Tagged.terminal_half_vacuous : ∀ {q : ℕ} (p : Params q) (Q : ℕ), 1 < Tagged.terminalError p (1 / 2) Q
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.terminal_half_vacuous

/--
info: def Cryptix.CertiAkita.TerminalExtract.autoSolve? : {q : ℕ} →
  [NeZero q] → (st : TerminalExtract.Statement q) → Option (TerminalExtract.Opening st) :=
fun {q} [NeZero q] st =>
  TerminalExtract.solve? st (Fin.ofNat q ((q + 1) / 2)) (TerminalExtract.inverse (TerminalExtract.determinant st))
-/
#guard_msgs (whitespace := lax) in
#print TerminalExtract.autoSolve?

/--
info: @TerminalExtract.autoSolve_complete : ∀ {q : ℕ} [inst : NeZero q] (st : TerminalExtract.Statement q),
  Nat.Prime q →
    2 < q →
      (∃ inv, inv * TerminalExtract.determinant st = { re := 1, im := 0 }) →
        (∃ o, TerminalExtract.WeakOpening st o) → (TerminalExtract.autoSolve? st).isSome = true
-/
#guard_msgs (whitespace := lax) in
#check @TerminalExtract.autoSolve_complete

/--
info: def Cryptix.CertiAkita.TerminalBatch.extractBytes? : {q : ℕ} →
  [NeZero q] →
    {σ : Type} → Params q → Oracle q σ → R q → Point q → Fin q → ByteArray → Option (TerminalBatch.Result q) :=
fun {q} [NeZero q] {σ} p o cm r v bytes => do
  let a ← Wire.decodeOpening p o bytes
  let t ← TerminalBatch.checkedPoint? p o cm r v a
  have st : TerminalExtract.Statement q := TerminalBatch.terminal p a t
  let w ← TerminalExtract.autoSolve? st
  pure ⟨st, w⟩
-/
#guard_msgs (whitespace := lax) in
#print TerminalBatch.extractBytes?

/--
info: @TerminalBatch.extract_sound : ∀ {q : ℕ} [inst : NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ) (cm : R q)
  (r : Point q) (v : Fin q) {bytes : ByteArray} {result : TerminalBatch.Result q},
  TerminalBatch.extractBytes? p o cm r v bytes = some result →
    Wire.verifyOpeningBytes p o cm r v bytes = true ∧
      TerminalExtract.WeakOpening result.fst result.snd ∧
        ∃ a,
          Wire.encodeOpening p o a = some bytes ∧
            TerminalBatch.terminal p a (Params.replay o cm r v a.proof).1.finalPoint = result.fst
-/
#guard_msgs (whitespace := lax) in
#check @TerminalBatch.extract_sound

/--
info: @TerminalBatch.direct_iff : ∀ {q : ℕ} [inst : NeZero q] {σ : Type} (p : Params q) (o : Oracle q σ) (f : Qrom.Frame q)
  (a : Opening q),
  Nat.Prime q →
    2 < q →
      Wire.encodeOpening p o a = some f.bytes →
        p.verifyOpening o f.commitment f.point f.value a = true →
          (∃ u, u * TerminalExtract.determinant (TerminalBatch.atOpening p o f a) = { re := 1, im := 0 }) →
            (TerminalBatch.verifySolved p o f.commitment f.point f.value f.bytes = true ↔
              ∃ w, TerminalExtract.WeakOpening (TerminalBatch.atOpening p o f a) w)
-/
#guard_msgs (whitespace := lax) in
#check @TerminalBatch.direct_iff

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.wrongTable : {q : ℕ} →
  [NeZero q] →
    (p : Params q) → (tries : ℕ) → {W : Type} → (W → Qrom.Frame q) → W → (Tagged.Key p tries → Tagged.Word) → Prop :=
fun {q} [NeZero q] p tries {W} frame out H =>
  have f := frame out;
  ∃ result,
    Tagged.extracted p tries f H = some result ∧
      ∃ a,
        Wire.encodeOpening p ((Tagged.plan p tries).oracle H) a = some f.bytes ∧
          ¬Tagged.Algebraic p f a.proof (Tagged.CoinsAt p tries H f a) result.snd.table
-/
#guard_msgs (whitespace := lax) in
#print Tagged.wrongTable

/--
info: @Tagged.direct_bound : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries : ℕ) {W : Type} (frame : W → Qrom.Frame q)
  [inst_1 : Fintype W],
  Nat.Prime q →
    ∀ (A : Qrom.Prover (Tagged.Key p tries) Tagged.Word W) (op : Tagged.Word → Equiv.Perm Tagged.Word),
      (∀ (u : Tagged.Word), (op u) (0, 0) = u) →
        ∀ (x₀ : Tagged.Key p tries) (Q : ℕ),
          Qrom.probability A op Q (Tagged.wrongTable p tries frame) ≤
            Qrom.probability A op Q (Tagged.solverConflict p tries frame) + Tagged.algebraicError p Q
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.direct_bound

/--
info: def Cryptix.CertiAkita.Qrom.Joint.probability₂ : {X Z Y W : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Z] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] →
          Qrom.Joint X Z Y W →
            (Y → Equiv.Perm Y) → [DecidableEq X] → [DecidableEq Z] → ℕ → (W → (X → Y) → (Z → Y) → Prop) → ℝ :=
fun {X Z Y W} [Fintype X] [Fintype Z] [Fintype Y] [Fintype W] A op [DecidableEq X] [DecidableEq Z] Q P =>
  1 / ↑(Fintype.card (Z → Y)) * ∑ G, Qrom.probability (A.left op G) op Q fun w H => P w.2.2 H G
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Joint.probability₂

/--
info: @Qrom.vector_query_bound : ∀ {X Y W : Type} {k : ℕ} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y]
  [DecidableEq Y] [Nonempty Y] [inst_5 : Fintype W] (key : W → X) (mark : X → (Fin k → Y) → Prop) {ε : ℝ},
  (∀ (x : X), Cryptix.CertiFRI.Oracle.FractionLE (mark x) ε) →
    0 ≤ ε →
      ∀ (A : Qrom.Prover (X × Fin k) Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y),
        (∀ (u : Y), (op u) y₀ = u) →
          (∀ (u : Y), Function.Involutive ⇑(op u)) →
            ∀ (Q : ℕ),
              (Qrom.probability A op Q fun w H => mark (key w) fun i => H (key w, i)) ≤
                16 * ↑(2 * Q + 2) ^ 2 * ε + 2 / ↑(Fintype.card (Fin k → Y))
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.vector_query_bound

/--
info: def Cryptix.CertiAkita.TerminalBatch.key : {q : ℕ} →
  [NeZero q] → (p : Params q) → (tries : ℕ) → R q → Point q → Fin q → Opening q → Point q → TerminalBatch.Key p tries :=
fun {q} [NeZero q] p tries cm r v a t =>
  have b := a.proof;
  have ranges := fun i =>
    have m := b.range[↑i]?.getD { linear := 0, quadratic := 0 };
    (m.linear, m.quadratic);
  have fused := fun i =>
    have m := b.fused[↑i]?.getD { constant := 0, quadratic := 0, cubic := 0 };
    (m.constant, m.quadratic, m.cubic);
  (((cm.re, cm.im), TerminalBatch.coordinates p.vars r, v, (b.opening.re, b.opening.im), ranges, b.sClaim, fused,
      Fin.ofNat (tries + 1) a.nonce),
    TerminalBatch.rows p b.images, TerminalBatch.rows p b.terminal.partials, TerminalBatch.coordinates p.tail t,
    b.wClaim)
-/
#guard_msgs (whitespace := lax) in
#print TerminalBatch.key

/--
info: def Cryptix.CertiAkita.TerminalBatch.checkAll : {q : ℕ} →
  [NeZero q] →
    (p : Params q) →
      (tries k : ℕ) →
        (TerminalBatch.Key p tries × Fin k → TerminalBatch.Word) →
          TerminalBatch.Key p tries → (Fin k → TerminalExtract.Response q) → Bool :=
fun {q} [NeZero q] p tries k oracle x zs =>
  have st := TerminalBatch.statement p tries x;
  (List.finRange k).all fun i => TerminalBatch.check st (oracle (x, i)) (zs i)
-/
#guard_msgs (whitespace := lax) in
#print TerminalBatch.checkAll

/--
info: def Cryptix.CertiAkita.TerminalBatch.verifyPacket : {q : ℕ} →
  [NeZero q] →
    {σ : Type} →
      (p : Params q) →
        (o : Oracle q σ) →
          R q →
            Point q → Fin q → (k : ℕ) → (TerminalBatch.Key p o.tries × Fin k → TerminalBatch.Word) → ByteArray → Bool :=
fun {q} [NeZero q] {σ} p o cm r v k G bytes =>
  decide (2 ^ p.tail ≤ 256) &&
    TerminalPacket.verifyBytes p o.tries k
      (fun packet =>
        Option.any
          (fun t => TerminalBatch.checkAll p o.tries k G (TerminalBatch.key p o.tries cm r v packet.1 t) packet.2)
          (TerminalBatch.checkedPoint? p o cm r v packet.1))
      bytes
-/
#guard_msgs (whitespace := lax) in
#print TerminalBatch.verifyPacket

/--
info: def Cryptix.CertiAkita.TerminalBatch.hasWitness : {q : ℕ} →
  [NeZero q] → {σ : Type} → Params q → Oracle q σ → Qrom.Frame q → Prop :=
fun {q} [NeZero q] {σ} p o f =>
  ∃ a,
    Wire.decodeOpening p o (TerminalBatch.original p o f).bytes = some a ∧
      ∃ z, TerminalExtract.WeakOpening (TerminalBatch.atOpening p o f a) z
-/
#guard_msgs (whitespace := lax) in
#print TerminalBatch.hasWitness

/--
info: def Cryptix.CertiAkita.TerminalBatch.passes : {q : ℕ} →
  [NeZero q] →
    {σ : Type} →
      (p : Params q) →
        (o : Oracle q σ) → (k : ℕ) → Qrom.Frame q → (TerminalBatch.Key p o.tries × Fin k → TerminalBatch.Word) → Prop :=
fun {q} [NeZero q] {σ} p o k f G => TerminalBatch.verifyPacket p o f.commitment f.point f.value k G f.bytes = true
-/
#guard_msgs (whitespace := lax) in
#print TerminalBatch.passes

/--
info: def Cryptix.CertiAkita.TerminalBatch.accepted : {q : ℕ} →
  [NeZero q] →
    (p : Params q) →
      (tries k : ℕ) →
        {W : Type} → (W → Qrom.Frame q) → W → TerminalBatch.First p tries → TerminalBatch.Second p tries k → Prop :=
fun {q} [NeZero q] p tries k {W} frame w H G => TerminalBatch.passes p ((Tagged.plan p tries).oracle H) k (frame w) G
-/
#guard_msgs (whitespace := lax) in
#print TerminalBatch.accepted

/--
info: def Cryptix.CertiAkita.TerminalBatch.error : ℕ → ℕ → ℝ :=
fun k Q => 16 * ↑(2 * Q + 2) ^ 2 * (1 / 2 ^ k) + 2 / ↑(Fintype.card (Fin k → TerminalBatch.Word))
-/
#guard_msgs (whitespace := lax) in
#print TerminalBatch.error

/--
info: def Cryptix.CertiAkita.TerminalBatch.missing : {q : ℕ} →
  [NeZero q] →
    (p : Params q) →
      (tries k : ℕ) →
        {W : Type} → (W → Qrom.Frame q) → W → TerminalBatch.First p tries → TerminalBatch.Second p tries k → Prop :=
fun {q} [NeZero q] p tries k {W} frame w H G =>
  TerminalBatch.accepted p tries k frame w H G ∧ ¬TerminalBatch.hasWitness p ((Tagged.plan p tries).oracle H) (frame w)
-/
#guard_msgs (whitespace := lax) in
#print TerminalBatch.missing

/--
info: def Cryptix.CertiAkita.TerminalBatch.failedUnit : {q : ℕ} →
  [NeZero q] → {σ : Type} → Params q → Oracle q σ → Qrom.Frame q → Prop :=
fun {q} [NeZero q] {σ} p o f =>
  (∃ a,
      Wire.decodeOpening p o (TerminalBatch.original p o f).bytes = some a ∧
        ∃ u, u * TerminalExtract.determinant (TerminalBatch.atOpening p o f a) = { re := 1, im := 0 }) ∧
    TerminalBatch.extractBytes? p o f.commitment f.point f.value (TerminalBatch.original p o f).bytes = none
-/
#guard_msgs (whitespace := lax) in
#print TerminalBatch.failedUnit

/--
info: def Cryptix.CertiAkita.TerminalBatch.solverFailure : {q : ℕ} →
  [NeZero q] →
    (p : Params q) →
      (tries k : ℕ) →
        {W : Type} → (W → Qrom.Frame q) → W → TerminalBatch.First p tries → TerminalBatch.Second p tries k → Prop :=
fun {q} [NeZero q] p tries k {W} frame w H G =>
  TerminalBatch.accepted p tries k frame w H G ∧ TerminalBatch.failedUnit p ((Tagged.plan p tries).oracle H) (frame w)
-/
#guard_msgs (whitespace := lax) in
#print TerminalBatch.solverFailure

/--
info: def Cryptix.CertiAkita.TerminalBatch.failedSuccessor : {q : ℕ} →
  [NeZero q] →
    (p : Params q) →
      (tries k : ℕ) →
        {W : Type} → (W → Qrom.Frame q) → W → TerminalBatch.First p tries → TerminalBatch.Second p tries k → Prop :=
fun {q} [NeZero q] p tries k {W} frame w H G =>
  TerminalBatch.accepted p tries k frame w H G ∧
    Tagged.onAccept p tries (TerminalBatch.base p tries frame) (fun f a h => ¬Tagged.successor p tries f a h) w H
-/
#guard_msgs (whitespace := lax) in
#print TerminalBatch.failedSuccessor

/--
info: def Cryptix.CertiAkita.TerminalBatch.conflict : {q : ℕ} →
  [NeZero q] →
    (p : Params q) →
      (tries k : ℕ) →
        {W : Type} → (W → Qrom.Frame q) → W → TerminalBatch.First p tries → TerminalBatch.Second p tries k → Prop :=
fun {q} [NeZero q] p tries k {W} frame w H G =>
  TerminalBatch.accepted p tries k frame w H G ∧
    Tagged.onAccept p tries (TerminalBatch.base p tries frame)
      (fun x a x_1 => Tagged.ambiguous p (Tagged.rows p a.proof.images)) w H
-/
#guard_msgs (whitespace := lax) in
#print TerminalBatch.conflict

/--
info: @TerminalBatch.missing_bound_128 : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries k : ℕ) {W : Type}
  (frame : W → Qrom.Frame q) [inst_1 : Fintype W]
  (A : Qrom.Joint (Tagged.Key p tries) (TerminalBatch.Key p tries × Fin k) TerminalBatch.Word W)
  (op : TerminalBatch.Word → Equiv.Perm TerminalBatch.Word),
  (∀ (u : TerminalBatch.Word), (op u) (0, 0) = u) →
    (∀ (u : TerminalBatch.Word), Function.Involutive ⇑(op u)) →
      ∀ (Q : ℕ),
        Nat.Prime q →
          2 < q →
            2 ^ p.tail ≤ 256 →
              264 ≤ k → A.probability₂ op Q (TerminalBatch.missing p tries k frame) ≤ (↑(Q + 1) / 2 ^ 128) ^ 2 / 2
-/
#guard_msgs (whitespace := lax) in
#check @TerminalBatch.missing_bound_128

/--
info: @TerminalBatch.missing_at_64 : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries k : ℕ) {W : Type}
  (frame : W → Qrom.Frame q) [inst_1 : Fintype W]
  (A : Qrom.Joint (Tagged.Key p tries) (TerminalBatch.Key p tries × Fin k) TerminalBatch.Word W)
  (op : TerminalBatch.Word → Equiv.Perm TerminalBatch.Word),
  (∀ (u : TerminalBatch.Word), (op u) (0, 0) = u) →
    (∀ (u : TerminalBatch.Word), Function.Involutive ⇑(op u)) →
      ∀ (Q : ℕ),
        Nat.Prime q →
          2 < q →
            2 ^ p.tail ≤ 256 →
              264 ≤ k → Q + 1 ≤ 2 ^ 64 → A.probability₂ op Q (TerminalBatch.missing p tries k frame) ≤ 1 / 2 ^ 129
-/
#guard_msgs (whitespace := lax) in
#check @TerminalBatch.missing_at_64

/--
info: @TerminalBatch.solver_bound_128 : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries k : ℕ) {W : Type}
  (frame : W → Qrom.Frame q) [inst_1 : Fintype W]
  (A : Qrom.Joint (Tagged.Key p tries) (TerminalBatch.Key p tries × Fin k) TerminalBatch.Word W)
  (op : TerminalBatch.Word → Equiv.Perm TerminalBatch.Word),
  (∀ (u : TerminalBatch.Word), (op u) (0, 0) = u) →
    (∀ (u : TerminalBatch.Word), Function.Involutive ⇑(op u)) →
      ∀ (Q : ℕ),
        Nat.Prime q →
          2 < q →
            2 ^ p.tail ≤ 256 →
              264 ≤ k → A.probability₂ op Q (TerminalBatch.solverFailure p tries k frame) ≤ (↑(Q + 1) / 2 ^ 128) ^ 2 / 2
-/
#guard_msgs (whitespace := lax) in
#check @TerminalBatch.solver_bound_128

/--
info: @TerminalBatch.repeated_successor_bound : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries k : ℕ) {W : Type}
  (frame : W → Qrom.Frame q) [inst_1 : Fintype W]
  (A : Qrom.Joint (Tagged.Key p tries) (TerminalBatch.Key p tries × Fin k) TerminalBatch.Word W)
  (op : TerminalBatch.Word → Equiv.Perm TerminalBatch.Word),
  (∀ (u : TerminalBatch.Word), (op u) (0, 0) = u) →
    (∀ (u : TerminalBatch.Word), Function.Involutive ⇑(op u)) →
      ∀ (Q : ℕ),
        Nat.Prime q →
          2 < q →
            2 ^ p.tail ≤ 256 →
              264 ≤ k →
                ∀ (x₀ : Tagged.Key p tries),
                  A.probability₂ op Q (TerminalBatch.failedSuccessor p tries k frame) ≤
                    (↑(Q + 1) / 2 ^ 128) ^ 2 / 2 + A.probability₂ op Q (TerminalBatch.conflict p tries k frame) +
                      Tagged.algebraicError p Q
-/
#guard_msgs (whitespace := lax) in
#check @TerminalBatch.repeated_successor_bound

/--
info: Tagged.Example.packet_nonvacuous : ∀ (G : TerminalBatch.Second Tagged.Example.params 1 264),
  ∃ out,
    TerminalBatch.augment? Tagged.Example.params Tagged.Example.oracle 0 Tagged.Example.point 0 264 G
          Tagged.Example.bytes Tagged.Example.witness.table =
        some out ∧
      TerminalBatch.verifyPacket Tagged.Example.params Tagged.Example.oracle 0 Tagged.Example.point 0 264 G out = true ∧
        TerminalPacket.prefix Tagged.Example.params 1 out = Tagged.Example.bytes ∧ out.size = 6415
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.Example.packet_nonvacuous

/--
info: @Tagged.Example.packet_successor : ∀ {W : Type} [inst : Fintype W] (frame : W → Qrom.Frame Tagged.Example.modulus)
  (A :
    Qrom.Joint (Tagged.Key Tagged.Example.params 1) (TerminalBatch.Key Tagged.Example.params 1 × Fin 264)
      TerminalBatch.Word W)
  (Q : ℕ),
  A.probability₂ Tagged.Example.op Q (TerminalBatch.failedSuccessor Tagged.Example.params 1 264 frame) ≤
    (↑(Q + 1) / 2 ^ 128) ^ 2 / 2 + Tagged.algebraicError Tagged.Example.params Q
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.Example.packet_successor

/--
info: @Tagged.Example.packet_extraction_128 : ∀ {W : Type} [inst : Fintype W] (frame : W → Qrom.Frame Tagged.Example.modulus)
  (A :
    Qrom.Joint (Tagged.Key Tagged.Example.params 1) (TerminalBatch.Key Tagged.Example.params 1 × Fin 264)
      TerminalBatch.Word W)
  (Q : ℕ),
  A.probability₂ Tagged.Example.op Q (TerminalBatch.solverFailure Tagged.Example.params 1 264 frame) ≤
    (↑(Q + 1) / 2 ^ 128) ^ 2 / 2
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.Example.packet_extraction_128

/--
info: @Tagged.Example.packet_one_query : ∀ {W : Type} [inst : Fintype W] (frame : W → Qrom.Frame Tagged.Example.modulus)
  (A :
    Qrom.Joint (Tagged.Key Tagged.Example.params 1) (TerminalBatch.Key Tagged.Example.params 1 × Fin 264)
      TerminalBatch.Word W),
  A.probability₂ Tagged.Example.op 1 (TerminalBatch.failedSuccessor Tagged.Example.params 1 264 frame) ≤ 703 / 1000
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.Example.packet_one_query

/--
info: @Tagged.Example.packet_six_queries : ∀ {W : Type} [inst : Fintype W] (frame : W → Qrom.Frame Tagged.Example.modulus)
  (A :
    Qrom.Joint (Tagged.Key Tagged.Example.params 1) (TerminalBatch.Key Tagged.Example.params 1 × Fin 264)
      TerminalBatch.Word W),
  ∀ Q ≤ 6,
    A.probability₂ Tagged.Example.op Q (TerminalBatch.failedSuccessor Tagged.Example.params 1 264 frame) ≤ 999 / 1000
-/
#guard_msgs (whitespace := lax) in
#check @Tagged.Example.packet_six_queries

/-! ## Kernel dependencies -/

/--
info: 'Cryptix.CertiAkita.TerminalExtract.solve_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalExtract.solve_sound

/--
info: 'Cryptix.CertiAkita.TerminalExtract.solve_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalExtract.solve_complete

/--
info: 'Cryptix.CertiAkita.TerminalExtract.solve_source_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalExtract.solve_source_eq

/--
info: 'Cryptix.CertiAkita.TerminalExtract.autoSolve_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalExtract.autoSolve_sound

/--
info: 'Cryptix.CertiAkita.TerminalExtract.autoSolve_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalExtract.autoSolve_complete

/--
info: 'Cryptix.CertiAkita.TerminalPacket.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalPacket.decode_encode

/--
info: 'Cryptix.CertiAkita.TerminalPacket.encode_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalPacket.encode_decode

/--
info: 'Cryptix.CertiAkita.TerminalPacket.decode_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalPacket.decode_prefix

/--
info: 'Cryptix.CertiAkita.TerminalBatch.verified_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalBatch.verified_prefix

/--
info: 'Cryptix.CertiAkita.TerminalBatch.augment_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalBatch.augment_sound

/--
info: 'Cryptix.CertiAkita.TerminalBatch.augment_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalBatch.augment_complete

/--
info: 'Cryptix.CertiAkita.TerminalBatch.extract_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalBatch.extract_sound

/--
info: 'Cryptix.CertiAkita.TerminalBatch.direct_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalBatch.direct_iff

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.direct_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.direct_bound

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.adaptive_missing_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.adaptive_missing_bound

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.terminal_half_vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.terminal_half_vacuous

/--
info: 'Cryptix.CertiAkita.Qrom.Joint.exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Joint.exchange

/--
info: 'Cryptix.CertiAkita.Qrom.VectorOracle.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.VectorOracle.probability_eq

/--
info: 'Cryptix.CertiAkita.Qrom.vector_query_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.vector_query_bound

/--
info: 'Cryptix.CertiAkita.TerminalBatch.adaptive_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalBatch.adaptive_bound

/--
info: 'Cryptix.CertiAkita.TerminalBatch.missing_bound_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalBatch.missing_bound_128

/--
info: 'Cryptix.CertiAkita.TerminalBatch.missing_at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalBatch.missing_at_64

/--
info: 'Cryptix.CertiAkita.TerminalBatch.solver_bound_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalBatch.solver_bound_128

/--
info: 'Cryptix.CertiAkita.TerminalBatch.repeated_successor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalBatch.repeated_successor_bound

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.packet_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.packet_nonvacuous

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.packet_successor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.packet_successor

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.packet_extraction_128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.packet_extraction_128

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.packet_six_queries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.packet_six_queries
