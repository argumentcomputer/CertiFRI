import CryptixProofs.CertiAkita.ReferenceGuarantee
import CryptixProofs.CertiAkita.TerminalDraw

/-!
# Statement locks for the linked verifier reduction

Pin the measured byte predicate, both residual events, the transition
cost and the scope of the numerical example. No profile is selected
by the prover.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OracleReplay.Tagged

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.onAccept : {q : ℕ} →
  [NeZero q] →
    (p : Params q) →
      (tries : ℕ) →
        {W : Type} →
          (W → Qrom.Frame q) →
            (Qrom.Frame q → Opening q → (Key p tries → Word) → Prop) → W → (Key p tries → Word) → Prop :=
fun {q} [NeZero q] p tries {W} frame event out H =>
  have f := frame out;
  Qrom.accepts p (plan p tries) frame out H ∧
    ∃ a, Wire.encodeOpening p ((plan p tries).oracle H) a = some f.bytes ∧ event f a H
-/
#guard_msgs (whitespace := lax) in
#print onAccept

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.authentic : {q : ℕ} →
  [NeZero q] → (p : Params q) → (tries : ℕ) → Qrom.Frame q → Opening q → (Key p tries → Word) → (ℕ → Fin q) → Prop :=
fun {q} [NeZero q] p tries f a H w =>
  have st := terminalStatement p tries H f.commitment f.point f.value a;
  ∃ o, TerminalExtract.WeakOpening st o ∧ o.table = w
-/
#guard_msgs (whitespace := lax) in
#print authentic

/--
info: structure Cryptix.CertiAkita.OracleReplay.Tagged.Algebraic {q : ℕ} [NeZero q] (p : Params q) (f : Qrom.Frame q)
  (π : Proof q) (d : Coins q) (w : ℕ → Fin q) : Prop
number of parameters: 7
fields:
  Cryptix.CertiAkita.OracleReplay.Tagged.Algebraic.range : ∀ i < 2 ^ (p.tail + 2), mapped (w i) * (mapped (w i) - 2) = 0
  Cryptix.CertiAkita.OracleReplay.Tagged.Algebraic.binary : ∀ i < 2 ^ (p.tail + 2),
      p.layout.binary i = true → mapped (w i) = 0
  Cryptix.CertiAkita.OracleReplay.Tagged.Algebraic.rows : ∀ j < 9,
      ∀ (a : Fin q), p.row f.point d.root a j w = Params.target f.commitment π.opening f.value a j
  Cryptix.CertiAkita.OracleReplay.Tagged.Algebraic.mappedClaim : π.sClaim = Sumcheck.mappedTerm d.virt w
  Cryptix.CertiAkita.OracleReplay.Tagged.Algebraic.witnessClaim : π.wClaim = mle d.finalPoint.coords w
constructor:
  Cryptix.CertiAkita.OracleReplay.Tagged.Algebraic.mk {q : ℕ} [NeZero q] {p : Params q} {f : Qrom.Frame q} {π : Proof q}
    {d : Coins q} {w : ℕ → Fin q} (range : ∀ i < 2 ^ (p.tail + 2), mapped (w i) * (mapped (w i) - 2) = 0)
    (binary : ∀ i < 2 ^ (p.tail + 2), p.layout.binary i = true → mapped (w i) = 0)
    (rows : ∀ j < 9, ∀ (a : Fin q), p.row f.point d.root a j w = Params.target f.commitment π.opening f.value a j)
    (mappedClaim : π.sClaim = Sumcheck.mappedTerm d.virt w) (witnessClaim : π.wClaim = mle d.finalPoint.coords w) :
    Algebraic p f π d w
-/
#guard_msgs (whitespace := lax) in
#print Algebraic

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.certified : {q : ℕ} →
  [NeZero q] → (p : Params q) → Rows p → (ℕ → Fin q) → Prop :=
fun {q} [NeZero q] p I w =>
  ∃ st o,
    st.setup = p.setup ∧
      st.cap = p.cap ∧
        st.r.blocks.length = p.tail ∧ rows p st.images = I ∧ TerminalExtract.WeakOpening st o ∧ o.table = w
-/
#guard_msgs (whitespace := lax) in
#print certified

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.ambiguous : {q : ℕ} → [NeZero q] → (p : Params q) → Rows p → Prop :=
fun {q} [NeZero q] p I => ∃ u v, certified p I u ∧ certified p I v ∧ u ≠ v
-/
#guard_msgs (whitespace := lax) in
#print ambiguous

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.residual : {q : ℕ} →
  [NeZero q] → (p : Params q) → (tries : ℕ) → Qrom.Frame q → Opening q → (Key p tries → Word) → Prop :=
fun {q} [NeZero q] p tries f a H => (¬∃ w, authentic p tries f a H w) ∨ ambiguous p (rows p a.proof.images)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.OracleReplay.Tagged.residual

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.successor : {q : ℕ} →
  [NeZero q] → (p : Params q) → (tries : ℕ) → Qrom.Frame q → Opening q → (Key p tries → Word) → Prop :=
fun {q} [NeZero q] p tries f a H => ∃ w, authentic p tries f a H w ∧ Algebraic p f a.proof (CoinsAt p tries H f a) w
-/
#guard_msgs (whitespace := lax) in
#print successor

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.algebraicError : {q : ℕ} → Params q → ℕ → ℝ :=
fun {q} p Q =>
  have N := ↑(Q + 1 + OracleReplay.budget p);
  8 * N ^ 2 * ((↑p.tail + 9) / ↑q + 2 * N / 2 ^ 256) + 2 * ↑(OracleReplay.budget p) / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#print algebraicError

/--
info: @mismatch_bound : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries : ℕ) {W : Type} (frame : W → Qrom.Frame q)
  [inst_1 : Fintype W],
  Nat.Prime q →
    ∀ (A : Qrom.Prover (Key p tries) Word W) (op : Word → Equiv.Perm Word),
      (∀ (u : Word), (op u) (0, 0) = u) →
        ∀ (x₀ : Key p tries) (Q : ℕ) (resolve : Resolver p),
          Qrom.probability A op Q (onAccept p tries frame (mismatch p tries resolve)) ≤ algebraicError p Q
-/
#guard_msgs (whitespace := lax) in
#check @mismatch_bound

/--
info: @successor_bound : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries : ℕ) {W : Type} (frame : W → Qrom.Frame q)
  [inst_1 : Fintype W],
  Nat.Prime q →
    ∀ (A : Qrom.Prover (Key p tries) Word W) (op : Word → Equiv.Perm Word),
      (∀ (u : Word), (op u) (0, 0) = u) →
        ∀ (x₀ : Key p tries) (Q : ℕ),
          Qrom.probability A op Q (onAccept p tries frame fun f a H => ¬successor p tries f a H) ≤
            Qrom.probability A op Q (onAccept p tries frame (OracleReplay.Tagged.residual p tries)) + algebraicError p Q
-/
#guard_msgs (whitespace := lax) in
#check @successor_bound

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.branchResidual : {q : ℕ} →
  [NeZero q] → (p : Params q) → (tries : ℕ) → ℕ → Qrom.Frame q → Opening q → (Key p tries → Word) → Prop :=
fun {q} [NeZero q] p tries cap f a H =>
  (¬∃ w, authentic p tries f a H w ∧ admissible p cap w) ∨ ambiguous p (rows p a.proof.images)
-/
#guard_msgs (whitespace := lax) in
#print branchResidual

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.branchSuccess : {q : ℕ} →
  [NeZero q] → (p : Params q) → (tries : ℕ) → ℕ → Qrom.Frame q → Opening q → (Key p tries → Word) → Prop :=
fun {q} [NeZero q] p tries cap f a H =>
  ∃ w, authentic p tries f a H w ∧ Algebraic p f a.proof (CoinsAt p tries H f a) w ∧ branchFor p tries cap f a H w
-/
#guard_msgs (whitespace := lax) in
#print branchSuccess

/--
info: @branch_bound : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries : ℕ) {W : Type} (frame : W → Qrom.Frame q) (cap : ℕ),
  2 < q →
    ∀ (half third : Fin q),
      half + half = 1 →
        third + third + third = 1 →
          ∀ [inst_1 : Fintype W],
            Nat.Prime q →
              ∀ (A : Qrom.Prover (Key p tries) Word W) (op : Word → Equiv.Perm Word),
                (∀ (u : Word), (op u) (0, 0) = u) →
                  ∀ (x₀ : Key p tries) (Q : ℕ),
                    Qrom.probability A op Q (onAccept p tries frame fun f a H => ¬branchSuccess p tries cap f a H) ≤
                      Qrom.probability A op Q (onAccept p tries frame (branchResidual p tries cap)) + algebraicError p Q
-/
#guard_msgs (whitespace := lax) in
#check @branch_bound

/--
info: @missing_word_rate : ∀ {q : ℕ} [inst : NeZero q] (st : TerminalExtract.Statement q),
  st.params.count ≤ 256 →
    ∀ (half : Fin q),
      half + half = 1 →
        (¬∃ o, TerminalExtract.WeakOpening st o) →
          Cryptix.CertiFRI.Oracle.FractionLE (fun w => TerminalExtract.possible st (finalChallenge st w)) (1 / 2)
-/
#guard_msgs (whitespace := lax) in
#check @missing_word_rate

/--
info: @trace_bytes_of_unit : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries : ℕ) (H : Key p tries → Word) (cm : R q)
  (r : Point q) (v : Fin q) (bytes : ByteArray) (cm' : R q) (r' : Point q) (v' : Fin q) (bytes' : ByteArray)
  (y0 : Word),
  Wire.verifyOpeningBytes p ((plan p tries).oracle H) cm r v bytes = true →
    Wire.verifyOpeningBytes p ((plan p tries).oracle H) cm' r' v' bytes' = true →
      OracleReplay.trace H (OracleReplay.verify p (plan p tries) y0 cm r v bytes) =
          OracleReplay.trace H (OracleReplay.verify p (plan p tries) y0 cm' r' v' bytes') →
        (∀ (a : Opening q),
            Wire.decodeOpening p ((plan p tries).oracle H) bytes = some a →
              ∃ inv, inv * TerminalExtract.determinant (terminalStatement p tries H cm r v a) = { re := 1, im := 0 }) →
          cm = cm' ∧ r = r' ∧ v = v' ∧ bytes = bytes'
-/
#guard_msgs (whitespace := lax) in
#check @trace_bytes_of_unit

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.Example.params : Params Example.modulus :=
{ setup := fun i => if i = 0 then 1 else if i = 2 then 5 else 0, vars := 1, n := 9, m := 17, cap := 1 }
-/
#guard_msgs (whitespace := lax) in
#print Example.params

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.Example.inconsistent : Qrom.Frame Example.modulus →
  Opening Example.modulus → (Key Example.params 1 → Word) → Prop :=
fun f a H =>
  ∃ w, authentic Example.params 1 f a H w ∧ ¬Algebraic Example.params f a.proof (CoinsAt Example.params 1 H f a) w
-/
#guard_msgs (whitespace := lax) in
#print Example.inconsistent

/--
info: @Example.inconsistent_bound : ∀ {W : Type} (frame : W → Qrom.Frame Example.modulus) [inst : Fintype W]
  (A : Qrom.Prover (Key Example.params 1) Word W) (Q : ℕ),
  Qrom.probability A Example.op Q (onAccept Example.params 1 frame Example.inconsistent) ≤
    algebraicError Example.params Q
-/
#guard_msgs (whitespace := lax) in
#check @Example.inconsistent_bound

/--
info: @Example.six_queries : ∀ {W : Type} [inst : Fintype W] (frame : W → Qrom.Frame Example.modulus)
  (A : Qrom.Prover (Key Example.params 1) Word W),
  ∀ Q ≤ 6, Qrom.probability A Example.op Q (onAccept Example.params 1 frame Example.inconsistent) ≤ 998 / 1000
-/
#guard_msgs (whitespace := lax) in
#check @Example.six_queries

/--
info: Example.has_successor : successor Example.params 1 Example.zeroFrame Example.opening Example.zeroOracle
-/
#guard_msgs (whitespace := lax) in
#check @Example.has_successor

/-! ## Kernel dependencies -/

/--
info: 'Cryptix.CertiAkita.Qrom.fiber_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.fiber_sq

/--
info: 'Cryptix.CertiAkita.Qrom.transition_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.transition_bound

/--
info: 'Cryptix.CertiAkita.Qrom.database_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.database_bound

/--
info: 'Cryptix.CertiAkita.TerminalExtract.weak_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalExtract.weak_of_pairs

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.trace_bytes_of_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.trace_bytes_of_unit

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.sign_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.sign_bijective

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.link_progress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.link_progress

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.prefix_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.prefix_rate

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.ambiguous_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.ambiguous_blocks

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.algebraic_of_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.algebraic_of_clean

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.mismatch_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.mismatch_bound

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.successor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.successor_bound

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.branch_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.branch_bound

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.missing_terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.missing_terminal

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.unique_images' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.unique_images

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.inconsistent_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.inconsistent_bound

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.six_queries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.six_queries

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.nonvacuous

/--
info: 'Cryptix.CertiAkita.OracleReplay.Tagged.Example.has_successor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.Example.has_successor
