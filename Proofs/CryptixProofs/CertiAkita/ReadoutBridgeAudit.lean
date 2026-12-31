import CryptixProofs.CertiAkita.ReadoutBridgeAverage

/-!
# Statement and axiom locks for interactive response measurements

The games use one workspace and reversible responses. The extraction
identity retains every failed history charge. It does not claim a
numerical QROM bound for noninteractive Fiat–Shamir proofs.
-/

open Cryptix.CertiAkita.Quantum
open Cryptix.CertiAkita.Quantum.Transcript

/--
info: def Cryptix.CertiAkita.Quantum.Strategy.readoutDelta : {S C A : Type} →
  [inst : Fintype S] → Strategy S C A → (C → A → Prop) → [Fintype A] → C → List C → State S → ℝ :=
fun {S C A} [Fintype S] U V [Fintype A] c suffix y =>
  ‖U.coherent V suffix y‖ ^ 2 - ∑ a, ‖U.coherent V suffix (U.record V c a y)‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#print Strategy.readoutDelta

/--
info: def Cryptix.CertiAkita.Quantum.Strategy.SingleReadout : {S C A : Type} →
  [inst : Fintype S] → Strategy S C A → (C → A → Prop) → [Fintype A] → C → List C → ℝ → Prop :=
fun {S C A} [Fintype S] U V [Fintype A] c suffix ε =>
  ∀ (y : State S), ‖y‖ ^ 2 = 1 → U.accept V c y = y → |U.readoutDelta V c suffix y| ≤ ε
-/
#guard_msgs (whitespace := lax) in
#print Strategy.SingleReadout

/--
info: def Cryptix.CertiAkita.Quantum.Strategy.responseTest : {S C A : Type} →
  [inst : Fintype S] →
    Strategy S C A → (C → A → Prop) → [Fintype A] → {n : ℕ} → (Fin (n + 1) → C) → State S → Fin n → Bool → ℝ :=
fun {S C A} [Fintype S] U V [Fintype A] {n} cs x i read =>
  have c := cs i.castSucc;
  have suffix := List.drop (↑i + 1) (List.ofFn cs);
  ∑ a,
    have y := U.path V (fun j => cs ⟨↑j, ⋯⟩) a x;
    if read = true then ∑ b, ‖U.coherent V suffix (U.record V c b y)‖ ^ 2
    else ‖U.coherent V suffix (U.accept V c y)‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#print Strategy.responseTest

/--
info: def Cryptix.CertiAkita.Quantum.Strategy.oneReadout : {S C A : Type} →
  [inst : Fintype S] →
    Strategy S C A → (C → A → Prop) → [Fintype A] → {n : ℕ} → (Fin (n + 1) → C) → State S → Bool → ℝ :=
fun {S C A} [Fintype S] U V [Fintype A] {n} cs x read => (∑ i, U.responseTest V cs x i read) / ↑n
-/
#guard_msgs (whitespace := lax) in
#print Strategy.oneReadout

/--
info: def Cryptix.CertiAkita.Quantum.Transcript.wireAdvantage : {q : ℕ} →
  [NeZero q] →
    (p : Cryptix.CertiAkita.Params q) →
      Cryptix.CertiAkita.FoldExtract.Challenge p →
        Cryptix.CertiAkita.FoldExtract.Statement q →
          {S : Type} → [inst : Fintype S] → Strategy S (Cryptix.CertiAkita.Coins q) (Packet p) → State S → ℝ :=
fun {q} [NeZero q] p seed st {S} [Fintype S] U x =>
  |U.oneReadout (wireTest p st) (probes p seed) x false - U.oneReadout (wireTest p st) (probes p seed) x true|
-/
#guard_msgs (whitespace := lax) in
#print wireAdvantage

/--
info: def Cryptix.CertiAkita.Quantum.Transcript.Defect : {q : ℕ} →
  [inst : NeZero q] →
    (p : Cryptix.CertiAkita.Params q) →
      Cryptix.CertiAkita.FoldExtract.Statement q → (Slot p → Cryptix.CertiAkita.Proof q) → Fin q → Fault → Prop :=
fun {q} [NeZero q] p st a half x =>
  match x with
  | Fault.terminalPrefix => ∃ k i b v u, terminalFields (a (k, i, b, ⟨v, u⟩)) ≠ terminalFields (head p a k i b v)
  | Fault.fusedPrefix => ∃ k i b, PrefixConflict p fun v => (head p a k i b v).fused
  | Fault.leaf => ∃ k i b v l, leafTable p a k i b v half ↑l ≠ table p a k half l
  | Fault.digits => ∃ k, ¬Cryptix.CertiAkita.FoldRows.Canonical p (table p a k half)
  | Fault.cap =>
    ∃ k l, ¬Cryptix.CertiAkita.FoldExtract.Small st.cap (Cryptix.CertiAkita.FoldRows.response p (table p a k half) l)
  | Fault.paths =>
    (∃ k,
        Cryptix.CertiAkita.FoldRows.paths p (table p a k half) ≠
          Cryptix.CertiAkita.FoldRows.paths p (table p a 0 half)) ∧
      ∀ (j : Fin (p.count + 1)),
        Cryptix.CertiAkita.FoldExtract.PathOK p st (Cryptix.CertiAkita.FoldRows.paths p (table p a j half))
-/
#guard_msgs (whitespace := lax) in
#print Defect

/--
info: def Cryptix.CertiAkita.Quantum.Transcript.firstFault : {q : ℕ} →
  [inst : NeZero q] →
    (p : Cryptix.CertiAkita.Params q) →
      Cryptix.CertiAkita.FoldExtract.Statement q → (Slot p → Cryptix.CertiAkita.Proof q) → Fin q → Option Fault :=
fun {q} [NeZero q] p st a half =>
  if Defect p st a half Fault.terminalPrefix then some Fault.terminalPrefix
  else
    if Defect p st a half Fault.fusedPrefix then some Fault.fusedPrefix
    else
      if Defect p st a half Fault.leaf then some Fault.leaf
      else
        if Defect p st a half Fault.digits then some Fault.digits
        else
          if Defect p st a half Fault.cap then some Fault.cap
          else if Defect p st a half Fault.paths then some Fault.paths else none
-/
#guard_msgs (whitespace := lax) in
#print firstFault

/--
info: def Cryptix.CertiAkita.Quantum.Transcript.missed : {q : ℕ} →
  [NeZero q] →
    (p : Cryptix.CertiAkita.Params q) →
      Cryptix.CertiAkita.FoldExtract.Statement q →
        Fin q →
          Cryptix.CertiAkita.FoldExtract.Challenge p →
            {S : Type} →
              [inst : Fintype S] → Strategy S (Cryptix.CertiAkita.Coins q) (Packet p) → State S → Fault → ℝ :=
fun {q} [NeZero q] p st half seed {S} [Fintype S] U x f =>
  U.event (wireTest p st) (probes p seed) x fun z =>
    charged p st half f z ∧ ¬recovered p seed st (schedule p) (parse p) half z
-/
#guard_msgs (whitespace := lax) in
#print missed

/--
info: def Cryptix.CertiAkita.Quantum.Transcript.PrefixConflict : {q : ℕ} →
  [inst : NeZero q] →
    (p : Cryptix.CertiAkita.Params q) → (Vertex p → List (Cryptix.CertiAkita.Sumcheck.FusedMsg q)) → Prop :=
fun {q} [NeZero q] p f => ∃ v w j, List.take ↑j ↑v = List.take ↑j ↑w ∧ (f v)[↑j]? ≠ (f w)[↑j]?
-/
#guard_msgs (whitespace := lax) in
#print PrefixConflict

/--
info: def Cryptix.CertiAkita.Quantum.Transcript.terminalFields : {q : ℕ} →
  Cryptix.CertiAkita.Proof q → List (Cryptix.CertiAkita.R q) × List (Cryptix.CertiAkita.R q) × Fin q :=
fun {q} π => (π.images, π.terminal.partials, π.wClaim)
-/
#guard_msgs (whitespace := lax) in
#print terminalFields

/--
info: def Cryptix.CertiAkita.Quantum.Transcript.oneShot : {q : ℕ} →
  [NeZero q] →
    (p : Cryptix.CertiAkita.Params q) →
      Cryptix.CertiAkita.FoldExtract.Statement q →
        {S : Type} → [inst : Fintype S] → Strategy S (Cryptix.CertiAkita.Coins q) (Packet p) → State S → ℝ :=
fun {q} [NeZero q] p st {S} [Fintype S] U x =>
  average p fun c => (∑ z, ‖U.accept (wireTest p st) (tape p c (0, z)) x‖ ^ 2) / ↑(Fintype.card (SideProbe p))
-/
#guard_msgs (whitespace := lax) in
#print oneShot

/--
info: def Cryptix.CertiAkita.Quantum.Transcript.randomReadout : {q : ℕ} →
  [NeZero q] →
    (p : Cryptix.CertiAkita.Params q) →
      Cryptix.CertiAkita.FoldExtract.Statement q →
        {S : Type} → [inst : Fintype S] → Strategy S (Cryptix.CertiAkita.Coins q) (Packet p) → State S → Bool → ℝ :=
fun {q} [NeZero q] p st {S} [Fintype S] U x read => average p fun c => U.oneReadout (wireTest p st) (probes p c) x read
-/
#guard_msgs (whitespace := lax) in
#print randomReadout

/--
info: def Cryptix.CertiAkita.Quantum.Transcript.randomAdvantage : {q : ℕ} →
  [NeZero q] →
    (p : Cryptix.CertiAkita.Params q) →
      Cryptix.CertiAkita.FoldExtract.Statement q →
        {S : Type} → [inst : Fintype S] → Strategy S (Cryptix.CertiAkita.Coins q) (Packet p) → State S → ℝ :=
fun {q} [NeZero q] p st {S} [Fintype S] U x => |randomReadout p st U x false - randomReadout p st U x true|
-/
#guard_msgs (whitespace := lax) in
#print randomAdvantage

/--
info: @Strategy.acceptedBranch_mass : ∀ {S C A : Type} [inst : Fintype S] (U : Strategy S C A) (V : C → A → Prop)
  [inst_1 : Fintype A] {n : ℕ} (cs : Fin (n + 1) → C) (x : State S) {k : ℕ} (hk : k ≤ n),
  ∑ a, ‖U.acceptedBranch V cs x hk a‖ ^ 2 = U.mass V (fun i => cs ⟨↑i, ⋯⟩) x
-/
#guard_msgs (whitespace := lax) in
#check @Strategy.acceptedBranch_mass

/--
info: @Strategy.normalized_difference : ∀ {S C A : Type} [inst : Fintype S] (U : Strategy S C A) (V : C → A → Prop)
  [inst_1 : Fintype A] {n : ℕ} (cs : Fin (n + 1) → C) (x : State S) {k : ℕ} (hk : k ≤ n),
  U.hybrid V k cs x - U.hybrid V (k + 1) cs x =
    ∑ a,
      ‖U.acceptedBranch V cs x hk a‖ ^ 2 *
        U.readoutDelta V (cs ⟨k, ⋯⟩) (List.drop (k + 1) (List.ofFn cs))
          (Strategy.unitBranch (U.acceptedBranch V cs x hk a))
-/
#guard_msgs (whitespace := lax) in
#check @Strategy.normalized_difference

/--
info: @Strategy.tapeGap_readout : ∀ {S C A : Type} [inst : Fintype S] (U : Strategy S C A) (V : C → A → Prop)
  [inst_1 : Fintype A] {n : ℕ} (cs : Fin (n + 1) → C) (x : State S) {k : ℕ} (hk : k ≤ n) {ε : ℝ},
  U.SingleReadout V (cs ⟨k, ⋯⟩) (List.drop (k + 1) (List.ofFn cs)) ε →
    U.tapeGap V cs x k ≤ ε * U.mass V (fun i => cs ⟨↑i, ⋯⟩) x
-/
#guard_msgs (whitespace := lax) in
#check @Strategy.tapeGap_readout

/--
info: @Strategy.total_readout : ∀ {S C A : Type} [inst : Fintype S] (U : Strategy S C A) (V : C → A → Prop)
  [inst_1 : Fintype A] {n : ℕ} (cs : Fin (n + 1) → C) (x : State S),
  ‖x‖ ^ 2 = 1 → ∀ {ε : ℝ}, 0 ≤ ε → U.TapeReadout V cs ε → ∑ k ∈ Finset.range n, U.tapeGap V cs x k ≤ ↑n * ε
-/
#guard_msgs (whitespace := lax) in
#check @Strategy.total_readout

/--
info: @Strategy.oneReadout_bounds : ∀ {S C A : Type} [inst : Fintype S] (U : Strategy S C A) (V : C → A → Prop)
  [inst_1 : Fintype A] {n : ℕ} (cs : Fin (n + 1) → C) (x : State S) (read : Bool),
  ‖x‖ ^ 2 = 1 → 0 ≤ U.oneReadout V cs x read ∧ U.oneReadout V cs x read ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Strategy.oneReadout_bounds

/--
info: @Strategy.oneReadout_difference : ∀ {S C A : Type} [inst : Fintype S] (U : Strategy S C A) (V : C → A → Prop)
  [inst_1 : Fintype A] {n : ℕ} (cs : Fin (n + 1) → C) (x : State S),
  ‖U.coherent V (List.ofFn cs) x‖ ^ 2 - U.mass V cs x = ↑n * (U.oneReadout V cs x false - U.oneReadout V cs x true)
-/
#guard_msgs (whitespace := lax) in
#check @Strategy.oneReadout_difference

/--
info: @Strategy.oneReadout_le : ∀ {S C A : Type} [inst : Fintype S] (U : Strategy S C A) (V : C → A → Prop)
  [inst_1 : Fintype A] {n : ℕ} (cs : Fin (n + 1) → C) (x : State S),
  ↑n * |U.oneReadout V cs x false - U.oneReadout V cs x true| ≤ ∑ k ∈ Finset.range n, U.tapeGap V cs x k
-/
#guard_msgs (whitespace := lax) in
#check @Strategy.oneReadout_le

/--
info: @wire_extraction_game : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (seed : Cryptix.CertiAkita.FoldExtract.Challenge p) (st : Cryptix.CertiAkita.FoldExtract.Statement q) {S : Type}
  [inst_1 : Fintype S] (U : Strategy S (Cryptix.CertiAkita.Coins q) (Packet p)) (x : State S) (half third : Fin q),
  ‖x‖ ^ 2 = 1 →
    2 < q →
      half + half = 1 →
        third + third + third = 1 →
          U.tapeBase (wireTest p st) (probes p seed) x - ↑(N p) * wireAdvantage p seed st U x -
              incompatible p seed st U x half ≤
            opens p seed st U x half
-/
#guard_msgs (whitespace := lax) in
#check @wire_extraction_game

/--
info: @wire_extraction_common_basis : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (seed : Cryptix.CertiAkita.FoldExtract.Challenge p) (st : Cryptix.CertiAkita.FoldExtract.Statement q) {S : Type}
  [inst_1 : Fintype S] (U : Strategy S (Cryptix.CertiAkita.Coins q) (Packet p)) (x : State S) (half third : Fin q),
  ‖x‖ ^ 2 = 1 →
    2 < q →
      half + half = 1 →
        third + third + third = 1 →
          (∀ (c d : Cryptix.CertiAkita.Coins q), U.act c = U.act d) →
            U.tapeBase (wireTest p st) (probes p seed) x - incompatible p seed st U x half ≤ opens p seed st U x half
-/
#guard_msgs (whitespace := lax) in
#check @wire_extraction_common_basis

/--
info: @wireAdvantage_common_basis : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (seed : Cryptix.CertiAkita.FoldExtract.Challenge p) (st : Cryptix.CertiAkita.FoldExtract.Statement q) {S : Type}
  [inst_1 : Fintype S] (U : Strategy S (Cryptix.CertiAkita.Coins q) (Packet p)) (x : State S),
  (∀ (c d : Cryptix.CertiAkita.Coins q), U.act c = U.act d) → wireAdvantage p seed st U x = 0
-/
#guard_msgs (whitespace := lax) in
#check @wireAdvantage_common_basis

/--
info: @tree_iff : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (f : Vertex p → List (Cryptix.CertiAkita.Sumcheck.FusedMsg q)),
  (∀ (v : Vertex p), (f v).length = p.tail + 2) →
    ((∃ tree, ∀ (v : Vertex p), f v = Cryptix.CertiAkita.FusedTree.path tree ↑v) ↔ ¬PrefixConflict p f)
-/
#guard_msgs (whitespace := lax) in
#check @tree_iff

/--
info: @alignment_iff : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (st : Cryptix.CertiAkita.FoldExtract.Statement q) (a : Slot p → Cryptix.CertiAkita.Proof q) (half : Fin q)
  (seed : Cryptix.CertiAkita.FoldExtract.Challenge p),
  (∀ (s : Slot p), accepts p seed st s (a s)) →
    ((∀ (k : Fin (p.count + 1)), aligned p st a k half) ↔
      ¬Defect p st a half Fault.terminalPrefix ∧
        ¬Defect p st a half Fault.fusedPrefix ∧
          ¬Defect p st a half Fault.leaf ∧ ¬Defect p st a half Fault.digits ∧ ¬Defect p st a half Fault.cap)
-/
#guard_msgs (whitespace := lax) in
#check @alignment_iff

/--
info: @charged_unique : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (st : Cryptix.CertiAkita.FoldExtract.Statement q) (half : Fin q) {z : Recorded p} {f g : Fault},
  charged p st half f z → charged p st half g z → f = g
-/
#guard_msgs (whitespace := lax) in
#check @charged_unique

/--
info: @charged_defect : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (st : Cryptix.CertiAkita.FoldExtract.Statement q) (half : Fin q) {z : Recorded p} {f : Fault},
  charged p st half f z → Defect p st (observed p z) half f
-/
#guard_msgs (whitespace := lax) in
#check @charged_defect

/--
info: @incompatible_eq : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (st : Cryptix.CertiAkita.FoldExtract.Statement q) (half : Fin q) (seed : Cryptix.CertiAkita.FoldExtract.Challenge p)
  {S : Type} [inst_1 : Fintype S] (U : Strategy S (Cryptix.CertiAkita.Coins q) (Packet p)) (x : State S),
  incompatible p seed st U x half = ∑ f, loss p st half seed U x f
-/
#guard_msgs (whitespace := lax) in
#check @incompatible_eq

/--
info: @recorded_partition : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (st : Cryptix.CertiAkita.FoldExtract.Statement q) (half : Fin q) (seed : Cryptix.CertiAkita.FoldExtract.Challenge p)
  {S : Type} [inst_1 : Fintype S] (U : Strategy S (Cryptix.CertiAkita.Coins q) (Packet p)) (x : State S)
  (third : Fin q),
  2 < q →
    half + half = 1 →
      third + third + third = 1 →
        U.mass (wireTest p st) (probes p seed) x = opens p seed st U x half + ∑ f, missed p st half seed U x f
-/
#guard_msgs (whitespace := lax) in
#check @recorded_partition

/--
info: @extraction_identity : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (st : Cryptix.CertiAkita.FoldExtract.Statement q) (half : Fin q) (seed : Cryptix.CertiAkita.FoldExtract.Challenge p)
  {S : Type} [inst_1 : Fintype S] (U : Strategy S (Cryptix.CertiAkita.Coins q) (Packet p)) (x : State S)
  (third : Fin q),
  2 < q →
    half + half = 1 →
      third + third + third = 1 →
        have V := wireTest p st;
        have cs := probes p seed;
        ‖U.coherent V (List.ofFn cs) x‖ ^ 2 =
          opens p seed st U x half + ∑ f, missed p st half seed U x f +
            ↑(N p) * (U.oneReadout V cs x false - U.oneReadout V cs x true)
-/
#guard_msgs (whitespace := lax) in
#check @extraction_identity

/--
info: @wire_extraction_breakdown : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (st : Cryptix.CertiAkita.FoldExtract.Statement q) (half : Fin q) (seed : Cryptix.CertiAkita.FoldExtract.Challenge p)
  {S : Type} [inst_1 : Fintype S] (U : Strategy S (Cryptix.CertiAkita.Coins q) (Packet p)) (x : State S)
  (third : Fin q),
  ‖x‖ ^ 2 = 1 →
    2 < q →
      half + half = 1 →
        third + third + third = 1 →
          1 - 4 * (↑(N p) + 1) * (1 - (∑ i, ‖U.accept (wireTest p st) (probes p seed i) x‖ ^ 2) / (↑(N p) + 1)) -
                ↑(N p) * wireAdvantage p seed st U x -
              ∑ f, missed p st half seed U x f ≤
            opens p seed st U x half
-/
#guard_msgs (whitespace := lax) in
#check @wire_extraction_breakdown

/--
info: @honest_no_losses : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q) (half : Fin q)
  (seed : Cryptix.CertiAkita.FoldExtract.Challenge p) (f : ℕ → Fin q) (r : Cryptix.CertiAkita.Point q) (cap : ℕ),
  half + half = 1 →
    2 < q →
      p.Covers →
        r.blocks.length = p.vars →
          2 * p.count ≤ cap →
            q / 2 ≤ p.cap →
              have s := Cryptix.CertiAkita.FoldExtract.statement p f r cap;
              have D := Strategy.deterministic (send p f r);
              wireAdvantage p seed s D initial = 0 ∧
                ∀ (e : Fault), loss p s half seed D initial e = 0 ∧ missed p s half seed D initial e = 0
-/
#guard_msgs (whitespace := lax) in
#check @honest_no_losses

/--
info: @wireAdvantage_bounds : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (seed : Cryptix.CertiAkita.FoldExtract.Challenge p) (st : Cryptix.CertiAkita.FoldExtract.Statement q) {S : Type}
  [inst_1 : Fintype S] (U : Strategy S (Cryptix.CertiAkita.Coins q) (Packet p)) (x : State S),
  ‖x‖ ^ 2 = 1 → 0 ≤ wireAdvantage p seed st U x ∧ wireAdvantage p seed st U x ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @wireAdvantage_bounds

/--
info: @uniform_probe : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (st : Cryptix.CertiAkita.FoldExtract.Statement q) {S : Type} [inst_1 : Fintype S]
  (U : Strategy S (Cryptix.CertiAkita.Coins q) (Packet p)) (x : State S),
  (average p fun c => (∑ i, ‖U.accept (wireTest p st) (probes p c i) x‖ ^ 2) / (↑(N p) + 1)) = oneShot p st U x
-/
#guard_msgs (whitespace := lax) in
#check @uniform_probe

/--
info: @oneShot_bounds : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (st : Cryptix.CertiAkita.FoldExtract.Statement q) {S : Type} [inst_1 : Fintype S]
  (U : Strategy S (Cryptix.CertiAkita.Coins q) (Packet p)) (x : State S),
  ‖x‖ ^ 2 = 1 → 0 ≤ oneShot p st U x ∧ oneShot p st U x ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @oneShot_bounds

/--
info: @random_bounds : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (st : Cryptix.CertiAkita.FoldExtract.Statement q) {S : Type} [inst_1 : Fintype S]
  (U : Strategy S (Cryptix.CertiAkita.Coins q) (Packet p)) (x : State S) (read : Bool),
  ‖x‖ ^ 2 = 1 → 0 ≤ randomReadout p st U x read ∧ randomReadout p st U x read ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @random_bounds

/--
info: @average_extraction_identity : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (st : Cryptix.CertiAkita.FoldExtract.Statement q) {S : Type} [inst_1 : Fintype S]
  (U : Strategy S (Cryptix.CertiAkita.Coins q) (Packet p)) (x : State S) (half third : Fin q),
  2 < q →
    half + half = 1 →
      third + third + third = 1 →
        (average p fun c => ‖U.coherent (wireTest p st) (List.ofFn (probes p c)) x‖ ^ 2) =
          ((average p fun c => opens p c st U x half) + ∑ f, average p fun c => missed p st half c U x f) +
            ↑(N p) * (randomReadout p st U x false - randomReadout p st U x true)
-/
#guard_msgs (whitespace := lax) in
#check @average_extraction_identity

/--
info: @wire_average_extraction : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (st : Cryptix.CertiAkita.FoldExtract.Statement q) {S : Type} [inst_1 : Fintype S]
  (U : Strategy S (Cryptix.CertiAkita.Coins q) (Packet p)) (x : State S) (half third : Fin q),
  ‖x‖ ^ 2 = 1 →
    2 < q →
      half + half = 1 →
        third + third + third = 1 →
          (1 - 4 * (↑(N p) + 1) * (1 - oneShot p st U x) - ↑(N p) * randomAdvantage p st U x -
              ∑ f, average p fun c => missed p st half c U x f) ≤
            average p fun c => opens p c st U x half
-/
#guard_msgs (whitespace := lax) in
#check @wire_average_extraction

/--
info: @Reference.readout_cost : ∀ {S : Type} [inst : Fintype S] (x : State S)
  (st : Cryptix.CertiAkita.FoldExtract.Statement 13)
  (U : Strategy S (Cryptix.CertiAkita.Coins 13) (Packet Reference.params)),
  ‖x‖ ^ 2 = 1 →
    (1 - 1824768 * (1 - oneShot Reference.params st U x) - 456191 * randomAdvantage Reference.params st U x -
        ∑ f, average Reference.params fun c => missed Reference.params st 7 c U x f) ≤
      average Reference.params fun c => opens Reference.params c st U x 7
-/
#guard_msgs (whitespace := lax) in
#check @Reference.readout_cost

/--
info: Reference.readout_honest : have st :=
  Cryptix.CertiAkita.FoldExtract.statement Reference.params Reference.source Reference.point 4;
have U := Strategy.deterministic (send Reference.params Reference.source Reference.point);
oneShot Reference.params st U initial = 1 ∧
  randomAdvantage Reference.params st U initial = 0 ∧
    (∀ (f : Fault), (average Reference.params fun c => missed Reference.params st 7 c U initial f) = 0) ∧
      (average Reference.params fun c => opens Reference.params c st U initial 7) = 1
-/
#guard_msgs (whitespace := lax) in
#check @Reference.readout_honest

/--
info: 'Cryptix.CertiAkita.Quantum.Strategy.acceptedBranch_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Strategy.acceptedBranch_mass

/--
info: 'Cryptix.CertiAkita.Quantum.Strategy.normalized_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Strategy.normalized_difference

/--
info: 'Cryptix.CertiAkita.Quantum.Strategy.tapeGap_readout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Strategy.tapeGap_readout

/--
info: 'Cryptix.CertiAkita.Quantum.Strategy.total_readout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Strategy.total_readout

/--
info: 'Cryptix.CertiAkita.Quantum.Strategy.oneReadout_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Strategy.oneReadout_bounds

/--
info: 'Cryptix.CertiAkita.Quantum.Strategy.oneReadout_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Strategy.oneReadout_difference

/--
info: 'Cryptix.CertiAkita.Quantum.Strategy.oneReadout_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Strategy.oneReadout_le

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.wire_extraction_game' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wire_extraction_game

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.wire_extraction_common_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wire_extraction_common_basis

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.wireAdvantage_common_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wireAdvantage_common_basis

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.tree_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tree_iff

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.alignment_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alignment_iff

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.charged_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms charged_unique

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.charged_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms charged_defect

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.incompatible_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms incompatible_eq

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.recorded_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recorded_partition

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.extraction_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms extraction_identity

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.wire_extraction_breakdown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wire_extraction_breakdown

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.honest_no_losses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms honest_no_losses

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.wireAdvantage_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wireAdvantage_bounds

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.uniform_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniform_probe

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.oneShot_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oneShot_bounds

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.random_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms random_bounds

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.average_extraction_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms average_extraction_identity

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.wire_average_extraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wire_average_extraction

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.Reference.readout_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Reference.readout_cost

/--
info: 'Cryptix.CertiAkita.Quantum.Transcript.Reference.readout_honest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Reference.readout_honest
