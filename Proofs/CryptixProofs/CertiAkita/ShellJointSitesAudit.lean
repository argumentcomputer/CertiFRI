import CryptixProofs.CertiAkita.ShellJointSites

/-!
# Finite parent choice audit

Check the single-row correspondence, explicit parent restriction,
finite choice bound, two-parent instance and cost per guessed site.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.Shallow
open Cryptix.CertiAkita.Shallow.ShellJoint
open Cryptix.CertiAkita.Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)

/--
info: structure Cryptix.CertiAkita.Shallow.ShellJoint.Family (p : Plan) (B W : Type) [Fintype W] : Type
number of parameters: 4
fields:
  Cryptix.CertiAkita.Shallow.ShellJoint.Family.rows : (v : Site p) → ShellTicket.Rows (atSite p v)
  Cryptix.CertiAkita.Shallow.ShellJoint.Family.limits : Site p → ℕ
  Cryptix.CertiAkita.Shallow.ShellJoint.Family.parent : B → Site p
  Cryptix.CertiAkita.Shallow.ShellJoint.Family.extra : B → ScalarProgram p Bool
  Cryptix.CertiAkita.Shallow.ShellJoint.Family.response : (v : Site p) → B → (self.rows v).Value
  Cryptix.CertiAkita.Shallow.ShellJoint.Family.packet : W → B
  Cryptix.CertiAkita.Shallow.ShellJoint.Family.prover : Qrom.Prover (Lane p) Digest64 W
  Cryptix.CertiAkita.Shallow.ShellJoint.Family.Q : ℕ
  Cryptix.CertiAkita.Shallow.ShellJoint.Family.Nv : ℕ
  Cryptix.CertiAkita.Shallow.ShellJoint.Family.restore : Bool
constructor:
  Cryptix.CertiAkita.Shallow.ShellJoint.Family.mk {p : Plan} {B W : Type} [Fintype W]
    (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) (limits : Site p → ℕ) (parent : B → Site p)
    (extra : B → ScalarProgram p Bool) (response : (v : Site p) → B → (rows v).Value) (packet : W → B)
    (prover : Qrom.Prover (Lane p) Digest64 W) (Q Nv : ℕ) (restore : Bool) : Family p B W
-/
#guard_msgs (whitespace := lax) in
#print ShellJoint.Family

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Family.indexed : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → Machine p B W :=
fun {p} {B W} [Fintype W] F =>
  { rows := F.rows, limits := F.limits, choose := fun i b => (F.parent b, i), extra := F.extra,
    value := fun x => F.response x.1, packet := F.packet, prover := F.prover, Q := F.Q, Nv := F.Nv,
    restore := F.restore }
-/
#guard_msgs (whitespace := lax) in
#print Family.indexed

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Family.ordinary : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → B → ScalarProgram p Bool :=
fun {p} {B W} [Fintype W] F =>
  ShellCost.rowCheck p F.rows F.limits (fun b => (F.parent b, 0)) F.extra fun x => F.response x.1
-/
#guard_msgs (whitespace := lax) in
#print Family.ordinary

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Family.accepts : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → W → ShellTicket.Table p → Prop :=
fun {p} {B W} [Fintype W] F w H => ShellCost.predicate F.ordinary (F.packet w) (ShellTicket.keys p H)
-/
#guard_msgs (whitespace := lax) in
#print Family.accepts

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Family.success : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → ℝ :=
fun {p} {B W} [Fintype W] F => Qrom.probability F.prover Qrom.xor F.Q F.accepts
-/
#guard_msgs (whitespace := lax) in
#print Family.success

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Family.valid : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → Site p → W → ShellTicket.Table p → Prop :=
fun {p} {B W} [Fintype W] F v w H =>
  let s := F.rows v;
  ShellCost.predicate F.extra (F.packet w) (ShellTicket.keys p H) ∧
    Bind.boundedCheck (atSite p v) s.h (F.limits v) s.A s.images (ShellTicket.window p (ShellTicket.keys p H) v ⋯)
        (F.response v (F.packet w)) =
      true
-/
#guard_msgs (whitespace := lax) in
#print Family.valid

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Family.Eligible : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → Finset (Site p) → Prop :=
fun {p} {B W} [Fintype W] F S => ∀ (b : B) (G : ShellTicket.Oracle p), ShellCost.predicate F.extra b G → F.parent b ∈ S
-/
#guard_msgs (whitespace := lax) in
#print Family.Eligible

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Family.restrict : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → Finset (Site p) → Family p B W :=
fun {p} {B W} [Fintype W] F S =>
  { rows := F.rows, limits := F.limits, parent := F.parent,
    extra := fun b => if F.parent b ∈ S then F.extra b else Cryptix.CertiFRI.Oracle.OracleComp.pure false,
    response := F.response, packet := F.packet, prover := F.prover, Q := F.Q, Nv := F.Nv, restore := F.restore }
-/
#guard_msgs (whitespace := lax) in
#print Family.restrict

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Family.matched : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Family p B W → Finset (Site p) → ℝ :=
fun {p} {B W} [Fintype W] F S => Cryptix.CertiFRI.Oracle.Program.avg fun j => F.indexed.evidence ↑j
-/
#guard_msgs (whitespace := lax) in
#print Family.matched

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Family.outputs : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (F : Family p B W) → (S : Finset (Site p)) → ((j : ↥S) → ShellJoint.Layout (F.rows ↑j)) → ℕ → ℝ :=
fun {p} {B W} [Fintype W] F S L R =>
  Cryptix.CertiFRI.Oracle.Program.avg fun j =>
    F.indexed.sourceMass (↑j) (L j) R + F.indexed.badMass (↑j) (L j) R + F.indexed.witnessMass (↑j) (L j) R
-/
#guard_msgs (whitespace := lax) in
#print Family.outputs

/--
info: @Family.ordinary_iff : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (w : W)
  (H : ShellTicket.Table p),
  F.accepts w H ↔ 0 < (F.rows (F.parent (F.packet w))).m ∧ F.valid (F.parent (F.packet w)) w H
-/
#guard_msgs (whitespace := lax) in
#check @Family.ordinary_iff

/--
info: @Family.selected : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (v : Site p),
  0 < (F.rows v).m →
    ∀ (w : W) (H : ShellTicket.Table p), F.indexed.event v w H ↔ F.parent (F.packet w) = v ∧ F.accepts w H
-/
#guard_msgs (whitespace := lax) in
#check @Family.selected

/--
info: @Family.restricted_eligible : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p)),
  (F.restrict S).Eligible S
-/
#guard_msgs (whitespace := lax) in
#check @Family.restricted_eligible

/--
info: @Family.restrict_iff : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p)) (w : W)
  (H : ShellTicket.Table p), (F.restrict S).accepts w H ↔ F.parent (F.packet w) ∈ S ∧ F.accepts w H
-/
#guard_msgs (whitespace := lax) in
#check @Family.restrict_iff

/--
info: @Family.indexed_cost : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) {n k : ℕ},
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (F.extra b) n) →
    (∀ (v : Site p), (F.rows v).m ≤ k) → n + k ≤ F.Nv → F.indexed.Budget
-/
#guard_msgs (whitespace := lax) in
#check @Family.indexed_cost

/--
info: @Family.restricted_cost : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p))
  {n k : ℕ},
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (F.extra b) n) →
    (∀ (v : Site p), (F.rows v).m ≤ k) → n + k ≤ F.Nv → (F.restrict S).indexed.Budget
-/
#guard_msgs (whitespace := lax) in
#check @Family.restricted_cost

/--
info: @Family.eligible_lane : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) {S : Finset (Site p)},
  F.Eligible S →
    ∀ (i : Fin (2 ^ 64)) (H : ShellTicket.Table p) (x : Lane p),
      (∃ d b, ShellTicket.pass p (F.indexed.choose i) (ShellCost.predicate (F.indexed.test i)) H x d b) →
        x.1 ∈ S ∧ x.2 = i
-/
#guard_msgs (whitespace := lax) in
#check @Family.eligible_lane

/--
info: @Family.partition : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p)),
  F.Eligible S → (∀ v ∈ S, 0 < (F.rows v).m) → F.success = ∑ j, F.indexed.acceptance ↑j
-/
#guard_msgs (whitespace := lax) in
#check @Family.partition

/--
info: @Family.restricted_partition : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p)),
  (∀ v ∈ S, 0 < (F.rows v).m) → (F.restrict S).success = ∑ j, (F.restrict S).indexed.acceptance ↑j
-/
#guard_msgs (whitespace := lax) in
#check @Family.restricted_partition

/--
info: @Family.two : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (v w : Site p),
  v ≠ w →
    0 < (F.rows v).m →
      0 < (F.rows w).m →
        have M := (F.restrict {v, w}).indexed;
        (F.restrict {v, w}).success = M.acceptance v + M.acceptance w
-/
#guard_msgs (whitespace := lax) in
#check @Family.two

/--
info: @Family.outputs_bound : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p))
  (L : (j : ↥S) → ShellJoint.Layout (F.rows ↑j)) (R : ℕ),
  S.Nonempty → F.indexed.Budget → 0 ≤ F.outputs S L R ∧ F.outputs S L R ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Family.outputs_bound

/--
info: @Family.finite : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p))
  (L : (j : ↥S) → ShellJoint.Layout (F.rows ↑j)) (R : ℕ) {k : ℕ},
  F.indexed.Budget →
    F.Eligible S →
      S.Nonempty →
        (∀ v ∈ S, 0 < (F.rows v).m) →
          (∀ v ∈ S, (F.rows v).m ≤ k) →
            ∀ {η g : ℝ},
              0 < η →
                0 ≤ g →
                  g ≤ 1 →
                    2 * ↑k ≤ ↑R * g ^ 3 →
                      F.success ≤
                        ↑S.card *
                          (↑k * (ShellTicket.factor F.Q * (ShellTicket.rate + g + η)) + F.matched S / η ^ 2 +
                            2 * F.outputs S L R)
-/
#guard_msgs (whitespace := lax) in
#check @Family.finite

/--
info: @Family.two_bound : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (R : ℕ) {k : ℕ} (v w : Site p),
  v ≠ w →
    ∀ (layouts : (j : ↥{v, w}) → ShellJoint.Layout (F.rows ↑j)),
      (F.restrict {v, w}).indexed.Budget →
        0 < (F.rows v).m →
          0 < (F.rows w).m →
            max (F.rows v).m (F.rows w).m ≤ k →
              ∀ {η g : ℝ},
                0 < η →
                  0 ≤ g →
                    g ≤ 1 →
                      2 * ↑k ≤ ↑R * g ^ 3 →
                        let G := F.restrict {v, w};
                        G.success ≤
                          2 *
                            (↑k * (ShellTicket.factor F.Q * (ShellTicket.rate + g + η)) + G.matched {v, w} / η ^ 2 +
                              2 * G.outputs {v, w} layouts R)
-/
#guard_msgs (whitespace := lax) in
#check @Family.two_bound

/--
info: @Family.cost_per_guess : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (F : Family p B W) (S : Finset (Site p))
  (L : (j : ↥S) → ShellJoint.Layout (F.rows ↑j)) (R : ℕ) {k : ℕ},
  (∀ v ∈ S, (F.rows v).m ≤ k) →
    ∀ (j : ↥S) (H : ShellTicket.Table p) (a : F.indexed.Log ↑j) (logs : Fin R → F.indexed.Log ↑j),
      ∑ q, ∑ i, F.indexed.trialCalls (↑j) i (logs q i) +
          (OracleReplay.trace (ShellTicket.keys p H) (F.indexed.process (↑j) (L j) a)).length ≤
        R * (k * ((if F.restore = true then 4 else 3) * (F.Q + F.Nv))) + k
-/
#guard_msgs (whitespace := lax) in
#check @Family.cost_per_guess

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.ordinary_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.ordinary_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.selected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.selected

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.restricted_eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.restricted_eligible

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.restrict_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.restrict_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.indexed_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.indexed_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.restricted_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.restricted_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.eligible_lane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.eligible_lane

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.partition

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.restricted_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.restricted_partition

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.two

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.outputs_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.outputs_bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.finite

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.two_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.two_bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Family.cost_per_guess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.cost_per_guess
