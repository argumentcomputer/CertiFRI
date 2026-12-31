import CryptixProofs.CertiAkita.BlindedMerkleBound

/-!
# Indexed Merkle privacy under post-disclosure quantum queries

These locks cover the indexed, fixed-opening tree game.
The concrete WHIR byte encoding requires a separate argument.
-/

open Cryptix.CertiAkita.BlindedHop.Merkle

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Merkle.Address : ℕ → Type → Type → Type :=
fun L Row Digest => Cryptix.CertiFRI.Zk.SaltedMerkleQuery L Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest
-/
#guard_msgs (whitespace := lax) in
#print Address

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Merkle.Hidden : {L : ℕ} → Finset (Fin L) → Type :=
fun {L} opened => Fin (Finset.univ \ opened).card
-/
#guard_msgs (whitespace := lax) in
#print Hidden

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Merkle.Shown : {L : ℕ} → Finset (Fin L) → Type :=
fun {L} opened => ↥opened
-/
#guard_msgs (whitespace := lax) in
#print Shown

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Merkle.Salts : {L : ℕ} → Finset (Fin L) → Type :=
fun {L} opened => Fin opened.card → Cryptix.CertiWHIR.WhirZk.Salt64
-/
#guard_msgs (whitespace := lax) in
#print Salts

/--
info: def Cryptix.CertiAkita.BlindedHop.Merkle.location : {L : ℕ} →
  {Row Digest : Type} →
    (opened : Finset (Fin L)) →
      (Fin L → Row) → Hidden opened → Cryptix.CertiWHIR.WhirZk.Salt64 → Address L Row Digest :=
fun {L} {Row Digest} opened rows i σ =>
  have j := ↑((Cryptix.CertiFRI.Zk.unopenedEquiv opened) i);
  Cryptix.CertiFRI.Zk.SaltedMerkleQuery.leaf j (rows j) σ
-/
#guard_msgs (whitespace := lax) in
#print location

/--
info: def Cryptix.CertiAkita.BlindedHop.Merkle.visible : {L : ℕ} →
  {Row Digest : Type} →
    (opened : Finset (Fin L)) → (Shown opened → Row) → Salts opened → Fin opened.card → Address L Row Digest :=
fun {L} {Row Digest} opened known salts j =>
  have i := (Cryptix.CertiFRI.Zk.openedEquiv opened) j;
  Cryptix.CertiFRI.Zk.SaltedMerkleQuery.leaf (↑i) (known i) (salts j)
-/
#guard_msgs (whitespace := lax) in
#print visible

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Merkle.Tree : {L : ℕ} → Finset (Fin L) → Type → Type → Type :=
fun {L} opened Row Digest => Cryptix.CertiFRI.Zk.SaltedMerkleView L Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BlindedHop.Merkle.Tree

/--
info: def Cryptix.CertiAkita.BlindedHop.Merkle.view : {L : ℕ} →
  {Row Digest : Type} →
    ℕ →
      (opened : Finset (Fin L)) →
        (Shown opened → Row) →
          Salts opened →
            (Address L Row Digest → Digest) →
              (Hidden opened → Digest) → Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest :=
fun {L} {Row Digest} depth opened known salts H d =>
  have shown := Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiFRI.Zk.queryFin (visible opened known salts));
  have leaves := List.ofFn (Cryptix.CertiFRI.Zk.combineLeafDigests opened shown d);
  { openedRows := known, openedSalts := fun i => salts ((Cryptix.CertiFRI.Zk.openedEquiv opened).symm i),
    layers := Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiFRI.Zk.buildMerkleLayers depth leaves) }
-/
#guard_msgs (whitespace := lax) in
#print view

/--
info: def Cryptix.CertiAkita.BlindedHop.Merkle.full : {L : ℕ} →
  {Row Digest : Type} →
    ℕ →
      (opened : Finset (Fin L)) →
        (Fin L → Row) →
          Salts opened →
            (Hidden opened → Cryptix.CertiWHIR.WhirZk.Salt64) →
              (Address L Row Digest → Digest) → Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest :=
fun {L} {Row Digest} depth opened rows salts σ H =>
  have d :=
    Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiFRI.Zk.queryFin fun i => location opened rows i (σ i));
  view depth opened (fun i => rows ↑i) salts H d
-/
#guard_msgs (whitespace := lax) in
#print full

/--
info: def Cryptix.CertiAkita.BlindedHop.Merkle.real.{u_1} : {L : ℕ} →
  {Row Digest : Type} →
    {W : Type u_1} →
      [inst : Fintype Row] →
        [inst_1 : Fintype Digest] →
          [inst_2 : Fintype W] →
            ℕ →
              (opened : Finset (Fin L)) →
                (Fin L → Row) →
                  (Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
                      Cryptix.CertiAkita.BlindedHop.Observer.Strategy (Address L Row Digest) W Digest) →
                    (Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
                        Cryptix.CertiAkita.BlindedHop.Observer.Aux (Address L Row Digest) W) →
                      (Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest → ℕ) → ℝ :=
fun {L} {Row Digest} {W} [Fintype Row] [Fintype Digest] [Fintype W] depth opened rows obs aux q =>
  Cryptix.CertiFRI.Oracle.Program.avg fun salts =>
    Cryptix.CertiFRI.Oracle.Program.avg fun σ =>
      Cryptix.CertiFRI.Oracle.Program.avg fun H =>
        have v := full depth opened rows salts σ H;
        Cryptix.CertiAkita.BlindedHop.Observer.accept (obs v) (aux v) (q v) H
-/
#guard_msgs (whitespace := lax) in
#print real

/--
info: def Cryptix.CertiAkita.BlindedHop.Merkle.ideal.{u_1} : {L : ℕ} →
  {Row Digest : Type} →
    {W : Type u_1} →
      [inst : Fintype Row] →
        [inst_1 : Fintype Digest] →
          [inst_2 : Fintype W] →
            ℕ →
              (opened : Finset (Fin L)) →
                (Shown opened → Row) →
                  (Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
                      Cryptix.CertiAkita.BlindedHop.Observer.Strategy (Address L Row Digest) W Digest) →
                    (Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
                        Cryptix.CertiAkita.BlindedHop.Observer.Aux (Address L Row Digest) W) →
                      (Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest → ℕ) → ℝ :=
fun {L} {Row Digest} {W} [Fintype Row] [Fintype Digest] [Fintype W] depth opened known obs aux q =>
  Cryptix.CertiFRI.Oracle.Program.avg fun salts =>
    Cryptix.CertiFRI.Oracle.Program.avg fun H =>
      Cryptix.CertiFRI.Oracle.Program.avg fun d =>
        have v := view depth opened known salts H d;
        Cryptix.CertiAkita.BlindedHop.Observer.accept (obs v) (aux v) (q v) H
-/
#guard_msgs (whitespace := lax) in
#print ideal

/--
info: @index_injective : ∀ {L : ℕ} {Row Digest : Type} (opened : Finset (Fin L)) (rows : Fin L → Row)
  (σ : Hidden opened → Cryptix.CertiWHIR.WhirZk.Salt64), Function.Injective fun i => location opened rows i (σ i)
-/
#guard_msgs (whitespace := lax) in
#check @index_injective

/--
info: @salt_injective : ∀ {L : ℕ} {Row Digest : Type} (opened : Finset (Fin L)) (rows : Fin L → Row) (i : Hidden opened),
  Function.Injective (location opened rows i)
-/
#guard_msgs (whitespace := lax) in
#check @salt_injective

/--
info: @separate : ∀ {L : ℕ} {Row Digest : Type} (opened : Finset (Fin L)) (rows : Fin L → Row) (known : Shown opened → Row)
  (salts : Salts opened) (i : Hidden opened) (σ : Cryptix.CertiWHIR.WhirZk.Salt64) (j : Fin opened.card),
  visible opened known salts j ≠ location opened rows i σ
-/
#guard_msgs (whitespace := lax) in
#check @separate

/--
info: @queryFin_run : ∀ {Digest X : Type} (H : X → Digest) {n : ℕ} (queries : Fin n → X),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiFRI.Zk.queryFin queries) = fun i => H (queries i)
-/
#guard_msgs (whitespace := lax) in
#check @queryFin_run

/--
info: @layers_same : ∀ {L : ℕ} {Row Digest : Type} (opened : Finset (Fin L)) (rows : Fin L → Row)
  (σ : Hidden opened → Cryptix.CertiWHIR.WhirZk.Salt64) (G H : Address L Row Digest → Digest),
  (∀ (x : Address L Row Digest), (∀ (i : Hidden opened), x ≠ location opened rows i (σ i)) → G x = H x) →
    ∀ (depth : ℕ) (leaves : List Digest),
      Cryptix.CertiFRI.Oracle.OracleComp.run G (Cryptix.CertiFRI.Zk.buildMerkleLayers depth leaves) =
        Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiFRI.Zk.buildMerkleLayers depth leaves)
-/
#guard_msgs (whitespace := lax) in
#check @layers_same

/--
info: @real_run : ∀ {L : ℕ} {Row Digest : Type} (depth : ℕ) (opened : Finset (Fin L)) (rows : Fin L → Row)
  (salts : Salts opened) (σ : Hidden opened → Cryptix.CertiWHIR.WhirZk.Salt64)
  (D :
    Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
      Cryptix.CertiFRI.Oracle.OracleComp
        (Cryptix.CertiFRI.Zk.SaltedMerkleAns L Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool)
  (H : Address L Row Digest → Digest),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiFRI.Zk.realSaltedMerkleComp depth rows opened salts σ D) =
    Cryptix.CertiFRI.Oracle.OracleComp.run H (D (full depth opened rows salts σ H))
-/
#guard_msgs (whitespace := lax) in
#check @real_run

/--
info: @full_eq : ∀ {L : ℕ} {Row Digest : Type} (depth : ℕ) (opened : Finset (Fin L)) (rows : Fin L → Row)
  (salts : Salts opened) (σ : Hidden opened → Cryptix.CertiWHIR.WhirZk.Salt64) (H : Address L Row Digest → Digest),
  full depth opened rows salts σ H =
    view depth opened (fun i => rows ↑i) salts H fun i => H (location opened rows i (σ i))
-/
#guard_msgs (whitespace := lax) in
#check @full_eq

/--
info: @view_same : ∀ {L : ℕ} {Row Digest : Type} (depth : ℕ) (opened : Finset (Fin L)) (rows : Fin L → Row)
  (known : Shown opened → Row) (salts : Salts opened) (σ : Hidden opened → Cryptix.CertiWHIR.WhirZk.Salt64)
  (G H : Address L Row Digest → Digest) (d : Hidden opened → Digest),
  (∀ (x : Address L Row Digest), (∀ (i : Hidden opened), x ≠ location opened rows i (σ i)) → G x = H x) →
    view depth opened known salts G d = view depth opened known salts H d
-/
#guard_msgs (whitespace := lax) in
#check @view_same

/--
info: @real_eq : ∀ {L : ℕ} {Row Digest : Type} {W : Type u_1} [inst : Fintype Row] [inst_1 : Fintype Digest]
  [inst_2 : Fintype W] (depth : ℕ) (opened : Finset (Fin L)) (rows : Fin L → Row)
  (obs :
    Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
      Cryptix.CertiAkita.BlindedHop.Observer.Strategy (Address L Row Digest) W Digest)
  (aux :
    Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
      Cryptix.CertiAkita.BlindedHop.Observer.Aux (Address L Row Digest) W)
  (q : Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest → ℕ),
  real depth opened rows obs aux q =
    Cryptix.CertiFRI.Oracle.Program.avg fun salts =>
      Cryptix.CertiAkita.BlindedHop.Salt.real64 (location opened rows) (view depth opened (fun i => rows ↑i) salts) obs
        aux q
-/
#guard_msgs (whitespace := lax) in
#check @real_eq

/--
info: @ideal_eq : ∀ {L : ℕ} {Row Digest : Type} {W : Type u_1} [inst : Fintype Row] [inst_1 : Fintype Digest]
  [inst_2 : Fintype W] (depth : ℕ) (opened : Finset (Fin L)) (known : Shown opened → Row)
  (obs :
    Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
      Cryptix.CertiAkita.BlindedHop.Observer.Strategy (Address L Row Digest) W Digest)
  (aux :
    Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
      Cryptix.CertiAkita.BlindedHop.Observer.Aux (Address L Row Digest) W)
  (q : Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest → ℕ),
  ideal depth opened known obs aux q =
    Cryptix.CertiFRI.Oracle.Program.avg fun salts =>
      Cryptix.CertiAkita.BlindedHop.Salt.ideal64 (view depth opened known salts) obs aux q
-/
#guard_msgs (whitespace := lax) in
#check @ideal_eq

/--
info: @hidden_leaves : ∀ {L : ℕ} {Row Digest : Type} {W : Type u_1} [inst : Fintype Row] [inst_1 : Fintype Digest]
  [inst_2 : Fintype W] (depth : ℕ) (opened : Finset (Fin L)) (rows : Fin L → Row)
  (obs :
    Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
      Cryptix.CertiAkita.BlindedHop.Observer.Strategy (Address L Row Digest) W Digest)
  (aux :
    Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
      Cryptix.CertiAkita.BlindedHop.Observer.Aux (Address L Row Digest) W)
  (q : Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest → ℕ) [Nonempty Digest],
  (Finset.univ \ opened).card ≤ 2 ^ 24 →
    (∀ (b : Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest), q b ≤ 2 ^ 64) →
      |real depth opened rows obs aux q - ideal depth opened (fun i => rows ↑i) obs aux q| ≤ 1 / 2 ^ 179
-/
#guard_msgs (whitespace := lax) in
#check @hidden_leaves

/--
info: @two_rows : ∀ {L : ℕ} {Row Digest : Type} {W : Type u_1} [inst : Fintype Row] [inst_1 : Fintype Digest]
  [inst_2 : Fintype W] (depth : ℕ) (opened : Finset (Fin L)) (rows : Fin L → Row)
  (obs :
    Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
      Cryptix.CertiAkita.BlindedHop.Observer.Strategy (Address L Row Digest) W Digest)
  (aux :
    Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
      Cryptix.CertiAkita.BlindedHop.Observer.Aux (Address L Row Digest) W)
  (q : Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest → ℕ) [Nonempty Digest] (other : Fin L → Row),
  (∀ i ∈ opened, rows i = other i) →
    (Finset.univ \ opened).card ≤ 2 ^ 24 →
      (∀ (b : Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest), q b ≤ 2 ^ 64) →
        |real depth opened rows obs aux q - real depth opened other obs aux q| ≤ 1 / 2 ^ 178
-/
#guard_msgs (whitespace := lax) in
#check @two_rows

/--
info: @m22 : ∀ {Row Digest : Type} {W : Type u_1} [inst : Fintype Row] [inst_1 : Fintype Digest] [inst_2 : Fintype W]
  [Nonempty Digest] (opened : Finset (Fin Cryptix.CertiAkita.BlindedHop.leaves))
  (rows : Fin Cryptix.CertiAkita.BlindedHop.leaves → Row)
  (obs :
    Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
      Cryptix.CertiAkita.BlindedHop.Observer.Strategy (Address Cryptix.CertiAkita.BlindedHop.leaves Row Digest) W
        Digest)
  (aux :
    Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest →
      Cryptix.CertiAkita.BlindedHop.Observer.Aux (Address Cryptix.CertiAkita.BlindedHop.leaves Row Digest) W)
  (q : Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest → ℕ),
  (∀ (b : Cryptix.CertiAkita.BlindedHop.Merkle.Tree opened Row Digest), q b ≤ 2 ^ 64) →
    have depth := Cryptix.CertiAkita.BlindedHop.cert.params.activeParams.roundLeaves 0;
    |real depth opened rows obs aux q - ideal depth opened (fun i => rows ↑i) obs aux q| ≤ 1 / 2 ^ 179
-/
#guard_msgs (whitespace := lax) in
#check @m22

/--
info: 'Cryptix.CertiAkita.BlindedHop.Merkle.index_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms index_injective

/--
info: 'Cryptix.CertiAkita.BlindedHop.Merkle.salt_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms salt_injective

/--
info: 'Cryptix.CertiAkita.BlindedHop.Merkle.separate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms separate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Merkle.queryFin_run' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms queryFin_run

/--
info: 'Cryptix.CertiAkita.BlindedHop.Merkle.layers_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms layers_same

/--
info: 'Cryptix.CertiAkita.BlindedHop.Merkle.real_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms real_run

/--
info: 'Cryptix.CertiAkita.BlindedHop.Merkle.full_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms full_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Merkle.view_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms view_same

/--
info: 'Cryptix.CertiAkita.BlindedHop.Merkle.real_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms real_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Merkle.ideal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ideal_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Merkle.hidden_leaves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hidden_leaves

/--
info: 'Cryptix.CertiAkita.BlindedHop.Merkle.two_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_rows

/--
info: 'Cryptix.CertiAkita.BlindedHop.Merkle.m22' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms m22
