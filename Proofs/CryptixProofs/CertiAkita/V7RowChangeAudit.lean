import CryptixProofs.CertiAkita.V7RowChange

/-! Recorded Merkle graph under fresh insertions and reordering. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.RowLog.refs : Cryptix.CertiAkita.V7.RowLog.Query → List Cryptix.CertiFRI.P3.Digest64 :=
fun x =>
  match x with
  | Cryptix.CertiFRI.Oracle.HashQuery.rows xs => []
  | Cryptix.CertiFRI.Oracle.HashQuery.node a b => [a, b]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.refs

/--
info: def Cryptix.CertiAkita.V7.RowLog.references : Cryptix.CertiAkita.V7.RowLog.Log → List Cryptix.CertiFRI.P3.Digest64 :=
fun l => List.flatMap (fun e => Cryptix.CertiAkita.V7.RowLog.refs e.1) l
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.RowLog.references

/--
info: Cryptix.CertiAkita.V7.RowLog.refs_length : ∀ (q : Cryptix.CertiAkita.V7.RowLog.Query),
  (Cryptix.CertiAkita.V7.RowLog.refs q).length ≤ 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.refs_length

/--
info: Cryptix.CertiAkita.V7.RowLog.references_cons : ∀ (p : Cryptix.CertiAkita.V7.RowLog.Query × Cryptix.CertiFRI.P3.Digest64)
  (l : Cryptix.CertiAkita.V7.RowLog.Log),
  Cryptix.CertiAkita.V7.RowLog.references (p :: l) =
    Cryptix.CertiAkita.V7.RowLog.refs p.1 ++ Cryptix.CertiAkita.V7.RowLog.references l
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.references_cons

/--
info: Cryptix.CertiAkita.V7.RowLog.references_length : ∀ (l : Cryptix.CertiAkita.V7.RowLog.Log),
  (Cryptix.CertiAkita.V7.RowLog.references l).length ≤ 2 * List.length l
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.references_length

/--
info: Cryptix.CertiAkita.V7.RowLog.lookup_cons_eq : ∀ (l : Cryptix.CertiAkita.V7.RowLog.Log)
  (q : Cryptix.CertiAkita.V7.RowLog.Query) (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.RowLog.lookup ((q, d) :: l) q = some d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.lookup_cons_eq

/--
info: @Cryptix.CertiAkita.V7.RowLog.lookup_cons_ne : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log}
  {q x : Cryptix.CertiAkita.V7.RowLog.Query} {d : Cryptix.CertiFRI.P3.Digest64},
  x ≠ q → Cryptix.CertiAkita.V7.RowLog.lookup ((q, d) :: l) x = Cryptix.CertiAkita.V7.RowLog.lookup l x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.lookup_cons_ne

/--
info: @Cryptix.CertiAkita.V7.RowLog.lookup_pull : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log}
  {q x : Cryptix.CertiAkita.V7.RowLog.Query} {d y : Cryptix.CertiFRI.P3.Digest64},
  y ≠ d →
    Cryptix.CertiAkita.V7.RowLog.lookup ((q, d) :: l) x = some y → Cryptix.CertiAkita.V7.RowLog.lookup l x = some y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.lookup_pull

/--
info: @Cryptix.CertiAkita.V7.RowLog.lookup_keep : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log}
  {q x : Cryptix.CertiAkita.V7.RowLog.Query} {d y : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.RowLog.lookup l q = none →
    Cryptix.CertiAkita.V7.RowLog.lookup l x = some y → Cryptix.CertiAkita.V7.RowLog.lookup ((q, d) :: l) x = some y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.lookup_keep

/--
info: @Cryptix.CertiAkita.V7.RowLog.old_node : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log}
  {d y a b : Cryptix.CertiFRI.P3.Digest64},
  d ∉ Cryptix.CertiAkita.V7.RowLog.references l →
    Cryptix.CertiAkita.V7.RowLog.lookup l (Cryptix.CertiFRI.Oracle.HashQuery.node a b) = some y → a ≠ d ∧ b ≠ d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.old_node

/--
info: @Cryptix.CertiAkita.V7.RowLog.opens_cons : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log}
  {q : Cryptix.CertiAkita.V7.RowLog.Query} {d root : Cryptix.CertiFRI.P3.Digest64}
  {dims : Array Cryptix.CertiFRI.Dimensions} {index : ℕ} {rows : Array (Array Cryptix.CertiFRI.P3.Fp5Model)},
  Cryptix.CertiAkita.V7.RowLog.lookup l q = none →
    d ≠ root →
      d ∉ Cryptix.CertiAkita.V7.RowLog.references l →
        (Cryptix.CertiFRI.Oracle.Opens (Cryptix.CertiAkita.V7.RowLog.entries ((q, d) :: l)) root dims index rows ↔
          Cryptix.CertiFRI.Oracle.Opens (Cryptix.CertiAkita.V7.RowLog.entries l) root dims index rows)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.opens_cons

/--
info: @Cryptix.CertiAkita.V7.RowLog.com_cons : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log}
  {q : Cryptix.CertiAkita.V7.RowLog.Query} {d root : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.RowLog.lookup l q = none →
    d ≠ root →
      d ∉ Cryptix.CertiAkita.V7.RowLog.references l →
        Cryptix.CertiAkita.V7.RowLog.com ((q, d) :: l) root = Cryptix.CertiAkita.V7.RowLog.com l root
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.com_cons

/--
info: @Cryptix.CertiAkita.V7.RowLog.com_cons_all : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log}
  {q : Cryptix.CertiAkita.V7.RowLog.Query} {d root : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.RowLog.lookup l q = none →
    d ≠ root →
      d ∉ Cryptix.CertiAkita.V7.RowLog.references ((q, d) :: l) →
        Cryptix.CertiAkita.V7.RowLog.com ((q, d) :: l) root = Cryptix.CertiAkita.V7.RowLog.com l root
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.com_cons_all

/--
info: @Cryptix.CertiAkita.V7.RowLog.com_congr : ∀ {l l' : Cryptix.CertiAkita.V7.RowLog.Log},
  (∀ (x : Cryptix.CertiAkita.V7.RowLog.Query),
      Cryptix.CertiAkita.V7.RowLog.lookup l x = Cryptix.CertiAkita.V7.RowLog.lookup l' x) →
    Cryptix.CertiAkita.V7.RowLog.com l = Cryptix.CertiAkita.V7.RowLog.com l'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.com_congr

/--
info: @Cryptix.CertiAkita.V7.RowLog.lookup_graph : ∀ {l l' : Cryptix.CertiAkita.V7.RowLog.Log},
  Cryptix.CertiAkita.V7.RowLog.Distinct l →
    Cryptix.CertiAkita.V7.RowLog.Distinct l' →
      (∀ (x : Cryptix.CertiAkita.V7.RowLog.Query) (y : Cryptix.CertiFRI.P3.Digest64), (x, y) ∈ l ↔ (x, y) ∈ l') →
        ∀ (x : Cryptix.CertiAkita.V7.RowLog.Query),
          Cryptix.CertiAkita.V7.RowLog.lookup l x = Cryptix.CertiAkita.V7.RowLog.lookup l' x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.lookup_graph

/--
info: @Cryptix.CertiAkita.V7.RowLog.com_graph : ∀ {l l' : Cryptix.CertiAkita.V7.RowLog.Log},
  Cryptix.CertiAkita.V7.RowLog.Distinct l →
    Cryptix.CertiAkita.V7.RowLog.Distinct l' →
      (∀ (x : Cryptix.CertiAkita.V7.RowLog.Query) (y : Cryptix.CertiFRI.P3.Digest64), (x, y) ∈ l ↔ (x, y) ∈ l') →
        Cryptix.CertiAkita.V7.RowLog.com l = Cryptix.CertiAkita.V7.RowLog.com l'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.com_graph

/--
info: @Cryptix.CertiAkita.V7.RowLog.distinct_cons : ∀ {l : Cryptix.CertiAkita.V7.RowLog.Log}
  {q : Cryptix.CertiAkita.V7.RowLog.Query} {d : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.RowLog.Distinct l →
    Cryptix.CertiAkita.V7.RowLog.lookup l q = none → Cryptix.CertiAkita.V7.RowLog.Distinct ((q, d) :: l)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.distinct_cons

/--
info: @Cryptix.CertiAkita.V7.RowLog.com_graph_cons : ∀ {l l' : Cryptix.CertiAkita.V7.RowLog.Log}
  {q : Cryptix.CertiAkita.V7.RowLog.Query} {d root : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.RowLog.Distinct l →
    Cryptix.CertiAkita.V7.RowLog.Distinct l' →
      (∀ (x : Cryptix.CertiAkita.V7.RowLog.Query) (y : Cryptix.CertiFRI.P3.Digest64),
          (x, y) ∈ l' ↔ (x, y) ∈ (q, d) :: l) →
        Cryptix.CertiAkita.V7.RowLog.lookup l q = none →
          d ≠ root →
            d ∉ Cryptix.CertiAkita.V7.RowLog.references l →
              Cryptix.CertiAkita.V7.RowLog.com l' root = Cryptix.CertiAkita.V7.RowLog.com l root
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.RowLog.com_graph_cons

/--
info: 'Cryptix.CertiAkita.V7.RowLog.refs_length' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.refs_length

/--
info: 'Cryptix.CertiAkita.V7.RowLog.references_cons' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.references_cons

/--
info: 'Cryptix.CertiAkita.V7.RowLog.references_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.references_length

/--
info: 'Cryptix.CertiAkita.V7.RowLog.lookup_cons_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.lookup_cons_eq

/--
info: 'Cryptix.CertiAkita.V7.RowLog.lookup_cons_ne' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.lookup_cons_ne

/--
info: 'Cryptix.CertiAkita.V7.RowLog.lookup_pull' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.lookup_pull

/--
info: 'Cryptix.CertiAkita.V7.RowLog.lookup_keep' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.lookup_keep

/--
info: 'Cryptix.CertiAkita.V7.RowLog.old_node' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.old_node

/--
info: 'Cryptix.CertiAkita.V7.RowLog.opens_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.opens_cons

/--
info: 'Cryptix.CertiAkita.V7.RowLog.com_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.com_cons

/--
info: 'Cryptix.CertiAkita.V7.RowLog.com_cons_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.com_cons_all

/--
info: 'Cryptix.CertiAkita.V7.RowLog.com_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.com_congr

/--
info: 'Cryptix.CertiAkita.V7.RowLog.lookup_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.lookup_graph

/--
info: 'Cryptix.CertiAkita.V7.RowLog.com_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.com_graph

/--
info: 'Cryptix.CertiAkita.V7.RowLog.distinct_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.distinct_cons

/--
info: 'Cryptix.CertiAkita.V7.RowLog.com_graph_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.RowLog.com_graph_cons
