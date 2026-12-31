import CryptixProofs.CertiAkita.V7RowLog

/-!
# Stability of the physical Merkle row interpretation

An opening can be transferred back across an insertion by following
its root through the old node inputs. The new digest need only miss
the root and those inputs. No assumption excludes collisions between
old outputs, and the argument does not require that the root itself
already occur in the log.

The lookup graph also suffices to compare logs stored in different
orders. This permits canonical enumeration of a finite database.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RowLog

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Merkle
open Cryptix.CertiFRI.Oracle
open scoped Classical

/-- Digest inputs of a recorded node. Row hashes have no digest inputs. -/
def refs : Query → List Digest64
  | .rows _ => []
  | .node a b => [a,b]

theorem refs_length (q : Query) : (refs q).length ≤ 2 := by
  cases q <;> simp [refs]

def references (l : Log) := l.flatMap fun e => refs e.1

theorem references_cons (p : Query × Digest64) (l : Log) :
    references (p :: l) = refs p.1 ++ references l := rfl

theorem references_length (l : Log) : (references l).length ≤ 2 * l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons p l ih =>
    rw [references_cons,List.length_append,List.length_cons]
    have bound := refs_length p.1
    omega

variable {l l' : Log} {q x : Query} {d y root : Digest64}

theorem lookup_cons_eq (l : Log) (q : Query) (d : Digest64) :
    lookup ((q,d) :: l) q = some d :=
  List.dlookup_cons_eq (entries l) (FSQuery.other q) d

theorem lookup_cons_ne (ne : x ≠ q) :
    lookup ((q,d) :: l) x = lookup l x :=
  List.dlookup_cons_ne (entries l) (a := FSQuery.other x) (entry (q,d))
    (fun e => ne (FSQuery.other.inj e))

/-- Every lookup except one returning the newly inserted digest
is supported by the original log. -/
theorem lookup_pull (ne : y ≠ d) (hit : lookup ((q,d) :: l) x = some y) :
    lookup l x = some y := by
  by_cases same : x = q
  · subst x
    rw [lookup_cons_eq] at hit
    exact (ne (Option.some.inj hit).symm).elim
  rwa [lookup_cons_ne same] at hit

theorem lookup_keep (fresh : lookup l q = none) (hit : lookup l x = some y) :
    lookup ((q,d) :: l) x = some y := by
  have ne : x ≠ q := by
    rintro rfl
    rw [fresh] at hit
    contradiction
  rwa [lookup_cons_ne ne]

/-- A recorded node with an old output can only contain old references. -/
theorem old_node {a b : Digest64} (miss : d ∉ references l)
    (hit : lookup l (.node a b) = some y) : a ≠ d ∧ b ≠ d := by
  have avoid : d ∉ refs (.node a b) :=
    fun h => miss (List.mem_flatMap.mpr ⟨(.node a b,y),lookup_mem hit,h⟩)
  constructor
  · rintro rfl
    exact avoid (by simp [refs])
  · rintro rfl
    exact avoid (by simp [refs])

theorem opens_cons {dims : Array Dimensions} {index : ℕ} {rows : Array (Array Fp5Model)}
    (fresh : lookup l q = none) (ne : d ≠ root) (miss : d ∉ references l) :
    Opens (entries ((q,d) :: l)) root dims index rows ↔
      Opens (entries l) root dims index rows := by
  constructor
  · intro h
    refine Opens.transfer (P := fun z => z ≠ d)
      (fun x y nz hit => lookup_pull (q := q) (l := l) (x := x) (y := y) nz hit)
      ?_ (Ne.symm ne) h
    intro a b y nz hit
    exact old_node miss (lookup_pull (q := q) (x := .node a b) (y := y) nz hit)
  · intro h
    exact Opens.mono (fun x y hit => lookup_keep (d := d) (x := x) (y := y) fresh hit) h

theorem com_cons (fresh : lookup l q = none) (ne : d ≠ root) (miss : d ∉ references l) :
    com ((q,d) :: l) root = com l root := by
  funext dims
  exact committedRow_congr (l := entries ((q,d) :: l)) (l' := entries l)
    (root := root) (dims := dims) (fun _ _ => opens_cons fresh ne miss)

theorem com_cons_all (fresh : lookup l q = none) (ne : d ≠ root)
    (miss : d ∉ references ((q,d) :: l)) : com ((q,d) :: l) root = com l root := by
  rw [references_cons] at miss
  exact com_cons fresh ne (fun h => miss (List.mem_append_right _ h))

theorem com_congr (same : ∀ x, lookup l x = lookup l' x) : com l = com l' := by
  funext root dims
  exact committedRow_congr (l := entries l) (l' := entries l') (root := root) (dims := dims)
    (fun _ _ => opens_congr (l := entries l) (l' := entries l') same)

theorem lookup_graph (left : Distinct l) (right : Distinct l')
    (same : ∀ x y, (x,y) ∈ l ↔ (x,y) ∈ l') (x : Query) :
    lookup l x = lookup l' x := by
  cases h : lookup l x with
  | some y => exact (lookup_of_mem right ((same x y).mp (lookup_mem h))).symm
  | none =>
    cases h' : lookup l' x with
    | none => rfl
    | some y =>
      have old := lookup_of_mem left ((same x y).mpr (lookup_mem h'))
      rw [h] at old
      contradiction

theorem com_graph (left : Distinct l) (right : Distinct l')
    (same : ∀ x y, (x,y) ∈ l ↔ (x,y) ∈ l') : com l = com l' :=
  com_congr (lookup_graph left right same)

theorem distinct_cons (old : Distinct l) (fresh : lookup l q = none) :
    Distinct ((q,d) :: l) := by
  rw [Distinct,List.map_cons,List.nodup_cons]
  refine ⟨?_,old⟩
  intro mem
  obtain ⟨⟨x,y⟩,hit,eq⟩ := List.mem_map.mp mem
  change x = q at eq
  subst x
  have found := lookup_of_mem old hit
  rw [fresh] at found
  contradiction

theorem com_graph_cons (left : Distinct l) (right : Distinct l')
    (same : ∀ x y, (x,y) ∈ l' ↔ (x,y) ∈ ((q,d) :: l))
    (fresh : lookup l q = none) (ne : d ≠ root) (miss : d ∉ references l) :
    com l' root = com l root := by
  rw [com_graph right (distinct_cons (d := d) left fresh) same]
  exact com_cons fresh ne miss

end Cryptix.CertiAkita.V7.RowLog
