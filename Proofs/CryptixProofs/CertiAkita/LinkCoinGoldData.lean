import CryptixProofs.CertiAkita.LinkDigestRate

/-!
# The five Goldilocks draws for the link mixer

The 80 answers are ordered by component, then trial. Each component
uses the first canonical low 64-bit word in its 16 answers. Failure in
any one component prevents the array from being returned.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3 (Goldilocks)
open LinkDigest (toDigest)
open Fp128 (le)

abbrev GoldRow := Qrom.Chain.Row 79

def goldIndex (i : Fin 5) (k : Fin 16) : Fin 80 :=
  ⟨16*i.val+k.val,by omega⟩

def goldTrial (v : GoldRow) (i : Fin 5) (k : ℕ) : Option Goldilocks :=
  if h : k < 16 then Goldilocks.ofCanonical? (v (goldIndex i ⟨k,h⟩)).w0 else none

def gold (v : GoldRow) (i : Fin 5) : Option Goldilocks :=
  (List.range 16).findSome? (goldTrial v i)

def golds (v : GoldRow) : Option (Array Goldilocks) :=
  ((List.finRange 5).mapM (gold v)).map List.toArray

def MatchesGold (v : GoldRow) (seed : P3.Digest64) : Prop :=
  ∀ (i : Fin 5) (k : Fin 16), v (goldIndex i k) =
    toDigest (WideAir.hashParts "IX.Akita.LGold01" [seed.toBytes,le 4 i.val,le 4 k.val])

private theorem find_same (xs : List ℕ) (f g : ℕ → Option Goldilocks)
    (same : ∀ i ∈ xs, f i = g i) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp same
    rw [List.findSome?,List.findSome?,first,ih rest]

private theorem indices : (List.finRange 5).map Fin.val = List.range 5 := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    rw [List.getElem_map,List.getElem_finRange,List.getElem_range]
    rfl

attribute [local irreducible] WideAir.hashParts LinkWire.gold? List.findSome?

theorem gold_concrete (v : GoldRow) (seed : P3.Digest64) (j : Fin 5)
    (h : MatchesGold v seed) : gold v j = LinkWire.gold? seed j.val := by
  unfold gold LinkWire.gold?
  refine find_same _ _ _ ?_
  intro k live
  rw [goldTrial,dite_eq_left (List.mem_range.mp live),h]
  rfl

theorem golds_actual {v : GoldRow} {seed : P3.Digest64} (h : MatchesGold v seed) :
    golds v = ((List.range 5).mapM (LinkWire.gold? seed)).map List.toArray := by
  have same : gold v = LinkWire.gold? seed ∘ Fin.val := funext fun i => gold_concrete _ _ i h
  rw [golds,same,← List.mapM_map,indices]

private def goldAt (v : GoldRow) (i : ℕ) : Option Goldilocks :=
  if h : i < 5 then gold v ⟨i,h⟩ else none

theorem golds_eq_map (v : GoldRow) : golds v =
    ((List.range 5).mapM (fun i => if h : i < 5 then gold v ⟨i,h⟩ else none)).map
      List.toArray := by
  have same : gold v = goldAt v ∘ Fin.val := by
    funext i
    simp [goldAt]
  change golds v = ((List.range 5).mapM (goldAt v)).map List.toArray
  rw [golds,same,← List.mapM_map,indices]

private theorem reads {v : GoldRow} {g : Array Goldilocks} (h : golds v = some g) :
    LinkWire.Reads 5 (goldAt v) g := by
  rw [golds_eq_map] at h
  obtain ⟨xs,read,rfl⟩ := Option.map_eq_some_iff.mp h
  exact LinkWire.mapped read

theorem golds_size {v : GoldRow} {g : Array Goldilocks} (h : golds v = some g) :
    g.size = 5 := (reads h).size

theorem golds_at {v : GoldRow} {g : Array Goldilocks} (h : golds v = some g) (i : Fin 5) :
    gold v i = some (g[i.val]'(i.isLt.trans_eq (golds_size h).symm)) := by
  have get := (reads h).at_index i.val i.isLt
  rw [goldAt,dite_eq_left i.isLt] at get
  exact get

end Cryptix.CertiAkita.LinkCoin
