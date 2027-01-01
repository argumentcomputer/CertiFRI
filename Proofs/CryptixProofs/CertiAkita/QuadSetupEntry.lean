import CryptixProofs.CertiAkita.QuadSetupPrefix

/-!
# Scalar-by-scalar provenance of the setup

The selected candidate is identified both by its little-endian byte
window and by the number of canonical words strictly preceding it on
the page. The latter is its exact local output index.
-/

namespace Cryptix.CertiAkita.QuadSetup

open QuadField (p F)


private def scan {A : Type} (f : Nat → Option A) (n : Nat) :=
  (List.range n).filterMap f

private theorem source {A : Type} (f : Nat → Option A) (n k : Nat) (x : A) :
    (scan f n)[k]? = some x ↔
      ∃ j, j < n ∧ f j = some x ∧ (scan f j).length = k := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    cases last : f n with
    | none =>
      have stop : scan f (n+1) = scan f n := by
        rw [scan,List.range_succ,List.filterMap_append,List.filterMap_cons_none last]
        simp [scan]
      rw [stop,ih]
      constructor
      · rintro ⟨j,hj,hit,before⟩
        exact ⟨j,by omega,hit,before⟩
      · rintro ⟨j,hj,hit,before⟩
        by_cases eq : j = n
        · subst j
          rw [last] at hit
          contradiction
        exact ⟨j,by omega,hit,before⟩
    | some a =>
      have push : scan f (n+1) = scan f n ++ [a] := by
        rw [scan,List.range_succ,List.filterMap_append,List.filterMap_cons_some last]
        rfl
      rw [push]
      constructor
      · intro get
        by_cases old : k < (scan f n).length
        · rw [List.getElem?_append_left old] at get
          obtain ⟨j,hj,hit,before⟩ := ih.mp get
          exact ⟨j,by omega,hit,before⟩
        obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp get
        rw [List.length_append,List.length_cons,List.length_nil] at bound
        have rank : (scan f n).length = k := by omega
        rw [List.getElem?_append_right (Nat.le_of_eq rank),rank,Nat.sub_self] at get
        have same : a = x := Option.some.inj get
        exact ⟨n,Nat.lt_succ_self _,last.trans (congrArg some same),rank⟩
      · rintro ⟨j,hj,hit,before⟩
        by_cases old : j < n
        · have get := ih.mpr ⟨j,old,hit,before⟩
          obtain ⟨live,_⟩ := List.getElem?_eq_some_iff.mp get
          rw [List.getElem?_append_left live]
          exact get
        obtain rfl : j = n := by omega
        rw [List.getElem?_append_right (Nat.le_of_eq before),before,Nat.sub_self]
        exact last.symm.trans hit

def Entry (xof : Xof) (n k : Nat) (x : F) : Prop :=
  let i := k / pageSize
  let len := width n i
  let b := stream xof i len
  ∃ j, j < len+spare ∧
    b.extract (16*j) (16*j+16) = Fp128.le 16 x.val ∧
    ((List.range j).filterMap (candidate b)).length = k % pageSize

variable {xof : Xof} {n k : Nat} {out : Array F}

theorem entry_iff (hit : deriveWith? xof n = some out) (live : k < n) (x : F) :
    out[k]? = some x ↔ Entry xof n k x := by
  rw [deriveWith_get hit live,chunk,words,List.getElem?_take_of_lt (coordinate live).2]
  let bytes := stream xof (k / pageSize) (width n (k / pageSize))
  let count := width n (k / pageSize) + spare
  change (scan (candidate bytes) count)[k % pageSize]? = some x ↔ _
  rw [source]
  simp only [Entry,bytes,count,candidate_iff,scan]

theorem derive_entry (hit : deriveWith? xof n = some out) (live : k < n) :
    Entry xof n k (out[k]'(by rw [deriveWith_size hit]; exact live)) := by
  apply (entry_iff hit live _).mp
  exact Array.getElem?_eq_getElem _

theorem entry_unique (hit : deriveWith? xof n = some out) (live : k < n)
    {x y : F} (left : Entry xof n k x) (right : Entry xof n k y) : x = y :=
  Option.some.inj (((entry_iff hit live _).mpr left).symm.trans ((entry_iff hit live _).mpr right))

end Cryptix.CertiAkita.QuadSetup
