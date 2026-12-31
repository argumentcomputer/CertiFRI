import CryptixProofs.CertiAkita.WeightedRecorderLinkFinal

/-!
# Stability of the two weighted setup predicates

In addition to the generic WHIR references, remember up to five digest
references per key. A fresh output outside these references cannot
change the weighted root, its extracted columns, the four extra-mask
observations or the path from the second flush to the first.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom

def firstRefs (b : ByteArray) : List Digest64 :=
  match Pending.read b with
  | none => []
  | some p => [p.root,p.mask,p.coord,p.dots,p.value]

def secondRefs (st : Digest64) (b : ByteArray) : List Digest64 :=
  st :: match decodeDigest64Pair b with
  | none => []
  | some (u,v) => [u,v]

def links (x : WhirQromX) : Finset Digest64 :=
  List.toFinset <| match absorbKeyInfoOfOpt (some x) with
    | none => []
    | some (r,s,b) => if r = 1 then firstRefs b else if r = 2 then secondRefs s b else []

theorem links_card (x : WhirQromX) : (links x).card ≤ 5 := by
  unfold links
  refine (List.toFinset_card_le _).trans ?_
  cases absorbKeyInfoOfOpt (some x) with
  | none => decide
  | some i =>
    obtain ⟨r,s,b⟩ := i
    dsimp only
    split
    · unfold firstRefs
      cases Pending.read b <;> simp
    split
    · unfold secondRefs
      cases decodeDigest64Pair b <;> simp
    · decide

def touched (D : Table) : Finset Digest64 :=
  dbTouchedDigests D ∪ (Finset.univ.filter fun x => (D x).isSome).biUnion links

theorem touched_card (D : Table) : (touched D).card ≤ 9 * dbSize D := by
  have more : ((Finset.univ.filter fun x => (D x).isSome).biUnion links).card ≤ 5 * dbSize D := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun x _ => links_card x).trans ?_)
    rw [Finset.sum_const,smul_eq_mul,mul_comm]
    exact le_rfl
  exact (Finset.card_union_le ..).trans
    ((Nat.add_le_add (dbTouchedDigests_card_le D) more).trans (by rw [←Nat.add_mul]))

variable {D : Table} {x : WhirQromX} {u : WhirQromY} {d : Digest64}

theorem fresh_link (fresh : d ∉ touched D) (existsKey : (D x).isSome) :
    d ∉ links x := fun mem =>
  fresh (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,existsKey⟩,mem⟩))

theorem fresh_old (fresh : d ∉ touched D) : d ∉ dbTouchedDigests D :=
  fun mem => fresh (Finset.mem_union_left _ mem)

private theorem first_fresh {s prev : Digest64} {b : ByteArray} {y : WhirQromY}
    (fresh : d ∉ touched D) (old : dbAbsorbInfo D s = some (1,prev,b,y)) :
    d ∉ firstRefs b := by
  unfold dbAbsorbInfo at old
  obtain ⟨k,_,old⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨⟨r,st,v⟩,key,old⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨ans,ka,eq⟩ := Option.map_eq_some_iff.mp old
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  have remote := fresh_link (x := k) fresh (by rw [ka]; rfl)
  simpa only [links,key,ite_true,List.mem_toFinset] using remote

variable (scope : Scope) (nc : ¬DbHasCollision whirObs D)
  (absent : D x = none) (fresh : u 0 ∉ touched D)
include nc absent fresh

private theorem instance_same (root : Digest64) (different : u 0 ≠ root)
    (point targets : Array EF) (em : ExtraMaskOpening) (mask : EF) :
    fromDb (Function.update D x (some u)) root point targets em mask =
      fromDb D root point targets em mask := by
  have cols : dbExtractZkCols (Function.update D x (some u)) cert.params root =
      dbExtractZkCols D cert.params root := by
    funext c
    exact dbExtractBaseCol_update_of_ne_root nc absent (fresh_old fresh) different _ _ _ _ _
  unfold fromDb
  rw [cols,dbExtractZkMaskCol_update_of_ne_root nc absent (fresh_old fresh) different]

attribute [local irreducible] dbExtractZkCols dbExtractZkMaskCol dbPreimageExt5
  dbPreimageRes dbAbsorbInfo scanFive fromDb

omit nc absent fresh in
private theorem no_step {A B : Type} (f g : A → Option B) :
    (none >>= f) = (none >>= g) := by
  exact (show (none >>= f) = none from rfl).trans (show none = (none >>= g) from rfl)

omit nc absent fresh in
private theorem some_do {A B : Type} (a : A) (f : A → Option B) : (some a >>= f) = f a := rfl

omit nc absent fresh in
private theorem same_step {A B : Type} {a b : Option A} {f g : A → Option B}
    (eq : a = b) (next : ∀ x, f x = g x) : (a >>= f) = (b >>= g) := by rw [eq,funext next]

theorem first_stable (st : Digest64) (b : ByteArray) (avoid : u 0 ∉ firstRefs b) :
    readFirst scope (Function.update D x (some u)) st b = readFirst scope D st b := by
  unfold readFirst
  cases h : Pending.read b with
  | none => exact no_step ..
  | some p =>
    simp only [firstRefs,h,List.mem_cons,List.not_mem_nil,or_false,not_or] at avoid
    obtain ⟨r,m,c,d,v⟩ := avoid
    rw [some_do,some_do]
    refine same_step (dbPreimageExt5_update_of_ne nc absent m) fun mask => ?_
    refine same_step (dbPreimageExt5_update_of_ne nc absent c) fun coord => ?_
    refine same_step (dbPreimageRes_update_of_ne nc absent d) fun dots => ?_
    refine same_step (dbPreimageExt5_update_of_ne nc absent v) fun value => ?_
    exact congrArg some (instance_same nc absent fresh p.root r (scope st).point
      (scope st).targets ⟨coord,(scope st).weights,dots,value⟩ mask)

theorem second_stable (st : Digest64) (b : ByteArray) (avoid : u 0 ∉ secondRefs st b) :
    readSecond scope (Function.update D x (some u)) st b = readSecond scope D st b := by
  simp only [secondRefs,List.mem_cons,not_or] at avoid
  unfold readSecond
  rw [dbAbsorbInfo_update_of_ne nc absent avoid.1]
  cases h : dbAbsorbInfo D st with
  | none => exact no_step ..
  | some info =>
    obtain ⟨r,s,v,y⟩ := info
    rw [some_do,some_do]
    dsimp only
    by_cases hr : r = 1
    · subst r
      rw [ite_eq_right (by decide : ¬ ((1:UInt64) != 1) = true),
        ite_eq_right (by decide : ¬ ((1:UInt64) != 1) = true)]
      refine same_step (first_stable scope nc absent fresh s v (first_fresh fresh h))
        fun active => ?_
      refine same_step rfl ?_
      rintro ⟨n,rho,gamma,beta,z,u'⟩
      cases dec : decodeDigest64Pair b with
      | none => exact no_step ..
      | some pair =>
        obtain ⟨a,b'⟩ := pair
        have both := avoid.2
        simp only [dec,List.mem_cons,List.not_mem_nil,or_false,not_or] at both
        rw [some_do,some_do]
        refine same_step (dbPreimageExt5_update_of_ne nc absent both.1) fun _ => ?_
        refine same_step (dbPreimageExt5_update_of_ne nc absent both.2) fun _ => ?_
        rfl
    · have bad : (r != 1) = true := bne_iff_ne.mpr hr
      rw [ite_eq_left bad,ite_eq_left bad]
      exact no_step ..

theorem mark_stable (key : WhirQromX) (y : WhirQromY) (safe : u 0 ∉ links key) :
    mark scope (Function.update D x (some u)) key y ↔ mark scope D key y := by
  unfold mark
  cases h : absorbKeyInfoOfOpt (some key) with
  | none => rfl
  | some info =>
    obtain ⟨r,s,b⟩ := info
    simp only [links,h,List.mem_toFinset] at safe
    dsimp only
    split
    · next one =>
      rw [ite_eq_left one] at safe
      rw [first_stable scope nc absent fresh s b safe]
    · next one =>
      rw [ite_eq_right one] at safe
      split
      · next two =>
        rw [ite_eq_left two] at safe
        rw [second_stable scope nc absent fresh s b safe]
      · rfl

end Cryptix.CertiAkita.BlindedHop.Weighted
