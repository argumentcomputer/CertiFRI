import Cryptix.CertiAkita.QuadraticRoot
import Cryptix.CertiAkita.CommitBinding
import Cryptix.CertiAkita.AirWork

/-!
# Canonical inputs to the first quadratic fold

A direct opening sends the eight inputs of B and the two components
of the D input. B values are paired across blocks i and i+4 for the
canonical scalar codec. The D input has a short encoding exactly when
each of the eight 64-entry vectors is constant. Dense packets always
have a representation. Neither format contains the original grid.
-/

namespace Cryptix.CertiAkita.OuterAir.FirstFold

open Fp128
open Fp128.QuadraticRoot (Partials)

abbrev Blocks := CommitBinding.Blocks
abbrev Setup := CommitBinding.Setup

def words {n : Nat} (xs : Vector Ext n) := Ext.encodeList xs.toList

@[simp] theorem words_size {n : Nat} (xs : Vector Ext n) :
    (words xs).size = n*32 := by simp [words]

def readWords? (n : Nat) (b : ByteArray) : Option (Vector Ext n) := do
  if b.size != n*32 then return ← none
  let xs ← Ext.readList? b 0 n
  if h : xs.length = n then return ⟨xs.toArray,by simpa⟩ else none

theorem words_iff {n : Nat} (b : ByteArray) (x : Vector Ext n) :
    readWords? n b = some x ↔ b = words x := by
  constructor
  · intro h
    unfold readWords? at h
    split at h
    · contradiction
    next len =>
      obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · cases h
        have eq := (Ext.readList_iff ..).mp hx |>.2
        rw [Nat.zero_add, ← (show b.size = n*32 by simpa using len),
          ByteArray.extract_zero_size] at eq
        simpa [words] using eq
      · contradiction
  · rintro rfl
    have h : Ext.readList? (words x) 0 n = some x.toList := by
      rw [Ext.readList_iff,Nat.zero_add,← words_size x, ByteArray.extract_zero_size]
      exact ⟨by simp,rfl⟩
    simp [readWords?,h,← Vector.toList_toArray]

/-- Low four blocks supply even limbs and high four blocks odd limbs. -/
def pair (x : Blocks) : Vector Ext 2048 :=
  Vector.ofFn fun i =>
    ⟨(x.get ⟨i.val/512,by omega⟩).get ⟨i.val%512,by omega⟩,
     (x.get ⟨i.val/512+4,by omega⟩).get ⟨i.val%512,by omega⟩⟩

def unpair (x : Vector Ext 2048) : Blocks :=
  Vector.ofFn fun i => Vector.ofFn fun k =>
    let z := x.get ⟨(i.val%4)*512+k.val,by omega⟩
    if i.val < 4 then z.re else z.im

theorem unpair_pair (x : Blocks) : unpair (pair x) = x := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro k hk
  change ((unpair (pair x)).get ⟨i,hi⟩).get ⟨k,hk⟩ = (x.get ⟨i,hi⟩).get ⟨k,hk⟩
  have same (j : Fin 8) (l : Fin 512) (a : j.val = i) (b : l.val = k) :
      (x.get j).get l = (x.get ⟨i,hi⟩).get ⟨k,hk⟩ := by
    rw [show j = ⟨i,hi⟩ from Fin.ext a,show l = ⟨k,hk⟩ from Fin.ext b]
  simp only [unpair, pair, get_ofFn]
  split <;> apply same <;> dsimp <;> omega

theorem pair_unpair (x : Vector Ext 2048) : pair (unpair x) = x := by
  apply Vector.ext
  intro i hi
  let j : Fin 2048 := ⟨i,hi⟩
  change (pair (unpair x)).get j = x.get j
  have lo : j.val / 512 < 4 := by omega
  have high : ¬j.val/512+4 < 4 := by omega
  simp only [pair,unpair,get_ofFn,lo,high,↓reduceIte]
  have same (k : Nat) (h : k = j.val) (lt : k < 2048) :
      x.get ⟨k,lt⟩ = x.get j := congrArg x.get (Fin.ext h)
  rw [same (j.val/512%4*512+j.val%512) (by omega),
    same ((j.val/512+4)%4*512+j.val%512) (by omega)]

def images (x : Blocks) := words (pair x)

def readImages? (b : ByteArray) := (readWords? 2048 b).map unpair

theorem images_iff (b : ByteArray) (x : Blocks) :
    readImages? b = some x ↔ b = images x := by
  rw [readImages?, Option.map_eq_some_iff]
  constructor
  · rintro ⟨w,h,rfl⟩
    rw [images,pair_unpair]
    exact (words_iff ..).mp h
  · intro h
    exact ⟨pair x,(words_iff b (pair x)).mpr h,unpair_pair x⟩

def heads (x : Partials) : Vector Ext 8 :=
  Vector.ofFn fun i => x.get ⟨64*i.val,by omega⟩

def repeatHeads (x : Vector Ext 8) : Partials :=
  Vector.ofFn fun i => x.get ⟨i.val/64,by omega⟩

theorem heads_repeat (x : Vector Ext 8) : heads (repeatHeads x) = x := by
  apply Vector.ext
  intro i hi
  change (heads (repeatHeads x)).get ⟨i,hi⟩ = x.get ⟨i,hi⟩
  simp only [heads,repeatHeads,get_ofFn]
  exact congrArg x.get (Fin.ext (by dsimp; omega))

private def same {n : Nat} (x y : Vector Ext n) := x == y

private theorem same_iff {n : Nat} (x y : Vector Ext n) : same x y = true ↔ x = y := by
  rw [same,beq_iff_eq]

def compact (x : Partials) := same (repeatHeads (heads x)) x

def partialBytes (x : Partials) :=
  if compact x then words (heads x) else words x

def partialSize (short : Bool) := if short then 256 else 16384

theorem partial_size (x : Partials) :
    (partialBytes x).size = partialSize (compact x) := by
  unfold partialBytes partialSize
  split <;> rw [words_size] <;> rfl

def readPartials? (short : Bool) (b : ByteArray) : Option Partials :=
  if short then (readWords? 8 b).map repeatHeads
  else (readWords? 512 b).bind fun x => if compact x then none else some x

theorem compact_iff (x : Partials) : compact x = true ↔ repeatHeads (heads x) = x :=
  same_iff _ _

theorem compact_repeat (w : Vector Ext 8) : compact (repeatHeads w) = true :=
  (compact_iff _).mpr (congrArg repeatHeads (heads_repeat w))

theorem partial_iff (short : Bool) (b : ByteArray) (x : Partials) :
    readPartials? short b = some x ↔ short = compact x ∧ b = partialBytes x := by
  cases short with
  | true =>
    simp only [readPartials?, ↓reduceIte, Option.map_eq_some_iff]
    constructor
    · rintro ⟨w,hw,rfl⟩
      rw [partialBytes,ite_eq_left (compact_repeat _),heads_repeat]
      exact ⟨(compact_repeat w).symm,(words_iff ..).mp hw⟩
    · rintro ⟨h,eq⟩
      rw [partialBytes,ite_eq_left h.symm] at eq
      exact ⟨heads x,(words_iff ..).mpr eq,(compact_iff x).mp h.symm⟩
  | false =>
    simp only [readPartials?, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨w,hw,ok⟩
      split at ok
      · cases ok
      next no =>
        cases ok
        exact ⟨(Bool.eq_false_iff.mpr no).symm, by rw [partialBytes,ite_eq_right no]; exact (words_iff ..).mp hw⟩
    · rintro ⟨h,eq⟩
      have no := Bool.eq_false_iff.mp h.symm
      rw [partialBytes,ite_eq_right no] at eq
      exact ⟨x,(words_iff ..).mpr eq,ite_eq_right no⟩

end Cryptix.CertiAkita.OuterAir.FirstFold
