import Cryptix.CertiAkita.QuadProduct

/-!
# Exact quadratic fixture framing

Each input window consists of two canonical scalars, real coordinate
first. Every output ring is serialized in increasing degree order with
one 16-byte scalar per coefficient.
-/

namespace Cryptix.CertiAkita.QuadProduct

open QuadField (F E)
open Fp128 (le le_size)

theorem stride_spec {d n : Nat} (ok : stride? d = some n) :
    d = 4*n ∧ 0 < n ∧ ∃ s : Nat, n = 2^s := by
  unfold stride? at ok
  split at ok <;> cases ok
  · exact ⟨rfl,by decide,6,rfl⟩
  · exact ⟨rfl,by decide,7,rfl⟩
  · exact ⟨rfl,by decide,8,rfl⟩
  · exact ⟨rfl,by decide,9,rfl⟩

private theorem ordered (f : Nat → Option E) (is : List Nat) (xs : List E) :
    is.mapM f = some xs ↔
      xs.length = is.length ∧ ∀ i, ∀ hi : i < is.length, f is[i] = xs[i]? := by
  induction is generalizing xs with
  | nil => cases xs <;> simp
  | cons a is ih =>
    constructor
    · intro h
      rw [List.mapM_cons] at h
      obtain ⟨x,head,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ys,tail,h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      obtain ⟨len,get⟩ := (ih _).mp tail
      refine ⟨congrArg Nat.succ len,?_⟩
      rintro (_ | i) hi
      · exact head
      · exact get i (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨len,get⟩
      cases xs with
      | nil =>
        simp at len
      | cons x xs =>
        have head : f a = some x := get 0 (Nat.succ_pos _)
        have tail : is.mapM f = some xs :=
          (ih _).mpr ⟨Nat.succ.inj len,fun i hi => get (i+1) (Nat.succ_lt_succ hi)⟩
        rw [List.mapM_cons,head,tail]
        rfl

private theorem indexed {d : Nat} (f : Nat → Option E) (v : Vector E d) :
    (List.range d).mapM f = some v.toArray.toList ↔ ∀ i : Fin d, f i.val = some (v.get i) := by
  have get (i : Nat) (hi : i < (List.range d).length) :
      f ((List.range d)[i]) = v.toArray.toList[i]? ↔ f i = some (v.get ⟨i,by
        rwa [List.length_range] at hi⟩) := by
    have live : i < d := by rwa [List.length_range] at hi
    rw [List.getElem_range,Array.getElem?_toList,Vector.getElem?_toArray,
      Vector.getElem?_eq_getElem live]
    rfl
  rw [ordered]
  constructor
  · rintro ⟨_,all⟩ i
    have live : i.val < (List.range d).length := by rw [List.length_range]; exact i.isLt
    exact (get i.val live).mp (all _ live)
  · intro all
    exact ⟨by simp,fun i hi => (get i hi).mpr (all ⟨i,by rwa [List.length_range] at hi⟩)⟩

attribute [local irreducible] QuadField.read? List.mapM

theorem decode_iff (n : Nat) (src : ByteArray) (v : Vector E (4*n)) :
    decode? n src = some v ↔ src.size = 4*n*32 ∧
      ∀ i : Fin (4*n), src.extract (32*i.val) (32*i.val+32) = QuadField.encode (v.get i) := by
  let f := fun i => QuadField.read? src (32*i)
  have raw : decode? n src = some v ↔ src.size = 4*n*32 ∧
      (List.range (4*n)).mapM f = some v.toArray.toList := by
    constructor
    · intro h
      obtain ⟨_,guarded,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨xs,parsed,h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> try contradiction
      obtain rfl := Option.some.inj h
      refine ⟨?_,parsed⟩
      unfold guard at guarded
      split at guarded
      · assumption
      · cases guarded
    · rintro ⟨size,parsed⟩
      refine Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,size],?_⟩
      refine Option.bind_eq_some_iff.mpr ⟨_,parsed,?_⟩
      rw [Array.toArray_toList,dite_eq_left v.size_toArray]
      rfl
  simp only [raw,indexed,f,QuadField.read_iff]

private def words : List F → ByteArray
  | [] => .empty
  | x :: xs => le 16 x.val ++ words xs

private theorem encodeRow_eq {d : Nat} (xs : Vector F d) :
    encodeRow xs = words xs.toArray.toList := by
  have fold (ys : List F) (pre : ByteArray) :
      ys.foldl (fun bs x => bs ++ le 16 x.val) pre = pre ++ words ys := by
    induction ys generalizing pre with
    | nil => simp [words]
    | cons x ys ih => rw [List.foldl_cons,ih,ByteArray.append_assoc,words]
  rw [encodeRow,← Array.foldl_toList,fold,ByteArray.empty_append]

theorem encodeRow_size {d : Nat} (xs : Vector F d) : (encodeRow xs).size = 16*d := by
  have length (ys : List F) : (words ys).size = 16*ys.length := by
    induction ys with
    | nil => rfl
    | cons x ys ih => rw [words,ByteArray.size_append,le_size,ih,List.length_cons]; omega
  rw [encodeRow_eq,length,Array.length_toList,Vector.size_toArray]

theorem encodeRow_at {d : Nat} (xs : Vector F d) (i : Fin d) :
    (encodeRow xs).extract (16*i.val) (16*i.val+16) = le 16 (xs.get i).val := by
  have read (ys : List F) (j : Nat) (hj : j < ys.length) :
      (words ys).extract (16*j) (16*j+16) = le 16 ys[j].val := by
    induction ys generalizing j with
    | nil => contradiction
    | cons x ys ih =>
      rw [words]
      cases j with
      | zero => exact ByteArray.extract_append_eq_left (le_size 16 _).symm
      | succ j =>
        have len := le_size 16 x.val
        rw [show 16*(j+1) = (le 16 x.val).size + 16*j by omega,
          Nat.add_assoc,ByteArray.extract_append_size_add]
        exact ih j (Nat.lt_of_succ_lt_succ hj)
  rw [encodeRow_eq,read _ i.val (by simp)]
  rfl

theorem encode_size {n : Nat} (out : Output n) : (encode out).size = (4*n)*64 + 32 := by
  simp only [encode,ByteArray.size_append,encodeRow_size,QuadField.encode_size]
  omega

end Cryptix.CertiAkita.QuadProduct
