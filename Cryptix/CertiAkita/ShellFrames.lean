import Cryptix.CertiAkita.ShellFramesHead

/-!
# Canonical frame reader for a complete public plan

The caller fixes the plan, per-prefix byte cap and full statement.
Check the batch byte ceiling before slicing. Each frame then checks
its length, lane-zero header, canonical claim and commitment, and
position. The empty suffix check rejects trailing bytes.
-/

namespace Cryptix.CertiAkita.Shallow.ShellFrames

open Cryptix.CertiBlake2b
open Cryptix.CertiAkita.OuterAir.Paired
open ShellMessage (Level Message bounded parentInput)

private def readLength? (cap : Nat) (b : ByteArray) : Option Nat :=
  let n := littleEndian b.data.toList
  if n ≤ cap ∧ lengthBytes cap n = b then some n else none

private theorem read_length_iff (cap : Nat) (b : ByteArray) (n : Nat) :
    readLength? cap b = some n ↔ n ≤ cap ∧ lengthBytes cap n = b := by
  constructor
  · intro h
    dsimp only [readLength?] at h
    split at h
    · cases h;assumption
    · cases h
  · rintro ⟨le,rfl⟩
    have h : littleEndian (lengthBytes cap n).data.toList = n := by
      simpa only [lengthBytes,List.toList_toArray] using
        littleEndian_encode (width cap) n (Nat.lt_of_le_of_lt le (fits cap))
    simp only [readLength?,h,le,and_self,ite_true]

private theorem cut (b : ByteArray) (n : Nat) :
    b.extract 0 n ++ b.extract n b.size = b := by
  rw [ByteArray.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
    ByteArray.extract_zero_max_size]

variable (p : Plan) (cap : Nat) (st : Public.Statement)

private def take? (level : Level p) (b : ByteArray) :
    Option (Message p cap × ByteArray) := do
  let n ← readLength? cap (b.extract 0 (width cap))
  let rest := b.extract (width cap) b.size
  let parent := rest.extract 0 (384+n)
  if parent.size = 384+n then
    let m ← ShellMessage.read? p cap level 0 parent
    if m.2.1 = st then return (m,rest.extract (384+n) rest.size)
    else none
  else none

private theorem take_iff (level : Level p) (b : ByteArray) (m : Message p cap)
    (tail : ByteArray) :
    take? p cap st level b = some (m,tail) ↔
      m.1 = level ∧ m.2.1 = st ∧ frame p cap m ++ tail = b := by
  constructor
  · intro h
    unfold take? at h
    obtain ⟨n,len,h⟩ := Option.bind_eq_some_iff.mp h
    have size := ((read_length_iff ..).mp len).2
    dsimp only at h
    split at h
    next stop =>
      obtain ⟨x,parsed,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      next scope =>
        cases h
        obtain ⟨pos,eq⟩ := (ShellMessage.read_iff ..).mp parsed
        have count : m.2.2.bytes.size = n := Nat.add_left_cancel
          ((parent_size p cap m).symm.trans ((congrArg ByteArray.size eq).trans stop))
        refine ⟨pos,scope,?_⟩
        rw [frame,count,size,eq,ByteArray.append_assoc,cut,cut]
      · cases h
    · cases h
  · rintro ⟨rfl,rfl,rfl⟩
    have first := (length_size cap m.2.2.bytes.size).symm
    have second := (parent_size p cap m).symm
    have len := (read_length_iff cap _ _).mpr ⟨m.2.2.bound,rfl⟩
    simp only [take?,frame,ByteArray.append_assoc,ByteArray.extract_append_eq_left first,
      ByteArray.extract_append_eq_right first ByteArray.size_append,len,bind,Option.bind_some,
      ByteArray.extract_append_eq_left second,ByteArray.extract_append_eq_right second
        ByteArray.size_append,parent_size,ite_true,ShellMessage.read_parent,pure]

private def readLevels? : List (Level p) → ByteArray → Option (List (Message p cap))
  | [],b => if b = ByteArray.empty then some [] else none
  | level :: remaining,b => do
    let pair ← take? p cap st level b
    let rest ← readLevels? remaining pair.2
    return pair.1 :: rest

private theorem levels_iff (levels : List (Level p)) (bs : ByteArray)
    (ms : List (Message p cap)) :
    readLevels? p cap st levels bs = some ms ↔
      ms.map Prod.fst = levels ∧ (∀ m ∈ ms, m.2.1 = st) ∧ encode p cap ms = bs := by
  induction levels generalizing bs ms with
  | nil =>
    rw [readLevels?]
    split
    next empty =>
      subst bs
      cases ms <;> simp [encode]
    next nonempty =>
      constructor
      · intro h;cases h
      · rintro ⟨order,_,bytes⟩
        cases ms with
        | nil => exact False.elim (nonempty bytes.symm)
        | cons => cases order
  | cons level levels ih =>
    constructor
    · intro h
      rw [readLevels?] at h
      obtain ⟨⟨m,tail⟩,first,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rest,following,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨pos,authorized,start⟩ := (take_iff ..).mp first
      obtain ⟨positions,scopes,stop⟩ := (ih tail rest).mp following
      refine ⟨by rw [List.map_cons,pos,positions],
        List.forall_mem_cons.mpr ⟨authorized,scopes⟩,?_⟩
      rw [encode,stop,start]
    · rintro ⟨positions,scopes,rfl⟩
      cases ms with
      | nil => cases positions
      | cons m rest =>
        obtain ⟨pos,tail⟩ := List.cons.inj positions
        obtain ⟨authorized,others⟩ := List.forall_mem_cons.mp scopes
        rw [readLevels?]
        exact Option.bind_eq_some_iff.mpr ⟨(m,encode p cap rest),
          (take_iff ..).mpr ⟨pos,authorized,rfl⟩,
          Option.bind_eq_some_iff.mpr ⟨rest,(ih ..).mpr ⟨tail,others,rfl⟩,rfl⟩⟩

def read? (bs : ByteArray) : Option (List (Message p cap)) :=
  if bs.size ≤ bound p cap then
    readLevels? p cap st (List.finRange p.levels.length) bs
  else none

theorem read_iff (bs : ByteArray) (ms : List (Message p cap)) :
    read? p cap st bs = some ms ↔
      ms.map Prod.fst = List.finRange p.levels.length ∧
      (∀ m ∈ ms, m.2.1 = st) ∧ encode p cap ms = bs := by
  rw [read?]
  split
  · exact levels_iff ..
  next tooLong =>
    constructor
    · intro h;cases h
    rintro ⟨positions,_,rfl⟩
    have length := congrArg List.length positions
    rw [List.length_map,List.length_finRange] at length
    apply False.elim
    apply tooLong
    rw [bound,←length]
    exact encode_bound p cap ms

theorem read_encode (ms : List (Message p cap))
    (order : ms.map Prod.fst = List.finRange p.levels.length)
    (scopes : ∀ m ∈ ms, m.2.1 = st) :
    read? p cap st (encode p cap ms) = some ms :=
  (read_iff ..).mpr ⟨order,scopes,rfl⟩

theorem oversized {bs : ByteArray} (over : bound p cap < bs.size) :
    read? p cap st bs = none := by
  rw [read?,ite_eq_right (Nat.not_le.mpr over)]

variable {bs : ByteArray} {ms : List (Message p cap)}

theorem encode_read (ok : read? p cap st bs = some ms) :
    encode p cap ms = bs := ((read_iff ..).mp ok).2.2

theorem count (ok : read? p cap st bs = some ms) : ms.length = p.levels.length := by
  simpa only [List.length_map,List.length_finRange] using
    congrArg List.length ((read_iff ..).mp ok).1

theorem distinct (ok : read? p cap st bs = some ms) : (ms.map Prod.fst).Nodup := by
  rw [((read_iff ..).mp ok).1]
  exact List.nodup_finRange _

theorem authorized (ok : read? p cap st bs = some ms) :
    ∀ m ∈ ms, m.2.1 = st := ((read_iff ..).mp ok).2.1

private theorem no_suffix (extra : ByteArray) (ne : extra ≠ ByteArray.empty)
    (xs : List (Message p cap)) (scopes : ∀ m ∈ xs, m.2.1 = st) :
    readLevels? p cap st (xs.map Prod.fst) (encode p cap xs ++ extra) = none := by
  induction xs with
  | nil =>
    rw [List.map_nil,encode,ByteArray.empty_append,readLevels?,ite_eq_right ne]
  | cons m xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp scopes
    have first := (take_iff p cap st m.1 _ m (encode p cap xs ++ extra)).mpr ⟨rfl,head,rfl⟩
    rw [List.map_cons,encode,ByteArray.append_assoc,readLevels?,first]
    simp only [bind,Option.bind_some,ih tail,Option.bind_none]

/-- Every accepted batch is prefix-free at the fixed plan and cap,
including when extra bytes would fit inside the batch size limit. -/
theorem no_trailing (ok : read? p cap st bs = some ms)
    (extra : ByteArray) (ne : extra ≠ ByteArray.empty) :
    read? p cap st (bs ++ extra) = none := by
  obtain ⟨order,scopes,rfl⟩ := (read_iff ..).mp ok
  rw [read?]
  split
  · rw [← order]
    exact no_suffix p cap st extra ne ms scopes
  · rfl

theorem no_truncation {extra : ByteArray} (ne : extra ≠ ByteArray.empty)
    (ok : read? p cap st (bs ++ extra) = some ms) :
    read? p cap st bs = none := by
  cases h : read? p cap st bs with
  | none => rfl
  | some ys =>
    rw [no_trailing p cap st h extra ne] at ok
    cases ok

end Cryptix.CertiAkita.Shallow.ShellFrames
