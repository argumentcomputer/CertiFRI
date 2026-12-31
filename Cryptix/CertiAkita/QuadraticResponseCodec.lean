import Cryptix.CertiAkita.QuadraticResponsePacking

/-!
# Canonical response bytes

The sparse decoder requires exactly one tag for each column, rejecting
unknown tags and explicit zero bodies. Both decoders consume the last
byte and check every coefficient before exposing the response.
-/

namespace Cryptix.CertiAkita.Fp128.QuadraticResponse

theorem empty_iff (x : Column) : empty x = true ↔ x = zero := by
  rw [empty, Vector.all_eq_true]
  constructor
  · intro h
    apply Vector.ext
    intro i hi
    simpa [zero] using h i hi
  · rintro rfl
    simp [zero]

private theorem zero_small : Small zero := by
  intro k
  exact Or.inl (by simp [zero, Vector.get])

private theorem takeBody_iff (s : Bool) (b rest : ByteArray) (x : Column) :
    takeBody? s b = some (x,rest) ↔
      Small x ∧ (s = true → x ≠ zero) ∧ columnBytes x ++ rest = b := by
  constructor
  · intro h
    unfold takeBody? at h
    split at h
    · cases h
    next len =>
      dsimp only at h
      split at h
      · next good =>
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hx,hr⟩ := h
        subst x rest
        rw [Bool.and_eq_true, columnCheck_iff, Bool.not_eq_true',
          Bool.and_eq_false_iff] at good
        refine ⟨good.1, ?_, ?_⟩
        · intro hs he
          have hzero := (empty_iff _).mpr he
          simp [hs,hzero] at good
        rw [column_unpack _ (by rw [ByteArray.size_extract]; omega),
          ← ByteArray.extract_eq_extract_append_extract columnSize (by omega) (by omega),
          ByteArray.extract_zero_size]
      · cases h
  · rintro ⟨small,live,rfl⟩
    rw [takeBody?, ite_eq_right (by simp), ByteArray.extract_append_eq_left (column_size x).symm,
      unpack_column x small]
    have h : (columnCheck x && !(s && empty x)) = true := by
      have he : ¬ (s && empty x) = true := by
        rw [Bool.and_eq_true, empty_iff]
        exact fun a => live a.1 a.2
      simp [columnCheck_iff, small, he]
    rw [ite_eq_left h, ByteArray.extract_append_eq_right (column_size x).symm ByteArray.size_append]
    rfl

private theorem tag_split {b : ByteArray} {t : UInt8} (h : b[0]? = some t) :
    ByteArray.mk #[t] ++ b.extract 1 b.size = b := by
  have len : 0 < b.size := by
    apply Nat.lt_of_not_ge
    intro bad
    rw [getElem?_neg b 0 (Nat.not_lt.mpr bad)] at h
    cases h
  rw [getElem?_pos b 0 len] at h
  cases h
  have tag : b.extract 0 1 = ByteArray.mk #[b[0]] :=
    ByteArray.extract_add_one (i := 0) len
  rw [← tag, ← ByteArray.extract_eq_extract_append_extract 1 (by decide) len,
    ByteArray.extract_zero_size]

private theorem tagged_head (t : UInt8) (xs : ByteArray) :
    readHead? true (ByteArray.mk #[t] ++ xs) =
      if t == 0 then some (zero, xs)
      else if t == 1 then takeBody? true xs else none := by
  have read : (ByteArray.mk #[t] ++ xs)[0]? = some t := by
    rw [getElem?_pos (ByteArray.mk #[t] ++ xs) 0
      (by rw [ByteArray.size_append]; exact Nat.add_pos_left (show 0 < 1 by decide) _),
      ByteArray.getElem_append_left (show 0 < 1 by decide)]
    rfl
  have tail : (ByteArray.mk #[t] ++ xs).extract 1 (ByteArray.mk #[t] ++ xs).size = xs :=
    ByteArray.extract_append_eq_right rfl ByteArray.size_append
  rw [readHead?, ite_eq_left rfl, read, tail]
  rfl

private theorem head_complete (s : Bool) (x : Column) (rest : ByteArray) (h : Small x) :
    readHead? s (head s x ++ rest) = some (x,rest) := by
  cases s with
  | false =>
    rw [head, ite_eq_right (by decide), readHead?, ite_eq_right (by decide)]
    exact (takeBody_iff false (columnBytes x ++ rest) rest x).mpr ⟨h,by simp,rfl⟩
  | true =>
    by_cases he : x = zero
    · rw [head, ite_eq_left rfl, ite_eq_left ((empty_iff _).mpr he),
        tagged_head, ite_eq_left (by decide), he]
    · rw [head, ite_eq_left rfl, ite_eq_right (fun a => he ((empty_iff _).mp a)),
        ByteArray.append_assoc, tagged_head, ite_eq_right (by decide), ite_eq_left (by decide)]
      exact (takeBody_iff true _ rest x).mpr ⟨h,fun _ => he,rfl⟩

private theorem tagged_sound {t : UInt8} {b rest : ByteArray} {x : Column}
    (run : readHead? true (ByteArray.mk #[t] ++ b) = some (x,rest)) :
    Small x ∧ head true x ++ rest = ByteArray.mk #[t] ++ b := by
  rw [tagged_head] at run
  split at run
  · next isZero =>
    have e : (zero, b) = (x,rest) := Option.some.inj run
    rw [← show zero = x from congrArg Prod.fst e, ← show b = rest from congrArg Prod.snd e,
      head, ite_eq_left rfl, ite_eq_left ((empty_iff _).mpr rfl), eq_of_beq isZero]
    exact ⟨zero_small,rfl⟩
  · split at run
    · next isOne =>
      obtain ⟨small,live,eq⟩ := (takeBody_iff true b rest x).mp run
      rw [head, ite_eq_left rfl, ite_eq_right (fun h => live rfl ((empty_iff _).mp h)),
        ByteArray.append_assoc, eq, eq_of_beq isOne]
      exact ⟨small,rfl⟩
    · contradiction

private theorem head_sound {s : Bool} {b rest : ByteArray} {x : Column}
    (run : readHead? s b = some (x,rest)) : Small x ∧ head s x ++ rest = b := by
  cases s with
  | false =>
    rw [readHead?, ite_eq_right (by decide)] at run
    obtain ⟨small,_,eq⟩ := (takeBody_iff false b rest x).mp run
    rw [head, ite_eq_right (by decide)]
    exact ⟨small,eq⟩
  | true =>
    cases tag : b[0]? with
    | none =>
      rw [readHead?, ite_eq_left rfl, tag] at run
      contradiction
    | some t =>
      have split := tag_split tag
      rw [← split] at run ⊢
      exact tagged_sound run

private theorem read_iff (s : Bool) (n : Nat) (b : ByteArray) (xs : List Column) :
    read? s n b = some xs ↔ xs.length = n ∧ (∀ x ∈ xs, Small x) ∧ write s xs = b := by
  induction n generalizing b xs with
  | zero =>
    cases xs <;> simp [read?, ByteArray.size_eq_zero_iff, write, eq_comm]
  | succ n ih =>
    constructor
    · intro run
      rw [read?] at run
      obtain ⟨⟨x,rest⟩,first,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨ys,more,done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      obtain ⟨small,h⟩ := head_sound first
      obtain ⟨len,good,eq⟩ := (ih _ _).mp more
      exact ⟨congrArg Nat.succ len, List.forall_mem_cons.mpr ⟨small,good⟩,
        by rw [write,eq,h]⟩
    · rintro ⟨len,good,rfl⟩
      cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨small,ok⟩ := List.forall_mem_cons.mp good
        rw [read?, write]
        refine Option.bind_eq_some_iff.mpr ⟨_,head_complete s x _ small,?_⟩
        exact Option.bind_eq_some_iff.mpr ⟨xs,(ih _ _).mpr
          ⟨Nat.succ.inj len,ok,rfl⟩,rfl⟩

private theorem all_small (z : Response) :
    (∀ x ∈ z.toList, Small x) ↔ Bounded z := by
  constructor
  · intro h j
    have hj : j.val < z.toList.length := by simp
    have hj' := h _ (List.getElem_mem hj)
    rw [Vector.getElem_toList] at hj'
    exact hj'
  · intro h x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [Vector.getElem_toList]
    exact h ⟨j,by simpa using hj⟩

private theorem parse_iff (s : Bool) (b : ByteArray) (z : Response) :
    parse? s b = some z ↔ Bounded z ∧ write s z.toList = b := by
  constructor
  · intro h
    unfold parse? at h
    obtain ⟨xs,hx,done⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨len,ok,eq⟩ := (read_iff ..).mp hx
    rw [dite_eq_left len] at done
    have same := congrArg (fun v : Response => v.toList) (Option.some.inj done)
    simp only [Vector.toList_mk] at same
    rw [← all_small, ← same]
    exact ⟨ok,eq⟩
  · rintro ⟨ok,rfl⟩
    unfold parse?
    refine Option.bind_eq_some_iff.mpr ⟨z.toList, (read_iff ..).mpr
      ⟨by simp,(all_small z).mpr ok,rfl⟩,?_⟩
    simp [← Vector.toList_toArray]

private theorem write_size (xs : List Column) :
    (write false xs).size = xs.length * columnSize := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [write, head, ite_eq_right (by decide), ByteArray.size_append, column_size,
      ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

@[simp] theorem encode_size (z : Response) : (encode z).size = byteSize := by
  rw [encode,write_size, Vector.length_toList]
  rfl

def active (z : Response) := (z.toList.filter (fun x => !empty x)).length

private theorem sparse_size_list (xs : List Column) : (write true xs).size =
    xs.length + (xs.filter (fun x => !empty x)).length * columnSize := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one (b : UInt8) : (ByteArray.mk #[b]).size = 1 := rfl
    rw [write, head, ite_eq_left rfl, ByteArray.size_append, ih]
    cases hz : empty x <;> simp [hz,one,Nat.succ_mul] <;> omega

theorem sparse_size (z : Response) :
    (sparseEncode z).size = 52 + active z * columnSize := by
  rw [sparseEncode, sparse_size_list, Vector.length_toList]
  rfl

theorem sparse_bounds (z : Response) :
    52 ≤ (sparseEncode z).size ∧ (sparseEncode z).size ≤ sparseMax := by
  have h : active z ≤ 52 := Nat.le_trans (List.length_filter_le (fun x => !empty x) z.toList) (by simp)
  rw [sparse_size]
  unfold columnSize sparseMax
  omega

theorem encode_iff (z : Response) (b : ByteArray) :
    encode? z = some b ↔ Bounded z ∧ encode z = b := by
  simp only [encode?, check_iff, Option.ite_none_right_eq_some, Option.some.injEq]

theorem sparseEncode_iff (z : Response) (b : ByteArray) :
    sparseEncode? z = some b ↔ Bounded z ∧ sparseEncode z = b := by
  simp only [sparseEncode?, check_iff, Option.ite_none_right_eq_some, Option.some.injEq]

theorem decode_iff (b : ByteArray) (z : Response) :
    decode? b = some z ↔ Bounded z ∧ encode z = b := by
  rw [decode?, Option.ite_none_right_eq_some, parse_iff]
  exact ⟨fun h => h.2, fun h => ⟨by rw [← h.2, encode_size], h⟩⟩

theorem sparse_iff (b : ByteArray) (z : Response) :
    sparseDecode? b = some z ↔ Bounded z ∧ sparseEncode z = b := by
  rw [sparseDecode?, Option.ite_none_right_eq_some, parse_iff]
  exact ⟨fun h => h.2, fun h => ⟨by rw [← h.2]; exact sparse_bounds z, h⟩⟩

end Cryptix.CertiAkita.Fp128.QuadraticResponse
