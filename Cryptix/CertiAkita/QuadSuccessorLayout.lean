import Cryptix.CertiAkita.QuadSuccessor

/-!
# Reversibility of the successor layout

The main blocks have distinct digit and coefficient strides. The
two binary rows at each depth follow in source then opening order.
The round trips cover arbitrary residues, before any range checks.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F)
open QuadRoot (Profile)

variable {d n : Nat} {a : Profile}

theorem flatten_size (c : Columns d n) : (flatten c).size = n*d :=
  Vector.size_toArray _

theorem pack_size (x : Witness a) : (pack x).size = active a := by
  simp only [pack, Array.size_append, flatten_size, active, binaryStart, tStart, eStart]

private theorem index_lt (j : Fin n) (k : Fin d) : j.val*d+k.val < n*d := by
  have h := Nat.mul_le_mul_right d j.isLt
  rw [Nat.succ_mul] at h
  omega

theorem flatten_at (c : Columns d n) (j : Fin n) (k : Fin d) :
    (flatten c)[j.val*d+k.val]? = some (c j k) := by
  have live : j.val*d+k.val < (flatten c).size := by rw [flatten_size];exact index_lt j k
  have pos : 0 < d := Nat.zero_lt_of_lt k.isLt
  have dq : (j.val*d+k.val)/d = j.val := by
    rw [Nat.add_comm,Nat.mul_comm j.val,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt k.isLt,Nat.zero_add]
  have rm : (j.val*d+k.val)%d = k.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt k.isLt]
  rw [Array.getElem?_eq_getElem live]
  simp only [flatten,Vector.getElem_toArray,Vector.getElem_flatten,Vector.getElem_ofFn,dq,rm]

theorem load_flatten (c : Columns d n) {i : Nat} (h : i = 0) : load (flatten c) i = c := by
  funext j k
  rw [load,h,Nat.zero_add,Array.getD_eq_getD_getElem?,flatten_at,Option.getD_some]

theorem load_left (c : Columns d n) (suffix : Array F) {i : Nat} (h : i = 0) :
    load (flatten c ++ suffix) i = c := by
  funext j k
  have lt : j.val*d+k.val < (flatten c).size := by rw [flatten_size];exact index_lt j k
  rw [load,h,Nat.zero_add,Array.getD_eq_getD_getElem?,Array.getElem?_append_left lt,
    flatten_at,Option.getD_some]

theorem load_right (pre suffix : Array F) (i : Nat) (h : pre.size ≤ i) :
    load (d:=d) (n:=n) (pre ++ suffix) i = load suffix (i-pre.size) := by
  funext j k
  simp only [load,Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_append_right (by omega),show i+j.val*d+k.val-pre.size =
    i-pre.size+j.val*d+k.val by omega]

theorem unpack_pack (x : Witness a) : unpack a (pack x) = x := by
  unfold unpack pack
  simp (disch := first | rfl | (simp only [eStart,tStart,binaryStart,flatten_size];omega))
    only [Array.append_assoc,load_left,load_flatten,load_right]

theorem flatten_load (v : Array F) (i : Nat) (room : i+n*d ≤ v.size) :
    flatten (load v i : Columns d n) = v.extract i (i+n*d) := by
  apply Array.ext
  · rw [flatten_size, Array.size_extract,Nat.min_eq_left room];omega
  intro j hj hk
  have lt : j < n*d := by rw [flatten_size] at hj;exact hj
  have pos : 0 < d := by cases d <;> simp_all
  let u : Fin n := ⟨j/d, (Nat.div_lt_iff_lt_mul pos).mpr lt⟩
  let k : Fin d := ⟨j%d,Nat.mod_lt j pos⟩
  have idx : u.val*d+k.val = j := by
    change j/d*d+j%d = j
    rw [Nat.mul_comm, Nat.div_add_mod]
  have eq := flatten_at (load v i : Columns d n) u k
  rw [idx,Array.getElem?_eq_getElem hj] at eq
  rw [Option.some.inj eq, load, Nat.add_assoc, idx,Array.getElem_extract,Array.getElem_eq_getD 0]

private theorem join (v : Array F) (m k : Nat) :
    v.extract 0 m ++ v.extract m (m+k) = v.extract 0 (m+k) := by
  rw [Array.extract_append_extract,Nat.zero_min,Nat.max_eq_right (by omega)]

theorem pack_unpack (a : Profile) (v : Array F) (h : v.size = active a) :
    pack (unpack a v) = v := by
  unfold pack unpack
  simp only [active,binaryStart,tStart,eStart] at h ⊢
  simp (disch := omega) only [flatten_load]
  simp only [Nat.zero_add,join]
  rw [← h];simp

end Cryptix.CertiAkita.QuadSuccessor
