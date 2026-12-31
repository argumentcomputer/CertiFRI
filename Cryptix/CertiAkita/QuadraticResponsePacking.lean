import Cryptix.CertiAkita.QuadraticResponse

/-!
# Exact 19-bit column packing

Eight coefficients and nineteen bytes both fill a 152-bit word. Encoding
adds the cap before packing. Every 19-bit code has a distinct decoded
residue, including out-of-range codes that the bound check rejects.
-/

namespace Cryptix.CertiAkita.Fp128.QuadraticResponse

theorem within_code (x : F) : Within cap x ↔ code x ≤ 2*cap := by
  unfold Within code cap q
  omega

theorem ofCode_code (x : F) : ofCode (code x) = x := by
  apply Fin.ext
  rw [ofCode, Fin.val_ofNat, code]
  unfold cap q
  omega

theorem code_ofCode (n : Nat) (hn : n < radix) : code (ofCode n) = n := by
  rw [code, ofCode, Fin.val_ofNat]
  unfold radix at hn
  unfold cap q
  omega

private theorem digit (n k : Nat) (f : Nat → Nat) (hk : k < n)
    (hf : ∀ i < n, f i < radix) :
    Poly.Packed.pack radix n f / radix^k % radix = f k := by
  induction n generalizing k f with
  | zero => omega
  | succ n ih =>
    have h0 := hf 0 (by omega)
    rw [Poly.Packed.pack]
    cases k with
    | zero => simp [Nat.mod_eq_of_lt h0]
    | succ k =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < radix),
        Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih k _ (by omega) (fun i hi => hf _ (by omega))

private theorem repack (n w : Nat) (f : Nat → Nat)
    (h : ∀ i < n, f i = w / radix^i % radix) :
    Poly.Packed.pack radix n f = w % radix^n := by
  induction n generalizing w f with
  | zero => simp [Poly.Packed.pack, Nat.mod_one]
  | succ n ih =>
    rw [Poly.Packed.pack, h 0 (by omega), Nat.pow_zero, Nat.div_one, Nat.pow_succ', Nat.mod_mul]
    congr 2
    apply ih
    intro i hi
    rw [h (i+1) (by omega), Nat.pow_succ', ← Nat.div_div_eq_div_mul]

private theorem word_digits (b : ByteArray) (start n w : Nat)
    (h : ∀ i < n, b[start+i]?.getD 0 = UInt8.ofNat (w / 256^i)) :
    Sparse.word b start n = w % 256^n := by
  induction n generalizing start w with
  | zero => simp [Sparse.word, Nat.mod_one]
  | succ n ih =>
    have first := h 0 (by omega)
    rw [Nat.add_zero, Nat.pow_zero, Nat.div_one] at first
    rw [Sparse.word, first, UInt8.toNat_ofNat']
    conv => rhs; rw [Nat.pow_succ', Nat.mod_mul]
    change w % 256 + 256 * Sparse.word b (start+1) n = _
    congr 2
    apply ih
    intro i hi
    rw [show start+1+i = start+(i+1) by omega, h _ (by omega), Nat.pow_succ',
      ← Nat.div_div_eq_div_mul]

@[simp] theorem column_size (x : Column) : (columnBytes x).size = columnSize :=
  Array.size_ofFn

private theorem packed_word (x : Column) (j : Fin 64) :
    Sparse.word (columnBytes x) (19*j.val) 19 = (pack x).get j % radix^8 := by
  rw [show radix^8 = 256^19 by decide]
  apply word_digits
  intro i hi
  have len : 19*j.val+i < (columnBytes x).size := by
    rw [column_size]; unfold columnSize; omega
  rw [getElem?_pos (columnBytes x) _ len, Option.getD_some]
  simp only [columnBytes, ByteArray.getElem_eq_getElem_data, Array.getElem_ofFn,
    show (19*j.val+i)/19 = j.val by omega, show (19*j.val+i)%19 = i by omega]

theorem unpack_column (x : Column) (small : Small x) : unpack (columnBytes x) = x := by
  apply Vector.ext
  intro k hk
  let j : Fin 64 := ⟨k/8,by omega⟩
  have h (i : Nat) (hi : i < 8) : group x j i < radix := by
    rw [group, dite_eq_left hi]
    exact Nat.lt_of_le_of_lt ((within_code _).mp (small _)) (by decide)
  have hm : ∀ w : Nat, w % radix^8 / radix^(k%8) % radix = w / radix^(k%8) % radix := by
    intro w
    have he : radix^8 = radix^(k%8) * (radix^(7-k%8) * radix) := by
      rw [← Nat.pow_succ, ← Nat.pow_add, show k%8+(7-k%8+1) = 8 by omega]
    rw [he, Nat.mod_mul_right_div_self, Nat.mod_mul_left_mod]
  rw [unpack, Vector.getElem_ofFn, get_ofFn, word_eq]
  change ofCode (Sparse.word (columnBytes x) (19*j.val) 19 / radix^(k%8) % radix) = _
  rw [packed_word, hm, pack, get_ofFn, digit _ _ _ (by omega) h,
    group, dite_eq_left (by omega), ofCode_code]
  change x[8*(k/8) + k%8] = x[k]
  congr 1
  exact Nat.div_add_mod k 8

private theorem packed_read (b : ByteArray) (j : Fin 64) :
    (pack (unpack b)).get j = Sparse.word b (19*j.val) 19 := by
  let w := Sparse.word b (19*j.val) 19
  have hw : w < radix^8 := Sparse.word_bound b _ 19
  rw [pack, get_ofFn]
  refine Eq.trans (repack _ w _ ?_) (Nat.mod_eq_of_lt hw)
  intro i hi
  rw [group, dite_eq_left hi, unpack, get_ofFn, get_ofFn, word_eq,
    code_ofCode _ (Nat.mod_lt _ (by decide))]
  simp only [show (8*j.val+i)/8 = j.val by omega, show (8*j.val+i)%8 = i by omega, w]

/-- Every bit of a full column is preserved, even before checking its cap. -/
theorem column_unpack (b : ByteArray) (len : b.size = columnSize) :
    columnBytes (unpack b) = b := by
  apply ByteArray.ext_getElem (by simp only [column_size, len])
  intro i hi hi'
  let j : Fin 64 := ⟨i/19, by unfold columnSize at len; omega⟩
  have hw := packed_word (unpack b) j
  rw [packed_read, Nat.mod_eq_of_lt (show Sparse.word b (19*j.val) 19 < radix^8 from
    Sparse.word_bound _ _ _)] at hw
  have hb := Sparse.word_byte hw (i := i) (by unfold j; dsimp; omega) (by unfold j; dsimp; omega)
  have eq {x y : ByteArray} (ix : i < x.size) (iy : i < y.size)
      (h : x[i]?.getD 0 = y[i]?.getD 0) : x[i] = y[i] := by
    simpa only [getElem?_pos x i ix, getElem?_pos y i iy, Option.getD_some] using h
  exact eq hi hi' hb

end Cryptix.CertiAkita.Fp128.QuadraticResponse
