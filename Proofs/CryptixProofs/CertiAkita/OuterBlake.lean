import Cryptix.CertiAkita.OuterBlake
import Cryptix.CertiBlake2b.Proofs
import CryptixProofs.CertiAkita.Fp128Prime
import Mathlib.Data.ZMod.Basic

/-!
# Exact arithmetic for a BLAKE2b mixing row

All packed equalities lift to integer equalities since a 64-bit word
and two carry bits fit in fp128. The XOR equations use the bit indexing
of the executable rotation. Only the individual G operation is covered.
-/

namespace Cryptix.CertiAkita.OuterBlake

open Fp128 Cryptix.CertiBlake2b
open scoped Fin.CommRing

private def fp (n : ℕ) : F := Fin.ofNat q n

private theorem fp_add (x y : ℕ) : fp x + fp y = fp (x+y) := by
  apply Fin.ext
  simp [fp, Fin.val_add]

private theorem fp_mul (x y : ℕ) : fp x * fp y = fp (x*y) := by
  apply Fin.ext
  simp [fp, Fin.val_mul]

private theorem fp_val (x : F) : fp x.val = x := Fin.ofNat_val_eq_self _

private theorem bit_zero (x : ℕ) : bit (x.testBit 0) = fp (x%2) := by
  rcases show x % 2 = 0 ∨ x % 2 = 1 by omega with h | h <;>
    rw [Nat.testBit_zero, h] <;> rfl

private theorem pack_nat (n x : ℕ) (hx : x < 2^n) :
    (List.ofFn (fun i : Fin n => bit (x.testBit i.val))).foldr
      (fun b v => b + 2*v) 0 = fp x := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    rw [List.ofFn_zero]
    rfl
  | succ n ih =>
    have lt : x/2 < 2^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [← Nat.pow_succ])
    rw [List.ofFn_succ, List.foldr_cons]
    simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
    rw [ih _ lt, bit_zero, ← show fp 2 = 2 from rfl, fp_mul, fp_add, Nat.mod_add_div]

theorem pack_word (x : UInt64) : pack (word x) = Fin.ofNat q x.toNat :=
  pack_nat 64 x.toNat x.toNat_lt

@[simp] theorem value_word (x : UInt64) : value (word x) = x := by
  rw [value, pack_word, Fin.val_ofNat, Nat.mod_eq_of_lt (x.toNat_lt.trans (by decide))]
  exact UInt64.ofNat_toNat

private theorem all_bits (g : Fin 64 → F) :
    (List.ofFn g).all (· == 0) = true ↔ ∀ i, g i = 0 := by
  simp only [List.all_eq_true, List.mem_ofFn, beq_iff_eq]
  exact ⟨fun h i => h _ ⟨i,rfl⟩, fun h _ ⟨i,e⟩ => e ▸ h i⟩

private theorem bit_iff (b : F) : bitGate b = 0 ↔ b.val < 2 := by
  constructor
  · intro h
    rcases Fp128.mul_eq_zero _ _ h with hz | ho
    · rw [hz]; decide
    · rw [sub_eq_zero.mp ho]; decide
  · intro h
    have e : b = 0 ∨ b = 1 := by
      rcases show b.val = 0 ∨ b.val = 1 by omega with hz | ho
      · exact .inl (Fin.ext hz)
      · exact .inr (Fin.ext ho)
    rcases e with rfl | rfl <;> decide

theorem bitGates_iff (z : Word) :
    (bitGates z).all (· == 0) = true ↔ ∃ u, z = word u := by
  rw [bitGates, all_bits]
  constructor
  · intro h
    let bs := List.ofFn fun i => decide (z i = 1)
    have len : bs.length = 64 := List.length_ofFn
    refine ⟨UInt64.ofBitVec ((BitVec.ofBoolListLE bs).cast len), ?_⟩
    funext i
    rw [word, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD]
    simp only [bs, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
    have hi := (bit_iff _).mp (h i)
    rcases show (z i).val = 0 ∨ (z i).val = 1 by omega with hz | ho
    · rw [show z i = 0 from Fin.ext hz]; decide
    · rw [show z i = 1 from Fin.ext ho]; decide
  · rintro ⟨u, rfl⟩ i
    unfold word bit
    split <;> decide

private theorem xor_bit (x y : Bool) : bit (x ^^ y) = bit x + bit y - 2 * bit x * bit y := by
  cases x <;> cases y <;> decide +kernel

/-- The rotated expression fixes every output bit, for any nonzero
rotation below the width. -/
theorem xor_iff (n : UInt64) (pos : 0 < n.toNat) (lt : n.toNat < 64)
    (x y : UInt64) (z : Word) :
    (xorGates n (word x) (word y) z).all (· == 0) = true ↔
      z = word (rotR64 (x ^^^ y) n) := by
  rw [xorGates, all_bits, funext_iff]
  refine forall_congr' fun i => ?_
  dsimp only
  rw [sub_eq_zero]
  simp only [word, rotR64_getLsbD _ n pos lt i.val i.isLt, UInt64.toBitVec_xor,
    BitVec.getLsbD_xor, xor_bit, Fin.val_ofNat]

private theorem balance (x y t z : UInt64) (l h : F) (hl : l.val < 2) (hh : h.val < 2) :
    (pack (word x) + pack (word y) + pack (word t)) -
        (pack (word z) + Fin.ofNat q (2^64) * (l + 2*h)) = 0 ↔
      x.toNat + y.toNat + t.toNat = z.toNat + 2^64 * (l.val + 2*h.val) := by
  have carry : l + 2*h = fp (l.val + 2*h.val) := by
    rw [← fp_add, ← fp_mul, fp_val, fp_val]
    rfl
  rw [sub_eq_zero, pack_word, pack_word, pack_word, pack_word, carry]
  change fp x.toNat + fp y.toNat + fp t.toNat =
    fp z.toNat + fp (2^64) * fp _ ↔ _
  rw [fp_add, fp_add, fp_mul, fp_add]
  have left : x.toNat + y.toNat + t.toNat < q := by
    have := x.toNat_lt
    have := y.toNat_lt
    have := t.toNat_lt
    unfold q
    omega
  have right : z.toNat + 2^64 * (l.val + 2*h.val) < q := by
    have := z.toNat_lt
    unfold q
    omega
  simp only [fp, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right]

/-- Uniqueness of both the low 64 bits and the two carry bits.
Use a zero third operand for an ordinary two-word addition. -/
theorem addition_iff (x y t : UInt64) (s : Addition) :
    (s.gates (word x) (word y) (word t)).all (· == 0) = true ↔ s = addition x y t := by
  let n := x.toNat + y.toNat + t.toNat
  have total : n < 3 * 2^64 := by
    have := x.toNat_lt
    have := y.toNat_lt
    have := t.toNat_lt
    unfold n
    omega
  have sum : (x+y+t).toNat = n % 2^64 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_add_mod]
  simp only [Addition.gates, List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true,
    beq_iff_eq, bit_iff, and_true]
  constructor
  · obtain ⟨w, l, h⟩ := s
    rintro ⟨bits, hl, hh, eq⟩
    obtain ⟨z, rfl⟩ := (bitGates_iff w).mp bits
    change l.val < 2 at hl
    change h.val < 2 at hh
    have hz : n = z.toNat + 2^64 * (l.val + 2*h.val) := (balance x y t z l h hl hh).mp eq
    have := z.toNat_lt
    have out : z = x+y+t := UInt64.toNat_inj.mp (by omega)
    have lo : l = Fin.ofNat q (n / 2^64 % 2) := by
      apply Fin.ext
      rw [Fin.val_ofNat]
      unfold q
      omega
    have hi : h = Fin.ofNat q (n / 2^64 / 2) := by
      apply Fin.ext
      rw [Fin.val_ofNat]
      unfold q
      omega
    rw [out, lo, hi]
    rfl
  · rintro rfl
    let l := Fin.ofNat q (n / 2^64 % 2)
    let h := Fin.ofNat q (n / 2^64 / 2)
    have hl : l.val < 2 := by simp only [l, Fin.val_ofNat, q]; omega
    have hh : h.val < 2 := by simp only [h, Fin.val_ofNat, q]; omega
    refine ⟨(bitGates_iff _).mpr ⟨x+y+t, rfl⟩, hl, hh, (balance x y t _ l h hl hh).mpr ?_⟩
    change n = (x+y+t).toNat + 2^64 * (l.val + 2*h.val)
    simp only [sum, l, h, Fin.val_ofNat, q]
    omega

theorem Half.check_iff (s : Half) (rd rb : UInt64)
    (hd : 0 < rd.toNat ∧ rd.toNat < 64) (hb : 0 < rb.toNat ∧ rb.toNat < 64)
    (a b c d x : UInt64) :
    (s.gates rd rb (word a) (word b) (word c) (word d) (word x)).all (· == 0) = true ↔
      s = half rd rb a b c d x := by
  obtain ⟨sa, sd, sc, sb⟩ := s
  simp only [gates, List.all_append, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨ac, dc⟩, cc⟩, bc⟩
    obtain rfl := (addition_iff a b x sa).mp ac
    obtain rfl := (xor_iff rd hd.1 hd.2 d (a+b+x) sd).mp dc
    obtain rfl := (addition_iff c (rotR64 (d ^^^ (a+b+x)) rd) 0 sc).mp cc
    simp only [addition, UInt64.add_zero] at bc
    have good := (xor_iff rb hb.1 hb.2 b _ sb).mp bc
    rw [good]
    rfl
  · intro eq
    cases eq
    refine ⟨⟨⟨(addition_iff ..).mpr rfl, ?_⟩, (addition_iff ..).mpr rfl⟩, ?_⟩
    · exact (xor_iff rd hd.1 hd.2 d (a+b+x) _).mpr rfl
    · simp only [addition, UInt64.add_zero]
      exact (xor_iff rb hb.1 hb.2 b _ _).mpr rfl

theorem Row.check_iff (r : Row) (a b c d x y : UInt64) :
    r.check a b c d x y = true ↔ r = witness a b c d x y := by
  obtain ⟨s, t⟩ := r
  let f := half 32 24 a b c d x
  change ((s.gates 32 24 (word a) (word b) (word c) (word d) (word x) ++
      t.gates 16 63 s.a.out s.b s.c.out s.d (word y)).all (· == 0) = true) ↔
    Row.mk s t = Row.mk f (half 16 63 f.result.1 f.result.2.1 f.result.2.2.1 f.result.2.2.2 y)
  rw [List.all_append, Bool.and_eq_true, Half.check_iff _ _ _ (by decide) (by decide),
    Row.mk.injEq]
  refine and_congr_right fun eq => ?_
  subst s
  simp only [f, half, Half.result, addition, value_word]
  exact Half.check_iff t 16 63 (by decide) (by decide) _ _ _ _ _

theorem complete (a b c d x y : UInt64) :
    (witness a b c d x y).check a b c d x y = true := (Row.check_iff ..).mpr rfl

theorem witness_result (a b c d x y : UInt64) :
    (witness a b c d x y).result = Cryptix.CertiBlake2b.mix a b c d x y := by
  simp only [witness, Row.result, Half.result, half, addition, value_word, UInt64.add_zero, mix]

/-- Every passing row has the four native outputs in order. -/
theorem Row.sound (r : Row) (a b c d x y : UInt64) (h : r.check a b c d x y = true) :
    r.result = Cryptix.CertiBlake2b.mix a b c d x y := by
  rw [(r.check_iff ..).mp h, witness_result]

end Cryptix.CertiAkita.OuterBlake
