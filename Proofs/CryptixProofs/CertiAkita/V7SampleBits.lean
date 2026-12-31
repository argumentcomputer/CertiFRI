import CryptixProofs.CertiAkita.V7SamplePhysical

/-!
# Ordered low-bit samples from the v7 challenger

A call to sampleBits consumes one complete word even for zero bits.
The separate checkWitness shortcut for zero difficulty observes the
witness and skips the call. Every requested width up to 32 uses only
the low 32 bits of its own word.
-/

namespace Cryptix.CertiAkita.V7Sample

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7

def pad32 (w : UInt64) : Fin (2^32) := Fin.ofNat (2^32) w.toNat

theorem pad_mod (w : UInt64) {bits : ℕ} (le : bits ≤ 32) :
    (pad32 w).val % 2^bits = w.toNat % 2^bits := by
  rw [pad32,Fin.val_ofNat,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)]

private theorem mask {bits : ℕ} (le : bits ≤ 32) (w : UInt64) :
    (w &&& (((1 : UInt64) <<< bits.toUInt64) - 1)).toNat = w.toNat % 2^bits := by
  have small : bits < 64 := by omega
  have exactShift : ((1 : UInt64) <<< bits.toUInt64).toNat = 2^bits := by
    rw [UInt64.toNat_shiftLeft,UInt64.toNat_one,Nat.toUInt64_eq,UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show bits < 2^64 by omega),Nat.mod_eq_of_lt small,
      Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) small)]
  have pos : (1 : UInt64) ≤ ((1 : UInt64) <<< bits.toUInt64) := by
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_one,exactShift]
    exact Nat.one_le_pow _ _ two_pos
  rw [UInt64.toNat_and,UInt64.toNat_sub_of_le _ _ pos,exactShift,UInt64.toNat_one,
    Nat.and_two_pow_sub_one_eq_mod]

theorem sample_next (c : V7Challenger) (bits : ℕ) :
    (c.sampleBits bits).1 = c.sampleU64.1 := by
  unfold V7Challenger.sampleBits
  dsimp only
  split <;> rfl

theorem sample_bits (c : V7Challenger) {bits : ℕ} (le : bits ≤ 32) :
    (c.sampleBits bits).1 = c.sampleU64.1 ∧
      (c.sampleBits bits).2.toNat = c.sampleU64.2.toNat % 2^bits := by
  refine ⟨sample_next ..,?_⟩
  unfold V7Challenger.sampleBits
  dsimp only
  split
  · next zero => simp [beq_iff_eq.mp zero,Nat.mod_one]
  · exact mask le _

theorem sample_at (c : V7Challenger) (i : ℕ) {bits : ℕ} (le : bits ≤ 32) :
    ((after i c).sampleBits bits).1 = after (i+1) c ∧
    ((after i c).sampleBits bits).2.toNat = (pad32 (wordAt i c)).val % 2^bits := by
  rw [after_add i 1,pad_mod _ le]
  have word : wordAt i c = (after i c).sampleU64.2 := word_after i 0 c
  rw [word]
  exact sample_bits _ le

theorem first_bits {c : V7Challenger} (start : Boundary c) {bits : ℕ} (le : bits ≤ 32) :
    (c.sampleBits bits).2.toNat = (pad32 (block c.flushIfPending 0).w0).val % 2^bits := by
  have word : c.sampleU64.2 = (block c.flushIfPending 0).w0 :=
    word_at_block start 0 (i := 0) (by decide)
  rw [(sample_bits c le).2,word,pad_mod _ le]

theorem zero_bits (c : V7Challenger) : c.sampleBits 0 = (c.sampleU64.1,0) := by
  simp [V7Challenger.sampleBits]

theorem zero_check (c : V7Challenger) (a : Goldilocks) :
    c.checkWitness 0 a = (c.observeBase a,true) := rfl

def sequential (c : V7Challenger) : List ℕ → V7Challenger × List ℕ
  | [] => (c,[])
  | b :: bs =>
    let step := c.sampleBits b
    let rest := sequential step.1 bs
    (rest.1,step.2.toNat :: rest.2)

theorem ordered (c : V7Challenger) (widths : List ℕ)
    (small : ∀ b ∈ widths, b ≤ 32) :
    sequential c widths =
      (after widths.length c,List.ofFn fun i : Fin widths.length =>
        (pad32 (wordAt i.val c)).val % 2 ^ widths.get i) := by
  induction widths generalizing c with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨le,rest⟩ := List.forall_mem_cons.mp small
    rw [sequential]
    dsimp only
    rw [(sample_bits c le).1,ih _ rest,(sample_bits c le).2,←pad_mod _ le]
    simp only [List.length_cons,List.ofFn_succ,after]
    rfl

theorem lane_bits {c : V7Challenger} (start : Boundary c) (j : ℕ) (i : Fin 8)
    {bits : ℕ} (le : bits ≤ 32) :
    ((after (8*j+i.val) c).sampleBits bits).2.toNat =
      (pad32 (digest64EquivFun (block c.flushIfPending j) i)).val % 2^bits := by
  rw [(sample_at _ _ le).2,word_at_block start j i.isLt]
  apply congrArg (fun w => (pad32 w).val % 2^bits)
  generalize block c.flushIfPending j = d
  fin_cases i <;> rfl

theorem check_positive (c : V7Challenger) (a : Goldilocks) {bits : ℕ}
    (pos : 0 < bits) (le : bits ≤ 32) :
    (c.checkWitness bits a).2 = true ↔
      (pad32 (block (c.observeBase a).flushIfPending 0).w0).val % 2^bits = 0 := by
  have start : Boundary (c.observeBase a) := boundary_observe _ _
  have low := first_bits start le
  simp only [V7Challenger.checkWitness,beq_iff_eq,Nat.ne_of_gt pos,ite_false]
  rw [←UInt64.toNat_inj,low,UInt64.toNat_zero]

end Cryptix.CertiAkita.V7Sample
