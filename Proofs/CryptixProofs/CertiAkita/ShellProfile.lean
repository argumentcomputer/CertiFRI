import Cryptix.CertiAkita.ShellProfile
import CryptixProofs.CertiAkita.Digest
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced

/-!
# Uniform digest sampling of the pinned signed unit shells

The executable slot is a balanced projection of the digest. Each output
of the injective slot decoder therefore has probability at most `2^(-k)`.
The result concerns one unfiltered answer at a fixed profile.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell

open Cryptix.CertiBlake2b Cryptix.CertiFRI.Oracle

set_option exponentiation.threshold 512

theorem choose_eq (d w : ℕ) : Sparse.choose d w = d.choose w := by
  induction d generalizing w with
  | zero =>
    cases w with
    | zero => rw [Sparse.choose_zero, Nat.choose_zero_right]
    | succ w =>
      rw [Nat.choose_zero_succ]
      by_contra hn
      have h := (Sparse.unrank_spec 0 (w+1) 0 (Nat.pos_of_ne_zero hn)).1
      simp [Sparse.unrank] at h
  | succ d ih =>
    cases w with
    | zero => rw [Sparse.choose_zero, Nat.choose_zero_right]
    | succ w => rw [Sparse.choose_succ, Nat.choose_succ_succ, ih, ih]

private theorem choose_increasing (d w u : ℕ) (hw : w ≤ u) (hu : u ≤ d/2) :
    d.choose w ≤ d.choose u := by
  induction hw with
  | refl => exact le_rfl
  | step h ih =>
    exact (ih (Nat.le_of_succ_le hu)).trans (Nat.choose_le_succ_of_lt_half_left hu)

/-- Each profile uses the least weight achieving a 265-bit slot for its
dimension and the signed unit alphabet. -/
theorem Profile.minimal_weight (p : Profile) (w : ℕ) (lt : w < p.w) :
    2^w * Sparse.choose p.d w < 2^265 := by
  refine lt_of_le_of_lt ?_ p.predecessor
  have le : w ≤ p.w-1 := by omega
  rw [choose_eq, choose_eq]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le)
    (choose_increasing _ _ _ le (by cases p <;> decide))

private def join (m n : ℕ) : Fin (2^m) × Fin (2^n) ≃ Fin (2^(m+n)) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans
    (finCongr (by rw [← Nat.pow_add, Nat.add_comm])))

private def takeHigh (p : Profile) (w : Qrom.Word × Qrom.Word) : Fin (2^p.high) :=
  ⟨w.1.val % 2^p.high, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private theorem takeHigh_balanced (p : Profile) : Balanced (takeHigh p) :=
  (Balanced.finMod (w := 128) (p.high_le.trans (by decide))).comp Balanced.fst

private theorem high_eq (p : Profile) (d : Digest64) :
    (Qrom.unpack d).2.2.1.val % 2^p.high = d.w4.toNat % 2^p.high := by
  have low : (Qrom.unpack d).2.2.1.val % 2^64 = d.w4.toNat := by
    change (d.w4.toNat + 2^64 * d.w5.toNat) % 2^64 = d.w4.toNat
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.w4.toNat_lt]
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 p.high_le), low]

/-- The first two 128-bit words are kept in full. In the remaining pair
of words, only the required low bits of the first word enter the slot. -/
theorem slot_balanced (p : Profile) : Balanced (slot p) := by
  let parts : Digest64 ≃ (Qrom.Word × Qrom.Word) × (Qrom.Word × Qrom.Word) :=
    Qrom.words.trans (Equiv.prodAssoc _ _ _).symm
  have pair := (Balanced.of_equiv (join 128 128)).prodMap (takeHigh_balanced p)
  have combined := (Balanced.of_equiv (join 256 p.high)).comp
    (pair.comp (Balanced.of_equiv parts))
  refine combined.congr fun d => Fin.ext ?_
  let lo := (Qrom.unpack d).1.val + 2^128 * (Qrom.unpack d).2.1.val
  change lo + 2^256 * ((Qrom.unpack d).2.2.1.val % 2^p.high) =
    lo + 2^256 * (d.w4.toNat % 2^p.high)
  rw [high_eq]

/-- A fixed output admits at most one slot, counting all unused digest bits. -/
theorem draw_rate_bits (p : Profile) (v : Vector F p.d) :
    FractionLE (fun d : Digest64 => draw p d = v) (1 / (2 : ℝ)^p.k) := by
  have inj : Function.Injective (decode p.d p.w p.k) :=
    fun _ _ h => decode_injective p.d p.w p.k p.bounds.1 h
  have rate := (FractionLE.of_injective inj v).comap (slot_balanced p)
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at rate
  exact rate

/-- A single upper bound shared by all four profiles. -/
theorem draw_rate (p : Profile) (v : Vector F p.d) :
    FractionLE (fun d : Digest64 => draw p d = v) (1 / (2 : ℝ)^265) := by
  refine (draw_rate_bits p v).mono_right ?_
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) p.min_bits)

end Cryptix.CertiAkita.Fp128.UnitShell
