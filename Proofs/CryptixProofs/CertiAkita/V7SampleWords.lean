import CryptixProofs.CertiAkita.V7Sample
import CryptixProofs.CertiFRI.P3.DigestCard
import CryptixProofs.CertiFRI.P3.GoldilocksExt5

/-!
# Independent block experiment for the v7 sampler

Split an array of independent uniform 512-bit values in precisely the
order used by the v7 squeeze buffer. This bijection transfers the
word experiments at a block boundary. It says nothing about whether
the hash calls on a given transcript supply independent blocks.
-/

namespace Cryptix.CertiAkita.V7Sample

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle.Program (avg)

abbrev Blocks (m : ℕ) := Fin m → Digest64

variable {m : ℕ}

def words (b : Blocks m) : Tape (m*8) := fun i =>
  (digest64Words (b ⟨i.val/8,by omega⟩)).getD (i.val%8) 0

private theorem lane (d : Digest64) (j : Fin 8) :
    (digest64Words d).getD j.val 0 = digest64EquivFun d j := by
  fin_cases j <;> rfl

theorem word_at (b : Blocks m) (i : Fin (m*8)) :
    words b i = digest64EquivFun (b ⟨i.val/8,by omega⟩) ⟨i.val%8,by omega⟩ :=
  lane (b ⟨i.val/8,by omega⟩) ⟨i.val%8,by omega⟩

def unpack (m : ℕ) : Blocks m ≃ Tape (m*8) where
  toFun := words
  invFun t j := digest64EquivFun.symm fun i => t ⟨8*j.val+i.val,by omega⟩
  left_inv b := by
    funext j
    apply digest64EquivFun.injective
    funext i
    rw [Equiv.apply_symm_apply,word_at]
    dsimp only
    have q : (8*j.val+i.val)/8 = j.val := by omega
    have r : (8*j.val+i.val)%8 = i.val := by omega
    simp [q,r]
  right_inv t := by
    funext i
    rw [word_at,Equiv.apply_symm_apply]
    congr 1
    apply Fin.ext
    dsimp only
    omega

theorem words_average (m : ℕ) (f : Tape (m*8) → ℝ) :
    avg (fun b : Blocks m => f (words b)) = avg f := by
  unfold avg
  rw [Fintype.card_congr (unpack m)]
  exact congrArg (· / _) (Equiv.sum_comp (unpack m) f)

theorem base_blocks :
    avg (fun b : Blocks 8 => if base 64 (words b) = none then (1 : ℝ) else 0) = exhaust64 ∧
    ∀ x : Goldilocks, avg (fun b : Blocks 8 =>
      if base 64 (words b) = some x then (1 : ℝ) else 0) =
        (1 - exhaust64) / Goldilocks.order := by
  constructor
  · exact (words_average 8 (fun t => if base 64 t = none then (1 : ℝ) else 0)).trans base64.1
  · intro x
    exact (words_average 8 (fun t => hit x (base 64 t))).trans (base64.2 x)

theorem ext_blocks :
    avg (fun b : Blocks 40 => if ext 64 (words b) = none then (1 : ℝ) else 0) =
      1 - (1 - exhaust64) ^ 5 ∧
    ∀ x : GoldilocksExt5, avg (fun b : Blocks 40 =>
      if ext 64 (words b) = some x then (1 : ℝ) else 0) =
        ((1 - exhaust64) / Goldilocks.order) ^ 5 := by
  constructor
  · exact (words_average 40 (fun t => if ext 64 t = none then (1 : ℝ) else 0)).trans ext64.1
  · intro x
    exact (words_average 40 (fun t => hit x (ext 64 t))).trans (ext64.2 x)

private def canonical (x : GoldilocksField) : Goldilocks :=
  Goldilocks.ofUInt64 x.val.toUInt64

private theorem canonical_eq (x : GoldilocksField) : (canonical x).toZMod = x := by
  have lt : x.val < 2^64 := (ZMod.val_lt x).trans (by decide)
  rw [canonical,Goldilocks.toZMod_ofUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt lt,
    ZMod.natCast_zmod_val]

private def fromModel (x : Fp5Model) : GoldilocksExt5 :=
  ⟨canonical x.c0,canonical x.c1,canonical x.c2,canonical x.c3,canonical x.c4⟩

private theorem model_right (x : Fp5Model) : (fromModel x).toModel = x := by
  simp only [fromModel,GoldilocksExt5.toModel,canonical_eq]

/-- Every modeled field element is represented by exactly one executable
quintic element. -/
def model : GoldilocksExt5 ≃ Fp5Model where
  toFun := GoldilocksExt5.toModel
  invFun := fromModel
  left_inv x := decide_eq_true_eq.mp ((GoldilocksExt5.beq_iff_toModel _ _).mpr
    (model_right x.toModel))
  right_inv := model_right

def extModel (b : Blocks 40) : Option Fp5Model :=
  (ext 64 (words b)).map GoldilocksExt5.toModel

private theorem point_iff (v : Option GoldilocksExt5) (x : Fp5Model) :
    v.map GoldilocksExt5.toModel = some x ↔ v = some (model.symm x) := by
  cases v with
  | none => simp
  | some a =>
    rw [Option.map_some,Option.some.injEq,Option.some.injEq]
    exact model.eq_symm_apply.symm

theorem extModel_mass (x : Fp5Model) :
    avg (fun b : Blocks 40 => if extModel b = some x then (1 : ℝ) else 0) =
      (1 - exhaust64)^5 / (Fintype.card Fp5Model : ℝ) := by
  simp only [extModel,point_iff]
  rw [ext_blocks.2 (model.symm x),Fp5Model.card_fp5Model,Nat.cast_pow,div_pow]

theorem extModel_le (x : Fp5Model) :
    avg (fun b : Blocks 40 => if extModel b = some x then (1 : ℝ) else 0) ≤
      1 / (Fintype.card Fp5Model : ℝ) := by
  rw [extModel_mass]
  have lo : 0 ≤ exhaust64 := by rw [exhaust64_eq];positivity
  have hi : exhaust64 ≤ 1 := exhaust64_lt.le.trans (one_div_le_one_div_of_le
    (by norm_num : (0 : ℝ) < 1) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) |>.trans (by norm_num))
  exact div_le_div_of_nonneg_right
    (pow_le_one₀ (sub_nonneg.mpr hi) (sub_le_self 1 lo)) (Nat.cast_nonneg _)

theorem extModel_none :
    avg (fun b : Blocks 40 => if extModel b = none then (1 : ℝ) else 0) =
      1 - (1 - exhaust64)^5 := by
  simpa only [extModel,Option.map_eq_none_iff] using ext_blocks.1

theorem extModel_none_lt :
    avg (fun b : Blocks 40 => if extModel b = none then (1 : ℝ) else 0) < 5 / 2 ^ 2048 := by
  rw [extModel_none,←ext64.1,show (2048 : ℕ) = 32*64 from rfl]
  change avg (fun t : Tape (5*64) => if ext 64 t = none then (1 : ℝ) else 0) < 5 / 2 ^ (32*64)
  generalize h : (64 : ℕ) = n
  exact ext_lt (n := n) (by omega)

end Cryptix.CertiAkita.V7Sample
