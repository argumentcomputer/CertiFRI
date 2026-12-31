import CryptixProofs.CertiAkita.V7PinPriceLive

/-!
# Numerical cost through the two main shard challenges

Append the constraint and out-of-domain turns to the actual three
pinned-prefix prices. The five field fractions agree with the original
pinned state errors at indices zero through four. The total charges
paths of depths two through six, including each recording term.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.MainPrice

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)

set_option exponentiation.threshold 1024

def alphaRate (sys : System5) : ℝ :=
  (10 * (constraintBound (Profile.capped sys) 5 - 1) : ℕ) / Fintype.card Fp5Model

def zetaRate (sys : System5) : ℝ :=
  (10 * zetaBound (Profile.capped sys) + cosetBound (Profile.capped sys) : ℕ) /
    Fintype.card Fp5Model

def total (sys : System5) (b : BatchBounds) (Q : ℕ) :=
  PinPrice.total sys b Q + Qrom.Chain.price Q 5 (alphaRate sys) +
    Qrom.Chain.price Q 6 (zetaRate sys)

theorem alpha_nonneg (sys : System5) : 0 ≤ alphaRate sys := by unfold alphaRate; positivity

theorem zeta_nonneg (sys : System5) : 0 ≤ zetaRate sys := by unfold zetaRate; positivity

theorem alpha_eq (sys : System5) :
    alphaRate sys = 10 * (((constraintBound (Profile.capped sys) 5 - 1 : ℕ):ℝ) /
      Fintype.card Fp5Model) := by
  rw [alphaRate,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]

theorem zeta_eq (sys : System5) :
    zetaRate sys = 10 * ((zetaBound (Profile.capped sys) : ℝ) / Fintype.card Fp5Model) +
      (cosetBound (Profile.capped sys) : ℝ) / Fintype.card Fp5Model := by
  rw [zetaRate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_assoc]

theorem round_errors (sys : System5) (b : BatchBounds) (pcs : ℝ) :
    let e := roundErrP starkModel (Profile.capped sys) b.toBounds 10 pcs
    PinPrice.zRate b = e 0 ∧ PinPrice.betaRate b = e 1 ∧
    PinPrice.gammaRate sys b = e 2 ∧ alphaRate sys = e 3 ∧ zetaRate sys = e 4 := by
  obtain ⟨z,beta,gamma⟩ := PinPrice.pinned sys b
  simp only [roundErrP,z,beta,gamma]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show roundErrJ starkModel (Profile.capped sys) 10 pcs (0-1) = 0 from rfl,add_zero]
  · rw [show roundErrJ starkModel (Profile.capped sys) 10 pcs (1-1) = 0 from rfl,add_zero]
  · rw [show roundErrJ starkModel (Profile.capped sys) 10 pcs (2-1) = 0 from rfl,add_zero]
  · rw [show pinPrefixErr (K := Fp5Model) (Profile.capped sys) b.toBounds 10 3 = 0 from rfl,
      zero_add,alpha_eq]
    rfl
  · rw [show pinPrefixErr (K := Fp5Model) (Profile.capped sys) b.toBounds 10 4 = 0 from rfl,
      zero_add,zeta_eq]
    rfl

/-- Executable numerator for the five extension-field rates, with all natural
numbers retained exactly. -/
def tally (sys : System5) (b : BatchBounds) : ℕ :=
  let s := Profile.capped sys
  45*b.rows + 2*Admissible.rowItemBound b +
    2*Admissible.rowItemBound b*Admissible.lenBound s b +
    10*(Admissible.constraintBound s 5 - 1) +
    (10*Admissible.zetaBound s + Admissible.cosetBound s)

theorem rates (sys : System5) (b : BatchBounds) :
    PinPrice.zRate b + PinPrice.betaRate b + PinPrice.gammaRate sys b +
      alphaRate sys + zetaRate sys =
      (tally sys b:ℝ) / (Goldilocks.order:ℝ)^5 := by
  simp only [PinPrice.zRate,PinPrice.betaRate,PinPrice.gammaRate,alphaRate,zetaRate,
    Fp5Model.card_fp5Model,tally,Admissible.rowItemBound_eq,
    Admissible.lenBound_eq,Admissible.constraintBound_eq,Admissible.zetaBound_eq,
    Admissible.cosetBound_eq,show (10:ℕ).choose 2 = 45 from rfl]
  push_cast
  ring

/-- Coefficient relative to the physical query share. The last
summand bounds all five recording and linked-address costs. -/
def coefficient (n : ℕ) : ℝ :=
  8*2^256*((n:ℝ)/(Goldilocks.order:ℝ)^5) + 1/2^185

theorem estimate {sys : System5} {b : BatchBounds} {Q N : ℕ}
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    total sys b Q ≤ coefficient (tally sys b) * WireHash.share N := by
  have first := PinPrice.estimate (sys := sys) (b := b) cost cap
  have smallN : (N:ℝ) ≤ 2^64 := by exact_mod_cast cap
  have h6 : ((Q+1+5:ℕ):ℝ) ≤ N := by exact_mod_cast (show Q+1+5 ≤ N by omega)
  have h7 : ((Q+1+6:ℕ):ℝ) ≤ N := by exact_mod_cast (show Q+1+6 ≤ N by omega)
  have step {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (size : a ≤ N) :
      8*a^2*max e (2*a/2^512) ≤ 8*(N:ℝ)^2*(e + 2*2^64/2^512) := by
    have bound : max e (2*a/2^512) ≤ e + 2*2^64/2^512 := by
      refine max_le (le_add_of_nonneg_right (by positivity)) ?_
      refine le_trans ?_ (le_add_of_nonneg_left he)
      gcongr
      exact size.trans smallN
    gcongr
  have alpha := step (by positivity) (alpha_nonneg sys) h6
  have zeta := step (by positivity) (zeta_nonneg sys) h7
  have one : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have sq : (1:ℝ) ≤ (N:ℝ)^2 := one_le_pow₀ one
  rw [coefficient,← rates]
  unfold total Qrom.Chain.price
  unfold WireHash.share at first ⊢
  dsimp only
  norm_num only [Nat.cast_ofNat]
  linarith only [first,alpha,zeta,sq]

end Cryptix.CertiAkita.V7.MainPrice
