import CryptixProofs.CertiAkita.V7Budget
import Cryptix.CertiAkita.V7Profile
import CryptixProofs.CertiAkita.LinkedStreamBound
import CryptixProofs.CertiAkita.LinkedPathBound
import CryptixProofs.CertiAkita.V7WirePrice

/-!
# Three physical prices for the pinned prefix of a v7 batch

The rates are exactly the first three pinned state errors, on the
system capped at its public key's degree. They include no row or
digest simplification. The numerical estimates do not by themselves
identify any verifier event with a linked path.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PinPrice

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark

set_option exponentiation.threshold 1024

def zRate (b : BatchBounds) : ℝ :=
  ((10:ℕ).choose 2 * b.rows : ℕ) / Fintype.card Fp5Model

def betaRate (b : BatchBounds) : ℝ :=
  (2 * rowItemBound b.toBounds : ℕ) / Fintype.card Fp5Model

def gammaRate (sys : System5) (b : BatchBounds) : ℝ :=
  (2 * rowItemBound b.toBounds * lenBound (Profile.capped sys) b.toBounds : ℕ) /
    Fintype.card Fp5Model

def total (sys : System5) (b : BatchBounds) (Q : ℕ) :=
  Qrom.Linked.price Q (zRate b) + Qrom.Chain.price Q 3 (betaRate b) +
    Qrom.Chain.price Q 4 (gammaRate sys b)

theorem pinned (sys : System5) (b : BatchBounds) :
    let e := pinPrefixErr (K := Fp5Model) (Profile.capped sys) b.toBounds 10
    zRate b = e 0 ∧ betaRate b = e 1 ∧ gammaRate sys b = e 2 := ⟨rfl,rfl,rfl⟩

theorem z_nonneg (b : BatchBounds) : 0 ≤ zRate b := by unfold zRate; positivity

theorem beta_nonneg (b : BatchBounds) : 0 ≤ betaRate b := by unfold betaRate; positivity

theorem gamma_nonneg (sys : System5) (b : BatchBounds) :
    0 ≤ gammaRate sys b := by unfold gammaRate; positivity

private theorem small (n : ℕ) (h : 4 * 2^261 * n ≤ 3 * Goldilocks.order^5) :
    (n:ℝ) / Fintype.card Fp5Model ≤ (3/4:ℝ) / 2^261 := by
  have cast : (4:ℝ) * 2^261 * n ≤ 3 * (Goldilocks.order:ℝ)^5 := by exact_mod_cast h
  rw [Fp5Model.card_fp5Model,Nat.cast_pow]
  have pos : 0 < (Goldilocks.order:ℝ)^5 := by unfold Goldilocks.order; positivity
  rw [div_le_iff₀ pos]
  linarith only [cast]

theorem rates {sys : System5} {b : BatchBounds} (prepared : Profile.prepared sys b = true) :
    let c := (3/4:ℝ) / 2^261
    zRate b ≤ c ∧ betaRate b ≤ c ∧ gammaRate sys b ≤ c := by
  have h := Budget.valid ((Profile.prepared_iff ..).mp prepared).2.2
  exact ⟨small _ h.pin,small _ h.beta,small _ h.gamma⟩

/-- Isolate the extra price of discovering a recorded link and the
constant recording loss. At this cap their combined coefficient is
at most 2⁻¹⁸⁶, relative to the same query share. -/
theorem estimate {sys : System5} {b : BatchBounds} {Q N : ℕ}
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    total sys b Q ≤
      (8 * 2^256 * (zRate b + betaRate b + gammaRate sys b) + 1/2^186) * WireHash.share N := by
  have smallN : (N:ℝ) ≤ 2^64 := by exact_mod_cast cap
  have h3 : ((Q+3:ℕ):ℝ) ≤ N := by exact_mod_cast (show Q+3 ≤ N by omega)
  have h4 : ((Q+1+3:ℕ):ℝ) ≤ N := by exact_mod_cast (show Q+1+3 ≤ N by omega)
  have h5 : ((Q+1+4:ℕ):ℝ) ≤ N := by exact_mod_cast (show Q+1+4 ≤ N by omega)
  have step {a e k : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hk : 0 ≤ k)
      (size : a ≤ N) (rate : k ≤ 2*a/2^512) :
      8*a^2*max e k ≤ 8*(N:ℝ)^2*(e + 2*2^64/2^512) := by
    have bound : max e k ≤ e + 2*2^64/2^512 := by
      refine max_le (le_add_of_nonneg_right (by positivity)) ?_
      refine rate.trans (le_trans ?_ (le_add_of_nonneg_left he))
      gcongr
      exact size.trans smallN
    gcongr
  have z := step (a := ((Q+3:ℕ):ℝ)) (by positivity) (z_nonneg b)
    (k := ((Q+3:ℕ):ℝ)/2^512) (by positivity) h3
    (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have beta := step (a := ((Q+1+3:ℕ):ℝ)) (by positivity) (beta_nonneg b)
    (k := 2*((Q+1+3:ℕ):ℝ)/2^512) (by positivity) h4 le_rfl
  have gamma := step (a := ((Q+1+4:ℕ):ℝ)) (by positivity) (gamma_nonneg sys b)
    (k := 2*((Q+1+4:ℕ):ℝ)/2^512) (by positivity) h5 le_rfl
  have one : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have sq : (1:ℝ) ≤ (N:ℝ)^2 := one_le_pow₀ one
  unfold total Qrom.Linked.price Qrom.Chain.price WireHash.share
  dsimp only
  norm_num only [Nat.cast_ofNat]
  linarith only [z,beta,gamma,sq]

theorem bounded {sys : System5} {b : BatchBounds} {Q N : ℕ}
    (prepared : Profile.prepared sys b = true) (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    total sys b Q ≤ 145/256 * WireHash.share N := by
  obtain ⟨z,beta,gamma⟩ := rates prepared
  refine (estimate cost cap).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith only [z,beta,gamma]

end Cryptix.CertiAkita.V7.PinPrice
