import CryptixProofs.CertiAkita.QuadShellSigns

/-!
# Pointwise fraction bounds for a p275 unit-shell draw

Each prescribed vector fixes at most one 267-bit signed rank.
The unused digest bits are unrestricted. This concerns a single
uniform digest and does not assign a distribution to a fixed hash.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadShell

open Cryptix.CertiBlake2b (Digest64)
open QuadField (F scalar)
open Cryptix.CertiFRI.Oracle (Balanced FractionLE)
set_option exponentiation.threshold 512


theorem draw_rate (v : Challenge) :
    FractionLE (fun d : Digest64 => draw d = v) (1 / (2 : ℝ)^267) := by
  have bound := (FractionLE.of_injective decode_injective v).comap slot_balanced
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at bound
  exact bound

theorem sign_rate (s : Fin (2^64)) :
    FractionLE (fun d : Digest64 => signWord (draw d) = s) (1 / (2 : ℝ)^64) := by
  have bound := (FractionLE.eq s).comap sign_balanced
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at bound
  exact bound

theorem rank_rate (r : Fin (2^203)) :
    FractionLE (fun d : Digest64 => supportRank (draw d) = r) (1 / (2 : ℝ)^203) := by
  have bound := (FractionLE.eq r).comap rank_balanced
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at bound
  exact bound

theorem list_rate (targets : List Challenge) :
    FractionLE (fun d : Digest64 => draw d ∈ targets)
      ((targets.length : ℝ) / 2^267) := by
  have bound := FractionLE.exists_mem_list (p := fun v d => draw d = v)
    targets (fun v _ => draw_rate v)
  rw [← mul_div_assoc,mul_one] at bound
  exact bound.mono_left fun d hit => ⟨draw d,hit,rfl⟩

end Cryptix.CertiAkita.QuadShell
