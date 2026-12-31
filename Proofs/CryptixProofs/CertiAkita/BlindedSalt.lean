import CryptixProofs.CertiAkita.BlindedSaltHybrid
import CryptixProofs.CertiWHIR.Theory.WhirZk

/-!
# Query privacy under independent hidden 64-byte salts

A row has one uniformly random 64-byte salt. A query may guess one
salt for each row. The modified oracle agrees with the reference on
every query that misses all those guesses. This is a conditional
finite-oracle statement. Applying it to a protocol requires an
independent reference experiment and a proof of that agreement.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Salt

open Cryptix.CertiWHIR.WhirZk Cryptix.CertiFRI.Oracle.Program Observer

/-- The 64-byte sample space shared with the classical salted WHIR game. -/
abbrev Salt64 := Cryptix.CertiWHIR.WhirZk.Salt64

theorem numeric {n q : ℕ} (rows : n ≤ 2^24) (queries : q ≤ 2^64) :
    2 * q * Real.sqrt ((n : ℝ) / Fintype.card Salt64) ≤ 1 / (2:ℝ)^179 := by
  have nr : (n : ℝ) ≤ 2^24 := by exact_mod_cast rows
  have qr : (q : ℝ) ≤ 2^64 := by exact_mod_cast queries
  have root : Real.sqrt ((n : ℝ) / Fintype.card Salt64) ≤ 1 / (2:ℝ)^244 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    refine (div_le_div_of_nonneg_right nr (Nat.cast_nonneg _)).trans_eq ?_
    rw [card_salt64, Nat.cast_pow, Nat.cast_ofNat, show 512 = 24 + 244*2 by decide,
      pow_add, pow_mul, div_pow, one_pow, ← div_div, div_self (by positivity)]
  calc
    _ ≤ 2 * (2:ℝ)^64 * (1 / (2:ℝ)^244) :=
      mul_le_mul (mul_le_mul_of_nonneg_left qr (by norm_num)) root
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by norm_num

variable {I X W Y S : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype W]
  (obs : Strategy X W Y) (ψ : Aux X W) (q : ℕ) (H : X → Y)

section Generic

variable [Fintype S] [Nonempty S] (G : (I → S) → X → Y) (decode : X → I → Option S)
  (agree : ∀ σ x, (∀ i, decode x i ≠ some (σ i)) → G σ x = H x)
include agree

/-- Average over the entire salt vector. Only the reference execution
must be independent of the salts. -/
theorem avg_salted :
    avg (fun σ => |accept obs ψ q (G σ) - accept obs ψ q H|) ≤
      2 * q * Real.sqrt ((Fintype.card I : ℝ) / Fintype.card S) :=
  avg_gap obs ψ q H G (guessed decode)
    (fun σ x h => agree σ x (fun i e => h ⟨i,e⟩)) (guessed_rare decode)

theorem salted :
    |avg (fun σ => accept obs ψ q (G σ)) - accept obs ψ q H| ≤
      2 * q * Real.sqrt ((Fintype.card I : ℝ) / Fintype.card S) :=
  gap obs ψ q H G (guessed decode)
    (fun σ x h => agree σ x (fun i e => h ⟨i,e⟩)) (guessed_rare decode)

end Generic

variable (G : (I → Salt64) → X → Y) (decode : X → I → Option Salt64)
  (agree : ∀ σ x, (∀ i, decode x i ≠ some (σ i)) → G σ x = H x)
  (rows : Fintype.card I ≤ 2^24) (queries : q ≤ 2^64)

include agree rows queries in
theorem avg_gap64 :
    avg (fun σ => |accept obs ψ q (G σ) - accept obs ψ q H|) ≤ 1 / (2:ℝ)^179 :=
  (avg_salted obs ψ q H G decode agree).trans (numeric rows queries)

include agree rows queries in
theorem gap64 :
    |avg (fun σ => accept obs ψ q (G σ)) - accept obs ψ q H| ≤ 1 / (2:ℝ)^179 :=
  (salted obs ψ q H G decode agree).trans (numeric rows queries)

include rows queries in
/-- The key format may instead be specified by a salt-injective
encoder per row. Cross-row disjointness is unnecessary for this bound. -/
theorem gap64_of_injective (location : I → Salt64 → X)
    (inj : ∀ i, Function.Injective (location i))
    (off : ∀ σ x, (∀ i, x ≠ location i (σ i)) → G σ x = H x) :
    |avg (fun σ => accept obs ψ q (G σ)) - accept obs ψ q H| ≤ 1 / (2:ℝ)^179 := by
  refine gap64 obs ψ q H G (fun x i => some (Function.invFun (location i) x))
    (fun σ x miss => off σ x (fun i e => miss i ?_)) rows queries
  rw [e, Function.leftInverse_invFun (inj i) (σ i)]

end Cryptix.CertiAkita.BlindedHop.Salt
