import CryptixProofs.CertiAkita.BlindedLeaf
import CryptixProofs.CertiAkita.BlindedSaltGood
import CryptixProofs.CertiAkita.BlindedSaltFresh

/-!
# Coupling at actual unindexed WHIR addresses

Condition on all publicly opened salts. If the hidden salts are fresh
then their leaf addresses are distinct even when the payloads coincide.
The only additional charge is the probability of freshness failure.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Leaf

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.WhirZk
open scoped Classical

open Observer

def rate : ℝ := 1/(2:ℝ)^179 + 1/(2:ℝ)^464

variable {I J B W : Type*} (rows : I → Payload) (shown : J → Salt64)
  (view : Oracle → (I → WhirQromY) → B)

theorem distinct (σ : I → Salt64) (fresh : Salt.Fresh shown σ) :
    Function.Injective (fun i => key (rows i) (σ i)) :=
  fun _ _ eq => fresh.1 (key_injective eq).2

theorem visible_key (p : Payload) (σ : I → Salt64) (fresh : Salt.Fresh shown σ)
    (i : I) (j : J) :
    key p (shown j) ≠ key (rows i) (σ i) :=
  fun eq => fresh.2 i j (key_injective eq.symm).2

/-- Once the hidden answers are supplied, the observation must ignore
the corresponding hidden locations. Opened leaves and internal nodes
satisfy this condition for fresh hidden salts. -/
def Off :=
  ∀ (σ : I → Salt64), Salt.Fresh shown σ → ∀ (G H : Oracle) (d : I → WhirQromY),
    (∀ x, (∀ i, x ≠ key (rows i) (σ i)) → G x = H x) → view G d = view H d

variable [Fintype I] [DecidableEq I] [Fintype J] [Fintype W]
  (obs : B → Strategy WhirQromX W WhirQromY)
  (aux : B → Aux WhirQromX W) (q : B → ℕ)

theorem coupling (size : Fintype.card I + Fintype.card J ≤ 2^24)
    (queries : ∀ b, q b ≤ 2^64) (off : Off rows shown view) :
    |Salt.real64 (fun i => key (rows i)) view obs aux q - Salt.ideal64 view obs aux q| ≤ rate :=
  (Salt.coupling64_good (fun i => key (rows i)) view obs aux q (Salt.Fresh shown)
    (by omega) queries (distinct rows shown)
    (fun _ _ _ eq => (key_injective eq).2) off).trans
    (add_le_add_right (Salt.fresh_bound shown size) _)

end Cryptix.CertiAkita.BlindedHop.Leaf
