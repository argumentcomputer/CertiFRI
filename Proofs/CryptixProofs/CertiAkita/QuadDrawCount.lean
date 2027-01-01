import CryptixProofs.CertiAkita.Digest
import CryptixProofs.CertiFRI.Theory.Oracle.BadEvent

/-! # A rectangular preimage count in the full digest space -/

noncomputable section
namespace Cryptix.CertiAkita.QuadDraw

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (FractionLE)

open scoped Classical

set_option exponentiation.threshold 512

theorem count {U V : Type} [Fintype V] (spare : Fintype.card V = 2^232)
    (decode : U × V → Digest64) (s : Finset U) (n : ℕ) (small : s.card ≤ n)
    (P : Digest64 → Prop)
    (covers : ∀ d, P d → ∃ x ∈ s, ∃ t, decode (x,t) = d) :
    FractionLE P ((n : ℝ)/2^280) := by
  let candidates := s ×ˢ (Finset.univ : Finset V)
  refine ⟨candidates.image decode,?_,?_⟩
  · have size : (candidates.image decode).card ≤ n * 2^232 := by
      refine Finset.card_image_le.trans ?_
      simp only [candidates,Finset.card_product,Finset.card_univ,spare]
      exact Nat.mul_le_mul_right _ small
    rw [Qrom.digest_card,Nat.cast_pow,Nat.cast_ofNat]
    calc
      _ ≤ (n : ℝ) * 2^232 := by exact_mod_cast size
      _ = _ := by rw [show (512 : ℕ) = 280 + 232 from rfl,pow_add]; field_simp
  · intro d h
    obtain ⟨x,mem,t,eq⟩ := covers d h
    exact Finset.mem_image.mpr ⟨(x,t),Finset.mem_product.mpr ⟨mem,Finset.mem_univ _⟩,eq⟩

end Cryptix.CertiAkita.QuadDraw
