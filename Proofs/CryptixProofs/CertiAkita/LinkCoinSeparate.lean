import CryptixProofs.CertiAkita.LinkCoinFields
import CryptixProofs.CertiAkita.LinkCoinSignStream

/-!
# Disjoint inputs of the link verifier

Freezing the complement of the sumcheck inputs preserves all other
samplers, even though the challenge streams use the same personalization.
Freezing the complement of the post-report chain preserves the mixer
and the sign vectors. These facts concern encoded inputs, with no
injectivity assumption on hash outputs.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (place Space Key)
open LinkPath (Hash)

private theorem ne_parent {z : Space}
    (code : tagCode z = 271 ∨ tagCode z = 253 ∨ tagCode z = 250 ∨ tagCode z = 270)
    (a : Key) : z ≠ parent a := by
  intro h
  rw [h] at code
  have := parent_code a
  omega

private theorem foreign {z : Space} (code : tagCode z = 271 ∨ tagCode z = 253 ∨ tagCode z = 270)
    (e : Digest64) (i : Fin 16) : z ≠ place (.inr (((),e),i)) := by
  intro h
  rw [h,draw_code] at code
  omega

theorem off_gold (d : Digest64) (i : Fin 80) : goldPlace d i ∉ Set.range place := by
  rintro ⟨a|⟨⟨⟨⟩,u⟩,k⟩,eq⟩
  · exact goldStream.apart d i a eq.symm
  · exact foreign (.inr (.inl (gold_code d i))) u k eq.symm

theorem off_sign (d : Digest64) (i : Fin 262144) : signPlace d i ∉ Set.range place := by
  rintro ⟨a|⟨⟨⟨⟩,u⟩,k⟩,eq⟩
  · exact signStream.apart d i a eq.symm
  · exact foreign (.inl (sign_code d i)) u k eq.symm

theorem off_post (d : Digest64) (i : Fin 48) : postPlace d i ∉ Set.range place := by
  rintro ⟨a|⟨⟨⟨⟩,u⟩,k⟩,eq⟩
  · exact postStream.apart d i a eq.symm
  · exact post_ne_draw d i u k eq.symm

theorem off_session (r d : P3.Digest64) : sessionPlace r d ∉ Set.range place := by
  rintro ⟨a|⟨⟨⟨⟩,u⟩,k⟩,eq⟩
  · exact ne_parent (.inr (.inr (.inr (session_code r d)))) a eq.symm
  · exact foreign (.inr (.inr (session_code r d))) u k eq.symm

private theorem outside_post {z : Space} (code : tagCode z = 271 ∨ tagCode z = 253) :
    z ∉ Set.range postStream.embed := by
  rintro ⟨a|⟨⟨⟨⟩,u⟩,k⟩,eq⟩
  · change parent a = z at eq
    rw [← eq] at code
    have := parent_code a
    omega
  · change postPlace u k = z at eq
    rw [← eq,post_code] at code
    omega

theorem gold_off_post (d : Digest64) (i : Fin 80) :
    goldPlace d i ∉ Set.range postStream.embed :=
  outside_post (.inr (gold_code d i))

theorem sign_off_post (d : Digest64) (i : Fin 262144) :
    signPlace d i ∉ Set.range postStream.embed :=
  outside_post (.inl (sign_code d i))

open Qrom.Restriction (Extra splice splice_off)

def fill {D : Type} (e : D ↪ Space) (G : Extra e → Digest64) : Hash :=
  splice e (fun _ => Digest64.zero) G

theorem view_fixed {D : Type} (e : D ↪ Space) (H : Hash) {k : ℕ} (s : Stream k)
    (away : ∀ d i, s.label d i ∉ Set.range e) :
    s.view (fill e (fun z => H z.1)) = s.view H := by
  funext d i
  exact splice_off e _ _ _ (away d i)

theorem fields_fixed (H : Hash) :
    fields (fill place (LinkPath.outside place H)) = fields H := by
  have g := view_fixed place H goldStream off_gold
  have p := view_fixed place H postStream off_post
  have sess (r d : P3.Digest64) :
      fill place (LinkPath.outside place H) (sessionPlace r d) = H (sessionPlace r d) :=
    splice_off place _ _ _ (off_session r d)
  unfold LinkPath.outside at sess ⊢
  simp only [fields,g,p,sess]

end Cryptix.CertiAkita.LinkCoin
