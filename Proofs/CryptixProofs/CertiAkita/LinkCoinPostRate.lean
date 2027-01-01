import CryptixProofs.CertiAkita.LinkCoinPostRow

/-!
# Conditional transfer from field roots to sampled points

A field set of size at most n is reached by one stream with
probability at most 16 n / 2^128. The allowance for skipped trials
is charged only on the coordinate whose roots are being counted.
Any exhausted stream rejects.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open Cryptix.CertiFRI.Oracle
open Fp128 (F le)
open Fp128.Ext (scalar)
open LinkDigest (Row toDigest)
open LinkSign (K Signs Wrong)
open LinkCombined (Claims Test Invalid SignMiss MomentMiss)


def Seen (P : K → Prop) (v : Row) : Prop :=
  ∃ r, LinkDigest.read v = some r ∧ P (scalar r)

def SeenTwo (P : K → K → Prop) (v : Row × Row) : Prop :=
  ∃ r s, LinkDigest.read v.1 = some r ∧ LinkDigest.read v.2 = some s ∧ P (scalar r) (scalar s)

def SeenThree (P : K → K → K → Prop) (v : (Row × Row) × Row) : Prop :=
  ∃ r s w, LinkDigest.read v.1.1 = some r ∧ LinkDigest.read v.1.2 = some s ∧ LinkDigest.read v.2 = some w ∧
    P (scalar r) (scalar s) (scalar w)

private def word (x : K) : F := x

theorem seen_rate (P : K → Prop) (n : ℕ)
    (h : FractionLE P ((n : ℝ) / Fintype.card K)) :
    FractionLE (Seen P) (16*(n : ℝ)/2^128) := by
  obtain ⟨s,size,hit⟩ := h
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at size
  have all := FractionLE.exists_mem_list
    (p := fun x v => LinkDigest.read v = some (word x)) s.toList
    (fun x _ => LinkDigest.read_rate (word x))
  apply FractionLE.mono_right (ε := (s.toList.length : ℝ) * (16 / 2^128))
  · apply all.mono_left
    rintro v ⟨x,draw,ok⟩
    exact ⟨scalar x,Finset.mem_toList.mpr (hit _ ok),draw⟩
  · rw [Finset.length_toList,← mul_div_assoc,mul_comm (s.card : ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left size (by norm_num))
      (by positivity)

theorem seen_pair (P : K → K → Prop) (E : K → Prop) (n m : ℕ)
    (first : FractionLE E ((n : ℝ) / Fintype.card K))
    (second : ∀ r, ¬ E r → FractionLE (P r) ((m : ℝ) / Fintype.card K)) :
    FractionLE (SeenTwo P) (16*(n : ℝ)/2^128 + 16*(m : ℝ)/2^128) := by
  apply LinkLift.pair_rate (Seen E) (SeenTwo P) (by positivity) (seen_rate E n first)
  intro v safe
  cases draw : LinkDigest.read v with
  | none =>
    refine (FractionLE.false.mono_right (by positivity :
      (0 : ℝ) ≤ 16*(m : ℝ)/2^128)).mono_left ?_
    rintro _ ⟨_,_,hit,_⟩
    cases (draw.symm.trans hit)
  | some x =>
    have clean : ¬ E (scalar x) := fun bad => safe ⟨_,draw,bad⟩
    apply (seen_rate _ m (second _ clean)).mono_left
    rintro _ ⟨_,s,hit,ss,ok⟩
    obtain rfl := Option.some.inj (draw.symm.trans hit)
    exact ⟨s,ss,ok⟩

theorem seen_last (P : K → K → K → Prop) (n : ℕ)
    (each : ∀ r s, FractionLE (P r s) ((n : ℝ) / Fintype.card K)) :
    FractionLE (SeenThree P) (16*(n : ℝ)/2^128) := by
  apply LinkSign.conditional_rate (fun pair v => SeenThree P (pair,v))
  intro pair
  cases left : LinkDigest.read pair.1 with
  | none =>
    refine (FractionLE.false.mono_right (by positivity :
      (0 : ℝ) ≤ 16*(n : ℝ)/2^128)).mono_left ?_
    rintro _ ⟨_,_,_,hit,_⟩
    cases (left.symm.trans hit)
  | some x =>
    cases right : LinkDigest.read pair.2 with
    | none =>
      refine (FractionLE.false.mono_right (by positivity :
        (0 : ℝ) ≤ 16*(n : ℝ)/2^128)).mono_left ?_
      rintro _ ⟨_,_,_,_,hit,_⟩
      cases (right.symm.trans hit)
    | some y =>
      apply (seen_rate _ n (each (scalar x) (scalar y))).mono_left
      rintro _ ⟨_,_,w,hx,hy,hw,ok⟩
      obtain rfl := Option.some.inj (left.symm.trans hx)
      obtain rfl := Option.some.inj (right.symm.trans hy)
      exact ⟨w,hw,ok⟩

end Cryptix.CertiAkita.LinkCoin
