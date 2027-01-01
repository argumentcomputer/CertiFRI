import CryptixProofs.CertiAkita.DatabaseProgress
import CryptixProofs.CertiAkita.DirectTraceBinding
import CryptixProofs.CertiAkita.Digest

/-!
# Recorded equal answers at distinct physical oracle addresses

The address includes the full personalization and the entire framed
message. A new entry can create the event only when its 512-bit answer
is one of the answers already present. The verifier must record both
addresses. The bound is for the random-oracle experiment.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Recording

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Cryptix.CertiFRI.Qrom (dbSize emptyDB)
open LinkDigest (Space)
open TraceLine (Hash)
open OracleReplay (trace)
open scoped Classical

abbrev Database := Space → Option Digest64

def Collision (D : Database) :=
  ∃ l t : Space, ∃ y : Digest64, l ≠ t ∧ D l = some y ∧ D t = some y

def answers (D : Database) :=
  (Finset.univ.filter fun x => (D x).isSome).image fun x => (D x).getD Digest64.zero

theorem answers_size (D : Database) : (answers D).card ≤ dbSize D :=
  Finset.card_image_le

theorem answers_iff (D : Database) (y : Digest64) :
    y ∈ answers D ↔ ∃ z, D z = some y := by
  constructor
  · intro h
    obtain ⟨z,mem,eq⟩ := Finset.mem_image.mp h
    have live := (Finset.mem_filter.mp mem).2
    cases hit : D z with
    | none => simp [hit] at live
    | some d =>
      rw [hit,Option.getD_some] at eq
      exact ⟨z,hit.trans (congrArg some eq)⟩
  · rintro ⟨z,hit⟩
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [hit]⟩,
      by rw [hit,Option.getD_some]⟩

theorem fresh_iff (D : Database) (x : Space) (y : Digest64)
    (blank : D x = none) (clean : ¬Collision D) :
    Collision (Function.update D x (some y)) ↔ y ∈ answers D := by
  rw [answers_iff]
  constructor
  · rintro ⟨l,t,d,ne,left,right⟩
    by_cases first : l = x
    · subst l
      rw [Function.update_self,Option.some.injEq] at left
      rw [Function.update_of_ne ne.symm] at right
      exact ⟨t,right.trans (congrArg some left.symm)⟩
    rw [Function.update_of_ne first] at left
    by_cases second : t = x
    · subst t
      rw [Function.update_self,Option.some.injEq] at right
      exact ⟨l,left.trans (congrArg some right.symm)⟩
    rw [Function.update_of_ne second] at right
    exact False.elim (clean ⟨l,t,d,ne,left,right⟩)
  · rintro ⟨t,seen⟩
    have ne : t ≠ x := by
      rintro rfl
      rw [blank] at seen
      cases seen
    exact ⟨t,x,y,ne,by rw [Function.update_of_ne ne,seen],Function.update_self ..⟩

theorem digest_space : (Fintype.card Digest64 : ℝ) = 2^512 := by
  rw [Qrom.digest_card,Nat.cast_pow,Nat.cast_ofNat]

theorem fresh_rate (D : Database) (x : Space) (blank : D x = none) (clean : ¬Collision D) :
    FractionLE (fun y => Collision (Function.update D x (some y))) ((dbSize D : ℝ)/2^512) := by
  refine ⟨answers D,?_,fun y => (fresh_iff D x y blank clean).mp⟩
  rw [digest_space,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0))]
  exact Nat.cast_le.mpr (answers_size D)

theorem progress (N : ℕ) : Qrom.Progress Collision N ((N : ℝ)/2^512) where
  nonneg := by positivity
  empty := by
    rintro ⟨l,t,y,_,found,_⟩
    cases found
  mono extend := by
    rintro ⟨l,t,y,ne,left,right⟩
    exact ⟨l,t,y,ne,extend l y left,extend t y right⟩
  step D x small blank clean :=
    (fresh_rate D x blank clean).mono_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr small.le) (by positivity))

theorem recorded {D : Database} {calls : List (Space × Digest64)}
    (record : ∀ x y, (x,y) ∈ calls → D x = some y) {l t : Space} {y : Digest64}
    (ne : l ≠ t) (left : (l,y) ∈ calls) (right : (t,y) ∈ calls) : Collision D :=
  ⟨l,t,y,ne,record _ _ left,record _ _ right⟩

private def blankKey : Space := ⟨"IX.Akita.PLine01".toUTF8,.empty,rfl,by decide⟩

variable {W α : Type} [Fintype W] (comp : W → OracleComp (fun _ : Space => Digest64) α)
    (P : W → Hash → Prop) (A : Qrom.Prover Space Digest64 W) (q m : ℕ)

theorem collision_bound (cost : ∀ w, (comp w).QueryBound m)
    (witness : Qrom.witnesses comp P Collision) :
    Qrom.probability A Qrom.xor q P ≤
      8 * ((q+1+m : ℕ) : ℝ)^3 / 2^512 + 2 * (m : ℝ)/2^512 := by
  have hit := Qrom.database_bound comp P A Qrom.xor blankKey Digest64.zero Qrom.xor_blank
    q m cost witness (progress _)
  rw [digest_space] at hit
  refine hit.trans_eq ?_
  rw [← mul_div_assoc,mul_assoc,← pow_succ]

theorem traced_bound (cost : ∀ w, (comp w).QueryBound m)
    (trace_hit : ∀ w H, P w H →
      ∃ l t : Space, ∃ y, l ≠ t ∧ (l,y) ∈ trace H (comp w) ∧ (t,y) ∈ trace H (comp w)) :
    Qrom.probability A Qrom.xor q P ≤
      8 * ((q+1+m : ℕ) : ℝ)^3 / 2^512 + 2 * (m : ℝ)/2^512 := by
  apply collision_bound comp P A q m cost
  intro w H hit D record
  obtain ⟨_,_,_,ne,left,right⟩ := trace_hit w H hit
  exact recorded record ne left right

end Cryptix.CertiAkita.Direct.Control.Recording
