import CryptixProofs.CertiAkita.LinkCombinedRate

/-!
# Concrete fixed-matrix interactive error

The displayed fp128 test uses the same powers and constant term
as the link sumcheck. The conclusion bounds the fraction of sign
and field samples for which an incorrect claim can meet that test.
It does not authenticate the equality or derive a random-oracle bound.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCombined

open Cryptix.CertiFRI.P3 (Fp5Model)
open LinkSign (K Signs claimed observed mix Bad Good Wrong)
open LinkLift (Diagonals Bounded table evalAt)


open Cryptix.CertiFRI.Oracle
open LinkSign (K2 lift)

variable {I J : Type} [Fintype I] [Fintype J]

def Test (X : I → J → K) (c : Claims I J K) (x : Sample I J K) : Prop :=
  let s := x.1.1
  let r := x.1.2.1
  let t := x.1.2.2
  Bounded (c.moments s) ∧ (∀ i, (c.reports x.1 i).natAbs ≤ 2^83) ∧
    mix (LinkLift.eval (c.moments s) r t) (claimed (c.reports x.1)) x.2 =
      mix (4 * LinkLift.separated X (c.a s) (c.b s) r t) (observed X s) x.2

def Invalid (X : I → J → K) (c : Claims I J K) (u : Prefix I J K) : Prop :=
  Bad X ∨ c.moments u.1 ≠ actual X c u.1 ∨
    ∃ i, c.reports u i ≠ (observed X u.1 i).valMinAbs

theorem test_iff (X : I → J → K) (c : Claims I J K) (x : Sample I J K) :
    Test X c x ↔ Accept (RingHom.id K) X c x := by
  unfold Test Accept Equality
  dsimp only
  rw [← LinkLift.table_eval]
  rfl

theorem invalid_iff (X : I → J → K) (c : Claims I J K) (u : Prefix I J K) :
    Invalid X c u ↔ ¬ Correct X c u := by
  constructor
  · rintro (⟨i,j,bad⟩|wrong|⟨i,ne⟩) good
    · exact bad (good.1 i j)
    · exact wrong good.2.1
    · exact ne (good.2.2 i)
  · intro failed
    by_cases bad : Bad X
    · exact .inl bad
    by_cases moments : c.moments u.1 = actual X c u.1
    · right
      right
      by_contra reports
      exact failed ⟨small_cells bad,moments,fun i => by
        by_contra wrong
        exact reports ⟨i,wrong⟩⟩
    · exact .inr (.inl moments)

variable [DecidableEq I] [DecidableEq J]

theorem joint_rate (X : I → J → K) (c : Claims I J K)
    (cells : Fintype.card I * Fintype.card J ≤ 2^32) :
    FractionLE (fun x => Test X c x ∧ Invalid X c x.1)
      (1/2^290 + 834 / (Fp128.q : ℝ)) := by
  have card : Fintype.card K = Fp128.q := ZMod.card _
  have h := compact_rate (RingHom.id K) X c cells
  rw [card] at h
  exact h.mono_left fun x bad => ⟨(test_iff ..).mp bad.1,(invalid_iff ..).mp bad.2⟩

theorem false_opening_rate (X : I → J → K) (c : Claims I J K)
    (cells : Fintype.card I * Fintype.card J ≤ 2^32) :
    FractionLE (fun x => Test X c x ∧
      LinkLift.reduce (c.moments x.1.1) ≠ LinkLift.weighted X (c.a x.1.1) (c.b x.1.1))
      (1/2^290 + 834 / (Fp128.q : ℝ)) := by
  apply (joint_rate X c cells).mono_left
  rintro x ⟨pass,wrong⟩
  exact ⟨pass,(invalid_iff ..).mpr fun ok => wrong ok.reduce⟩

theorem joint_rate_sq (X : I → J → K) (c : Claims I J K2)
    (cells : Fintype.card I * Fintype.card J ≤ 2^32) :
    FractionLE (Miss lift X c) (1/2^290 + 834 / (Fp128.q : ℝ)^2) := by
  have card : Fintype.card K2 = Fp128.q^2 := Fp128.Ext.card_K
  simpa only [card,Nat.cast_pow] using compact_rate lift X c cells

end Cryptix.CertiAkita.LinkCombined
