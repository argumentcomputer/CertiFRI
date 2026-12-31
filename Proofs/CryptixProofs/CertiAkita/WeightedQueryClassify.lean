import CryptixProofs.CertiAkita.WeightedQueryMarker

/-!
# Domains of the first weighted WHIR transition

The first work test is selected by a predecessor in the database.
Two different answers at the same work key therefore select the same
stage. This is needed to use a maximum of the per-stage rates.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR.Qrom

attribute [local irreducible] dbAbsorbInfo absorbKeyInfoOfOpt powKeyInfoOfOpt

variable {scope : Scope} {D : Table} {k : WhirQromX} {y : WhirQromY}

theorem classified (hit : joint scope D k y) :
    (∃ r s b, absorbKeyInfoOfOpt (some k) = some (r,s,b) ∧ r.toNat ≤ 6) ∨
    (∃ n s prev b z, powKeyInfoOfOpt (some k) = some (n,s) ∧
      dbAbsorbInfo D s = some (7,prev,b,z)) := by
  have prior (p : branch k = .prior) :
      ∃ r s b, absorbKeyInfoOfOpt (some k) = some (r,s,b) ∧ r.toNat ≤ 6 := by
    rw [joint,p] at hit
    obtain ⟨r,s,b,key,_,le⟩ := FoldMarker.mark_round_le hit
    exact ⟨r,s,b,key,le.trans (by decide)⟩
  cases a : absorbKeyInfoOfOpt (some k) with
  | some info =>
    obtain ⟨r,s,b⟩ := info
    left
    by_cases h : r = 6
    · exact ⟨r,s,b,rfl,by rw [h]; decide⟩
    · rw [← a]
      exact prior (by simp only [branch,a,ite_eq_right h])
  | none =>
    cases p : powKeyInfoOfOpt (some k) with
    | none =>
      left
      rw [← a]
      exact prior (by rw [branch,a,p];rfl)
    | some v =>
      obtain ⟨n,s⟩ := v
      have br : branch k = .work s := by rw [branch,a,p];rfl
      rw [joint,br] at hit
      obtain ⟨i,rd,_⟩ := hit
      unfold readShift at rd
      obtain ⟨⟨r,prev,b,z⟩,pre,rd⟩ := Option.bind_eq_some_iff.mp rd
      dsimp only at rd
      split at rd
      · subst r
        exact .inr ⟨n,s,prev,b,z,rfl,pre⟩
      · cases rd

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
