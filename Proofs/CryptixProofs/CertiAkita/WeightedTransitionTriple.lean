import CryptixProofs.CertiAkita.WeightedTransitionScan
import CryptixProofs.CertiAkita.WeightedLaterClean

/-!
# Database entries through the three later sum-check moves

Each lookup recovers the current coefficients before testing the
challenge block. In particular the second and third tests are indexed
by the preceding state in this same table.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Transition

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

variable {D : Table} {k : ℕ} {t t' : V7Challenger} {v v' : EF} {xs : Array EF}

attribute [local irreducible] dbInterSc1 dbInterSc2 dbInterSc3 dbAbsorbInfo dbPreimageSc

theorem Path.triple (p : Path D k t v t' v' xs)
    {seed : Entry.Seed} {e : RoundEntryState (Inter.ctx.mAt (k+1)+3)}
    (nc : ¬DbHasCollision whirObs D) (clean : ¬Later.Hit seed D) (lo : 1 ≤ k) (hi : k < 5)
    (hm : ChMeta t (Later.base k) t.state .empty)
    (entry : Entry.atRound seed k D t.state = some e) :
    dbInterSc3 (Entry.atRound seed k) (Later.base k) D t'.state = some (p.out e) ∧
    Inter.Clean k D (p.out e) ∧ ChMeta t' (Later.base k + 3) t'.state .empty := by
  have start : Entry.atRound seed k D (p.ch 0).state = some e := by rw [p.first]; exact entry
  obtain ⟨a₀,h₀,m₀⟩ := p.observed 0
  obtain ⟨a₁,h₁,m₁⟩ := p.observed 1
  obtain ⟨a₂,h₂,m₂⟩ := p.observed 2
  obtain ⟨good₀,_,scan₀⟩ := p.scan nc lo hi hm 0 (Later.no_sc₁ nc clean lo hi start a₀ h₀)
  have db₁ : dbInterSc1 (Entry.atRound seed k) (Later.base k) D (p.ch 1).state =
      some (p.out e).s2.s1 := by
    change ChMeta (p.ch 1) _ _ _ at m₀
    rw [m₀.2.2.2.1]
    exact dbInterSc1_eq (dbAbsorbInfo_of_noCol nc h₀) start (dbPreimageSc_of_noCol nc a₀) scan₀
  obtain ⟨good₁,_,scan₁⟩ := p.scan nc lo hi hm 1 (Later.no_sc₂ nc clean lo hi db₁ a₁ h₁)
  have db₂ : dbInterSc2 (Entry.atRound seed k) (Later.base k) D (p.ch 2).state =
      some (p.out e).s2 := by
    change ChMeta (p.ch 2) _ _ _ at m₁
    rw [m₁.2.2.2.1]
    exact dbInterSc2_eq (dbAbsorbInfo_of_noCol nc h₁) db₁ (dbPreimageSc_of_noCol nc a₁) scan₁
  obtain ⟨good₂,_,scan₂⟩ := p.scan nc lo hi hm 2 (Later.no_sc₃ nc clean lo hi db₂ a₂ h₂)
  have endMeta : ChMeta t' (Later.base k+3) t'.state .empty := by
    have last := p.metadata hm 3
    rw [p.last] at last
    exact last
  refine ⟨?_,⟨good₀,good₁,good₂⟩,endMeta⟩
  change ChMeta (p.ch 3) _ _ _ at m₂
  rw [p.last] at m₂
  rw [m₂.2.2.2.1]
  exact dbInterSc3_eq (dbAbsorbInfo_of_noCol nc h₂) db₂ (dbPreimageSc_of_noCol nc a₂) scan₂

end Cryptix.CertiAkita.BlindedHop.Weighted.Transition
