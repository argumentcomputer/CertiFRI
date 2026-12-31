import CryptixProofs.CertiAkita.WeightedInterShift

/-!
# M22 terminal residue and the three intermediate rounds

Each link identifies the full next entry, including its root, weighted
functional and scalar. The last link tests the decoded 256-coefficient
residue against the 40 queried leaves. The equality at entry to the
terminal sum-check remains an explicit input to this algebraic chain.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Inter

open Polynomial Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.Multilinear
open scoped Classical
set_option exponentiation.threshold 384

variable {m k : ℕ} {D : Table}

/-- The exceptional set at the terminal round has no OOD choice. -/
def terminalLeaves (D : Table) (u : InterSc3State 8) (xs : Array EF) :=
  let G := agreeOn 4 D u (polyOfArrayExt5 xs)
  if 8 * G.card < (stage 4).cert.thrLo then G else ∅

/-- The same filtering as the stock verifier, with the round entry
supplied by the weighted computation. -/
theorem terminalLeaves_eq (D : Table) (u : InterSc3State 8) (xs : Array EF) :
    terminalLeaves D u xs = finalPowBadQuerySetGen ctx D ⟨u,xs⟩ := by
  rfl

attribute [local irreducible] ctx stage count candidates logSize thirdWord point agreeOn

theorem terminal_small (D : Table) (u : InterSc3State 8) (xs : Array EF) :
    8 * (terminalLeaves D u xs).card < (stage 4).cert.thrLo := by
  unfold terminalLeaves
  dsimp only
  split
  · assumption
  · rw [Finset.card_empty,Nat.mul_zero]
    exact (constants (by decide : 1 ≤ 4) (by decide)).2.2.2.1

def terminalBad (D : Table) (u : InterSc3State 8) (xs : Array EF) (y : WhirQromY) :=
  checkPowDigest (stage 4).qpow (y 0) = true ∧
    ∀ j, positions (constants (by decide : 1 ≤ 4) (by decide)).2.2.1
      (constants (by decide : 1 ≤ 4) (by decide)).2.1 y j ∈ terminalLeaves D u xs

theorem terminal_rate (D : Table) (u : InterSc3State 8) (xs : Array EF) :
    FractionLE (terminalBad D u xs) ((1/2:ℝ)/2^259) := by
  have cap := constants (by decide : 1 ≤ 4) (by decide)
  have h := query_rate (by decide : 1 ≤ 4) (by decide) cap.2.2.1 cap.2.1
    (terminal_small D u xs) (test := fun _ _ => False)
    (fun _ => FractionLE.false.mono_right (by positivity))
  exact h.mono_left fun _ all => Or.inl all

def Final (D : Table) (u : InterSc3State 8) (xs : Array EF) (q : Queries 4) :=
  xs.size = 256 ∧ Clean 4 D u ∧
  (¬∀ j, q j ∈ terminalLeaves D u xs) ∧
  (∀ j, thirdWord 4 D u (point 4 (q j)) = (polyOfArrayExt5 xs).eval (point 4 (q j))) ∧
  u.claim3 = whirClaimSum u.wt3 (polyTable 8 (polyOfArrayExt5 xs))

theorem final {u : InterSc3State 8} {xs : Array EF} {q : Queries 4}
    (h : Final D u xs q) : Open 4 D u.s2.s1.entry := by
  obtain ⟨len,clean,good,agree,exact₃⟩ := h
  have degree : (stage 4).cert.d/8 = 256 := by rw [stage,ctx];decide +kernel
  have deg := degree_polyOfArrayExt5_lt xs
  rw [len,← degree] at deg
  have large : (stage 4).cert.thrLo ≤ 8*(agreeOn 4 D u (polyOfArrayExt5 xs)).card := by
    apply le_of_not_gt
    intro small
    apply good
    intro j
    simp only [terminalLeaves,ite_eq_left small]
    exact (agree_iff _).mpr (agree j)
  exact recover (by decide) clean ⟨_,_,deg,large,fun j hj => (agree_iff j).mp hj,exact₃⟩

def Link (k : ℕ) (D : Table) (s : InterOodValState m) (e : RoundEntryState m) :=
  Clean k D s.s4.s3 ∧ ∃ (q : Queries k) (r : Fp5Model), CleanShift D s q r ∧ out D s q r = e

theorem linked {s : InterOodValState m} {e : RoundEntryState m}
    (hi : k+1 < 5) (dim : (stage (k+1)).cert.d = 2^m)
    (link : Link k D s e) (opening : Open (k+1) D e) :
    Open k D s.s4.s3.s2.s1.entry := by
  obtain ⟨clean,q,r,good,eq⟩ := link
  rw [← eq] at opening
  exact recover (by omega) clean (shifted hi dim good opening)

/-- Backward implication with no ordinary `dbR8EntryGen` assumption.
The three intermediate states can carry any entering weight. -/
theorem chain {s₁ : InterOodValState 17} {s₂ : InterOodValState 14}
    {s₃ : InterOodValState 11} {u : InterSc3State 8} {xs : Array EF} {q : Queries 4}
    (a : Link 1 D s₁ s₂.s4.s3.s2.s1.entry) (b : Link 2 D s₂ s₃.s4.s3.s2.s1.entry)
    (c : Link 3 D s₃ u.s2.s1.entry) (h : Final D u xs q) :
    Open 1 D s₁.s4.s3.s2.s1.entry := by
  have dim₄ : (stage (3+1)).cert.d = 2^11 := by rw [stage,ctx];decide +kernel
  have dim₃ : (stage (2+1)).cert.d = 2^14 := by rw [stage,ctx];decide +kernel
  have dim₂ : (stage (1+1)).cert.d = 2^17 := by rw [stage,ctx];decide +kernel
  exact linked (by decide) dim₂ a (linked (by decide) dim₃ b
    (linked (by decide) dim₄ c (final h)))

end Cryptix.CertiAkita.BlindedHop.Weighted.Inter
