import CryptixProofs.CertiAkita

/-!
# Client checks for the weighted M22 proof

Run `lake env lean -DwarningAsError=true ../scripts/CheckAkitaWeighted.lean`
from Proofs after building CryptixProofs.CertiAkita. These applications
use the public umbrella alone. The first gives the verifier its exact
reserve. The second keeps the keyed distinguishing cost on the right.
-/

noncomputable section
namespace CertiAkitaWeightedCheck

open Cryptix.CertiAkita.BlindedHop Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
  Cryptix.CertiFRI.Oracle.Program Cryptix.CertiWHIR.Qrom
open scoped Classical

section Opening
open Weighted

/-- The same adversary selects the point, targets, mask and proof.
The policy for the sparse weights is fixed before the experiment. -/
theorem opening {W : Type*} [Fintype W] (policy : Adaptive.Policy)
    (input : Adv W → Input) (weights : ∀ a, Adaptive.Matches policy (input a))
    {U : ℕ → QState (Adv W) → QState (Adv W)} (unitary : ∀ k, IsUnitary (U k))
    {ψ : QState (Adv W)} (unit : IsUnitState ψ)
    (Q : ℕ) (budget : Q ≤ 2^64 - 32768) :
    let run := experiment (programOf input) unitary unit Q 32768
    measProb (Forgery input 32768) run ≤ 1 / (2:ℝ)^128 ∧
    measProb (Adaptive.EnvelopeFailure input 32768) run ≤ 1 / (2:ℝ)^128 := by
  intro run
  have cap : Q + 32768 ≤ 2^64 := by omega
  have decay : (50/64:ℝ) / 2^128 ≤ 1/2^128 := by norm_num
  have first := Adaptive.opening_at_64 policy input unitary unit Q 32768 weights le_rfl cap
  have second := Adaptive.envelope_at_64 policy input unitary unit Q 32768 weights le_rfl cap
  exact ⟨first.trans decay,second.trans decay⟩

end Opening

section Privacy
open Observer Merkle

/-- The independent-challenge experiment uses a fixed opening set and
the same conditional observer preparation. All displayed rows must be
obtainable from the public view. -/
theorem privacy {W A B R U : Type} [Fintype W] [Fintype A] [Fintype R]
    [Fintype U] [Nonempty U] (opened : Finset Joint.Index)
    (known : A → Shown opened → Joint.Row) (finish : A → Leaf.Exposure opened → B)
    (obs : B → Strategy WhirQromX W WhirQromY) (aux : B → Aux WhirQromX W) (q : B → ℕ)
    {k : ℕ} {point targets : Array GoldilocksExt5} {polys : Columns}
    {xs : Fin k → GoldilocksField}
    (h : honest point targets polys) (hk : k ≤ sampleCap) (inj : Function.Injective xs)
    (nz : ∀ i, xs i ≠ 0) (rest : Downstream R) (wrap : Public k R → U → A)
    (table : Joint.Coins U → Joint.Index → Joint.Row) (queries : ∀ b, q b ≤ 2^64)
    (reveal : ∀ r i, known (Joint.actual point polys xs rest wrap r) i = table r i.val) :
    let t := Joint.treeTest opened finish obs aux q (Joint.actual point polys xs rest wrap) table
    let sim := Joint.treeSim opened known finish obs aux q (Joint.ideal point targets xs rest wrap)
    (∀ output, 0 ≤ Keyed.byteTest t output ∧ Keyed.byteTest t output ≤ 1) ∧
    |(avg fun key => t (Keyed.derive key)) - sim| ≤
      Keyed.byteGap (Keyed.byteTest t) + 1/(2:ℝ)^178 := by
  intro t sim
  obtain ⟨bounded,le⟩ := Joint.first_tree opened known finish obs aux q h hk inj nz rest wrap
    table queries reveal
  exact ⟨Keyed.byteTest_bounded bounded,le.trans (add_le_add le_rfl Joint.statistical)⟩

end Privacy

#print axioms opening
#print axioms privacy

end CertiAkitaWeightedCheck
