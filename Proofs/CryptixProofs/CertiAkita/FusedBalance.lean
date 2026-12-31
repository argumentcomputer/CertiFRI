import CryptixProofs.CertiAkita.ComparedRounds
import CryptixProofs.CertiAkita.TerminalBinding

/-!
# The three contributions to the fused sum

Keep the binary term even for a table containing invalid digits.
The terminal opening certificate supplies the zero padding needed
to identify the linear term with the verifier's batched relation.
-/

namespace Cryptix.CertiAkita.Sumcheck

open OracleReplay.Tagged

variable {q : ℕ} [NeZero q]

def linearTerm (p : Params q) (r : Point q) (d : Coins q) (w : ℕ → Fin q) : Fin q :=
  cubeSum d.virt.length (fun i => w i * p.columns r d i)

def binaryTerm (p : Params q) (rs : List (Fin q)) (w : ℕ → Fin q) : Fin q :=
  mle rs (fun i => if p.layout.binary i then mapped (w i) else 0)

def mappedTerm (rs : List (Fin q)) (w : ℕ → Fin q) : Fin q :=
  mle rs (fun i => mapped (w i))

/-- Both weights act linearly on evaluations at the same virtual point. -/
theorem fused_balance (p : Params q) (r : Point q) (d : Coins q) (w : ℕ → Fin q)
    (len : d.finalPoint.coords.length = d.virt.length) :
    fusedSum p r d w = linearTerm p r d w + d.gamma * mappedTerm d.virt w +
      d.zetaBin * binaryTerm p d.virt w := by
  rw [fusedSum, len, linearTerm, mappedTerm, binaryTerm, mle_eq_sum, mle_eq_sum]
  simp only [← (linear_cubeSum d.virt.length).scale, ← (linear_cubeSum d.virt.length).add]
  apply congrArg (cubeSum d.virt.length)
  funext i
  unfold Params.weights fusedWeight
  split <;> grind only

/-- Each live block has two positions and two coefficients per position. -/
theorem linearTerm_eq (p : Params q) (r : Point q) (d : Coins q) (w : ℕ → Fin q)
    (len : d.virt.length = p.tail+2) (I : Rows p) (cert : certified p I w) :
    linearTerm p r d w = p.batch r d.root d.alpha d.tau1 w := by
  apply (p.batch_linear r d.root d.alpha d.tau1).expand d.virt.length w
  intro i hi
  apply certified_padding p I cert i
  rw [len, Nat.pow_succ, Nat.pow_succ] at hi
  omega

end Cryptix.CertiAkita.Sumcheck
