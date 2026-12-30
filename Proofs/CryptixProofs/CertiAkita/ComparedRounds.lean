import Cryptix.CertiAkita.Wire
import CryptixProofs.CertiAkita.RoundTrace

/-!
# From a false initial sum to an agreeing update

The two reference tables used in the comparison are arbitrary. If the
carried claims are their true evaluations, then a wrong initial sum and
an accepted opening imply a meeting of two distinct incoming claims.
No binding assumption is used here.
-/

namespace Cryptix.CertiAkita.Sumcheck

variable {q : ℕ} [NeZero q] (p : Params q) (cm : R q) (r : Point q) (v : Fin q)
  (π : Proof q) (d : Coins q) (table : ℕ → Fin q)

def rangeSum : Fin q :=
  mle d.tau0 (fun i => table i * (table i - 2))

def compareRange :=
  rangeTrace d.tau0 d.virt π.range (proveRange d.tau0 d.virt table) 0 (rangeSum d table)

def claimedFused : Fin q :=
  mle d.tau1 (Params.target cm π.opening v d.alpha) + d.gamma * π.sClaim

def fusedSum : Fin q :=
  cubeSum d.finalPoint.coords.length (fun i =>
    table i * p.columns r d i + p.weights d i * mapped (table i))

def compareFused :=
  fusedTrace d.finalPoint.coords π.fused
    (proveFused d.finalPoint.coords table (p.columns r d) (p.weights d))
    (claimedFused cm v π d) (fusedSum p r d table)

/-- Terminal coins do not affect either sum-check loop. -/
theorem range_meeting (h : checkRange d.tau0 d.virt π.range 0 π.sClaim = true)
    (wrong : 0 ≠ rangeSum d table) (carry : π.sClaim = mle d.virt table) :
    FirstHit (compareRange π d table) := by
  have len := (checkRange_lengths _ _ _ _ _ h).1
  apply checkRange_firstHit _ _ _ _ _ _ π.sClaim wrong h
  rw [carry]
  exact checkRange_complete _ _ _ len

theorem fused_meeting (h : p.verifyFused cm r v d π = true)
    (wrong : claimedFused cm v π d ≠ fusedSum p r d table)
    (carry : π.wClaim = mle d.finalPoint.coords table) :
    FirstHit (compareFused p cm r v π d table) := by
  apply checkFused_firstHit _ _ _ _ _ π.wClaim
    (p.batch r d.root d.alpha d.tau1 (weight d.finalPoint.coords))
    (mle d.finalPoint.coords (p.weights d)) wrong h
  rw [carry]
  have truth := checkFused_complete d.finalPoint.coords table (p.columns r d) (p.weights d)
  unfold Params.columns at truth
  rw [(p.batch_linear r d.root d.alpha d.tau1).eval_columns] at truth
  exact truth

/-- The actual decoded messages satisfy both checks with exactly the
replayed coins. This uses no prover-side reconstruction of the tape. -/
theorem checked_rounds {σ : Type} (o : Oracle q σ) (a : Opening q)
    (h : p.verifyOpening o cm r v a = true) :
    let t := (Params.replay o cm r v a.proof).1
    checkRange t.tau0 t.virt a.proof.range 0 a.proof.sClaim = true ∧
      p.verifyFused cm r v t a.proof = true := by
  unfold Params.verifyOpening at h
  dsimp only at h
  split at h
  · have ok := (Bool.and_eq_true_iff.mp h).2
    simp only [Params.verify, Bool.and_eq_true] at ok
    exact ⟨ok.1.1.2,ok.1.2⟩
  · contradiction

end Cryptix.CertiAkita.Sumcheck
