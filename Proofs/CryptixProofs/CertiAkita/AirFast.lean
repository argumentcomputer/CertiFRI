import Cryptix.CertiAkita.AirProver

/-!
# Exactness of the AIR prover's subtree evaluation

The prover skips the unselected half of the tree at each Boolean
coordinate. Its projected numerator is the scalar multilinear evaluation
at the full point, including all earlier non-Boolean challenges.
-/

namespace Cryptix.CertiAkita.OuterAir.Prover

open Fp128 OuterGkr OuterLogUp

private theorem evaluate_num (xs : List Ext) (f : Nat → Node) :
    (evaluate xs f).num = eval xs (fun i => (f i).num) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [evaluate, ih, eval]
    rfl

theorem partialRow_eq (xs : List Ext) (t : Trace) : partialRow xs t = row xs t := by
  funext j
  rw [partialRow, subtree_eq, evaluate_num]
  rfl

/-- Every prover message is the dense reference message for the
actual combined relation, at every prefix and previous claim. -/
theorem message_eq (ctx : Context) {n : Nat} (h : Head n) (ys : List Ext)
    (lam : Ext) (t : Trace) :
    message ctx h ys lam t = OuterRound.denseMessage .air n (summand ctx h ys lam t) := by
  simp only [message, partialRow_eq]
  rfl

end Cryptix.CertiAkita.OuterAir.Prover
