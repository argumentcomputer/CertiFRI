import CryptixProofs.CertiAkita.BlindedSalt

/-!
# Finite quantum experiments for hidden salted leaves

The observer receives the classical view before querying the same
oracle used in the experiment. The view may include the entire vector
of unopened digests. It controls the joint initial state, all query
and measurement operations, and the number of oracle calls.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Salt

open Cryptix.CertiFRI.Oracle.Program Observer

variable {X W Y I B : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype W] [Fintype Y] (location : I → Salt64 → X)
  (view : (X → Y) → (I → Y) → B) (obs : B → Strategy X W Y)
  (aux : B → Aux X W) (q : B → ℕ)

def run (H : X → Y) (d : I → Y) : ℝ :=
  let b := view H d
  accept (obs b) (aux b) (q b) H

/-- Each hidden digest is the value of the oracle at its salted address. -/
def real64 :=
  avg fun σ : I → Salt64 => avg fun H : X → Y =>
    run view obs aux q H (fun i => H (location i (σ i)))

/-- Each hidden digest is uniform and independent of the oracle. -/
def ideal64 :=
  avg fun H : X → Y => avg fun d : I → Y => run view obs aux q H d

end Cryptix.CertiAkita.BlindedHop.Salt
