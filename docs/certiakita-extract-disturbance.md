# Operational disturbance for two recorded labels

The [native procedure](../Proofs/CryptixProofs/CertiAkita/DirectExtractDisturbanceNative.lean)
instantiates the [measured registry reduction](certiakita-extract-registry.md).
Fix two prover steps i ≤ j ≤ Q, finite label registers, two computable
basis labels and two decoders. At step i, immediately after the prover
unitary, a controlled swap records the first label into a fresh register.
At step j the same operation records the second label. The second
label and its decoder may depend on the first. Oracle calls and later
prover steps preserve the records. Public replay forgets both labels.

The constructed prover uses the same Q oracle calls. The circuit costs
of computing, storing and decoding the labels are separate obligations.
The formal model takes finite label functions as inputs and imposes
no efficiency condition on them.

The [branch identity](../Proofs/CryptixProofs/CertiAkita/DirectExtractDisturbanceBranches.lean)
gives the joint probability of each pair of labels. Project the original
state onto the first label at i, run the original oracle calls and
prover steps through j, and project onto the second label with that
first label fixed. The squared norm of this unnormalized vector is
exactly the final probability of recording the pair. No division by the
first outcome probability occurs, even when it is zero.

## Two ways to price disturbance

Both estimates apply to positive variation of the **joint oracle and
projected public readout**, including rejections. Each bound is inserted
directly in the native recovery theorem, alongside local recovery failure,
rare-key and shared-setup conflict terms and the sequential QROM price.

1. [Prediction](../Proofs/CryptixProofs/CertiAkita/DirectExtractDisturbanceJoint.lean).
   For each oracle, choose an analysis prediction for the first label,
   then one for the second label conditional on the first. The procedure
   never receives these predictions. Let ε₁ bound the average probability
   of a missed first prediction just before copying it. Let ε₂ bound the
   analogous second miss in the once-recorded experiment. The latter
   is the sum of projected masses over the original first branches.
   The disturbance is at most
   2√ε₁ + 2√ε₂. This can be vacuous if the labels have high entropy.
2. [Suffix transport](../Proofs/CryptixProofs/CertiAkita/DirectExtractDisturbanceSuffix.lean).
   Choose a sequence of label functions beginning with the copied label
   at each measurement step. If U advances one oracle call and prover
   step and ψ is the corresponding trajectory, the squared gap is

   ```text
   Σₗ ‖P(next,l) U ψ − U P(current,l) ψ‖²
   ```

   Here P projects onto the indicated label value. Sum the square roots
   over the suffix, average over oracles, and multiply by two. Add this
   cost for the first read and the cost for the second on the recorded
   trajectory. The estimate vanishes when each projector is transported
   exactly on the reached states. A final-step read contributes zero
   regardless of its label distribution.

## Limits

The results do not show that an arbitrary noninteractive prover has
useful measurement steps, that the recorded labels recover the accepted
hidden arrays, or that the prediction or suffix costs are small.
They supply no numerical collapsing, MSIS, or implementation-time bound.
Those inputs remain necessary for an end-to-end extraction claim.
