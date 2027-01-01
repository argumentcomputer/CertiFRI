# Measured registries for the two direct p275² folds

The [native bound](../Proofs/CryptixProofs/CertiAkita/DirectExtractRegistryNative.lean)
compares two experiments. The source prover uses Q queries. A supplied
recovery prover uses R queries, a possibly larger work register, and a
decoder that reads its final computational basis. Both experiments keep
the same oracle law and public packet interpretation. The recovery
experiment fixes the profile width and the SHAKE setup by receipt.
Neither reading the whole oracle nor consulting hidden prover columns
is an input to the decoder.

## What is proved

For any such recovery experiment, the source probability of reaching
the continuation is bounded by

```text
Pr[recovered in the measured experiment]
+ Pr[failed local recovery in the measured experiment]
+ first conditional disagreement
+ second conditional disagreement
+ joint public readout disturbance
+ 2⁻¹⁴ × ((R+81)/2¹²⁸)².
```

[Recovered](../Proofs/CryptixProofs/CertiAkita/DirectExtractRegistryRecovery.lean)
requires a single measured branch with both arrays. The arrays must
match their actual accepted commitments, lengths, weak coefficient
bounds and five evaluations per layer. The second must also explain
the packed trace claim. The conclusion additionally gives the signed
digit and binary ranges on both arrays and the scalar evaluation
before the conjugate switch. Local failure charges missing or invalid
readouts on continued branches before those last deductions.

For each edge the registry sees only the masked oracle and the
commitment. The mask removes that edge's range draws and the line
region. Group the successful measured outcomes by this key. A
[modal label](../Proofs/CryptixProofs/CertiAkita/DirectExtractRegistryFibers.lean)
minimizes disagreement with the group. Its error is bounded by the
mass-weighted probability that two samples conditioned on the same
key report different arrays. Empty groups cost zero. This is an
information-theoretic selection inside the proof, with no claim that
the modal table can be computed efficiently. No independence between
the two layers' readouts is assumed.

The [threshold form](../Proofs/CryptixProofs/CertiAkita/DirectExtractRegistryDisputes.lean)
replaces each conditional disagreement by the full mass of keys
below a chosen positive threshold plus an unconditioned dispute
probability divided by that threshold. The unconditioned experiment
draws two independent oracle/output worlds and requires equality of
their visible keys. [Binding](../Proofs/CryptixProofs/CertiAkita/DirectExtractRegistryRows.lean)
exhibits a concrete row disagreement on the same public setup, with
radius twice the chosen weak bound for inner rows, 15 for the
radix-16 outer path, or 1 for either binary compression path.
The direct shapes have 1,024 or 256 positions per block.

## What remains

The recovery prover, its time bound and its relationship to the
source must still be constructed. The
[disturbance](../Proofs/CryptixProofs/CertiAkita/DirectExtractRegistryTransfer.lean)
is the positive variation of the joint oracle and projected public
readout laws, including rejected branches. It vanishes for identical
laws. A proof that actual multilayer measurements preserve this law
or have small disturbance is still needed. The threshold estimate can
be vacuous when visible keys are rare. It supplies neither efficient
conditional sampling nor a numerical MSIS advantage bound. The
terminal opening and registered recovery costs remain open.
