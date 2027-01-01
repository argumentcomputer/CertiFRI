# Recovering the second carry with a measured retry controller

[Control.pinned_metered](../Proofs/CryptixProofs/CertiAkita/DirectControlMetered.lean)
constructs the retry experiment required by the
[second-carry reduction](certiakita-fork-recovery.md). It proves an
upper bound on the original prover's event `r.bad pin` in the shared
512-bit random oracle. It is conditional on the continuation, the
readouts, the measured comparison programs and their game limits.
The statement has **no external controller distribution premise**.

This is an intermediate security theorem. It changes neither the
[packed proof](certiakita-packed-tail.md) nor the verifier's pending
terminal claim. The controller runs in the security proof. Its
private registers never become proof bytes.

## What the bound says

Let Q be the prover's oracle calls, L the continuation's verified
query cap and R a positive shared retry cap. An admission reads
the actual prefix, seed, lane answers, energy proof and continuation.
Each preparation uses the same reservation. The controller has
exactly B calls including the initial preparation.

```
B = (1 + R) (Q + 1592 + L)

Pr[r.bad pin] ≤ M.charges + M.expense + residual + (B / 2^128)² / 6
                when B ≤ 2^128
```

The [unrounded theorem](../Proofs/CryptixProofs/CertiAkita/DirectControlMetered.lean)
`Tapes.priced` works without the last restriction. It uses the original
and controller query counts separately. B counts **all preparations**.
Replacing B by Q would drop the cost of the entire recovery.

| Term | What it covers |
|---|---|
| [M.charges](../Proofs/CryptixProofs/CertiAkita/DirectControlClassical.lean) | Earlier single and paired comparison games, evaluated on the actual retained work register with decoding included |
| [M.expense](../Proofs/CryptixProofs/CertiAkita/DirectControlMatrix.lean) | One scan for a shared-matrix row from either path, at the measured preparation, port and CPU cost |
| [residual](../Proofs/CryptixProofs/CertiAkita/DirectControlSplit.lean) | Missing live cells or first carry, decoder rejection, third readout failure, overlap times row advantage under a square root, and the retry loss |
| [Squared allowance](../Proofs/CryptixProofs/CertiAkita/DirectControlAllowance.lean) | Only the covered prefix, energy and PFold03 random-oracle contributions |

The comparison terms average **advantages evaluated at individual
costs**. No assumption of linearity in runtime or memory is needed.
The theorem quantifies over the measured programs after constructing
the controller. A bound for a specific prover must still supply those
programs and prove the CPU implementations correct at the stated costs.

## What the controller does

1. [Admit an anchor](../Proofs/CryptixProofs/CertiAkita/DirectControlJudge.lean).
   Keep its work label, seed and original PLane03 replies. Reusing
   these replies removes the previous 45 or 69 extra oracle reads.
2. For the current lane, draw one independent 64-byte word. Redirect
   that address throughout a fresh preparation **and** admission.
   Keep the new word and work label only on acceptance at the same
   seed with a different decoded challenge. Every other outcome
   consumes one attempt at that lane.
3. Advance to the next lane after success. The
   [finite loop](../Proofs/CryptixProofs/CertiAkita/DirectControlLoopProgram.lean)
   uses one cap shared across lanes. Unused calls are padded.
   A rejected anchor or incomplete list produces the empty result.
4. [Measure the work register](../Proofs/CryptixProofs/CertiAkita/DirectControlProject.lean).
   The comparisons receive a projection of that word. The projection
   may map failure to a fixed default for an upper bound. Exact
   successful probabilities are proved before this fallback.

[Serial composition](../Proofs/CryptixProofs/CertiAkita/DirectControlSerialLaw.lean)
retains the full first basis label and factors the final amplitudes.
The [controller law](../Proofs/CryptixProofs/CertiAkita/DirectControlController.lean)
therefore holds at every fixed oracle. It sums the probabilities of
actual retry histories. The [classical tape proof](../Proofs/CryptixProofs/CertiAkita/DirectControlTapes.lean)
also proves that all valid records and the empty result have total
mass one. [Averaging](../Proofs/CryptixProofs/CertiAkita/DirectControlAverage.lean)
works even for events depending on the oracle. Each tape is fixed
independently of the oracle.

For m live lanes, [the boundary laws](../Proofs/CryptixProofs/CertiAkita/DirectControlBoundary.lean)
give the following success factors conditional on an admitted
anchor at a fixed oracle. Let pᵢ be the probability that a new
attempt succeeds on lane i.

| Shared cap | Complete-family factor |
|---|---|
| R < m | 0 |
| R = m | ∏ᵢ pᵢ |
| R = m + 1 | (1 + ∑ᵢ (1 − pᵢ)) ∏ᵢ pᵢ |

Success is monotone in R. These equalities do not imply that a
particular retry cap suffices against arbitrary provers. The
residual still charges `(2⁻²⁶⁷ + 1/R) K` for the occupied fibers K.
It also multiplies the remaining third readout and overlap terms by
m + 1. Neither K nor the lane probabilities are fixed by the profile.

## Charging conflicting records

[The row scan](../Proofs/CryptixProofs/CertiAkita/DirectControlRows.lean)
checks three rows per F or H path for each retained neighbor.
Its normalized output scores exactly when a lane satisfies
`Fork.Tail.Changed`. [The score](../Proofs/CryptixProofs/CertiAkita/DirectControlRowsShape.lean)
uses both main widths, the two binary widths and twice the allowed
radius. It checks the setup, nonzero difference, zero action,
coefficient and energy bounds. A computational limit for those
shapes is an explicit premise. An earlier bound for a different
radius does not discharge it.

[The digest scan](../Proofs/CryptixProofs/CertiAkita/DirectControlDigest.lean)
reconstructs the primary PFold03 messages for the anchor and all
retained work words. Changing PLane03 preserves the earlier header.
Two distinct reported inputs with equal full answers are both
present in the [actual trace](../Proofs/CryptixProofs/CertiAkita/DirectControlDigestEvidence.lean).

| Profile | m | Candidate rows | Extra row queries | Digest scan cap V |
|---|---:|---:|---:|---:|
| A26, A27 | 45 | 270 | 0 | 69,000 |
| C30 | 69 | 414 | 0 | 105,000 |

The [recording proof](../Proofs/CryptixProofs/CertiAkita/DirectControlRecording.lean)
bounds this particular digest event by
`(8(B+1+V)³ + 2V) / 2^512`. This argument uses the random-oracle
model. It leaves the earlier paired digest game in `M.charges`.
For B at most 2¹²⁸ the term fits inside
`2⁻⁹⁶ ((B+81)/2^128)²`. Adding it to the earlier oracle coefficients
and using B ≥ 1,592 gives the unshifted one-sixth allowance above.

## Why the computational budget is still open

The circuit construction is an existence proof over finite registers.
It uses classical choice and produces no controller executable.
The [addressed gate model](../Proofs/CryptixProofs/CertiAkita/DirectControlSupport.lean)
starts at one basis label. An addressed mix can increase support by
at most one. A uniform 512-bit digest therefore needs at least
2⁵¹² − 1 mixes in this model, even with deterministic decoding.
The reference sampler attains that count. This is specific to the
chosen gate set.

[Fixed classical tapes](../Proofs/CryptixProofs/CertiAkita/DirectControlFixed.lean)
let the charged experiment consume supplied words directly. The
proof of the distribution still uses the reference sampler.
[Serial control](../Proofs/CryptixProofs/CertiAkita/DirectControlPrice.lean)
can replicate gates over every basis label of a control register.
Consequently the query calculation does not supply a feasible time
bound. A useful implementation still needs efficient controlled
operations, metered decoding and comparison programs, and concrete
game limits at those costs.

## Rechecking and release status

Run the proof target in the matching checkout on the CPU build host.

```bash
cd Proofs
lake build --wfail CryptixProofs.CertiAkita.DirectControlAudit
```

[The audit](../Proofs/CryptixProofs/CertiAkita/DirectControlAudit.lean)
locks the kernel dependencies of the main results. The replay kit
includes the broader dependency report and strict replay logs.
The public fixtures still stop at a pending opening.

Production also requires arbitrary-prover recovery for the earlier
arrays and an authenticated terminal, a reviewed p275 parameter
certificate, the native Aiur relation through CheckEnv, a combined
numerical budget and the complete Route D verifier with reviewed
pins. Route B privacy remains separate. Neither release tag is enabled.
