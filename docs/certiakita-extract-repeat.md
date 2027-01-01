# A shared stopping budget for signed-shell neighbors

The first accepted measurement fixes one site and its complete oracle
table. For each required coordinate, substitute only that digest and
prepare the original prover afresh. Retain the first accepting response
that selects the same site and changes the decoded challenge. Stop
immediately on exhausting a **single total budget** of R attempts.

## What changed

The [previous calibrated bound](certiakita-shell.md#a-bound-calibrated-to-the-success-gap)
allowed `2 d t k (floor(log₂ k)+2)` attempts at **each** coordinate of
a selected site. Here d is a public integer certifying a success gap
of at least 1/d, t is the number of eligible sites and k bounds their
individual widths. The previous guarantee retained at least a quarter
of the gap before deductions.

[Shared.calibrated](../Proofs/CryptixProofs/CertiAkita/DirectExtractRepeatClient.lean)
proves that **2 d K attempts in total** retain at least half the gap
before deductions. K is the sum of the eligible widths, so K ≤ t k.
The proof charges the actual masses of bad recodings and inconsistent
signed differences. It uses the existing joint processor with its
original alphabet and slot rate. A retained history of positive mass
maps to a checked log via
[Shared.timed_support and Shared.checked_log](../Proofs/CryptixProofs/CertiAkita/DirectExtractRepeatMass.lean).
With the corresponding source output,
`ShellAdvantage.source_spec` then identifies a source explaining the
anchor's bounded reply and public images.

These are sufficient attempt allowances for one fixed eligible site
with width k. Each entry multiplies d and excludes the initial anchor.

| Width k | Previous total | Shared total | Ratio |
|---:|---:|---:|---:|
| 128 | 294,912 | 256 | 1,152 |
| 256 | 1,310,720 | 512 | 2,560 |
| 512 | 5,767,168 | 1,024 | 5,632 |
| 1,024 | 25,165,824 | 2,048 | 12,288 |

[Shared.capped](../Proofs/CryptixProofs/CertiAkita/DirectExtractRepeatClient.lean)
bounds scalar calls by `(1+R)(Q+Nv)+m` at a selected site of width m.
The m calls cache the original digests. Q is the per-run prover query
bound and Nv covers verification. Failed attempts count. The actual
costs may vary with the history because the call bound is pointwise.

## Why a single budget works

For a fixed table, put a for the original probability of acceptance at
the chosen site and cᵢ for the fresh probability of a qualifying neighbor
at coordinate i. A first success after j failures has mass
`(1−cᵢ)^j cᵢ`. The sum over delay vectors with `Σᵢ(jᵢ+1) ≤ R` defines
the conditional success probability W. Products of independent fresh
runs occur only **before** averaging the common oracle. The original
anchor mass occurs once.

A waiting time truncated at R has expectation eᵢ. Counting the
exhaustion branch gives eᵢ ≤ R and `cᵢ eᵢ = 1−(1−cᵢ)^R`.
For any δ > 0, `(cᵢ+δ)eᵢ ≤ 1+Rδ`. The
[finite waiting-time calculation](../Proofs/CryptixProofs/CertiAkita/DirectExtractRepeatLaw.lean)
proves

```
R a ≤ R a W + (1+Rδ) Σᵢ a/(cᵢ+δ).
```

For coordinate i, let fᵢ be the average of a over all replacements
of that digest, leaving every other digest untouched. Discarding equal
decoded challenges costs at most δ, giving fᵢ ≤ cᵢ+δ. Swapping one
oracle entry with an independent digest proves that the mean of
`a/(cᵢ+δ)` is at most the probability that fᵢ is positive. The zero
case is handled explicitly. See the
[active-fiber proof](../Proofs/CryptixProofs/CertiAkita/DirectExtractRepeatActive.lean).

## Full-width p275² specialization

[Direct.Extract.selected](../Proofs/CryptixProofs/CertiAkita/DirectExtractRepeatSelected.lean)
allows an arbitrary finite measured parent selection on the full
personalized BLAKE2b oracle space. Each parent fixes one edge, profile
and 64-byte seed. Both direct lane labels and their exact colex decoder
are covered by [Direct.Extract.actual](../Proofs/CryptixProofs/CertiAkita/DirectExtractRepeatDirect.lean).
The single-draw rate is δ = 2⁻²⁶⁷. The work register may depend on the
whole oracle. Each selected site's verifier predicate must bind every
prefix and descendant condition that is to survive a fresh trial.

Let K be the sum of the probabilities of positive fibers across the
candidate sites and their coordinates. For R > 0 the theorem gives

```
accepted probability ≤ collected neighbor mass + K (2⁻²⁶⁷ + 1/R).
```

The [transcript law and support](../Proofs/CryptixProofs/CertiAkita/DirectExtractRepeatTranscript.lean)
expand the collected mass into actual accepted work registers. Every
positive summand has a distinct decoded challenge at each specified
address and exactly the original off-axis digests. A public admission
rule can upper bound K via `adaptive_cap` if a site admitted after
substituting one of its own digests was already admitted before that
change. This condition needs proof for the selected application.
No small K is assumed for an unrestricted proof-dependent choice of
seeds. The one-site numerical examples do not bound that choice.

The result is a one-edge neighbor collection lemma. It does not yet
establish the descendant-certified transcript tree of Akita §10.3,
construct registered arrays from the native proof, validate p275²
matrix parameters, or establish a full runtime bound. In particular,
fresh state preparation must be available and the total work still
scales inversely with the success gap. The direct specialization does
not transport the older field's checked source processor to p275².
Neither result constitutes end-to-end soundness.
