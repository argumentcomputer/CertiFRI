# Metering the direct shared-attempt extractor

The [adaptive theorem](../Proofs/CryptixProofs/CertiAkita/DirectExtractAttemptsNative.lean)
connects the direct neighbor law to the physical XOR
[instruction meter](certiakita-extract-meter.md). It covers a selected
parent at either fold. A measured-slot procedure and an independent
fresh preparation are different experiments. The neighbor law uses the
latter on every retry.

## One actual history

Fix an oracle H, a site with m lane addresses, and a circuit with Q
standard oracle calls. The anchor runs once on H. A recorded callback
reads its measured work word and either rejects or selects one parent.
Rejection consumes no neighbor calls. On selection the controller reads
and caches each of the m original addresses and answers once.

Each attempt at coordinate i uses a new 512-bit digest and initializes
the full prover circuit in its basis state again. It executes every
prover call and every enabled callback query on the physical H, with
reversible correction at the selected address using the cached answer.
The scratch can be reused. The bit test compares the 267-bit slot,
which is proved equivalent to equality of the decoded shell challenges.
A repeated slot is a failed attempt, as is a rejected callback.

Let c₀ be the number of enabled queries in the anchor callback, and
cᵢⱼ those in the j-th neighbor callback at coordinate i. For a history
with uᵢ attempts on each axis, [chosen_calls](../Proofs/CryptixProofs/CertiAkita/DirectExtractAttemptsSelection.lean)
gives the following exact count after a parent was selected.

```
Q + c₀ + m + Σᵢ Σⱼ<uᵢ (Q + cᵢⱼ)
```

If the selection program reserves N₀ calls, the chosen site's callback
reserves Nⱼ calls and the shared cap is R, this is at most
Q + N₀ + m + R(Q + Nⱼ). The worst-case reservation takes componentwise
maxima over possible parents, including the rejection branch. It does
not charge a separate anchor per candidate parent. The fixed-site case
uses N₀ = Nⱼ. Visiting one window at each direct edge takes 512 + 128 =
640 cache reads for A and 1,024 + 256 = 1,280 for C. These totals count
only the two original windows.

## Time and live workspace

[Attempts.Batch](../Proofs/CryptixProofs/CertiAkita/DirectExtractAttemptsBatch.lean)
and [Attempts.History](../Proofs/CryptixProofs/CertiAkita/DirectExtractAttemptsHistory.lean)
sum the work on the actual history and maximize reusable widths. Every
attempt pays for basis initialization, the explicit gate tape, query
correction, work measurement, the digit comparison, packet formation
and the recorded callback. Its ordinary command time is the length of
the instruction list plus actual log length times the format's I/O
charge. Only enabled callback queries pay for the oracle and the extra
reversible correction. The conservative control allowance reserves a
result copy on every trial. The live bill separately holds the cached
addresses and answers, the initial measured word, the retained reply
slots and the selection result. It does not sum temporary workspaces
across retries.

The theorem `with_prefix` adds a separate measured-slot prelude exactly
once when one is needed. It charges its projected address and old-answer
fetch, any supplied additional controller bill and any still-live bits.
This composition is about resources. It does not assert an independence
or state-restoration property connecting two different experiments.

## Relation to the probability bound

[Attempts.Failures](../Proofs/CryptixProofs/CertiAkita/DirectExtractAttemptsFailures.lean)
expands every geometric failure factor into the physical probability of
the rejected work words and digest values. Summing over those histories
returns the original successful transcript mass. [Attempts.Stopped](../Proofs/CryptixProofs/CertiAkita/DirectExtractAttemptsStopped.lean)
proves that every nonzero complete history has the claimed first-success
positions and fits its shared cap. The deterministic resource bound
also applies to exhaustion histories with no retained result.

`Selector.native` retains the probability of successful metered
neighbor collection, the active-fiber allowance and the original
two-fold range and line price. It requires a recorded bit-program
selection implementation and a compatible acceptance callback for
each site. The callback must recognize that same site and the selector
must cover the outstanding native event. Any implementation of the
controller, site generation, challenge randomness, final witness
reconstruction and its checks still needs its own bill. No conversion
of the neighbor transcripts to authenticated arrays is supplied by
these cost theorems. They confer no parameter approval or full
security claim.
