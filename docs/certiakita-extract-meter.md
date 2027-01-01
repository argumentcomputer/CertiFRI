# Direct extractor resource accounting

The [direct bound](../Proofs/CryptixProofs/CertiAkita/DirectExtractMeterJoint.lean)
connects the two-fold native range and trace theorem to an explicitly
metered, single-address measurement and refresh. It retains the
registration and witness-conversion obligations. It certifies no MSIS
profile, terminal opening, native prover or executable.

## Executed operations

The address port uses 16 personalization bytes followed by a bounded
message of at most 2²⁰ + 380 bytes. Every byte position has a presence bit
and eight data bits. The resulting width K is 9,440,748 bits.
[Compare.test](../Proofs/CryptixProofs/CertiAkita/DirectExtractMeterCompare.lean)
checks all K bits by a ladder of mixed-polarity Toffoli operations.
Each operation targets a separate scratch bit, using the previous flag
and one query bit. The reverse sequence restores the initial K+1
scratch bits.

After observing the address, fetch its old digest once with one ordinary
query. A refreshed call queries the original oracle. At the measured
address only, the two controlled XOR banks cancel the old digest and
add the externally sampled new one. The
[physical call](../Proofs/CryptixProofs/CertiAkita/DirectExtractMeterOracle.lean)
returns clean scratch. Each answer bit has its own conditional XOR.
One refreshed query costs 1 + 2K + 1,024 = 18,882,521 instruction ticks.
This is a conservative full-port implementation.

The [trial proof](../Proofs/CryptixProofs/CertiAkita/DirectExtractMeterTrial.lean)
splits the actual gate list at every possible measured query, retaining
the projection's unnormalized probability mass. Depending on the slot,
the refreshed oracle starts at that query or the next one. The final
output slot uses the complete prover. Both the taped state and its
measurement probability equal those of the existing reprogramming game.

## Budget

Let Q be the physical prover call count and N the postprocessor's
reserved calls. The [slot meter](../Proofs/CryptixProofs/CertiAkita/DirectExtractMeterCost.lean)
charges basis initialization, address measurement and fetch, mask
and scratch allocation, the original tape, the refreshed suffix,
work readout, the bit-program reader and the final address comparison.
The fetch is reserved even at the output slot. The total for one
trial and its recorded postprocessor reserves Q + 1 + N calls.
Each postprocessing call incurs the original bus/log charge plus
the refreshed query allowance. The reserved time is

```
setup(reader) + tape.length + Q × (2K + 1,024)
  + plan.reserve(N).time + N × 18,882,521.
```

Widths are maximized across sequential phases including all live ports,
the scratch ladder, the old and new masks, and the postprocessor's log.
The separate paired-continuation theorem counts one prefix, one fetch
and four executions of the reversible suffix. With j prefix calls this
part reserves 1 + 4Q − 3j calls. Verification and the response
projections of a paired extractor are additional. The single-trial
bound does not use the paired cost.

## Conditional security statement

For a fixed public role, callback, registry and later continuation,
`ExtractMeter.native_bound` establishes

```
Pr[continued run with false range or line conclusions]
  ≤ (2Q + 1)² × adv(bill) + Sequential.price(Q).
```

The premises include a fixed compatible wire format, a proved output
reader and a `Meter.Realization` for the recorded extraction code. The
conversion proof must map the outstanding event on that very run to
a scored output. The `Limit` hypothesis bounds all such processors at
their time, width and query budget. Only the outstanding event incurs
the single-slot loss.

The physical oracle, two-level adversary gates, mixed-polarity Toffoli
operations and controlled bit flips are the instruction set. The
slot and fresh challenge are externally supplied randomness. Neither
the hardware decomposition of those gates nor sampling circuitry is
included. A real application still needs a compatible postprocessor,
the proof of conversion, its concrete scored relation and a justified
advantage bound. The current experimental p275 parameters provide none
of these approvals automatically.
