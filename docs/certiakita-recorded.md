# CertiAkita physical opening reduction

[Recorded.accepted_receipt](../scripts/akita-ixcc/CheckV7RecordedCertificate.lean)
starts with the six-input decision of `Ix.Cert.Akita.Binding.Admission.verify`.
It retains the previous concrete verifier statement, key checks and
[through-ζ reduction](certiakita-prefix.md). It adds estimates for all
three types of physical challenge event following the opening claims.

**Status.** The theorem is a conditional soundness reduction for a
public comparison that takes both proof bodies. Row authentication
and the metered matrix limit remain open. The current grid does not
encode acceptance of the entire v7 verifier. The Rust CPU benchmark
is a separate experiment. Neither a successful benchmark nor an
admitted theorem environment certifies the production ELF.

## Which probabilities are now bounded

Use the same physical byte oracle, one shard, a checked v7 system,
187 queries and a public domain covering the opening values. Write
`S = (N / 2^128)^2` with `Q+101 ≤ N ≤ 2^64`. The fixed public key,
route and policy precede the prover. The measured output may select
its own submitted bytes and proof shape.

| Contribution | Upper bound | Scope |
| --- | ---: | --- |
| APQ2 information loss | 21 S / 256 | Earlier public grid comparison |
| Any reachable sampler exhaustion | S / 256 | Uses the stronger simultaneous 2⁻¹⁴⁰² bound |
| Five prefix fields | S / 1024 | Sufficient when `MainPrice.tally k.sys b ≤ 2^50` |
| Tensor cancellation | 83 S / 256 | One sixth-round test |
| Loss of the fold invariant | 83 S / 256 | Sum over all 32 possible fold positions |
| Grinding and terminal indices | 13 S / 256 | Sum over all 33 possible termination depths |
| Disagreement with authenticated rows | 13 S / 256 | Sufficient **open** allocation, both row families together |
| Signed matrix witness | 41 S / 256 | Explicit computational assumption at the measured cost |

The [measured inequality](../scripts/akita-ixcc/CheckV7RecordedCost.lean)
retains exact rates before allocation. The
[numerical bound](../scripts/akita-ixcc/CheckV7RecordedBounds.lean)
gives, for a common auxiliary APQ2 table selected before the row
interpretation,

```text
Pr[failure] ≤ εmatrix + (201/256 + 1/1024) S + Pr[rowFault].
```

For one suitable interpretation at each auxiliary table, the two
open allocations suffice for failure at most S, hence at most 2⁻¹²⁸.
The circuit-size premise applies to the original measured circuit.
It requires the processor implementing the public extraction, the
assigned commitment and an explicit time, width and query ceiling.
The associated information inequality instead exposes the probability
of the actual matrix witness.

### Why the terminal count is covered

The physical analysis uses [agreement 105/256](../Proofs/CryptixProofs/CertiAkita/V7PhysicalThreshold.lean)
on the blowup-eight branch. The corresponding curve multiplicity and
degree estimates use 6 and 19. The independently addressed bank theorem
retains 215/512. This is a choice in the soundness proof. The original
verifier, wire format and FRI query count are unchanged.

* [Tensor](../Proofs/CryptixProofs/CertiAkita/V7RecordTensor.lean).
  Six recorded absorb inputs fix the predicate before the tensor draw.
  The successful sampler projects at most 32 coordinates out of 1,280
  counter blocks with their actual variable consumption.
* [Folds](../Proofs/CryptixProofs/CertiAkita/V7RecordFold.lean).
  Commit work has difficulty zero and consumes no witness bytes.
  The test at position i depends on the initial opening statement,
  the tensor schedule and commitment i. It may ignore the later suffix.
* [Terminal](../Proofs/CryptixProofs/CertiAkita/V7RecordQueries.lean).
  The final key records the last state, polynomial, arities and work
  witness. Matching parent logs [determine the full predicate](../Proofs/CryptixProofs/CertiAkita/V7RecordUnique.lean)
  on candidate counter rows, including when there are zero folds.
  The argument includes the actual 28-bit work answer and 187 indices.
  Each path pays quantum recording losses. The union over all depths
  allows the measured proof to choose its length.

## Remaining row problem

The [sum](../Proofs/CryptixProofs/CertiAkita/V7RecordSum.lean) leaves
the event that an authenticated input row or reconstructed FRI row
differs from a single interpretation of the commitments. For a
[finite record selector](../Proofs/CryptixProofs/CertiAkita/V7RecordLog.lean)
the event implies a digest collision inside that record or an omitted
physical call on a restored path with at most 97 hashes. A selector
may use the Merkle table and preamble. It cannot inspect the proof
suffix or the prover's private query history. No coverage guarantee
follows just from the finite cardinality of the record.

The separate [mutable-database lemmas](../Proofs/CryptixProofs/CertiAkita/V7LivePhysical.lean)
address recording the Merkle responses in the same compressed
oracle as one challenge. A new output changes the interpreted rows
only when it meets an old Merkle input or a root read from a parent.
Each parent mentions at most two such roots. The resulting bound
charges both creation and removal of marks. Its final readout still
assumes a witnessing verifier trace. The proof must connect these
per-challenge experiments to the same observed database and account
for all recording queries before this can discharge row authentication.

## Key and cost boundary

The opening cap is the larger of the previous prefix cap and
`72 + 40 × 9 × circuits × maxWidthBound`. With 62 circuits and
width bound 1,264 this is 28,212,552 bytes. The dynamic tagged
address has 225,700,954 bits. The [cost proof](../Proofs/CryptixProofs/CertiAkita/V7RecoverPort.lean)
gives fixed contributions of 69,119,440,898 time ticks and
23,264,178,190 bits, plus the processor and prover terms.
These describe the reduction's logical registers. The bound on
initialized hash messages is independent of transmission size.

The tested [fixed-C root](certiakita-ix-0.6-handoff.md) instead uses
70 circuits and a span of 31,852,872 bytes. Its measured header
passes the prefix gate with bounds `⟨1,1,64,18,2^30,2^31⟩` and gives
`MainPrice.tally = 3548716785950`. The six entries count shards,
claims, messages, argument length, trace rows and lookup rows.
The dynamic fixed-cost special case does not cover this cap.
The general bound retains `Port.cost B A` at the selected capacity.
The pure Lean verifier accepted the full original envelope and
rejected a changed claim. This does not supply the second proof
body required by `Admission.verify`.

## Replay

Run the [IxCK export and independent check](certiakita-v7-route-a.md#checking-a-theorem-environment)
with `--export-recorded`. The three candidate values must be reviewed
independently. This mechanism checks the theorem closure and the
verifier premise. The production Route D executable needs four
separate authenticated pins and both Ixon environments.

For a public fixed-C fixture, run the prefix probe or omit
`--prefix-only` to also check the original transparent proof and
a changed external claim. Use absolute input paths.

```sh
script="$PWD/scripts/akita-ixcc/CheckFixedC.lean"
(cd "$IX_ROOT" && lake build +Ix.Cert.Akita.Admission)
(cd Proofs && lake build CryptixProofs.CertiAkita.V7RecoverPort CryptixProofs.CertiAkita.V7MainPrice)
export LEAN_PATH="$(cd Proofs && lake env printenv LEAN_PATH):$(cd "$IX_ROOT" && lake env printenv LEAN_PATH)"
lean --run "$script" --prefix-only "$VK" "$CLAIMS" "$F900"
```
