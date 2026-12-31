# Public shell paths and adaptive message binding

[The byte client](../scripts/CheckAkitaPath.lean) proves a QROM
false-acceptance bound for comparing two **publicly resolved tables**
through the complete one- or two-step schedule, including its terminal
level. Every message selects a pair of tables and a common layout.
The original claim requires equality of the two tables selected at the
first level, before folding. A production PCS would have to justify
the relationship between those tables, a hidden opening, the public
commitment and the requested evaluation. This proof supplies no such
justification.

The public path uses a separate verifier from
[the APQ2 Route D artifact](certiakita-apq2.md). It has no Ix dispatch
tag. The result does not give a size estimate, soundness theorem or
hiding guarantee for a compressed Ix proof.

## Inputs and checks

The verifier fixes the plan, the maximum prefix length C, the public
statement, and functions that resolve tables and digit parameters from
complete messages. A measured output may select arbitrary input bytes.
For each level in order the [frame reader](../Cryptix/CertiAkita/ShellFrames.lean)
accepts one canonical frame.

| Field | Size in bytes |
| --- | ---: |
| Little-endian prefix length | w = floor(log₂(max(C,1))/8)+1 |
| Plan, level and lane-zero header | 64 |
| Expected claim digest | 64 |
| Sixteen canonical commitment words | 256 |
| Entire prefix, including any trailing zeros | 0 through C |

The first field delimits the parent hash input. All remaining fields
are hashed under `Ix-Akita-Q2-SP01`. Each child lane then uses the
level, lane and parent digest under `Ix-Akita-Q2-SH01`. A different
level order, length mismatch, missing level, unauthorized statement
or extra byte fails the checks. [Framing injectivity](../Cryptix/CertiAkita/ShellMessageKey.lean)
is about inputs to BLAKE2b-512. Equality of digests alone does not
authorize substituting a different message.

The [repacking checker](../Cryptix/CertiAkita/ShellRepack.lean)
checks both folded outputs. It expands each one into balanced digit
planes and repacks exactly their original coefficient order into
the next layout. It validates the digit alphabet, coverage of the
modulus and both total lengths. For each checked transition, equality
of the next two tables is equivalent to equality of the two folded
outputs at this level. At the final level the verifier compares the
folded outputs directly.

The [executable](../Cryptix/CertiAkita/ShellPathBytes.lean) and
[oracle replay](../Proofs/CryptixProofs/CertiAkita/ShellPathBytes.lean)
have identical results at the concrete hash. The replay always charges
the complete schedule for an accepted frame list, even for a native
short-circuit rejection during folding. Completeness requires a canonical
path with valid transitions and equal original tables.

## One experiment for all levels

Two tables can differ in many columns. A differing coefficient determines
a column and a residue class of the embedding stride before any digest
is drawn. [Projection](../Proofs/CryptixProofs/CertiAkita/ShellMessageSlice.lean)
carries this difference to a nonzero equation in the challenge ring.
Equality across the entire folded output requires that equation to
vanish. Its uniform probability is at most 2⁻²⁶⁵. The bound has no
factor for the number of coefficients, blocks or columns.

The parent and child oracles are parts of one domain. Prover queries
can superpose both, in any order. [The database bound](../Proofs/CryptixProofs/CertiAkita/ShellLinkProgress.lean)
charges either two recorded parents referencing the same child or a
recorded parent and a matching marked child. Before a conflict, a
new child can have at most one recorded parent. If the parent is
queried last, each existing entry rules out at most one of its 512-bit
links. For a database of fewer than N entries the maximum of the two
rates is at most max(2⁻²⁶⁵,N/2⁵¹²). This allows a comparison chosen from
the full preceding message, even if the prover selects it after making
quantum queries.

[The path induction](../Proofs/CryptixProofs/CertiAkita/ShellPath.lean)
finds an unequal pair with equal folded outputs on every falsely accepted
path. Both its parent request and a live child request occur in the
replayed trace. A zero-width input cannot witness a difference. The
[single bound](../Proofs/CryptixProofs/CertiAkita/ShellLinkBound.lean)
covers all such sites together. With Q scalar prover calls, at most Nv
scalar verifier calls and Q+Nv+1 ≤ 2⁶⁴, the
[client theorem](../Proofs/CryptixProofs/CertiAkita/ShellPathClient.lean)
gives

```text
Pr[accept with unequal original tables]
    ≤ (17/256) · ((Q+Nv+1)/2¹²⁸)²
    ≤ 2⁻¹³¹.
```

The exact verifier count is the sum of one plus the block count over
the levels. If every level has at most two blocks, Nv = 9 suffices.
There is no cryptographic hardness premise in this equality game. Its
scope excludes hidden-table recovery, computational binding and verifier
circuit costs. The [measured extraction theorem](certiakita-shell.md)
addresses a separate experiment.

## CPU and Lean checks

The [CPU vector](../CryptixTest/CertiAkita/ShellPath.lean) has 1,419
bytes and public tables prepared before verification. The test checks
three parent and six child hashes, two balanced radix-2³² repackings
and all 28,672 bytes of the three folded coefficient arrays against
independent reference digests. Altering the last source coefficient
and regenerating both successor tables passes both repacking checks
and fails at the terminal comparison.

Each accepted internal batch has at most
(number of levels) · (w + 384 + C) bytes. The downstream client checks
C = 49,613 for two levels and C = 32,947 for three. These choices
ensure fewer than 100,000 frame bytes. The public tables themselves
are supplied by the resolver, so the calculation does not show how
an arbitrary PCS witness can be sent in this space.

```sh
lake build --wfail Cryptix.CertiAkita.ShellPathBytes CryptixTest.CertiAkita.ShellPath
cd Proofs
lake build CryptixProofs.CertiAkita
lake env lean -DwarningAsError=true ../scripts/CheckAkitaPath.lean
lake env leanchecker --verbose CryptixProofs.CertiAkita.ShellPathClient
```
