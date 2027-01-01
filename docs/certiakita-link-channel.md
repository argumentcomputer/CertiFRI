# All seven link hash families in one QROM experiment

The [pinned Ix receipt](../scripts/akita-ixcc/CheckLinkedCertificate.lean)
now gives a single bound for the cross-field argument on the public
Init A route. The [previous reduction](certiakita-link-qrom.md) left
two events in the probability on the right. The new reduction charges
the sampling event and leaves **one opening error**. It uses the
existing 153,328-byte packet and the same verifier definition.

The [quadratic opening request](certiakita-quadratic-link.md)
uses the same public AIR fixture with a new field and work schedule.
Its link error term meets the allocated budget. The opening error
remains explicit and the candidate produces no PCS proof.

## What is proved

Fix the machine, key and expected output before the experiment. Fix a
function X assigning an fp128 matrix to each possible commitment root.
A quantum prover makes Q queries to a single random function with
512-bit outputs and selects all four public sections by measurement.
Put N = Q + 36. For N ≤ 2⁶⁴, Lean gives the following bound.

```text
Pr[accepted and the column conclusion fails]
    ≤ Pr[accepted and the Akita opening disagrees with X] + cost(Q)
    ≤ Pr[accepted and the Akita opening disagrees with X] + N² / 2¹⁰⁷.
```

The [Ix statement](../scripts/akita-ixcc/CheckLinkedChannel.lean)
ties both events to the same verifier, statement, measurement,
oracle and interpretation. The column conclusion bounds the centered
residue of four times every matrix cell by 2⁸⁵. It also equates all
20 AIR targets with the decoded Goldilocks column evaluations. The
opening event compares the PCS value with X at the exact linked
point used by Akita.

**This is a conditional reduction.** The experiment starts with X.
It does not extract such a table from the hidden lattice folds. The
[budget proof](../Proofs/CryptixProofs/CertiAkita/LinkCoinBudget.lean)
includes `cost_limit`, showing that the explicit cost exceeds one at
N = 2⁶⁴. This single-field estimate cannot certify the 128-bit target.
It gives no lower bound on an adversary's success probability.

## How the four error terms fit together

All hash inputs use the actual 16-byte personalizations and variable
length-framed messages. The adversary can query any personalization
and any message up to 1,048,956 bytes, in arbitrary superpositions.
The [address proofs](../Proofs/CryptixProofs/CertiAkita/LinkCoinSeparate.lean)
separate the relevant inputs. In particular, the three batching draws
and the round draw use the same `LDraw01` personalization. Their
four-byte coordinate fields separate their inputs even when the
digests coincide.

| Event | Fresh answers charged | Comparison fixed by |
| --- | ---: | --- |
| Column mixer collision | 19 / 2³⁰⁰ | Statement, AIR and root before sampling five Goldilocks coefficients |
| Oversized scaled cell passes all signed probes | 1 / 2²⁹⁰ | The candidate matrix before reading the two sign banks |
| Incorrect diagonal or probe reports pass | 16 × 834 / 2¹²⁸ | Header and 17,904 report bytes before the three fp128 draws |
| False quadratic sum reaches a correct endpoint | 32 / 2¹²⁸ per selected row | Reconstructed header, past draws and the current two coefficients |

The table lists fractions of fresh answers. The quantum bound
additionally includes recording, collision and selection costs.
Write P(Q,V,e) for the [recorded-chain estimate](../Proofs/CryptixProofs/CertiAkita/LinkedPathBound.lean).

```text
M = Q + 1 + V
P(Q,V,e) = 8 M² max(e, 2 M / 2⁵¹²) + 2 V / 2⁵¹²
cost(Q) = 32 × 128 × P(Q,35,32 / 2¹²⁸)
        + P(Q,2,19 / 2³⁰⁰)
        + P(Q,2,1 / 2²⁹⁰)
        + P(Q,3,16 × 834 / 2¹²⁸)
```

The first term includes the 32 possible rounds and the coloring
loss used to isolate a fresh draw. The last term accounts for the
ordered sixteen-trial samplers and the degrees 130 and 704. The
proofs use the [five-word projection](../Proofs/CryptixProofs/CertiAkita/LinkCoinGold.lean),
[sign-bit distribution](../Proofs/CryptixProofs/CertiAkita/LinkCoinSignsRate.lean)
and [post-report tests](../Proofs/CryptixProofs/CertiAkita/LinkCoinPost.lean).
No probability is conditioned on sampler success.

The [query bounds](../Proofs/CryptixProofs/CertiAkita/LinkCoinPrices.lean)
hold for the same ambient prover. For the post-report test the
complementary oracle fixes the mixer and signs. For the quadratic
steps it fixes all three earlier samplers. The [event split](../Proofs/CryptixProofs/CertiAkita/LinkCoinSplit.lean)
uses those exact observations. The [combined proof](../Proofs/CryptixProofs/CertiAkita/LinkCoinSecurity.lean)
uses a union bound without asserting independence of the events.
Substituting the concrete BLAKE2b function in the
[acceptance relation](../Proofs/CryptixProofs/CertiAkita/LinkCoinVerifier.lean)
recovers the executable verdict in both directions. That identity
does not assign a random distribution to the concrete hash.

## Verifier hash inputs and CPU replay

The recorder's V is a proof parameter. A verifier may actually
compute many more digests. The [finite support theorem](../Proofs/CryptixProofs/CertiAkita/LinkCoin.lean)
covers every candidate trial for one accepted nonce. Changing the
oracle anywhere else preserves the same accepted result, including
the challenge vector and final session.

| Family | Input bytes | Pinned Init A calls | Synthetic calls |
| --- | ---: | ---: | ---: |
| LSeed01 | 380 + AIR length | 1 | 1 |
| LGold01 | 96 | 5 | 5 |
| LSign01 | 105 | 262,144 | 131,072 |
| LBody01 | 17,984 | 1 | 1 |
| LDraw01, all four indices | 96 | 35 | 33 |
| LStep01 | 124 | 32 | 30 |
| LOpen01 | 144 | 1 | 1 |
| **Calls in the reference replay** | | **262,219** | **131,143** |
| **Compression blocks in that replay** | | **262,805** | **131,657** |
| All-trial input slots | | 262,819 | 131,713 |
| All-trial blocks at the actual AIR length | | 263,405 | 132,227 |
| Maximum blocks with a 1 MiB AIR | | 271,154 | 140,048 |

The [counting proof](../Proofs/CryptixProofs/CertiAkita/LinkCoinCalls.lean)
bounds distinct inputs and the sum of their unkeyed BLAKE2b compression
block counts. It includes all sixteen candidates even if the first
one succeeds. Neither measured fixture needed a second candidate.
The comparison digests of the two sign banks in the test harness
are excluded from protocol counts. The model excludes additional
nonce attempts, AIR verification, Akita verification and extractor
running time.

Reproduce on a CPU build host with the [paired checkouts](certiakita-linked-opening.md#reproduce-on-a-cpu-build-host).
Set PUBLIC to the four-section directory. The comparison is over
a separately verified statement.

```bash
bash scripts/akita-ixcc/check-book.sh --linked "$IX_ROOT"
trace=$(mktemp)
python3 -B scripts/akita-ixcc/linked-call-trace.py "$PUBLIC" > "$trace"
lake env lean --run scripts/akita-ixcc/CheckLinkedCalls.lean "$PUBLIC" "$trace"
```

For the small fixture use `CryptixTest/CertiAkita/vectors/fp128_link_30`.
The [reference](../scripts/akita-ixcc/linked-call-trace.py) and
[Lean diagnostic](../scripts/akita-ixcc/CheckLinkedCalls.lean)
compare the root, all field draws, a digest of each ordered sign
bank, the initial and final scalars, and the opening session.
The public case compared 1,080 bytes and the synthetic fixture 1,048.

## Remaining certification boundary

The commitment root, v7, wide AIR and Akita transcript computations
retain their ordinary functions in the link experiment. The
[hash-width audit](certiakita-hash-widths.md) identifies the shorter
bindings. The separate three-query memory estimate is in a different
game. The final theorem must cover those computations together,
supply the hidden-opening and computational reductions at the
extractor's budget, recover the intended Ix execution statement
and bind a production Route D executable. The byte cap and the
separate Route B hiding theorem remain open.
