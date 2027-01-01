# One-message switch into the quadratic evaluation trace

This is a candidate extension of the [two-fold verifier](p275-verifier-spec.md).
Keep the first two reductions exactly as they are. The new switch
uses the same degree-1024 commitment. It ends in a **pending packed
opening**. No child acceptance, terminal schedule or release tag is
authorized by this document.

The [packed tail candidate](certiakita-packed-tail.md) consumes this
claim and produces a smaller pending opening with 21 or 22 coordinates.
The following sizes stop before that additional reduction.

## What fits under 100,000 bytes

The first three numeric columns below are measured on all six native
CheckEnv examples. The [full-width v3 handoffs](certiakita-direct-qrom.md) now include
this message for all six native cases. Both readers matched every
packed output. Its length is fixed in Lean. Neither pending record nor the serialized IXOPREQ1 request belongs
in the packet.

| Profile | Arithmetic | Heights + F | Two reductions | Line | Subtotal | Left through 99,999 |
|---|---:|---:|---:|---:|---:|---:|
| A26 | 28,672 | 533 | 23,848 | 740 | 53,793 | 46,206 |
| A27 | 28,736 | 533 | 23,848 | 740 | 53,857 | 46,142 |
| C30 | 34,688 | 488 | 24,776 | 772 | 60,724 | 39,275 |

The tighter C case sets the shared budget. The previous dense
continuation cannot meet it. The [price theorem](../Proofs/CryptixProofs/CertiAkita/DirectDensePrice.lean)
charges at least 97,000 **additional** bytes for any number of those
continuations and their clear terminal, even with just one response
bit per slot. This gives lower bounds of 150,053, 150,117 and 156,952
bytes respectively. These are floors for that specific layout, not
packet forecasts. The assumptions include five response digits, two
32-plane image paths, the 73,728 binary suffix, the existing range and
product messages, and two terminal rings of degree at least 256 per
transmitted block with one block omitted.

### A concrete design budget

[DirectTraceBudget](../Proofs/CryptixProofs/CertiAkita/DirectTraceBudget.lean)
checks a conditional sizing example to guide the next reduction. Suppose
the terminal eventually receives just 8,192 signed digits. Two blocks
of 16 positions × 256 coefficients fit. With 64 signed terms per block
and digits in [−8,7], the honest response height is at most 1,024.
At 12 bits per response coefficient, the following allocation works.

| Terminal component | Bytes |
|---|---:|
| One transmitted T and E ring, 16 bytes per coefficient | 8,192 |
| Two full BLAKE2b-512 bindings for the omitted block | 128 |
| One four-byte nonce | 4 |
| 4,096 response coefficients | 6,144 |
| **Conditional total** | **14,468** |

The C case would then leave 24,807 bytes for **all** intervening
reductions and framing. Assigning 24,000 bytes to reductions would
give 99,192 bytes before framing, with 807 bytes left. This is a
design allocation only. No such complete schedule has been found.
It still needs a terminal inner-state commitment, a valid omitted-block
reconstruction, an approved parameter profile and its actual proof.
The 8,192-digit limit is far below the current 11,608,064 or 17,899,520
digits. The new line changes the representation of the evaluation.
It does not by itself shrink the committed vector.

Even a carry charging one digit per response entry and one digit per
inner and partial coefficient, with no range expansion, cannot reach
this example in two steps while retaining the present first block
order. The second output would exceed 26,900 entries. Any proposed
tail should account for that obstacle before freezing a circuit.

## Exact algebra

Let r be the previous 24- or 25-coordinate point, v the previous value
and J the full preceding pending bytes. Write x = r[8], y = r[9],
and let z be r without those coordinates, retaining order. Set
d = length(r) − 1. Write a bar for conjugation in p275². All base
coefficients come from the original zero-extended committed vector.

For flattened index i on the z cube, the four coefficients fⱼ have
addresses 1024 floor(i/256) + 256 j + (i mod 256). The existing ring
decoder yields two extension slots per i.

```text
A = f₀ + (u/2)(f₁−f₃)           B = f₂ + (u/2)(f₁+f₃)
c = [(1−x)(1−y), x(1−y), (1−x)y, xy]
h = (u/2)(c₁−c₃)                k = (u/2)(c₁+c₃)
w₀ = ((c₀+h)/2, (c₂+k)/2)
w₁ = (conj((c₀−h)/2), conj((c₂−k)/2))
z(T) = z + T (conj(z)−z)       w(T) = w₀ + T (w₁−w₀)
R(T) = w(T)₀ A(z(T)) + w(T)₁ B(z(T))
```

A and B denote their multilinear extensions. The selector has two
independent coefficients. Never divide by their sum. The verifier
rejects if both vanish. [DirectTraceSlots](../Proofs/CryptixProofs/CertiAkita/DirectTraceSlots.lean)
proves that packing these slots recovers the exact committed block.
[DirectTracePolynomial](../Proofs/CryptixProofs/CertiAkita/DirectTracePolynomial.lean)
proves degree at most d and R(0) + conj(R(1)) = v for honest input.

## Wire, oracle and statement

Send the constant coefficient followed by the coefficients of degrees
2 through d, each a canonical extension scalar encoded in 32 bytes.
Append the LE4 work nonce. That is 32d + 4 bytes. Recover the missing
linear coefficient as conj(v−R₀) − R₀ − Σ_{j≥2} Rⱼ. The challenge is
BLAKE2b-512 with personalization `IX.Akita.PLine01` over two LE64
length-framed parts [J, complete message including nonce]. The message
to the hash has 1,876 or 1,940 bytes, requiring 15 or 16 compression
blocks. Apply the existing 24-bit work predicate and canonical p275²
draw. Evaluate at t and retain (commitment, z(t), w(t), R(t), digest).
The 1,120- or 1,152-byte diagnostic packed claim is derived, never advice.

[DirectTraceHonest](../Proofs/CryptixProofs/CertiAkita/DirectTraceHonest.lean)
proves honest replay for a successful draw and nonzero selector.
[DirectTraceLive](../Proofs/CryptixProofs/CertiAkita/DirectTraceLive.lean)
bounds a successful work draw with a vanishing selector by 1/2²⁸⁰.
[DirectTraceQrom](../Proofs/CryptixProofs/CertiAkita/DirectTraceQrom.lean)
proves a single-oracle transition price at most
2⁻¹⁵ × ((Q+2)/2¹²⁸)². The registered array and prior selection may
depend on every answer outside the line domain. The prover measurement
may depend on the entire oracle. This result explicitly carries forward
the probability of a false packed opening. The registry, its connection
to extraction, the earlier two reductions, approved MSIS bounds and
Route D remain independent obligations.

## Cross-session test

For public native fixtures, `trace_line::prove_all(x,F,q,H,columns)`
returns the first two reductions and line in one producer call. To use
retained earlier proofs, `trace_line::prove(x,F,q,first,second,columns)`
regenerates the private vectors transiently. The verifier calls
`trace_line::derive_and_replay` with the arithmetic checker. Stage only
`line.bin` and the derived diagnostic `trace.bin` alongside each existing
v2 case. Do not export the columns or intermediate digits. The
`scripts/check-akita-direct.sh` runner checks the new files whenever
present. The experimental switch is separate from the frozen join
boundary pending review.
