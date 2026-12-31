"""Check the host or CUDA quadratic primitives against Python integer arithmetic."""

from ctypes import CDLL, c_size_t, c_uint32, c_void_p, create_string_buffer
from math import comb
from pathlib import Path
from random import Random
import sys

P = (1 << 128) - 0x6A23801F
RNG = Random(273)
ZERO, ONE, U = (0, 0), (1, 0), (0, 1)
# CryptixTest/CertiAkita/Fp128Ext.lean
X = (0x23456789abcdef00000111128c4e2ac2, 0xfedcba9876543210123456789abcdef0)
Y = (P-1, 0xccd12341234567801234567d8a44be52)
XY = (0xe2fc9d8f33c5bf5df728fca196ce4b12, 0x053714fd7d2670c1f70fba9ae32a7fde)


def add(*terms):
    return tuple(sum(c) % P for c in zip(*terms))


def neg(a):
    return -a[0] % P, -a[1] % P


def mul(a, b):
    return ((a[0]*b[0]+7*a[1]*b[1]) % P, (a[0]*b[1]+a[1]*b[0]) % P)


def random_ext():
    return RNG.randrange(P), RNG.randrange(P)


def encode(*xs):
    return b"".join(x.to_bytes(16, "little") for pair in xs for x in pair)


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def test_folds(lib):
    values = [ZERO, Y, ONE, U, X, (P-1, P-1), (2**64-1, 2**127), (P-2, P//2)]
    values += [random_ext() for _ in range(4097)]
    raw, n = encode(*values), len(values)
    count = (n+1)//2
    out = create_string_buffer(32*count)
    for r in [ZERO, ONE, U, X, Y, (P-1, P-1), random_ext()]:
        check(lib.akita_q2_fold(raw, n, encode(r), out, count) == 0, "fold error")
        left = add(ONE, neg(r))
        ref = [add(mul(left, a), mul(r, b))
               for a, b in zip(values[::2], values[1::2]+[ZERO])]
        check(out.raw == encode(*ref), f"fold mismatch at {r}")
        if r == X:
            check(out.raw[:32] == encode(XY), "Lean product vector")
    bad = encode((0, P))
    check(lib.akita_q2_fold(raw, n, bad, out, count) == 2, "noncanonical fold scalar")
    check(lib.akita_q2_fold(bad, 1, encode(X), out, 1) == 2, "noncanonical fold row")
    check(lib.akita_q2_fold(raw, n, encode(X), out, count-1) == 1, "short fold output")


def test_messages(lib):
    # Restore the linear term and evaluate via explicit powers, independently of Horner.
    for degree in (2, 3, 5):
        words, expected = [], []
        for r in [ZERO, ONE, U, X, Y] + [random_ext() for _ in range(512)]:
            claim, c0 = random_ext(), random_ext()
            higher = [random_ext() for _ in range(degree-1)]
            words.extend([claim, r, c0, *higher])
            linear = add(claim, neg(add(c0, c0, *higher)))
            y, power = c0, ONE
            for c in [linear, *higher]:
                power = mul(power, r)
                y = add(y, mul(c, power))
            expected.append(y)
        n, m = len(words), len(expected)
        raw, out = encode(*words), create_string_buffer(32*m)
        check(lib.akita_q2_next(raw, n, degree, out, m) == 0, "round error")
        check(out.raw == encode(*expected), f"degree {degree} update")
        check(lib.akita_q2_next(raw, n-1, degree, out, m) == 1, "truncated message")
        bad = raw[:-32]+encode((P, 0))
        check(lib.akita_q2_next(bad, n, degree, out, m) == 2, "noncanonical coefficient")
    check(lib.akita_q2_next(bytes(192), 6, 4, create_string_buffer(32), 1) == 1,
          "unsupported degree")


def test_shells(lib):
    for d, w, k in [(256, 64, 267), (512, 46, 265), (1024, 38, 268), (2048, 32, 265)]:
        inputs = [0, 1, 2**w-1, 2**w, 2**255, 2**256, 2**(k-1), 2**k-1, 2**k, 2**512-1]
        inputs += [RNG.getrandbits(512) for _ in range(127)]
        n = len(inputs)
        raw = b"".join(x.to_bytes(64, "little") for x in inputs)
        out = create_string_buffer(d*n)
        check(lib.akita_q2_shell(raw, n, d, out, d*n) == 0, "shell error")
        for i, x in enumerate(inputs):
            row = out[i*d:(i+1)*d]
            support = [j for j, c in enumerate(row) if c]
            check(len(support) == w and set(row) <= {0, 1, 255}, "invalid shell")
            signs = sum((row[j] == 255) << b for b, j in enumerate(support))
            rank = sum(comb(j, b+1) for b, j in enumerate(support))
            check(signs + (rank << w) == x % (1 << k), f"wrong slot d={d} i={i}")
        check(lib.akita_q2_shell(raw, n, d, out, d*n-1) == 1, "short shell output")
    check(lib.akita_q2_shell(bytes(64), 1, 64, create_string_buffer(64), 64) == 1,
          "unsupported shell")


def main():
    lib = CDLL(str(Path(sys.argv[1]).resolve()))
    ptr, size = c_void_p, c_size_t
    lib.akita_q2_fold.argtypes = [ptr, size, ptr, ptr, size]
    lib.akita_q2_next.argtypes = lib.akita_q2_shell.argtypes = [ptr, size, c_uint32, ptr, size]
    test_folds(lib)
    test_messages(lib)
    test_shells(lib)
    print("q2: 7 folds, 1551 compressed updates, 548 signed draws and rejection checks passed")


if __name__ == "__main__":
    main()
