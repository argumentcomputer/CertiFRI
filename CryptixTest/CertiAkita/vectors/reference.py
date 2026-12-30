"""Print the Interactive.lean fixture with Python 3.10+ and the standard library.

Run manually with python3 reference.py. The matrix is built by assigning each
row's coefficients directly. The sum-check polynomials are reconstructed from
evaluations by Lagrange interpolation and checked at all thirteen field points.
"""

from math import prod

Q = 13
POINT = [2, 3, 4]
ROOT = [(1, 0), (0, 1)]
ALPHA = 3
TAU0 = [2, 3, 4, 5, 6, 7, 8]
TAU1 = [2, 4, 6, 8]
VIRT = [6, 2, 4, 8, 11, 3, 9]
ZETA, GAMMA = 6, 8
FINAL = [3, 6, 10, 4, 2, 5, 12]
TERMINAL = [(1, 0), (0, 1), (-1, 0), (0, -1)] * 8
BINARY = {12, 13, 16, 17}  # Logical F and H values in the witness.


def pairs(xs):
    return list(zip(xs[::2], xs[1::2], strict=True))


def flatten(xs):
    return [v for row in xs for v in row]


SETUP = pairs([(i * i + 2 * i + 3) % Q for i in range(8)])


def digits(ring, binary=False):
    def split(x):
        if binary:
            return [-(((-x % Q) >> i) & 1) for i in range(4)]
        # Two balanced base-four digits cover [-10,5]. Lift residues 6..12
        # to negative representatives before extracting the low digit.
        x = x if x <= 5 else x - Q
        low = (x + 2) % 4 - 2
        return [low, (x - low) // 4]

    return list(zip(*map(split, ring)))


def dot(a, b):
    """Compute the polynomial product sum, then divide by X² + 1."""
    lo = mid = hi = 0
    for (r, s), (x, y) in zip(a, b, strict=True):
        lo += r * x
        mid += r * y + s * x
        hi += s * y
    return ((lo - hi) % Q, mid % Q), hi % Q


def chain(xs):
    raw, q0 = dot(SETUP, flatten(map(digits, xs)))
    first, q1 = dot(SETUP, digits(raw, True))
    last, q2 = dot(SETUP, digits(first, True))
    return [raw, first, last], [q0, q1, q2]


def weight(rs, i):
    return prod(r if (i >> j) & 1 else 1 - r for j, r in enumerate(rs)) % Q


def mle(rs, xs):
    assert len(xs) == 1 << len(rs)
    return sum(x * weight(rs, i) for i, x in enumerate(xs)) % Q


def interpolate(t, x, y):
    return tuple((u + t * (v - u)) % Q for u, v in zip(x, y, strict=True))


def evaluate(x):
    return (x[0] + ALPHA * x[1]) % Q


def matrix():
    """Rows for the two folded checks, B, D, F1, H1, F2, H2 and the claim."""
    rows = [[0] * 128 for _ in range(16)]
    offsets = [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 56, 64, 68, 72, 80, 88, 92]

    def add(row, j, factor):
        # A scalar factor acts on a recomposed value. A list acts on its digits.
        base, depth = (2, 4) if j in BINARY else (4, 2)
        for k in range(depth):
            coef = factor[k] if isinstance(factor, list) else factor * base**k
            for a, power in enumerate((1, ALPHA)):
                i = offsets[j] + 2 * k + a
                rows[row][i] = (rows[row][i] + power * coef) % Q

    setup = list(map(evaluate, SETUP))
    for j, axis in enumerate(setup):
        add(0, j, -weight([POINT[1]], j // 2) * 4 ** (j % 2))
        add(1, j, axis)
    for j, c in enumerate(ROOT):
        add(0, 4 + j, evaluate(c))
        add(1, 6 + j, -evaluate(c))
        add(2, 6 + j, setup[2 * j : 2 * j + 2])
        add(3, 4 + j, setup[2 * j : 2 * j + 2])
        for k in range(2):
            for a in range(2):
                i = offsets[4 + j] + 2 * k + a
                rows[8][i] = weight(POINT[::2], 2 * j + a) * 4**k % Q
    for j, index in enumerate(sorted(BINARY)):
        add(2 + j, index, -1)
        add(4 + j, index, setup)
    for row, j in enumerate((8, 9, 10, 11, 14, 15, 18, 19)):
        add(row, j, -(ALPHA**2 + 1))
    return rows


def coefficients(degree, fn):
    result = [0] * (degree + 1)
    for j in range(degree + 1):
        term = [fn(j)]
        for k in range(degree + 1):
            if k != j:
                # Multiply by (X - k) / (j - k).
                inv = pow(j - k, -1, Q)
                term = [(a - k * b) * inv % Q for a, b in zip([0] + term, term + [0])]
        result = [(a + b) % Q for a, b in zip(result, term)]
    for t in range(Q):
        assert sum(a * t**i for i, a in enumerate(result)) % Q == fn(t)
    return result


def bind(t, xs):
    return [(x + (y - x) * t) % Q for x, y in pairs(xs)]


def mapped(x):
    return x * (x + 1) % Q


def sumchecks(w, targets):
    rows = matrix()
    assert [sum(a * b for a, b in zip(row, w)) % Q for row in rows] == targets
    s = list(map(mapped, w))
    assert all(x in (0, 2) for x in s)
    assert not any(s[48:64] + s[72:88])
    state = 0
    messages = []
    for i, r in enumerate(VIRT):
        def quadratic(t):
            return mle(TAU0[i + 1 :], [x * (x - 2) for x in bind(t, s)])

        assert mle([TAU0[i]], [quadratic(0), quadratic(1)]) == state
        messages.append(coefficients(2, quadratic)[1:])
        state, s = quadratic(r), bind(r, s)
    assert state == s[0] * (s[0] - 2) % Q
    print("range", messages, "sClaim", s[0])

    def factor(i):
        binary = 48 <= i < 64 or 72 <= i < 88
        return (GAMMA + (ZETA if binary else 0)) * weight(VIRT, i) % Q

    m = [mle(TAU1, col) for col in zip(*rows)]
    a = list(map(factor, range(128)))
    state = (mle(TAU1, targets) + GAMMA * s[0]) % Q
    messages = []
    for r in FINAL:
        def cubic(t):
            columns = zip(bind(t, w), bind(t, m), bind(t, a))
            return sum(x * y + z * mapped(x) for x, y, z in columns) % Q

        assert (cubic(0) + cubic(1)) % Q == state
        constant, _, quadratic_term, cubic_term = coefficients(3, cubic)
        messages.append([constant, quadratic_term, cubic_term])
        state = cubic(r)
        w, m, a = bind(r, w), bind(r, m), bind(r, a)
    assert state == (w[0] * m[0] + a[0] * mapped(w[0])) % Q
    print("fused", messages, "wClaim", w[0], "column", m[0], "weight", a[0])


def main():
    f = list(range(1, 9))
    blocks = pairs(pairs(f))
    source = [flatten(map(digits, block)) for block in blocks]
    t = [dot(SETUP, x)[0] for x in source]
    e = [interpolate(POINT[1], a, b) for a, b in blocks]
    z = [dot(ROOT, col)[0] for col in zip(*source)]
    claim = mle(POINT, f)
    assert mle(POINT[::2], flatten(e)) == claim
    assert dot(SETUP, z)[0] == dot(ROOT, t)[0]
    positions = [tuple((x + 4 * y) % Q for x, y in zip(a, b)) for a, b in pairs(z)]
    assert interpolate(POINT[1], *positions) == dot(ROOT, e)[0]

    fs, fq = chain(t)
    hs, hq = chain(e)
    quotients = [dot(ROOT, e)[1], (dot(SETUP, z)[1] - dot(ROOT, t)[1]) % Q]
    quotients += flatten(zip(fq, hq))
    entries = z + e + t + [(x, 0) for x in quotients[:4]]
    for j in range(2):
        entries += [fs[j], hs[j], (fq[j + 1], 0), (hq[j + 1], 0)]
    live = [x % Q for j, a in enumerate(entries) for x in flatten(digits(a, j in BINARY))]
    assert len(live) == 96
    w = live + [0] * 32
    targets = [0] * 6 + [evaluate(fs[-1]), evaluate(hs[-1]), claim] + [0] * 7
    print("claim, commitment, opening", claim, fs[-1], hs[-1])
    print("quotients", quotients)
    print("logical values", entries)
    print("witness before padding", live)
    print("rows", targets[:9])
    sumchecks(w, targets)

    blocks = pairs(pairs(w))
    images = [dot(SETUP[:2], block)[0] for block in blocks]
    partials = [interpolate(FINAL[1], x, y) for x, y in blocks]
    response = [dot(TERMINAL, col)[0] for col in zip(*blocks)]
    assert dot(TERMINAL, images)[0] == dot(SETUP[:2], response)[0]
    assert dot(TERMINAL, partials)[0] == interpolate(FINAL[1], *response)
    assert mle(FINAL[:1] + FINAL[2:], flatten(partials)) == mle(FINAL, w)
    assert max(min(x, Q - x) for x in flatten(response)) == 4
    print("images", images)
    print("partials", partials)
    print("response", response)


if __name__ == "__main__":
    main()
