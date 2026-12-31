"""Independently generate and replay the public 5-bit OuterV2.lean fixture."""
from hashlib import blake2b, sha256
from itertools import product
from pathlib import Path

Q = 2**128 - 0x6A23801F
ZERO, ONE = (0, 0), (1, 0)
ALPHA, BETA = (12, 0), (0, 1)
PUBLIC = ((3, 1, (2, 3)), (-2, 4, (6,)))
ANCHOR = b"".join(i.to_bytes(8, "little") for i in range(1, 9))
# Child count, parent depth and remaining four-way layers.
LAYERS = ((2, 0, 2), (4, 1, 1), (4, 3, 0))
FIXTURE_SHA256 = "af297cdbaa8378516c097dd4957052161f4a1d5239b461c294373d4c14da9f61"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def add(*xs):
    return tuple(sum(coords) % Q for coords in zip(*xs))


def neg(x):
    return -x[0] % Q, -x[1] % Q


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c + 7*b*d) % Q, (a*d + b*c) % Q


def prod(xs):
    acc = ONE
    for x in xs:
        acc = mul(acc, x)
    return acc


def encode(*xs):
    return b"".join(z.to_bytes(16, "little") for pair in xs for z in pair)


def read(buf):
    require(len(buf) == 32, "truncated scalar")
    x, y = int.from_bytes(buf[:16], "little"), int.from_bytes(buf[16:], "little")
    require(max(x, y) < Q, "noncanonical scalar")
    return x, y


def entry(term):
    mult, tag, values = term
    fp, power = (tag, 0), BETA
    for value in values:
        fp = add(fp, mul(power, (value, 0)))
        power = mul(power, BETA)
    return (mult % Q, 0), add(ALPHA, neg(fp))


def combine(nodes):
    # Direct common denominator, including every signed term.
    dens = [den for _, den in nodes]
    num = ZERO
    for i, (x, _) in enumerate(nodes):
        num = add(num, mul(x, prod(dens[:i] + dens[i+1:])))
    return num, prod(dens)


def leaves():
    table = []
    for i in range(32):
        j = i % 16
        term = (1 if i < 16 else -1, 9+j, (1+j,))
        extra = PUBLIC[:1] if i == 0 else PUBLIC[1:] if i == 31 else ()
        table.append(combine([entry(t) for t in (*extra, term)]))
    return table


def start(den, anchor, public):
    def integer(x):
        return str(x).encode("ascii") + b"\0"

    require(den != ZERO, "zero root denominator")
    num, (a, b) = combine([entry(t) for t in public if t[0]])
    inv = pow((a*a-7*b*b) % Q, -1, Q)
    root = mul(mul(num, (a*inv, -b*inv)), den), den
    frame = anchor + b"\x05\x00" + encode(ALPHA, BETA, den, root[0]) + integer(len(public))
    for mult, tag, vals in public:
        frame += integer(mult) + integer(tag) + integer(len(vals)) + encode(*[(v, 0) for v in vals])
    return root, blake2b(frame, person=b"Ix-Akita-Q2-GR01").digest()


def mix(node, lam):
    return add(node[0], mul(node[1], lam))


def equality(point, other):
    require(len(point) == len(other), "point dimension")
    return prod(add(mul(x, y), mul(add(ONE, neg(x)), add(ONE, neg(y))))
                for x, y in zip(point, other))


def evaluate(table, point):
    # Expand the Boolean Lagrange basis directly, least significant bit first.
    require(len(table) == 1 << len(point), "wrong leaf count")
    weights = [prod(x if (i >> j) & 1 else add(ONE, neg(x)) for j, x in enumerate(point))
               for i in range(len(table))]
    return tuple(add(*(mul(c, w) for c, w in zip(col, weights))) for col in zip(*table))


def frame(tag, layer, anchor, point):
    return bytes([tag, *layer]) + anchor + encode(*point)


def chain_key(layer, anchor, point, lam, seed, link, claim):
    fan, n, _ = layer
    stage = 1 if fan == 2 else 2
    return (frame(1, layer, anchor, point) + encode(lam) + bytes([n]) + seed
            + bytes([stage]) + link + encode(claim))


def digest(key):
    return blake2b(key, person=b"Ix-Akita-Q2-GK02").digest()


def checked_draw(key):
    h = digest(key)
    require(int.from_bytes(h[32:48], "little") < 2**116, "work predicate")
    return h, read(h[:32])


def replay(proof, table, anchor=ANCHOR, public=PUBLIC):
    require(len(proof) == 1360, "wrong packet size")
    node, link = start(read(proof[:32]), anchor, public)
    cursor, point = 32, []
    nonces = []

    def take(n):
        nonlocal cursor
        cursor += n
        return proof[cursor-n:cursor]

    def draw(key, suffix=b""):
        nonces.append(cursor)
        return checked_draw(key + take(4) + suffix)

    for layer in LAYERS:
        fan, n, _ = layer
        seed, lam = draw(frame(0, layer, anchor, point) + link + encode(*node))
        link, claim, past = seed, mix(node, lam), []
        for _ in range(n):
            key = chain_key(layer, anchor, point, lam, seed, link, claim)
            coeffs = take(32*(fan+1))
            c0, *higher = [read(coeffs[j:j+32]) for j in range(0, len(coeffs), 32)]
            link, r = draw(key + coeffs, encode(*past))
            linear = add(claim, neg(add(c0, c0, *higher)))
            claim = ZERO
            for c in reversed([c0, linear, *higher]):
                claim = add(c, mul(r, claim))
            past.append(r)
        raw = take(fan*64)
        scalars = [read(raw[i:i+32]) for i in range(0, len(raw), 32)]
        children = list(zip(scalars[:fan], scalars[fan:]))
        gate = mul(equality(point, past), mix(combine(children), lam))
        require(gate == claim, "layer equation")
        child_key = bytes([fan]) + raw
        link, x = draw(frame(2, layer, anchor, past) + link + encode(claim) + child_key)
        low = [x]
        if fan == 4:
            link, y = draw(frame(3, layer, anchor, past) + link + child_key)
            low.append(y)
        node, point = evaluate(children, low), low + past
    require(cursor == len(proof), "trailing bytes")
    require(node == evaluate(table, point), "leaf evaluation")
    return link, point, node, nonces


def interpolate(values):
    # Lagrange coefficients on 0,...,degree, independent of Lean's divided differences.
    result = [ZERO]*len(values)
    for i, value in enumerate(values):
        scale, poly = 1, [1]
        for j in range(len(values)):
            if j != i:
                scale *= i-j
                poly = [a-j*b for a, b in zip([0]+poly, poly+[0])]
        result = [add(a, mul(value, (b*pow(scale, -1, Q), 0))) for a, b in zip(result, poly)]
    return result


def generate(table):
    levels = {32: table}
    for n in (8, 2):
        levels[n] = [combine(levels[4*n][4*i:4*i+4]) for i in range(n)]
    actual = combine(levels[2])
    node, link = start(actual[1], ANCHOR, PUBLIC)
    require(node == actual, "boundary disagrees with full table")
    proof, point = bytearray(encode(node[1])), []

    def search(key, suffix=b""):
        for i in range(65536):
            nonce = i.to_bytes(4, "little")
            h = digest(key + nonce + suffix)
            if h[47] == 0 and h[46] < 16 and all(int.from_bytes(h[j:j+16], "little") < Q
                                                for j in (0, 16)):
                proof.extend(nonce)
                return h, read(h[:32])
        raise RuntimeError("nonce search exhausted")

    for layer in LAYERS:
        fan, n, _ = layer
        rows = levels[fan << n]
        seed, lam = search(frame(0, layer, ANCHOR, point) + link + encode(*node))
        link, claim, past = seed, mix(node, lam), []

        def children(u):
            return [evaluate(rows[j::fan], u) for j in range(fan)]

        def summand(u):
            return mul(equality(point, u), mix(combine(children(u)), lam))

        for j in range(n):
            def partial(t):
                return add(*(summand(past + [t] + list(tail))
                             for tail in product((ZERO, ONE), repeat=n-j-1)))
            values = [partial((i, 0)) for i in range(fan+2)]
            require(add(*values[:2]) == claim, "sum-check endpoints")
            c0, _, *higher = interpolate(values)
            coeffs = encode(c0, *higher)
            proof.extend(coeffs)
            key = chain_key(layer, ANCHOR, point, lam, seed, link, claim)
            link, r = search(key + coeffs, encode(*past))
            claim = partial(r)
            past.append(r)
        kids = children(past)
        raw = b"".join(encode(*col) for col in zip(*kids))
        proof.extend(raw)
        child_key = bytes([fan]) + raw
        link, x = search(frame(2, layer, ANCHOR, past) + link + encode(claim) + child_key)
        low = [x]
        if fan == 4:
            link, y = search(frame(3, layer, ANCHOR, past) + link + child_key)
            low.append(y)
        point = low + past
        node = evaluate(rows, point)
    return bytes(proof), (link, point, node)


def main():
    table = leaves()
    proof = Path(__file__).with_suffix(".bin").read_bytes()
    rebuilt, state = generate(table)
    require(proof == rebuilt, "Lean and Python encodings differ")
    require(sha256(proof).hexdigest() == FIXTURE_SHA256, "changed fixture")
    link, point, node, nonces = replay(proof, table)
    require((link, point, node) == state, "transcript disagrees with full table")
    require(nonces == [32,164,168,332,592,596,600,764,928,1092,1352,1356], "nonce layout")

    flips = nonces + [0,36,172,336,604,768,932,1096,1351]
    bad = [(proof[:i] + bytes([proof[i] ^ 1]) + proof[i+1:], table) for i in flips]
    bad += [(proof[:i] + Q.to_bytes(16, "little") + proof[i+16:], table)
            for i in (0, 172, 188, 1096, 1112)]
    bad += [(proof+b"\0", table), (proof[:-1], table), (proof, table[:-1]),
            (proof, [(ZERO, ONE)] + table[1:]), (proof, table, bytes(64)),
            (proof, table, ANCHOR, PUBLIC[::-1])]
    for i, args in enumerate(bad):
        try:
            replay(*args)
        except ValueError:
            continue
        raise AssertionError(f"accepted mutation {i}")
    print(f"{len(proof)} bytes, sha256={sha256(proof).hexdigest()}")
    print(f"{len(nonces)} checked draws, {len(bad)} mutations rejected")
    print(f"final link={link.hex()}\npoint={point}\nnode={node}")


if __name__ == "__main__":
    main()
