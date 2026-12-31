"""Integer and hashlib replay of the 512-row public AirExample.lean fixture.

The GKR and AIR verifier consumes the first 11,340 bytes. Independently
regenerate all native rows, check the full public LogUp tree, recompute
the fp128 commitment by integer convolution, and verify the final opening.
"""
from hashlib import blake2b, sha256
from pathlib import Path
import runpy
import struct

from gkr_v2 import (ANCHOR, ONE, Q, ZERO, add, combine, encode, equality,
                    evaluate, frame, mix, mul, neg, read, require)


GOLD = 2**64 - 2**32 + 1
BASE = 2**32
CHUNK = 2**16
ROWS = 512
TREE, PREFIX, TOTAL = 8796, 11340, 44108
FIXTURE_SHA256 = "158a2263d6a2f1f93e1d512e273846f3ab219d1b6e4ae3eada490eee98b4ec5c"
ALPHA, BETA = (0, 1), ONE
GKR, AIR = b"Ix-Akita-Q2-GK02", b"Ix-Akita-Q2-AI01"
INPUTS = (
    (0, 1), (GOLD-1, GOLD-1), (BASE, BASE), (BASE-1, BASE-1), (CHUNK+1, GOLD-2),
    (0x0123456789abcdef, 0xd1b54a32d192ed03),
    (0xfedcba9876543210, 0x3141592653589793),
    (0xffffffff00000000, 0x9e3779b97f4a7c15),
)
# Expected public input from the independent Lean run, never read from the proof.
COMMITMENT = bytes.fromhex("""
280f979d7e4930a82a9ade208d0a0f45c8a5422417c361d9a2c5c3237f17963a
c39e820a9d2e8367f0a17f1b7984e5ef8b3de4d34ec84320d1c12249110978b0
1f9e5f31adc553f072f612b90d5685ab89d99d850f8b2cce28bd37c2c230bd5d
853a783d405121c7e295702c25654dcca1e58cea056b30abe6d1129771d0d412
0a5a19e4aab61daf5946f62a2a41c2839bf453306b528e7daa7a3228b7ff9522
55f2fb50536a92ce6d7596c951f37d0cb33738368874f4b5e678c2de5e810703
0436f6cc80ea67bc0da728c81550179eec603a29a7f0235f18878e16f743ed13
ef93e36682f113b71782ac1bc03c0dfd9bedeb4ba619708984ce1e756b0c652c
""")
EXPECTED_VALUE = (159630301102638800738734875668541606448,
                  51723514556525766297593967617893863854)


def embed(x):
    return x % Q, 0


def native_row(x, y):
    require(0 <= x < GOLD and 0 <= y < GOLD, "noncanonical Goldilocks operand")
    quotient, remainder = divmod(x*y, GOLD)
    carry, rem = divmod((x % BASE)*(y % BASE) + BASE - quotient % BASE - remainder % BASE, BASE)
    require(rem == 0 and 0 <= carry < BASE, "invalid carry")
    cells, flags = [], []
    for z in (x, y, quotient, remainder):
        hi, lo = divmod(z, BASE)
        overflow, nxt = divmod(hi+1, BASE)
        for limb in (lo, hi, nxt):
            cells.extend([limb % CHUNK, limb // CHUNK])
        flags.append(overflow)
    return cells + [carry % CHUNK, carry // CHUNK] + flags + [0, 0]


def gates(v):
    """Evaluate all fourteen equations in the extension, including off the cube."""
    def limb(i):
        return add(v[i], mul(embed(CHUNK), v[i+1]))

    def word(i):
        return add(limb(i), mul(embed(BASE), limb(i+2)))

    out = []
    for i, flag in zip((0, 6, 12, 18), v[26:30]):
        out.extend([mul(flag, add(flag, neg(ONE))), mul(flag, limb(i)),
                    add(limb(i+2), ONE, neg(limb(i+4)), neg(mul(embed(BASE), flag)))])
    out.append(add(mul(limb(0), limb(6)), embed(BASE), neg(limb(12)), neg(limb(18)),
                   neg(mul(embed(BASE), limb(24)))))
    out.append(add(mul(limb(2), word(6)), mul(limb(0), limb(8)), limb(24), neg(limb(14)),
                   neg(mul(embed(BASE-1), word(12))), neg(limb(20)), neg(ONE)))
    return out


def check_rows(grid):
    require(not any(grid[30*ROWS:]), "nonzero padding")
    for i in range(ROWS):
        require(gates(list(map(embed, grid[i::ROWS]))) == [ZERO]*14, f"gates at row {i}")


def commitment(grid):
    # This oracle uses SHAKE256 pages, balanced digits and integer multiplication
    # with 160-bit coefficient spacing. No native prover or CUDA library is loaded.
    ref = runpy.run_path(str(Path(__file__).resolve().parents[3] / "akita-gpu" / "prepare.py"))
    setup = list(ref["setup"]((0xDEADBEEFCAFEBABE).to_bytes(32, "little")))
    return ref["encode"](ref["commit"](setup, grid)[-1])


def mle(values, coords):
    require(len(values) == 1 << len(coords), "wrong MLE width")
    for x in coords:
        values = [add(a, mul(x, add(b, neg(a)))) for a, b in zip(values[::2], values[1::2])]
    return values[0]


def leaf(j, value):
    if j >= 26:
        return ZERO, ONE
    return ONE, add(ALPHA, neg(embed(16)), neg(value))


def boundary(rows, den, anchor):
    """Public bus has 64 copies of each of the eight rows' 26 lookup cells."""
    def integer(n):
        return str(n).encode("ascii") + b"\0"

    require(den != ZERO, "zero root denominator")
    terms = [x for row in rows for x in row[:26]]
    total, suffix = ZERO, integer(len(terms))
    for x in terms:
        # alpha - (16 + beta*x) = -(16+x) + u, u² = 7.
        a = -(16+x)
        scale = 64 * pow((a*a-7) % Q, -1, Q)
        total = add(total, (a*scale, -scale))
        suffix += integer(64) + integer(16) + integer(1) + encode(embed(x))
    node = mul(total, den), den
    key = anchor + b"\x0e\x00" + encode(ALPHA, BETA, den, node[0]) + suffix
    return node, blake2b(key, person=b"Ix-Akita-Q2-GR01").digest()


def horner(r, coeffs):
    total = ZERO
    for c in reversed(coeffs):
        total = add(c, mul(r, total))
    return total


class Replay:
    def __init__(self, prefix):
        require(len(prefix) == PREFIX, "wrong prefix size")
        self.data = prefix
        self.cursor = 0
        self.nonces = []

    def take(self, n):
        self.cursor += n
        require(self.cursor <= len(self.data), "truncated prefix")
        return self.data[self.cursor-n:self.cursor]

    def draw(self, domain, key, suffix=b""):
        self.nonces.append(self.cursor)
        digest = blake2b(key + self.take(4) + suffix, person=domain).digest()
        require(int.from_bytes(digest[32:48], "little") < 2**116, "work predicate")
        return digest, read(digest[:32])

    def chain(self, domain, head, stage, n, seed, claim):
        link, past = seed, []
        for _ in range(n):
            raw = self.take(5*32)
            c0, *higher = [read(raw[i:i+32]) for i in range(0, len(raw), 32)]
            linear = add(claim, neg(add(c0, c0, *higher)))
            key = head + bytes([n]) + seed + bytes([stage]) + link + encode(claim) + raw
            link, r = self.draw(domain, key, encode(*past))
            claim = horner(r, [c0, linear, *higher])
            past.append(r)
        return link, past, claim

    def gkr(self, rows, anchor):
        node, link = boundary(rows, read(self.take(32)), anchor)
        point, layers = [], []
        for n in range(0, 14, 2):
            layer = (4, n, 6-n//2)
            key = frame(0, layer, anchor, point) + link + encode(*node)
            seed, lam = self.draw(GKR, key)
            head = frame(1, layer, anchor, point) + encode(lam)
            link, past, claim = self.chain(GKR, head, 2, n, seed, mix(node, lam))
            raw = self.take(8*32)
            values = [read(raw[i:i+32]) for i in range(0, len(raw), 32)]
            kids = list(zip(values[:4], values[4:]))
            require(mul(equality(point, past), mix(combine(kids), lam)) == claim,
                    "GKR gate equation")
            layers.append((node, point, past, kids))
            low = frame(2, layer, anchor, past) + link + encode(claim) + b"\x04" + raw
            link, x = self.draw(GKR, low)
            high = frame(3, layer, anchor, past) + link + b"\x04" + raw
            link, y = self.draw(GKR, high)
            node, point = evaluate(kids, [x, y]), [x, y] + past
        require(self.cursor == TREE and len(self.nonces) == 63, "GKR framing")
        return link, point, node, layers

    def request(self, rows, cm):
        key = ANCHOR + b"\x09" + encode(ALPHA, BETA) + cm
        anchor = blake2b(key, person=b"Ix-Akita-Q2-TR01").digest()
        link, point, node, layers = self.gkr(rows, anchor)
        head = b"\x09" + anchor + link + encode(*node, *point)
        ys = []
        for _ in range(9):
            link, r = self.draw(AIR, b"\0" + head + link + encode(*ys))
            ys.append(r)
        seed, lam = self.draw(AIR, b"\0" + head + link + encode(*ys))
        prefix = b"\x01" + head + encode(*ys, lam)
        link, zs, claim = self.chain(AIR, prefix, 3, 9, seed, mix(node, lam))
        targets = [read(self.take(32)) for _ in range(32)]
        slot = evaluate([leaf(j, v) for j, v in enumerate(targets)], point[9:])
        expected = add(mul(equality(point[:9], zs), mix(slot, lam)),
                       mul(equality(ys, zs), mul(mul(lam, lam), horner(lam, gates(targets)))))
        require(claim == expected, "AIR gate equation")
        link, r = self.draw(AIR, b"\x02" + head + link + encode(*zs, *targets))
        cols = [r]
        for _ in range(4):
            cols.append(mul(cols[-1], cols[-1]))
        require(self.cursor == PREFIX and len(self.nonces) == 83, "AIR framing")
        return link, zs + cols, mle(targets, cols), targets, (point, node, layers)


def check_tree(grid, state):
    # Independently check the public table and every transmitted child column.
    point, node, layers = state
    table = [leaf(i // ROWS, embed(x)) for i, x in enumerate(grid)]
    require(evaluate(table, point) == node, "final GKR leaf")
    for parent, coords, past, kids in reversed(layers):
        for j, child in enumerate(kids):
            require(evaluate(table[j::4], past) == child, "child column")
        table = [combine(table[i:i+4]) for i in range(0, len(table), 4)]
        require(evaluate(table, coords) == parent, "GKR parent or public root")


def check_opening(grid, cm, point, value, targets):
    require(len(point) == 14, "opening point length")
    require(commitment(grid) == cm, "commitment mismatch")
    cells = list(map(embed, grid))
    require(mle(cells, point) == value, "packed evaluation")
    for j, target in enumerate(targets):
        require(mle(cells[j*ROWS:(j+1)*ROWS], point[:9]) == target, "column evaluation")


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(f"accepted mutation in {fn.__name__}")


def main():
    proof = Path(__file__).with_suffix(".bin").read_bytes()
    require(len(proof) == TOTAL, "frame length")
    require(sha256(proof).hexdigest() == FIXTURE_SHA256, "changed fixture")
    rows = [native_row(x, y) for x, y in INPUTS]
    grid = struct.unpack("<16384H", proof[PREFIX:])
    require(grid == tuple(rows[i % 8][j] for j in range(32) for i in range(ROWS)), "native grid")
    check_rows(grid)
    prefix = proof[:PREFIX]
    replay = Replay(prefix)
    link, point, value, targets, state = replay.request(rows, COMMITMENT)
    check_tree(grid, state)
    check_opening(grid, COMMITMENT, point, value, targets)
    require(value == EXPECTED_VALUE, "Lean opening value")

    # Exercise each work nonce, commitment binding, the original inputs,
    # gate residuals, actual disclosed data and both padding columns.
    first_round = TREE + 4*10
    first_target = first_round + 9*164
    for i in replay.nonces + [0, first_round, first_target, first_target+26*32]:
        changed = prefix[:i] + bytes([prefix[i] ^ 1]) + prefix[i+1:]
        reject(Replay(changed).request, rows, COMMITMENT)
    invalid = prefix[:first_target] + Q.to_bytes(16, "little") + prefix[first_target+16:]
    reject(Replay(invalid).request, rows, COMMITMENT)
    reject(Replay(prefix).request, rows, bytes(256))
    reject(Replay(prefix).request, [native_row(2, 1), *rows[1:]], COMMITMENT)
    reject(Replay, prefix[:-1])
    reject(Replay, prefix+b"\0")
    for column in (0, 24, 26, 30, 31):
        changed = list(grid)
        changed[column*ROWS] ^= 1
        reject(check_rows, changed)
    reject(check_opening, [grid[0] ^ 1, *grid[1:]], COMMITMENT, point, value, targets)
    reject(check_opening, grid, COMMITMENT, point, add(value, ONE), targets)
    reject(check_opening, grid, COMMITMENT, point[:-1], value, targets)
    print(f"{len(proof)} bytes, sha256={sha256(proof).hexdigest()}")
    print(f"512 native rows, {len(replay.nonces)} work checks, {len(point)} opening coordinates")
    print(f"commitment sha256={sha256(COMMITMENT).hexdigest()}")
    print(f"value={value}\nlink={link.hex()}\nmutation checks passed")


if __name__ == "__main__":
    main()
