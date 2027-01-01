"""Check the p275 link transcript against the public request fixture.

The binary comparison goes to stdout for CheckQuadCalls.lean. Hash
counts on stderr cover the seven link domains. With --matrix the
output is the fold seed and digest of the signed challenge bank.
The root and opening images are parsed from the public sections.
This assumes the public AIR was checked separately.
"""

import argparse
from math import comb
from collections import Counter
from hashlib import blake2b
from pathlib import Path
import sys

P = 2**128 - 275
GOLD = 2**64 - 2**32 + 1
START = 4 + 704 * 11 + 635 * 16 + 4


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def num(data):
    return int.from_bytes(data, "little")


def le(n, width=4):
    return n.to_bytes(width, "little")


def pair(data):
    x, y = num(data[:16]), num(data[16:32])
    require(len(data) >= 32 and max(x, y) < P, "invalid field coordinate")
    return x, y


def encode(z):
    return le(z[0], 16) + le(z[1], 16)


def add(x, y, scale=1):
    return (x[0] + scale*y[0]) % P, (x[1] + scale*y[1]) % P


def mul(x, y):
    return (x[0]*y[0] + 2*x[1]*y[1]) % P, (x[0]*y[1] + x[1]*y[0]) % P


def horner(rows, x):
    y = (0, 0)
    for term in reversed(rows):
        y = add(term, mul(x, y))
    return y


class Queries:
    def __init__(self):
        self.calls = Counter()
        self.blocks = Counter()

    def query(self, domain, *parts):
        data = b"".join(le(len(p), 8) + p for p in parts)
        tag = b"IX.Akita." + domain + b"01"
        require(len(tag) == 16, "bad hash personalization")
        self.calls[domain] += 1
        self.blocks[domain] += (len(data) + 127) // 128
        return blake2b(data, digest_size=64, person=tag).digest()

    def gold(self, seed, i):
        for j in range(16):
            raw = self.query(b"LGold", seed, le(i), le(j))[:8]
            if num(raw) < GOLD:
                return raw
        raise ValueError("exhausted Goldilocks draw")

    def bank(self, seed, side, size):
        # Only the two keyed-by-position public inputs count towards
        # the protocol. The final comparison digest is for this test.
        h = blake2b(digest_size=64)
        for i in range(size):
            parts = seed, le(side, 1), le(i)
            h.update(self.query(b"LSign", *parts, le(0)))
            h.update(self.query(b"LSign", *parts, le(1))[:24])
        return h.digest()

    def draw(self, state, index):
        raw = self.query(b"QDraw", state, le(index), le(0))
        if index in (0, 3):
            require(raw[45:48] == bytes(3), "work check failed")
        return pair(raw)

    def report(self, nv, air):
        total, blocks = sum(self.calls.values()), sum(self.blocks.values())
        signs = 4 * 2**(nv//2)
        gold = self.calls[b"LGold"]
        require(total == 6 + gold + signs + 2*nv, "wrong digest count")
        require(blocks == (len(air)+507)//128 + gold + signs + 146 + 3*nv, "wrong block count")
        for name in sorted(self.calls):
            print(f"{name.decode()} calls={self.calls[name]} blocks={self.blocks[name]}", file=sys.stderr)
        print(f"nv={nv} calls={total} blocks={blocks} gold_trials={gold}", file=sys.stderr)


def signed_row(raw):
    # Choose the 64 support positions in colexicographic order. The
    # low word then assigns signs in increasing coefficient order.
    rank = num(raw[8:34]) % 2**203
    signs = num(raw[:8])
    row = bytearray(256)
    k = 64
    for i in reversed(range(256)):
        if k and rank >= comb(i, k):
            row[i] = 1
            rank -= comb(i, k)
            k -= 1
    require(rank == k == 0, "support rank")
    for i, hit in enumerate(row):
        if hit:
            row[i] = 255 if signs & 1 else 1
            signs >>= 1
    return row


def matrix_root(ctx, nv, cm):
    width = 2**((nv-10)//2)
    count = 20 << (27 if nv == 32 else 24)
    shape = [2, nv, count, width, width, 1024, 1, 256, 1, 65536, 65536, 8, 8,
             1, 2, 256, 1, 256, 2, 128, 32, 1, 16, 1, 64, 267, 24, 1]
    data = b"IX.Akita.QMat002" + le(P, 16) + le(0xDEADBEEFCAFEBABE, 32)
    data += b"".join(le(x, 8) for x in shape)
    require(len(data) == 288, "unstable descriptor")
    return Queries().query(b"QRoot", ctx, data, cm)


def trace(directory, matrix=False):
    def read(filename, cap):
        with (directory / (filename + ".bin")).open("rb") as f:
            data = f.read(cap+1)
        require(0 < len(data) <= cap, "invalid " + filename)
        return data

    ctx = read("context", 280)
    air = read("air", 2**20)
    if matrix:
        cm = read("commitment", 256)
        tail = read("tail", START + 32*68 + 288)
        require(len(ctx)+len(cm)+len(air)+len(tail) < 100000, "request too large")
        wire, value, opening = tail[:-288], tail[-288:-256], tail[-256:]
        for image in (cm, opening):
            require(len(image) == 256, "matrix image size")
            for j in range(0, 256, 16):
                require(num(image[j:j+16]) < P, "matrix image coefficient")
        pair(value)
    else:
        wire = read("quad", START + 32*68)
        request = read("quad-request", 1120)
    nv, rem = divmod(len(wire)-START, 68)
    require(nv in (30, 32) and not rem, "invalid shape")
    require(len(ctx) == 280 and ctx[:16] == b"IX.Akita.Link.v1", "invalid context")
    root = air[4:68]
    require(len(root) == 64 and num(wire[:4]) < 16, "invalid root or nonce")
    if matrix:
        require(matrix_root(ctx, nv, cm) == root, "wrong matrix root")
    q = Queries()
    seed = q.query(b"LSeed", ctx, root, air, wire[:4])
    gold = b"".join(q.gold(seed, i) for i in range(5))
    banks = b"".join(q.bank(seed, side, 2**(nv//2)) for side in range(2))
    state = q.query(b"QBody", seed, wire[4:START])
    r, s, w = (q.draw(state, j) for j in range(3))
    reports = [(num(wire[k:k+11])-2**83, 0) for k in range(4, 4+11*704, 11)]
    moments = [(int.from_bytes(wire[k:k+16], "little", signed=True), 0)
               for k in range(4+11*704, START-4, 16)]
    require(all(abs(x) <= 2**83 for x, _ in reports), "invalid signed report")
    require(all(abs(x) <= 2**117 * 13 * 64 for x, _ in moments), "invalid signed moment")
    rows = [horner(moments[i:i+127], r) for i in range(0, 635, 127)]
    claim = add(horner(rows, s), mul(w, horner(reports, w)))
    out = bytearray(root + seed + gold + banks + state)
    out += b"".join(map(encode, (r, s, w, claim)))
    point = bytearray()
    for i in range(nv):
        body = wire[START+68*i:START+68*(i+1)]
        a, b = pair(body[:32]), pair(body[32:64])
        state = q.query(b"QStep", state, le(i), body)
        x = q.draw(state, 3)
        point += encode(x)
        claim = horner([a, add(add(claim, a, -2), b, -1), b], x)
    session = q.query(b"QOpen", root, state)
    q.report(nv, air)
    if matrix:
        seed = q.query(b"QFold", root, point + session + value, opening, le(0))
        lanes = 2**((nv-10)//2)
        bank = blake2b(digest_size=64)
        for i in range(lanes):
            bank.update(signed_row(q.query(b"QLane", seed, le(i, 8))))
        # Include the separately computed 848-byte root input.
        print(f"all_calls={sum(q.calls.values())+1} all_blocks={sum(q.blocks.values())+7}",
              file=sys.stderr)
        return seed + bank.digest()
    require(len(request) == nv*32 + 96 and request[:-32] == point + session,
            "request point or session mismatch")
    pair(request[-32:])
    return out + point + state + session + encode(claim)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    cli.add_argument("--matrix", action="store_true")
    args = cli.parse_args()
    sys.stdout.buffer.write(trace(args.directory, args.matrix))
