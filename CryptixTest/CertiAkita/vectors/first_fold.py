"""CPU-only integer replay for AFQ1, the direct first quadratic fold.

Run with a file argument to check an incoming packet against the pinned
public statement. Without arguments, also regenerate the test packet and
run negative controls. Only regeneration materializes the source grid.
"""
from hashlib import blake2b, sha256
from math import comb
from pathlib import Path
import runpy
import sys

import air_public as air
import air_work as work
import quadratic_root as root
from gkr_v2 import Q, encode, read, require


HERE = Path(__file__).resolve().parent
SHA256 = "0e32848901021016610a9c77bc9f7a7c8f264615b846515ebea9d1ec9654f9ca"
PERSONAL = b"Ix-Akita-Q2-FO01"
HEADER = b"AFQ1"
D = len(HEADER) + air.PREFIX
B = D + 512
TAG = B + 65536
CAP = 8 * (31 + 2*10) * 512
BODY = 1216
MASK = 2**19 - 1


def chunks(xs, n):
    require(len(xs) % n == 0, "truncated group")
    return [xs[i:i+n] for i in range(0, len(xs), n)]


def indices(n, k, rank):
    """Unrank a k-subset in colexicographic order."""
    selected = []
    for i in reversed(range(n)):
        space = comb(i, k)
        if k and rank >= space:
            rank -= space
            k -= 1
            selected.append(i)
    require(k == rank == 0, "invalid subset rank")
    return selected[::-1]


def sample(word):
    double_rank, unit_rank = divmod(word >> 41, comb(64, 31))
    units = indices(64, 31, unit_rank)
    remaining = [i for i in range(64) if i not in units]
    doubles = [remaining[j] for j in indices(33, 10, double_rank)]
    return [(i, (-1 if word & (1 << j) else 1) * (1 if j < 31 else 2))
            for j, i in enumerate(units + doubles)]


def draws(link, point, value, message):
    suffix = air.COMMITMENT + link + encode(*point, value) + message
    require(len(suffix) == 1312, "wrong fold request")
    words = [blake2b(bytes([i]) + suffix, person=PERSONAL).digest()[:16] for i in range(8)]
    return [sample(int.from_bytes(w, "little")) for w in words]


def fold(polys, coins):
    """Signed negacyclic products. For 512 inputs the stride is eight."""
    n = len(polys[0])
    out = [0] * n
    for poly, challenge in zip(polys, coins, strict=True):
        for power, weight in challenge:
            shift = power * (n // 64)
            for i, v in enumerate(poly):
                j = i + shift
                if j < n:
                    out[j] += weight*v
                else:
                    out[j-n] -= weight*v
    return out


def a_image(setup, z):
    # The largest possible convolution coefficient is bounded by
    # 52 * 512 * CAP * (Q-1) < 2^175. Use 176-bit carry-free slots.
    def pack(xs):
        return int.from_bytes(b"".join(x.to_bytes(22, "little") for x in xs), "little")

    bias = 1 << 175
    total = pack([bias] * 1024)
    offset = pack([CAP] * 512)
    for j, col in enumerate(z):
        if any(col):
            a = pack(setup[512*j:512*(j+1)])
            total += a * (pack(x + CAP for x in col) - offset)
    raw = [int.from_bytes(chunk, "little") - bias
           for chunk in chunks(total.to_bytes(1024*22, "little"), 22)]
    return [(x-y) % Q for x, y in zip(raw[:512], raw[512:])]


def project(z, point):
    # Recompose each of the four positions before evaluating the low
    # coefficient and position axes in fp128².
    values = [sum(x << (10*i) for i, x in enumerate(coeffs)) % Q
              for cols in chunks(z, 13) for coeffs in zip(*cols)]
    return [air.mle([air.embed(values[512*j + 8*k + u]) for j in range(4) for u in range(8)],
                    point[:3] + point[9:11]) for k in range(64)]


def inputs_payload(row, setup, inputs):
    stack = [x for a in inputs for x in row(setup, 64, a, 3, 43)]
    first = row(setup, 32, stack, 1, 128)
    return b"".join(x.to_bytes(16, "little") for x in row(setup, 16, first, 1, 128))


def write_column(xs):
    require(len(xs) == 512 and all(-CAP <= x <= CAP for x in xs), "response cap")
    return b"".join(sum((x + CAP) << (19*i) for i, x in enumerate(group)).to_bytes(19, "little")
                    for group in chunks(xs, 8))


def response(data):
    z = []
    cursor = 0
    for _ in range(52):
        require(cursor < len(data), "truncated tag")
        tag = data[cursor]
        cursor += 1
        require(tag in (0, 1), "response tag")
        if not tag:
            z.append([0] * 512)
            continue
        require(cursor + BODY <= len(data), "truncated column")
        groups = chunks(data[cursor:cursor+BODY], 19)
        cursor += BODY
        xs = [((int.from_bytes(g, "little") >> (19*i)) & MASK) - CAP
              for g in groups for i in range(8)]
        require(max(xs) <= CAP, "response cap")
        require(any(xs), "redundant zero column")
        z.append(xs)
    require(cursor == len(data), "trailing response")
    return z


def compact(es):
    return all(len(set(block)) == 1 for block in chunks(es, 64))


def verify(frame, ref, setup, rows):
    require(TAG < len(frame) < 100000 and frame[:4] == HEADER, "frame")
    link, point, value, _, _ = work.Replay(frame[4:D]).request(rows, air.COMMITMENT)
    message = frame[D:B]
    list(map(read, chunks(message, 32)))
    words = list(map(read, chunks(frame[B:TAG], 32)))
    inputs = chunks([pair[k] for k in range(2) for pair in words], 512)
    short = frame[TAG]
    require(short in (0, 1), "D tag")
    start = TAG + 1 + (256 if short else 16384)
    require(start <= len(frame), "truncated partials")
    es = list(map(read, chunks(frame[TAG+1:start], 32)))
    if short:
        es = [x for x in es for _ in range(64)]
    require(compact(es) == bool(short), "noncanonical D")
    z = response(frame[start:])
    require(air.mle(es, point[3:9] + point[11:]) == value, "scalar")
    require(encode(*root.opening(ref["row"], setup, es)) == message, "D payload")
    require(inputs_payload(ref["row"], setup, inputs) == air.COMMITMENT, "B payload")
    coins = draws(link, point, value, message)
    lhs = project(z, point)
    for k in range(2):
        rhs = fold(chunks([v[k] for v in es], 64), coins)
        require([x[k] for x in lhs] == [x % Q for x in rhs], "carrier")
    require(a_image(setup, z) == [x % Q for x in fold(inputs, coins)], "A image")
    return start, sum(bool(any(x)) for x in z)


def generate(ref, setup, rows):
    prefix = (HERE / "air_work.bin").read_bytes()
    link, point, value, _, _ = work.Replay(prefix).request(rows, air.COMMITMENT)
    grid = [rows[i % 8][j] for j in range(32) for i in range(512)]
    es, got = root.partials(grid, point)
    require(got == value, "honest evaluation")
    message = encode(*root.opening(ref["row"], setup, es))
    inputs = ref["commit"](setup, grid)[1]
    paired = encode(*zip(inputs[:2048], inputs[2048:]))
    coins = draws(link, point, value, message)
    planes = ref["digits"](grid, 10, 13)
    encoded = bytearray()
    for j in range(52):
        pos, digit = divmod(j, 13)
        polys = [[planes[(4*b+pos)*512+k][digit] for k in range(512)] for b in range(8)]
        col = fold(polys, coins) if any(map(any, polys)) else [0] * 512
        encoded.append(int(any(col)))
        if any(col):
            encoded.extend(write_column(col))
    short = compact(es)
    ds = encode(*(es[::64] if short else es))
    return HEADER + prefix + message + paired + bytes([short]) + ds + encoded


def controls(frame, start, ref, setup, rows):
    rejected = 0

    def reject(data, reason=None):
        nonlocal rejected
        try:
            verify(data, ref, setup, rows)
        except ValueError as e:
            require(reason is None or str(e) == reason, f"expected {reason}, got {e}")
            rejected += 1
        else:
            raise AssertionError(f"accepted mutation at {reason}")

    def flip(i):
        return frame[:i] + bytes([frame[i] ^ 1]) + frame[i+1:]

    reject(flip(0), "frame")
    reject(frame + bytes(100000-len(frame)), "frame")
    reject(flip(4+8832))
    reject(flip(4+11336))
    original = (HERE / "air_public.bin").read_bytes()
    reject(HEADER + original[:air.PREFIX] + frame[D:])
    for i in (D, D+16, B, B+16, TAG+1, TAG+17):
        reject(frame[:i] + Q.to_bytes(16, "little") + frame[i+16:], "noncanonical scalar")
    for i in (D, D+16):
        reject(flip(i), "D payload")
    for i in (B, B+16):
        reject(flip(i), "B payload")
    reject(flip(TAG+1), "scalar")
    reject(flip(TAG+17), "scalar")
    reject(frame[:TAG] + b"\x02" + frame[TAG+1:], "D tag")
    dense = b"".join(x*64 for x in chunks(frame[TAG+1:start], 32))
    reject(frame[:TAG] + b"\0" + dense + bytes(52), "noncanonical D")
    reject(frame[:start] + b"\x02" + frame[start+1:], "response tag")
    reject(frame[:start+1] + write_column([0]*512) + frame[start+1+BODY:],
           "redundant zero column")
    reject(frame[:start+BODY], "truncated column")
    reject(frame[:-1], "truncated tag")
    reject(frame + b"\0", "trailing response")
    reject(frame[:start+1] + b"\xff"*3 + frame[start+4:], "response cap")
    reject(flip(start+1), "carrier")
    # Offset two consecutive digits by (-1024,+1), preserving the
    # recomposed source and both projections but changing the A image.
    z = response(frame[start:])
    z[0][0] -= 1024
    z[1][0] += 1
    altered = b"".join(b"\x01" + write_column(col) if any(col) else b"\0" for col in z)
    reject(frame[:start] + altered, "A image")
    return rejected


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: first_fold.py [packet.bin]")
    ref = runpy.run_path(str(HERE.parents[2] / "akita-gpu" / "prepare.py"))
    setup = list(ref["setup"]((0xDEADBEEFCAFEBABE).to_bytes(32, "little")))
    rows = [air.native_row(x, y) for x, y in air.INPUTS]
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_suffix(".bin")
    with path.open("rb") as f:
        frame = f.read(100000)
    start, active = verify(frame, ref, setup, rows)
    digest = sha256(frame).hexdigest()
    print(f"AFQ1 {len(frame)} bytes, sha256={digest}")
    print(f"response_bytes={len(frame)-start} active_columns={active} all root rows checked")
    if len(sys.argv) == 1:
        require(digest == SHA256 and len(frame) == 87429, "changed Lean fixture")
        require(generate(ref, setup, rows) == frame, "byte mismatch with Lean")
        print(f"exact_match=true, {controls(frame, start, ref, setup, rows)} negative controls passed")


if __name__ == "__main__":
    main()
