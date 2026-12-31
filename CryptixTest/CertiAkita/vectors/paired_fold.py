"""Integer reference for two AFQ2 responses from one public root opening.

The two groups share B inputs, D partials, point, scalar, message and
nonce. The work predicate applies only to the last 128 bits of digest
number 16. Generation uses the test grid. Verification uses the pinned
public bus and the untrusted opening bytes.
"""
from hashlib import blake2b, sha256
from pathlib import Path
import runpy
import sys

import air_public as air
import air_work as work
import first_fold as first
import quadratic_root as root
from gkr_v2 import Q, encode, read, require


HERE = Path(__file__).resolve().parent
PERSONAL = b"Ix-Akita-Q2-PF01"
HEADER = b"AFQ2"
SIZE = 8 + air.PREFIX
LIMIT = 2**22


def base(link, point, value, message, es):
    raw = air.COMMITMENT + link + encode(*point, value) + message + encode(*es)
    require(len(raw) + 5 == 17701, "paired key length")
    return blake2b(raw, person=PERSONAL)


def passes(digest):
    return int.from_bytes(digest[48:], "little") < 2**110


def search(common):
    start = common.copy()
    start.update(bytes([16]))
    for i in range(LIMIT):
        nonce = i.to_bytes(4, "little")
        h = start.copy()
        h.update(nonce)
        if passes(h.digest()):
            return nonce
    raise ValueError("work limit exhausted")


def draws(common, nonce):
    def digest(i):
        h = common.copy()
        h.update(bytes([i]) + nonce)
        return h.digest()

    require(passes(digest(16)), "paired work")
    coins = [first.sample(int.from_bytes(digest(i)[:16], "little")) for i in range(16)]
    return coins[:8], coins[8:]


def generate(ref, setup, rows):
    prefix = (HERE / "air_work.bin").read_bytes()
    link, point, value, _, _ = work.Replay(prefix).request(rows, air.COMMITMENT)
    grid = [rows[i % 8][j] for j in range(32) for i in range(512)]
    es, got = root.partials(grid, point)
    require(got == value, "wrong honest scalar")
    message = encode(*root.opening(ref["row"], setup, es))
    inputs = ref["commit"](setup, grid)[1]
    paired = encode(*zip(inputs[:2048], inputs[2048:]))
    short = first.compact(es)
    ds = encode(*(es[::64] if short else es))
    common = base(link, point, value, message, es)
    nonce = search(common)
    coins = draws(common, nonce)
    planes = ref["digits"](grid, 10, 13)
    responses = [bytearray(), bytearray()]
    for j in range(52):
        pos, digit = divmod(j, 13)
        polys = [[planes[(4*b+pos)*512+k][digit] for k in range(512)] for b in range(8)]
        for i in range(2):
            col = first.fold(polys, coins[i]) if any(map(any, polys)) else [0]*512
            responses[i].append(int(any(col)))
            if any(col):
                responses[i].extend(first.write_column(col))
    z1, z2 = responses
    return (HEADER + nonce + prefix + len(z2).to_bytes(2, "little") + z2 +
            message + paired + bytes([short]) + ds + z1)


def verify(frame, ref, setup, rows):
    require(SIZE + 2 <= len(frame) < 100000 and frame[:4] == HEADER, "frame")
    nonce = frame[4:8]
    link, point, value, _, _ = work.Replay(frame[8:SIZE]).request(rows, air.COMMITMENT)
    second = SIZE + 2
    msg = second + int.from_bytes(frame[SIZE:second], "little")
    tag = msg + 512 + 65536
    require(tag < len(frame), "second length")
    z2 = first.response(frame[second:msg])
    message = frame[msg:msg+512]
    list(map(read, first.chunks(message, 32)))
    pairs = list(map(read, first.chunks(frame[msg+512:tag], 32)))
    inputs = first.chunks([v[k] for k in range(2) for v in pairs], 512)
    short = frame[tag]
    require(short in (0, 1), "D tag")
    start = tag + 1 + (256 if short else 16384)
    require(start <= len(frame), "truncated partials")
    es = list(map(read, first.chunks(frame[tag+1:start], 32)))
    if short:
        es = [v for v in es for _ in range(64)]
    require(first.compact(es) == bool(short), "noncanonical D")
    z1 = first.response(frame[start:])
    c1, c2 = draws(base(link, point, value, message, es), nonce)
    require(air.mle(es, point[3:9] + point[11:]) == value, "scalar")
    require(encode(*root.opening(ref["row"], setup, es)) == message, "D payload")
    require(first.inputs_payload(ref["row"], setup, inputs) == air.COMMITMENT, "B payload")
    for i, (z, coins) in enumerate(((z1, c1), (z2, c2)), start=1):
        lhs = first.project(z, point)
        for k in range(2):
            rhs = first.fold(first.chunks([v[k] for v in es], 64), coins)
            require([x[k] for x in lhs] == [x % Q for x in rhs], f"carrier {i}")
        require(first.a_image(setup, z) == [x % Q for x in first.fold(inputs, coins)],
                f"A image {i}")
    return second, msg, tag, start


def controls(b, offsets, ref, setup, rows):
    second, msg, tag, start = offsets
    rejected = 0

    def reject(data, why=None):
        nonlocal rejected
        try:
            verify(data, ref, setup, rows)
        except ValueError as e:
            require(why is None or str(e) == why, f"expected {why}, got {e}")
            rejected += 1
        else:
            raise AssertionError(f"accepted mutation at {why}")

    def flip(i):
        return b[:i] + bytes([b[i] ^ 1]) + b[i+1:]

    reject(flip(0), "frame")
    reject((HERE / "first_fold.bin").read_bytes(), "frame")
    reject(b + bytes(100000-len(b)), "frame")
    reject(b + b"\0", "trailing response")
    reject(b[:-1], "truncated tag")
    reject(flip(4), "paired work")
    reject(flip(8+8832))
    reject(flip(8+11336))
    reject(flip(SIZE))
    reject(flip(SIZE+1))
    reject(flip(msg), "paired work")
    reject(flip(tag+1), "paired work")
    reject(flip(msg+512), "B payload")
    reject(b[:tag] + b"\x02" + b[tag+1:], "D tag")
    for at in (msg, msg+512, tag+1):
        reject(b[:at] + Q.to_bytes(16, "little") + b[at+16:], "noncanonical scalar")
    for i, (left, right) in enumerate(((start, len(b)), (second, msg)), start=1):
        reject(flip(left+1), f"carrier {i}")
        reject(b[:left] + b"\x02" + b[left+1:], "response tag")
        reject(b[:left+1] + b"\xff"*3 + b[left+4:], "response cap")
        z = first.response(b[left:right])
        z[0][0] -= 1024
        z[1][0] += 1
        changed = b"".join(b"\x01" + first.write_column(c) if any(c) else b"\0" for c in z)
        reject(b[:left] + changed + b[right:], f"A image {i}")
    reject(b[:start] + b[second:msg], "carrier 1")
    reject(b[:second] + b[start:] + b[msg:], "carrier 2")
    reject(b[:second] + b[start:] + b[msg:start] + b[second:msg], "carrier 1")
    return rejected


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: paired_fold.py [packet.bin]")
    ref = runpy.run_path(str(HERE.parents[2] / "akita-gpu" / "prepare.py"))
    setup = list(ref["setup"]((0xDEADBEEFCAFEBABE).to_bytes(32, "little")))
    rows = [air.native_row(x, y) for x, y in air.INPUTS]
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_suffix(".bin")
    with path.open("rb") as f:
        packet = f.read(100000)
    offsets = verify(packet, ref, setup, rows)
    digest = sha256(packet).hexdigest()
    nonce = int.from_bytes(packet[4:8], "little")
    print(f"AFQ2 {len(packet)} bytes, nonce={nonce}, sha256={digest}")
    if len(sys.argv) == 1:
        require(digest == "1d03f26acb64e6babefc3f1f774bc33766d0214fdf6086fd5e03ee70e618d92c",
                "changed paired fixture")
        require(generate(ref, setup, rows) == packet, "paired packet mismatch")
        print(f"exact_match=true, {controls(packet, offsets, ref, setup, rows)} negative controls passed")


if __name__ == "__main__":
    main()
