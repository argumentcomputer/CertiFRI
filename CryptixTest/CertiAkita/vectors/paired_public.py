"""Independent replay of the public APQ2 multiplication example.

Run from the repository root with

    python3 -B CryptixTest/CertiAkita/vectors/paired_public.py

Optionally pass a regenerated APQ2 path. The expected claim, commitment
and multiplication table are fixed independently of the packet. This is
a known-answer test, including first-success nonce checks.
"""
from hashlib import blake2b, sha256
from pathlib import Path
import runpy
import sys

import air_public as air
import air_work as work
import first_fold as first
import paired_fold as paired
import quadratic_root as root
from gkr_v2 import encode, read, require

PERSONAL = b"Ix-Akita-Q2-PU01"
SCOPE = air.ANCHOR + air.COMMITMENT
SHA256 = "9fbc6a51868c4eeada6a6dd96c24885c87404fc96fa70c31ec0093ed918b40f0"


class Replay(air.Replay):
    def draw(self, domain, key, suffix=b""):
        extra = domain == air.AIR and (
            (key[0] == 0 and len(key) + 4 == 998) or key[0] == 2)
        require(extra == (self.cursor in work.EXPECTED), "AIR work schedule")
        self.nonces.append(self.cursor)
        winner = int.from_bytes(self.take(4), "little")
        require(winner < paired.LIMIT, "nonce outside fixture search range")
        old = work.PERSONAL if extra else domain
        prefix = blake2b(SCOPE + old + key, person=PERSONAL)
        for n in range(winner + 1):
            h = prefix.copy()
            h.update(n.to_bytes(4, "little") + suffix)
            digest = h.digest()
            if work.valid12(digest) and (not extra or digest[63] < 32):
                require(n == winner, "earlier AIR nonce")
                return digest, read(digest[:32])
        raise ValueError("no successful AIR nonce")


def response(planes, challenges):
    columns = []
    for j in range(52):
        pos, digit = divmod(j, 13)
        polys = [[planes[(4*b + pos)*512 + k][digit] for k in range(512)]
                 for b in range(8)]
        columns.append(first.fold(polys, challenges) if any(map(any, polys)) else [0]*512)
    return columns


def check(packet):
    require(len(packet) == 97539 and packet[:4] == b"APQ2", "public envelope")
    require(packet[4:324] == SCOPE, "unexpected public statement")
    frame = packet[324:]
    require(frame[:4] == paired.HEADER, "opening format")
    rows = [air.native_row(x, y) for x, y in air.INPUTS]
    grid = [rows[i % 8][j] for j in range(32) for i in range(512)]
    replay = Replay(frame[8:paired.SIZE])
    link, point, value, targets, state = replay.request(rows, air.COMMITMENT)
    air.check_tree(grid, state)
    air.check_opening(grid, air.COMMITMENT, point, value, targets)

    ref = runpy.run_path(str(paired.HERE.parents[2] / "akita-gpu" / "prepare.py"))
    setup = list(ref["setup"]((0xDEADBEEFCAFEBABE).to_bytes(32, "little")))
    partials, scalar = root.partials(grid, point)
    require(scalar == value and first.compact(partials), "quadratic partials")
    msg = encode(*root.opening(ref["row"], setup, partials))
    inputs = ref["commit"](setup, grid)[1]
    images = encode(*zip(inputs[:2048], inputs[2048:], strict=True))
    shared = msg + images + b"\x01" + encode(*partials[::64])
    i = paired.SIZE + 2
    j = i + int.from_bytes(frame[paired.SIZE:i], "little")
    require(frame[j:j+len(shared)] == shared, "B inputs, D message or compact partials")
    body = air.COMMITMENT + link + encode(*point, value) + msg + encode(*partials)
    common = blake2b(SCOPE + paired.PERSONAL + body, person=PERSONAL)
    nonce = frame[4:8]
    require(paired.search(common) == nonce, "paired work nonce")
    left, right = paired.draws(common, nonce)
    planes = ref["digits"](grid, 10, 13)
    require(first.response(frame[j+len(shared):]) == response(planes, left), "first response")
    require(first.response(frame[i:j]) == response(planes, right), "second response")
    digest = sha256(packet).hexdigest()
    require(digest == SHA256, "changed APQ2 fixture")
    print(f"APQ2 {len(packet)} bytes, {len(replay.nonces)} AIR and 17 opening draws, "
          f"nonce={int.from_bytes(nonce, 'little')}, sha256={digest}")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: paired_public.py [paired_public.bin]")
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_suffix(".bin")
    with path.open("rb") as f:
        check(f.read(100000))
