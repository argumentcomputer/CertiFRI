"""Independently replay the opt-in 15-bit mix and batch AIR fixture.

The GKR transcript, nine row coordinates and nine sum-check draws use
the previous domains. For the two changed draws, verify the complete
search before the winning nonce as well as the canonical response.
"""
from hashlib import blake2b, sha256
from pathlib import Path
import struct

import air_public as air
from gkr_v2 import Q, read, require


PERSONAL = b"Ix-Akita-Q2-AI02"
SHA256 = "3e8a5a8c4c0c8296e0eede43ed6a302c1f1ab80e6feb0cff3d7195754fc9d682"
# Offset -> (key tag, winning nonce, complete input length).
EXPECTED = {8832: (0, 133121, 998), 11336: (2, 15104, 2022)}


def valid12(d):
    return (int.from_bytes(d[:16], "little") < Q and
            int.from_bytes(d[16:32], "little") < Q and
            int.from_bytes(d[32:48], "little") < 2**116)


class Replay(air.Replay):
    def __init__(self, data):
        super().__init__(data)
        self.extra = {}

    def draw(self, domain, key, suffix=b""):
        strict = domain == air.AIR and (
            (key[0] == 0 and len(key) + 4 == 998) or key[0] == 2)
        offset = self.cursor
        require(strict == (offset in EXPECTED), "wrong work schedule")
        if not strict:
            return super().draw(domain, key, suffix)
        tag, _, size = EXPECTED[offset]
        require(not suffix and key[0] == tag and len(key) + 4 == size, "wrong key encoding")
        self.extra[offset] = key
        d, scalar = super().draw(PERSONAL, key)
        require(d[63] < 32, "extra work failed")
        return d, scalar


def search(key, limit):
    prefix = blake2b(key, person=PERSONAL)
    skipped = []
    for i in range(limit + 1):
        h = prefix.copy()
        h.update(i.to_bytes(4, "little"))
        d = h.digest()
        if valid12(d):
            if d[63] < 32:
                return i, skipped
            skipped.append(i)
    raise ValueError("search exhausted")


def main():
    b = Path(__file__).with_suffix(".bin").read_bytes()
    original = Path(__file__).with_name("air_public.bin").read_bytes()
    require(sha256(original).hexdigest() == air.FIXTURE_SHA256, "wrong initial frame")
    require(len(b) == air.PREFIX and sha256(b).hexdigest() == SHA256, "new work prefix")
    require(b[:8832] == original[:8832], "GKR or row nonce changed")
    rows = [air.native_row(x, y) for x, y in air.INPUTS]
    replay = Replay(b)
    link, point, value, targets, state = replay.request(rows, air.COMMITMENT)
    require(replay.extra.keys() == EXPECTED.keys(), "missing strict draw")
    grid = struct.unpack("<16384H", original[air.PREFIX:])
    air.check_tree(grid, state)
    air.check_opening(grid, air.COMMITMENT, point, value, targets)
    air.reject(air.Replay(b).request, rows, air.COMMITMENT)
    air.reject(Replay(original[:air.PREFIX]).request, rows, air.COMMITMENT)
    for offset, key in replay.extra.items():
        nonce = int.from_bytes(b[offset:offset+4], "little")
        first, skipped = search(key, nonce)
        require(nonce == first == EXPECTED[offset][1], "earlier valid nonce")
        for i in skipped:
            changed = b[:offset] + i.to_bytes(4, "little") + b[offset+4:]
            air.reject(Replay(changed).request, rows, air.COMMITMENT)
        print(f"offset={offset} nonce={nonce} rejected_12_bit_only={len(skipped)}")
    require(read(link[:32]) == point[9], "column challenge link")
    print(f"{len(b)} bytes, sha256={SHA256}")
    print(f"Full frame {len(b)+len(original[air.PREFIX:])} bytes, value={value}")


if __name__ == "__main__":
    main()
