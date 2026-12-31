"""Reference the dynamic-v7 first draw using only Python's standard library.

Compare the exact output of CheckSourceDraw.lean. The key comes from Ix
and is authenticated by its Lean checker. The two stage-one commitments
and output string are deliberately synthetic.
"""
from hashlib import blake2b
from pathlib import Path
import struct
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def words(*values):
    return struct.pack(f"<{len(values)}Q", *values)


def label_words(payload):
    require(len(payload) <= 16384, "expected one B2M16 leaf")
    salt = struct.pack("<QII", 0, len(payload), 1)
    digest = blake2b(payload, salt=salt, person=b"ix/b2m/leaf/v1").digest()
    return struct.unpack("<8I", digest[:32])


def parse(vk):
    require(struct.unpack_from("<3H", vk) == (8, 5, 1), "wrong key layout")
    params = struct.unpack_from("<9H", vk, 70)
    require(params == (3, 0, 8, 4, 187, 0, 28, 1, 62), "wrong dynamic schedule")
    n = params[-1]
    pos = 88
    shape = [n]
    degrees = []
    lengths = (2, 8, 1, 0, 0, 0, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2)
    for _ in range(n):
        main, prep, height, degree, group, nodes, _ = struct.unpack_from("<HHIHBHH", vk, pos)
        pos += 15
        for _ in range(nodes):
            tag = vk[pos]
            require(tag < len(lengths), "unknown node")
            pos += 1 + lengths[tag]
        zeros, = struct.unpack_from("<H", vk, pos)
        pos += 2 + 2 * zeros
        lookups, = struct.unpack_from("<H", vk, pos)
        pos += 2
        for _ in range(lookups):
            count, = struct.unpack_from("<H", vk, pos + 2)
            pos += 4 + 2 * count
        stage = 5 * max(1, (lookups + group - 1) // group)
        shape.extend([zeros + stage, degree, height, prep, main, stage, group])
        degrees.append(height.bit_length() - 1 if height else 9)
    require(vk[pos:pos + 3] == bytes([1, 1, 0]), "expected one fixed commitment")
    require(pos + 3 + 64 + 2 * n == len(vk), "truncated or extended key")
    fixed = vk[pos + 3:pos + 67]
    return words(*shape) + fixed, degrees, params[:7]


def reference(vk, manifest):
    pins = {}
    for line in manifest.splitlines():
        fields = line.split()
        if fields[:1] == ["vk-b2m16"]:
            _, name, value = fields
            require(name not in pins, "ambiguous key pin")
            pins[name] = bytes.fromhex(value)
    require(vk[6:70] == pins["aggregation-v7-vk64"], "unexpected key digest")
    allowed = pins["ixvm-c"] + words(0) + pins["aggregation-v7"] + words(0)
    claim = words(1, 18, 1, 0, *label_words(allowed), *label_words(b"CertiAkita v7 first draw"))
    shape, degrees, params = parse(vk)
    seed = b"multi-stark/v7" + b"\x01" + words(5) + b"\x01" + words(3) + b"\x01" + words(*params)
    require(len(allowed) == 144 and len(claim) == 160 and len(seed) == 89, "input sizes")
    for stage in (0, 1):
        first = words(0) + bytes(64) + seed
        state = blake2b(first, person=b"ix/v7/fs/abs/bt").digest()
        preamble = (shape + words(1, *([1] * len(degrees))) + bytes([stage]) * 64
                    + words(len(degrees), *degrees) + claim + words(0))
        second = words(1) + state + words(5, 1, 3) + vk[6:70] + preamble
        new = blake2b(second, person=b"ix/v7/fs/abs/bt").digest()
        third = words(1) + new + words(0)
        out = blake2b(third, person=b"ix/v7/fs/sqz/bt").digest()
        require([len(x) for x in (first, second, third)] == [161, 4944, 80], "call sizes")
        for msg, reply in [(first, state), (second, new), (third, out)]:
            yield f"{len(msg)} {reply.hex()}"
        values = [x for x in struct.unpack("<8Q", out) if x < 2**64 - 2**32 + 1]
        require(len(values) >= 5, "fixture now requires a second squeeze")
        yield " ".join(map(str, values[:5]))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("check-source-draw.py aggregation-v7.vk formal-aiur.keys")
    for row in reference(Path(sys.argv[1]).read_bytes(), Path(sys.argv[2]).read_text()):
        print(row)
