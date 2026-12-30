"""Produce the public nv=14 commitment corpus from the pinned Rust quickstart.

Only the source seed, setup samples, row identity and final Rust payload are
read from disk. All intermediate results use Python big integers, without
the CUDA implementation's transforms, auxiliary primes or limb reduction.
"""

import argparse
import hashlib
import pathlib
import struct

Q = 0xFFFFFFFFFFFFFFFFFFFFFFFF95DC7FE1
ROW = "611a4ba9a0022741182161760eb8968734980eca2923f84ec1f46bfa89f7d8d1"
VECTORS = pathlib.Path(__file__).resolve().parents[1] / (
    "CryptixTest/CertiAkita/vectors/fp128_dense_14"
)


def le64(n):
    return struct.pack("<Q", n)


def field(tag, value):
    return le64(len(tag)) + tag + le64(len(value)) + value


def encode(values):
    return b"".join(x.to_bytes(16, "little") for x in values)


def setup(seed):
    prefix = b"".join((
        field(b"domain", b"akita/commitment/public-field-stream"),
        field(b"derivation", b"shake256-paged-v1"),
        field(b"page_field_elements", le64(4096)),
        field(b"seed", seed),
        field(b"field", Q.to_bytes(32, "big")),
    ))
    for i in range(16):
        page = hashlib.shake_256(prefix + field(b"page", le64(i))).digest(16 * 4160)
        elems = (int.from_bytes(page[j:j+16], "little") for j in range(0, len(page), 16))
        good = [x for x in elems if x < Q]
        if len(good) < 4096:
            raise ValueError("setup rejection budget exhausted")
        yield from good[:4096]


def digits(xs, bits, count):
    if bits == 1:
        return [[-(((-x % Q) >> i) & 1) for i in range(count)] for x in xs]
    base = 1 << bits
    offset = (base // 2) * (base**count - 1) // (base - 1)
    lifts = [x + offset - (Q if 2*x > Q else 0) for x in xs]
    if not all(0 <= y < base**count for y in lifts):
        raise ValueError("unrepresentable scalar")
    return [[((y >> (i*bits)) % base) - base//2 for i in range(count)] for y in lifts]


# All ordinary convolution coefficients have absolute value < 2^153.
# Bias each packed digit by 2^159 before unsigned unpacking.
WIDTH = 20
BIAS = 1 << (8 * WIDTH - 1)


def pack(xs):
    return int.from_bytes(b"".join(x.to_bytes(WIDTH, "little") for x in xs), "little")


def row(matrix, d, xs, bits, count):
    planes = digits(xs, bits, count)
    cols = ([p[k] for p in planes[j:j+d]]
            for j in range(0, len(xs), d) for k in range(count))
    if bits == 1:
        cols = ([p[k] for p in planes[j:j+d]]
                for k in range(count) for j in range(0, len(xs), d))
    offset = pack([1 << (bits-1)] * d)
    total = pack([BIAS] * (2*d))
    for j, poly in enumerate(cols):
        a = pack(matrix[d*j:d*(j+1)])
        b = pack(x + (1 << (bits-1)) for x in poly) - offset
        total += a * b
    blocks = total.to_bytes(2*d*WIDTH, "little")
    raw = [int.from_bytes(blocks[i:i+WIDTH], "little") - BIAS
           for i in range(0, len(blocks), WIDTH)]
    return [(lo - hi) % Q for lo, hi in zip(raw[:d], raw[d:])]


def commit(matrix, xs):
    inner = [row(matrix, 512, xs[i:i+2048], 10, 13) for i in range(0, len(xs), 2048)]
    outer = [row(matrix, 64, block, 3, 43) for block in inner]
    stacked = [x for block in outer for x in block]
    first = row(matrix, 32, stacked, 1, 128)
    last = row(matrix, 16, first, 1, 128)
    return [xs, [x for block in inner for x in block], stacked, first, last]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=pathlib.Path)
    parser.add_argument("--vectors", type=pathlib.Path, default=VECTORS)
    args = parser.parse_args()
    read = lambda name: (args.vectors / (name + ".bin")).read_bytes()
    seed = read("seed")
    if read("row").hex() != ROW or seed != (0xDEADBEEFCAFEBABE).to_bytes(32, "little"):
        raise ValueError("wrong setup seed or schedule")
    matrix = list(setup(seed))
    indices = [0, 1, 2, 3, 4095, 4096, 4097, 8191, 26623, 65535]
    if encode(matrix[i] for i in indices) != read("setup-samples"):
        raise ValueError("Rust setup mismatch")
    edges = [0, 1, 3, 4, 511, 512, 513, 1023, 1024, Q//2, Q//2+1, Q-512, Q-1]
    dense = hashlib.shake_256(b"CertiAkita/gpu-test/v1").digest(16 * 16384)
    inputs = [
        list(range(1, 16385)),
        [edges[i % len(edges)] for i in range(16384)],
        [int.from_bytes(dense[j:j+16], "little") % Q for j in range(0, len(dense), 16)],
    ]
    data = bytearray(b"AK14GPU1" + encode(matrix))
    for i, source in enumerate(inputs):
        stages = commit(matrix, source)
        payload = encode(stages[-1])
        if i == 0 and payload != read("payload"):
            raise ValueError("reference does not reproduce Rust commitment")
        data.extend(b"".join(map(encode, stages)))
        print(f"case={i} commitment_sha256={hashlib.sha256(payload).hexdigest()}")
    args.output.write_bytes(data)
    print(f"bytes={len(data)} corpus_sha256={hashlib.sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
