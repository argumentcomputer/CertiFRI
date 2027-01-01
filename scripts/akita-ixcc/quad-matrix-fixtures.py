"""Reproducible dense p275 vectors for CheckQuadMatrix.lean."""

from hashlib import shake_256
from pathlib import Path
import argparse
import subprocess


P = 2**128 - 275
LIMIT = 32767 * ((2**128 - 1) // 65535)


def field_bytes(label: str, count: int) -> bytes:
    data = shake_256(label.encode()).digest(16 * count)
    words = [int.from_bytes(data[i:i+16], "little") % P for i in range(0, len(data), 16)]
    edges = [0, 1, 32767, 32768, 65535, LIMIT, LIMIT+1, P//2, P//2+1, P-2, P-1]
    words[:len(edges)] = edges
    words[-len(edges):] = reversed(edges)
    return b"".join(x.to_bytes(16, "little") for x in words)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    args.directory.mkdir()

    def fixture(op: str, dims: list[int], data: bytes) -> None:
        stem = "-".join([op, *map(str, dims)])
        src = args.directory / (stem + ".in")
        dst = args.directory / (stem + ".out")
        src.write_bytes(data)
        subprocess.run([args.binary.resolve(), op+"-fixture", *map(str, dims), src, dst], check=True)

    for m, n in [(1, 1), (2, 3), (4, 2)]:
        data = field_bytes(f"CertiAkita matrix {m} {n}", m*n*1024)
        fixture("matrix", [m, n], data)
    for w in (1, 2, 4):
        n = 10 + 2 * (w.bit_length()-1)
        point = field_bytes(f"CertiAkita point {w}", 2*n)
        source = shake_256(f"CertiAkita short cells {w}".encode()).digest(8192*w*w)
        fixture("partial", [w], point + source)


if __name__ == "__main__":
    main()
