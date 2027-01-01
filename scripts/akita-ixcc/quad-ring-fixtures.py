"""Create the dense quadratic interop vectors for CheckQuadRing.lean."""

import argparse
import hashlib
from pathlib import Path
import subprocess


def make_input(d: int) -> bytes:
    # Include both sides of the old scalar boundary in each operand.
    p = 2**128 - 275
    previous = 2**128 - 0x6A23801F
    tape = hashlib.shake_256(f"CertiAkita quadratic fixture D={d}".encode()).digest(32 * d)
    words = [int.from_bytes(tape[i:i + 16], "little") % p for i in range(0, len(tape), 16)]
    edges = [0, 1, previous - 1, previous, previous + 1, p - 1, p - 2, 2**127]
    words[:len(edges)] = edges
    words[-len(edges):] = reversed(edges)
    return b"".join(x.to_bytes(16, "little") for x in words)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, help="release akita-quadratic executable")
    parser.add_argument("directory", type=Path, help="new fixture directory")
    args = parser.parse_args()
    args.directory.mkdir()
    for d in (256, 512, 1024, 2048):
        src, dst = (args.directory / f"{d}.{ext}" for ext in ("in", "out"))
        src.write_bytes(make_input(d))
        subprocess.run([args.binary.resolve(), "ring", str(d), src, dst], check=True)


if __name__ == "__main__":
    main()
