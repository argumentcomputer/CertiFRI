"""Run a trusted matrix ELF on the pinned Init A frame and ten rejection controls.

This exercises the wire behavior. Authenticate the executable separately
with the Route D consumer before using it for a trust decision.
"""

import argparse
from pathlib import Path
import subprocess
import time


def flip(frame, index):
    return frame[:index] + bytes([frame[index] ^ 1]) + frame[index + 1:]


def cases(frame):
    """Mirror CheckMatrixStdinTest.lean at the same offsets."""
    start = 49 + int.from_bytes(frame[41:45], "little")
    if frame[:9] != b"IxQMat02\0" or start != 49 + 963682 or len(frame) - start != 77620:
        raise ValueError("expected the pinned 1,041,351-byte Init A challenge request")
    yield "positive", frame, b"#1\n"
    yield "magic", flip(frame, 0), b"#0\n"
    yield "machine", frame[:8] + b"\x02" + frame[9:], b"#0\n"
    for label, i in [
        ("claim", 9), ("key length", 41), ("AIR length", 45),
        ("key", 49), ("context", start), ("commitment", start + 280),
    ]:
        yield label, flip(frame, i), b"#0\n"
    yield "truncated", frame[:-1], b"#0\n"
    yield "trailing", frame + b"\0", b"#0\n"


def range_cases(frame):
    prior_size = int.from_bytes(frame[8:12], "little")
    ext_size = int.from_bytes(frame[12:16], "little")
    ext = 16 + prior_size
    proof = ext + ext_size
    if (frame[:8] != b"IxQSum01" or prior_size != 1041351 or ext_size != 372 or
            len(frame) != proof + 10912):
        raise ValueError("expected a pinned Init A range frame")
    yield "positive", frame, b"#1\n"
    for label, index in [
        ("magic", 0), ("prior length", 8), ("extension length", 12), ("claim", 25),
        ("commitment", ext + 9), ("range work", ext + 264), ("mix work", proof),
        ("coefficient", proof + 4), ("last claim", len(frame) - 1),
    ]:
        yield label, flip(frame, index), b"#0\n"
    yield "trailing", frame + b"\0", b"#0\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("--range", action="store_true", help="check the extended range frame")
    args = parser.parse_args()
    binary = args.executable.resolve(strict=True)
    for name, payload, expected in (range_cases if args.range else cases)(args.fixture.read_bytes()):
        start = time.monotonic()
        result = subprocess.run([binary], input=payload, capture_output=True, timeout=1200)
        elapsed = time.monotonic() - start
        print(f"{name} seconds={elapsed:.3f} exit={result.returncode} "
              f"stdout={result.stdout[:80]!r} stderr={result.stderr[:120]!r}", flush=True)
        if result.returncode != 0 or result.stdout != expected or result.stderr:
            raise SystemExit(f"unexpected result for {name}")
    print("Verified one request and ten rejection controls. The PCS opening is pending.")


if __name__ == "__main__":
    main()
