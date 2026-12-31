"""CPU-only cross-check of the public higher-work AIR and quadratic root.

The 44,620-byte frame contains a prefix, the full public grid and the
first quadratic opening message. The point and value come from replaying
the prefix. The final 512 bytes use the five contracted coordinates of
that point. This test does not authenticate later folding steps.
"""
from hashlib import sha256
from pathlib import Path
import runpy
import struct

import air_public as air
import air_work as work
import quadratic_root as root
from gkr_v2 import ONE, Q, add, encode, require


HERE = Path(__file__).resolve().parent
TOTAL = air.TOTAL + 512
SHA256 = "47d9cf4cb098c6141f782593ba48720f533bc1966c6795c9c13f3f314c8ac1bd"


def request(prefix, rows):
    replay = work.Replay(prefix)
    result = replay.request(rows, air.COMMITMENT)
    require(replay.extra.keys() == work.EXPECTED.keys(), "missing strict draw")
    return result


def payload(row, setup, grid, point, value):
    es, got = root.partials(grid, point)
    require(got == value, "wrong scalar at the supplied point")
    return root.opening(row, setup, es)


def verify(frame, row, setup, rows):
    require(len(frame) == TOTAL, "bad combined length")
    prefix = frame[:air.PREFIX]
    grid = struct.unpack("<16384H", frame[air.PREFIX:air.TOTAL])
    packet = frame[air.TOTAL:]
    _, point, value, targets, state = request(prefix, rows)
    air.check_rows(grid)
    root.check(packet, payload(row, setup, grid, point, value))
    air.check_opening(grid, air.COMMITMENT, point, value, targets)
    air.check_tree(grid, state)


def main():
    # The integer reference computes the same setup and convolution
    # without invoking either Lean or the CUDA implementation.
    ref = runpy.run_path(str(HERE.parents[2] / "akita-gpu" / "prepare.py"))
    setup = list(ref["setup"]((0xDEADBEEFCAFEBABE).to_bytes(32, "little")))
    row = ref["row"]
    rows = [air.native_row(x, y) for x, y in air.INPUTS]
    grid = [rows[i % 8][j] for j in range(32) for i in range(512)]
    body = struct.pack("<16384H", *grid)
    original = (HERE / "air_public.bin").read_bytes()
    prefix = (HERE / "air_work.bin").read_bytes()
    old_packet = (HERE / "quadratic_root.bin").read_bytes()
    require(sha256(original).hexdigest() == air.FIXTURE_SHA256, "original frame changed")
    require(sha256(prefix).hexdigest() == work.SHA256, "work prefix changed")
    require(sha256(old_packet).hexdigest() == root.SHA256, "original root changed")
    require(body == original[air.PREFIX:], "wrong grid layout")

    # Independently regenerate the complete frame, then verify its supplied bytes.
    _, point, value, _, _ = request(prefix, rows)
    packet = encode(*payload(row, setup, grid, point, value))
    frame = Path(__file__).with_suffix(".bin").read_bytes()
    require(frame == prefix + body + packet, "combined fixture differs")
    require(sha256(frame).hexdigest() == SHA256, "wrong fixture digest")
    verify(frame, row, setup, rows)

    # Confirm the old root really is correct for the old point before
    # testing all three wrong ways of combining the two profiles.
    _, old_point, old_value, _, _ = air.Replay(original[:air.PREFIX]).request(rows, air.COMMITMENT)
    root.check(old_packet, payload(row, setup, grid, old_point, old_value))
    require(point != old_point and packet != old_packet, "unexpectedly shared opening")
    for bad in (original + old_packet, original + packet, prefix + body + old_packet,
                original, prefix + body, frame[:-1], frame + b"\0"):
        air.reject(verify, bad, row, setup, rows)

    # Substitute a point in the contracted axis, even deriving a matching
    # scalar for it. The actual request still selects the original point.
    changed = [add(point[0], ONE), *point[1:]]
    es, _ = root.partials(grid, changed)
    wrong = encode(*root.opening(row, setup, es))
    air.reject(verify, prefix + body + wrong, row, setup, rows)

    # A retained block coordinate leaves the D images alone. The scalar
    # check must still distinguish the two requests.
    moved = [*point[:-1], add(point[-1], ONE)]
    moved_es, moved_value = root.partials(grid, moved)
    root.check(packet, root.opening(row, setup, moved_es))
    require(moved_value != value, "degenerate retained coordinate")
    air.reject(payload, row, setup, grid, moved, value)

    for i in (8832, 11336, air.PREFIX, air.PREFIX + 30*1024, air.TOTAL, TOTAL-1):
        air.reject(verify, frame[:i] + bytes([frame[i] ^ 1]) + frame[i+1:], row, setup, rows)
    for i in (air.TOTAL, air.TOTAL+16, TOTAL-32, TOTAL-16):
        air.reject(verify, frame[:i] + Q.to_bytes(16, "little") + frame[i+16:], row, setup, rows)
    print(f"{len(frame)} bytes, sha256={SHA256}")
    print(f"quadratic_root_bytes={len(packet)} sha256={sha256(packet).hexdigest()}")
    print("Higher-work AIR, disclosed grid and derived root matched, 19 negative controls passed")


if __name__ == "__main__":
    main()
