"""Reproduce the q=17 SHAKE256 oracle checks in CryptixTest/CertiAkita.lean."""

from hashlib import shake_256


def domain(label):
    return f"Cryptix.CertiAkita/local/SHAKE256/v1/{label}\0".encode()


def naturals(*values):
    out = bytearray()
    for x in values:
        while x >= 128:
            out.append(x % 128 + 128)
            x >>= 7
        out.append(x)
    return bytes(out)


def shake(msg, size=32):
    return shake_256(msg).digest(size)


def rings(label, state, count):
    return [shake(domain(label) + state + naturals(i), 1)[0] % 4 for i in range(count)]


def vector(a, b):
    return naturals(64) + b"".join(bytes([(i+a) % 17, (i+b) % 17]) for i in range(64))


seed = bytes(range(32))
setup = [int.from_bytes(shake(domain("setup") + seed + naturals(17, i), 17), "little") % 17
         for i in range(16)]
print("setup", setup)

params = naturals(17, 1, 3, 5, 8, 4, 2, 6, 10, 148, 6, 16, 17, 128)
statement = bytes([1, 2, 3, 3, 4, 5, 6, 7, 8, 0])
digest = shake(domain("statement") + seed + params + statement)


def bind(label, msg):
    global digest
    digest = shake(domain(label) + digest + msg)


def draw(label):
    global digest
    tape = shake(domain(label) + digest, 160)
    digest = tape[:32]
    return next(x % 32 for x in tape[32:] if x % 32 < 17)


def round_challenge(stage, msg):
    bind(stage + "-message", bytes(msg))
    return draw(stage + "-point")


print("root", rings("root-block", digest, 2))
bind("inner-images", vector(0, 1))
print("alpha and points", draw("alpha"), [draw("tau0") for _ in range(8)],
      [draw("tau1") for _ in range(4)])
print("range", [round_challenge("range", [2, 3]) for _ in range(8)])
bind("mapped-claim", bytes([9]))
print("mix", draw("zeta-bin"), draw("gamma"))
print("fused", [round_challenge("fused", [4, 5, 6]) for _ in range(8)])
bind("terminal", bytes([10]) + vector(4, 7) + naturals(3))
print("terminal", rings("terminal-block", digest, 64))
