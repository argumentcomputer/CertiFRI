"""Independent public vector for the 22-round fp128² sum-check verifier."""
from hashlib import blake2b, sha256
from pathlib import Path
import sys

Q = 2**128 - 0x6A23801F
N = 22
PERSON = b"Ix-Akita-Q2-SC01"
ANCHOR = blake2b(b"prod(1+x)^5/22", person=b"Ix-Akita-Q2-KAT1").digest()


def mul(a, b):
    return ((a[0]*b[0]+7*a[1]*b[1]) % Q, (a[0]*b[1]+a[1]*b[0]) % Q)


def times(a, c):
    return a[0]*c % Q, a[1]*c % Q


def encode(a):
    return b"".join(x.to_bytes(16, "little") for x in a)


def vector():
    point = bytearray()
    value = (1, 0)
    claim = (pow(33, N, Q), 0)
    proof = bytearray(encode(claim))
    link = ANCHOR
    nonces = []
    for i in range(N):
        factor = times(value, pow(33, N-i-1, Q))
        coeff = b"".join(encode(times(factor, a)) for a in [1, 10, 10, 5, 1])
        key = bytes([N])+ANCHOR+bytes([3])+link+encode(claim)+coeff
        for nonce in range(2**32):
            suffix = nonce.to_bytes(4, "little")
            d = blake2b(key+suffix+point, person=PERSON).digest()
            if d[47] or d[46] >= 16:
                continue
            x = int.from_bytes(d[:16], "little")
            y = int.from_bytes(d[16:32], "little")
            if max(x, y) < Q:
                break
        else:
            raise RuntimeError("nonce exhaustion")
        link = d
        nonces.append(nonce)
        point.extend(d[:32])
        proof.extend(coeff+suffix)
        for _ in range(5):
            value = mul(value, (x+1, y))
        claim = times(value, pow(33, N-i-1, Q))
    return bytes(proof), nonces, claim, link


if __name__ == "__main__":
    b, nonces, output, link = vector()
    path = Path(__file__).with_name("outer_q2.bin")
    if sys.argv[1:] == ["--write"]:
        path.write_bytes(b)
    elif sys.argv[1:] or path.read_bytes() != b:
        raise SystemExit("expected the exact 22-round fixture, use --write to regenerate")
    print(f"{len(b)} bytes, sha256={sha256(b).hexdigest()}")
    print(f"nonces={nonces} total hashes={sum(nonces)+N}")
    print(f"final value={output}\nfinal link={link.hex()}")
