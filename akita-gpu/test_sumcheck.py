"""Check real device messages against independent Python integer polynomials."""

import ctypes as ct
import random
from pathlib import Path
import sys

P = (1 << 128) - 0x6A23801F
RNG = random.Random(42)
PTR = ct.c_void_p
LEN = ct.c_size_t


def buffer(values):
    return ct.create_string_buffer(b"".join((x % P).to_bytes(16, "little") for x in values))


def compare(raw, expected):
    for i, x in enumerate(expected):
        got = int.from_bytes(raw[16*i:16*i+16], "little")
        if got != x % P:
            raise AssertionError(f"word {i}: {got} != {x % P}")


def example(n):
    edges = [0, P-1, 1, (1 << 64)-1, P-2, P//2, 1 << 127, P//2+1]
    return (edges + [RNG.randrange(P) for _ in range(n)])[:n]


def fold(table, r):
    xs = table + [0]
    return [(xs[i] + r*(xs[i+1]-xs[i])) % P for i in range(0,len(table),2)]


def suffix(pairs):
    width = 1 << (pairs-1).bit_length()
    n = 1 << ((width.bit_length()-1)//2)
    lo, hi = example(n), example(width//n)
    # The split weights can be arbitrary field elements. Use nonzero
    # values even when one of the tables contains just one element.
    lo[0], hi[0] = P-1, RNG.randrange(1, P)
    return (buffer(lo), len(lo), buffer(hi), len(hi)), [
        lo[i % n] * hi[i // n] % P for i in range(pairs)
    ]


def check_range(lib, n, live, degree, bits):
    limit = min(degree, 1 << (bits-1))
    digits = [RNG.randrange(-limit,limit) for _ in range(live)]
    xs = [v*(v+1) for v in digits] + [0]*(n-live)
    packed = bytearray((live*bits+7)//8)
    for i, d in enumerate(digits):
        for k in range(bits):
            bit = i*bits + k
            packed[bit//8] |= ((d >> k) & 1) << (bit % 8)
    raw = ct.create_string_buffer(bytes(packed))
    handle = lib.akita_range_start_packed(raw,len(packed),bits,live,n,degree)
    if not handle:
        raise RuntimeError("failed to start range prover")
    try:
        r = buffer([1])
        if n == 2 and degree == 2:
            print("Expect two errors for the truncated input and out-of-order bind", flush=True)
            if lib.akita_range_start_packed(raw,len(packed)-1,bits,live,n,degree):
                raise AssertionError("truncated digits accepted")
            if lib.akita_range_bind(handle, r, None) == 0:
                raise AssertionError("out-of-order bind accepted")
        while n > 1:
            n //= 2
            tables, weights = suffix(n)
            expected = [0] * degree
            for j, weight in enumerate(weights):
                a = xs[2*j]
                d = xs[2*j+1] - a
                poly = [weight]
                for k in range(degree):
                    # Direct product, independently of the CUDA Taylor formula.
                    y = a - k*(k+1)
                    poly = [(u*y + v*d) % P for u,v in zip(poly+[0],[0]+poly)]
                for k in range(degree):
                    expected[k] += poly[k+1]
            out = ct.create_string_buffer(16*degree)
            if lib.akita_range_round(handle,*tables,out):
                raise RuntimeError("range kernel failed")
            compare(out,expected)
            x = RNG.randrange(P)
            xs = fold(xs,x)
            final = ct.create_string_buffer(16) if n == 1 else None
            if lib.akita_range_bind(handle,buffer([x]),final):
                raise RuntimeError("range fold failed")
            if final is not None:
                compare(final,xs)
    finally:
        lib.akita_range_drop(handle)


def check_lane(lib, n, m, r):
    w, q = example(n), example(m)
    a, b = (fold(w,r), fold(q,r)) if r is not None else (w,q)
    pairs = (len(a)+1)//2
    tables, weights = suffix(pairs)
    b = b + [0] * max(0, 2*pairs - len(b))
    result = [0] * 5
    padded = a + [0]
    for i, e in enumerate(weights):
        u, v = padded[2*i:2*i+2]
        lo, hi = b[2*i:2*i+2]
        # Interpolate the weighted norm at 0,1,-1.
        n0, n1 = u*(u+1), v*(v+1)
        nm = (2*u-v)*(2*u-v+1)
        y = [e*n0, e*((n1-nm)//2), e*((n1+nm)//2-n0), v*hi, (v-u)*(hi-lo)]
        result = [x+t for x,t in zip(result,y)]
    out = ct.create_string_buffer(80)
    if r is None:
        args = None,0,None,0
    else:
        args = ct.create_string_buffer(16*len(a)),len(a),ct.create_string_buffer(16*len(b)),len(b)
    if lib.akita_lane_round(buffer(w),n,buffer(q),m,None if r is None else buffer([r]),
                            *tables,*args,out):
        raise RuntimeError("lane kernel failed")
    compare(out,result)
    if r is not None:
        compare(args[0],a)
        compare(args[2],b)


def main():
    lib = ct.CDLL(str(Path(sys.argv[1]).resolve()))
    lib.akita_range_start_packed.argtypes = [PTR,LEN,ct.c_uint,LEN,LEN,ct.c_uint]
    lib.akita_range_start_packed.restype = PTR
    lib.akita_range_round.argtypes = [PTR,PTR,LEN,PTR,LEN,PTR]
    lib.akita_range_bind.argtypes = [PTR,PTR,PTR]
    lib.akita_range_drop.argtypes = [PTR]
    lib.akita_range_drop.restype = None
    lib.akita_lane_round.argtypes = [PTR,LEN,PTR,LEN,PTR,PTR,LEN,PTR,LEN,PTR,LEN,PTR,LEN,PTR]
    for degree in (2,4):
        for n, live, bits in ((2,1,1),(32,32,2),(512,301,8),(32768,30117,3)):
            check_range(lib,n,live,degree,bits)
    for n,m in ((9,3),(20,32),(4096,4096),(65537,65539)):
        for r in (None,0,1,P-1,RNG.randrange(P)):
            check_lane(lib,n,m,r)
    print("sumcheck: 8 complete range sessions and 20 lane cases passed")


if __name__ == "__main__":
    main()
