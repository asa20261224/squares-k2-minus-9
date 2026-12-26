"""test_packing.py -- tests of verify_packing.c
   python3 test_packing.py packing_k7.txt [number of points] [seed]

1. The coverage C(p) of LIMIT.md is computed at random points by another method (double precision): the probability that a family covers p is
   an integral of the length of vertical sections of the tilted square, evaluated without error on every piece where it is linear.
   All values must be at most 1.  Half of the points are placed close to integer lines and walls, where C is largest.
2. Damaged copies of the packing must be rejected by verify_packing."""
import os, subprocess, sys, tempfile, time
import numpy as np
D = os.path.dirname(os.path.abspath(__file__)); EXE = D + "/verify_packing"

def read(name):
    with open(name) as f: h = f.readline().split(); a = np.loadtxt(f, dtype=np.int64, ndmin=2)
    assert h[0] == "PACKING" and len(a) == int(h[3]); return int(h[1]), int(h[2]), a

def covered(s, c, x0, x1, y0, y1):
    """area of {square with lower left corner of the bounding box at the origin} n [x0,x1] x [y0,y1]; vertices (0,c),(s,0),(s+c,s),(c,s+c)"""
    lo = lambda u: np.where(u <= s, c - u * c / s, (u - s) * s / c); hi = lambda u: np.where(u <= c, c + u * s / c, s + c - (u - c) * c / s)
    B = [np.zeros_like(x0), s, c, s + c, x0, x1]
    for y in (y0, y1): B += [(c - y) * s / c, s + y * c / s, (y - c) * c / s, c + (s + c - y) * s / c]          # where lower and upper boundary reach the heights y0, y1
    a, b = np.clip(x0, 0, s + c), np.clip(x1, 0, s + c); B = np.sort(np.clip(np.stack(B), a, b), axis=0)
    L = lambda u: np.maximum(0, np.minimum(hi(u), y1) - np.maximum(lo(u), y0)); return ((L(B[:-1]) + L(B[1:])) / 2 * np.diff(B, axis=0)).sum(0)

def coverage(K, a, P):
    u = a[:, 0] / 2**20; s, c = 2 * u / (1 + u * u), (1 - u * u) / (1 + u * u); X, Y, DX, DY, w = [a[:, i] / 2**40 for i in range(1, 6)]; out = np.zeros(len(P))
    for i, (x, y) in enumerate(P):
        for p, q in ((x, y), (y, x)):
            for px in (p, K - p):
                for py in (q, K - q): out[i] += (w / 8 * covered(s, c, px - X - DX, px - X, py - Y - DY, py - Y) / (DX * DY)).sum()
    return out

def verdict(K, c, a):
    with tempfile.TemporaryDirectory() as t:
        f = t + "/p.txt"
        with open(f, "w") as h: h.write("PACKING %d %d %d\n" % (K, c, len(a))); np.savetxt(h, a, fmt="%d")
        r = subprocess.run([EXE, f, "first"], capture_output=True, text=True).stdout.strip().split("\n")[-1]; return ("ACCEPTED" if r.startswith("PROVED") else "REJECTED"), r

if __name__ == "__main__":
    name = sys.argv[1]; n = int(sys.argv[2]) if len(sys.argv) > 2 else 400; rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 1); K, c, a = read(name); t0 = time.time()
    P = rng.random((n, 2)) * K; m = n // 2; k = rng.integers(0, K + 1, m); P[:m, 0] = np.clip(k + rng.normal(0, 1, m) * 10.0 ** rng.uniform(-4, -1, m), 1e-6, K - 1e-6)
    C = coverage(K, a, P); print("%s: K = %d, c = %d, %d families, total weight %.6f" % (os.path.basename(name), K, c, len(a), a[:, 5].sum() / 2**40))
    print("coverage at %d random points: largest %.9f, mean %.6f, above 1: %d  (%.0f s)" % (n, C.max(), C.mean(), (C > 1 + 1e-9).sum(), time.time() - t0), flush=True)
    bad = 0; one = 2**40; j = int(np.argmax(a[:, 5])); inner = int(np.argmax(np.where((a[:, 1] > one // 4) & (a[:, 2] > one // 4), a[:, 5], 0)))
    def test(text, f):
        global bad
        b = a.copy(); f(b); v, r = verdict(K, c, b); bad += v == "ACCEPTED"; print("  %s %-62s %s" % (v, text, r[:70]), flush=True)
    test("total weight below K^2 - c", lambda b: b.__setitem__((j, 5), 0))
    test("one family moved over the wall", lambda b: b.__setitem__((j, 1), K * one - one // 2))
    test("one family without width", lambda b: b.__setitem__((j, 3), 0))
    test("weight of the heaviest family raised by 1/2", lambda b: b.__setitem__((j, 5), b[j, 5] + one // 2))
    test("weight of the heaviest family away from the walls raised by 2", lambda b: b.__setitem__((inner, 5), b[inner, 5] + 2 * one))
    print("all damaged packings were rejected" if not bad else "%d damaged packings were ACCEPTED" % bad); sys.exit(1 if bad > 0 or bool((C > 1 + 1e-9).any()) else 0)
