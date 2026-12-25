"""tamper.py -- damaged certificates must be rejected.
   python3 tamper.py cover.txt [cover2.txt ...]
Every damaged copy is written to a temporary folder and checked with first_open, which has the tables, bounds and search of verify_exact.c and stops at the
first open box.  Copies that only fail the covering condition are run on the columns of start blocks next to the damage."""
import os, random, subprocess, sys, tempfile
D = os.path.dirname(os.path.abspath(__file__)); EXE = D + "/first_open"

def run(lines, cols=None, limit=1500):
    with tempfile.TemporaryDirectory() as t:
        f = t + "/damaged.txt"; open(f, "w").write("\n".join(" ".join(map(str, l)) for l in lines) + "\n")
        try: r = subprocess.run([EXE, f] + ([str(c) for c in cols] if cols else []), capture_output=True, text=True, timeout=limit)
        except subprocess.TimeoutExpired: return "TIMEOUT", ""
        out = r.stdout.strip().split("\n"); return ("REJECTED" if any(l.startswith("REJECTED") for l in out) else "ACCEPTED"), out[-1]

def cover_tests(L):
    nm, q, sc = L[0][1:]; at = {}                       # first line of every block B a b
    for i, l in enumerate(L):
        if l[0] == "B": at[l[1], l[2]] = i
    def cell(M, a, b, u, v): return M[at[a, b] + 1 + u], v
    def add(M, a, b, u, v, d): r, k = cell(M, a, b, u, v); r[k] += d
    def biggest(a, b, us=range(12), vs=range(12)): return max((L[at[a, b] + 1 + u][v], u, v) for u in us for v in vs)
    T = []
    def new(name, f, cols=None): M = [list(l) for l in L]; M = f(M) or M; T.append((name, M, cols))
    new("last line missing", lambda M: M[:-1])
    new("one entry negative", lambda M: add(M, 2, 1, 3, 3, -1 - M[at[2, 1] + 4][3]))
    new("one density above 16", lambda M: add(M, 2, 1, 3, 3, 17 * sc))
    new("scale halved in the header", lambda M: M[0].__setitem__(3, sc // 2))
    new("number of rows changed in the header", lambda M: M[0].__setitem__(1, nm + 1))
    new("diagonal symmetry broken in block (1,1)", lambda M: add(M, 1, 1, 2, 7, 1))
    new("mirror symmetry broken in the strip", lambda M: add(M, nm, 3, 2, 5, 1))
    new("row equality broken by 2 units", lambda M: (add(M, nm, 3, 2, 5, 1), add(M, nm, 3, 9, 5, 1)) and None)
    new("density of the middle raised by 1 unit", lambda M: add(M, nm, nm, 5, 5, 1))
    new("line on the wall", lambda M: M[at[nm, 0] + 14].__setitem__(4, 1))
    def lower_edge(M):                                   # the last cell column before the strip must not lie below the strip
        r, k = cell(M, nm - 1, 4, 11, 6); r[k] = max(0, L[at[nm, 4] + 1][6] - 1)
    new("last column before the strip below the strip", lower_edge)
    def swap(M): i, j = at[3, 1], at[4, 1]; M[i + 1:i + 13], M[j + 1:j + 13] = M[j + 1:j + 13], M[i + 1:i + 13]
    new("area tables of the blocks (3,1) and (4,1) exchanged", swap, (3, 3))
    d, u, v = biggest(1, 0); new("largest density of block (1,0) lowered by 1 percent", lambda M: add(M, 1, 0, u, v, -max(1, d // 100)), (0, 0))
    d2, u2, v2 = biggest(5, 4); new("largest density of block (5,4) lowered by 1 percent", lambda M: add(M, 5, 4, u2, v2, -max(1, d2 // 100)), (4, 4))
    k = max(range(12), key=lambda k: L[at[1, 0] + 13][k]); new("largest density of the line x = 1 lowered by 1 percent", lambda M: M[at[1, 0] + 13].__setitem__(k, int(L[at[1, 0] + 13][k] * 0.99)), (0, 0))
    return T

def finite_tests(L):
    K, q, sc = L[0][1:]; m = K * q // 2; T = []
    def new(name, f, cols=None): M = [list(l) for l in L]; M = f(M) or M; T.append((name, M, cols))
    def sym(M, i, j, d): M[1 + i][j] += d; (M[1 + j].__setitem__(i, M[1 + j][i] + d) if i != j else None)
    new("last line missing", lambda M: M[:-1])
    new("one entry negative", lambda M: M[5].__setitem__(5, -1))
    new("one density above 16", lambda M: sym(M, 30, 7, 17 * sc))
    new("scale halved in the header", lambda M: M[0].__setitem__(3, sc // 2))
    new("side changed in the header", lambda M: M[0].__setitem__(1, K + 1))
    new("diagonal symmetry broken", lambda M: M[1 + 20].__setitem__(9, L[1 + 20][9] + 1))
    best = max((L[1 + i][j], i, j) for i in range(12, 24) for j in range(12)); new("largest density of block (1,0) lowered by 1 percent", lambda M: sym(M, best[1], best[2], -max(1, best[0] // 100)), (0, 0))
    b2 = max((L[1 + i][j], i, j) for i in range(48, 60) for j in range(36, 48)); new("largest density of block (4,3) lowered by 1 percent", lambda M: sym(M, b2[1], b2[2], -max(1, b2[0] // 100)), (3, 3))
    def swap(M): M[1 + 30], M[1 + 31] = M[1 + 31], M[1 + 30]
    new("two rows of the area table exchanged", swap)
    k = max(range(12), key=lambda k: L[1 + m][k]); new("largest density of the line x = 1 lowered by 1 percent", lambda M: M[1 + m].__setitem__(k, int(L[1 + m][k] * 0.99)), (0, 0))
    return T

bad = 0
for name in sys.argv[1:]:
    L = [[(int(x) if x.lstrip("-").isdigit() else x) for x in l.split()] for l in open(name) if l.strip()]; tests = cover_tests(L) if L[0][0] == "COVER" else finite_tests(L)
    print(os.path.basename(name), flush=True)
    for t, M, cols in tests:
        r, last = run(M, cols); ok = r == "REJECTED"; bad += not ok; print("  %-8s %-62s %s" % (r, t, last), flush=True)
print("all damaged certificates were rejected" if not bad else "%d damaged certificates were NOT rejected" % bad); sys.exit(bad > 0)
