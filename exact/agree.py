"""agree.py -- the two checkers on the same damaged certificates
   python3 agree.py cover_c9.txt cover_k34.txt ... (first_open and the Lean program `agree` must be built)
Every change below alters the measure itself, not the format of the file.  The C program (first_open: tables, bounds and search of verify_exact) checks the
columns of start blocks next to the change, the Lean program the start lines next to it.  Three harmless changes are included; both programs must accept them there."""
import os, subprocess, sys, tempfile, time
D = os.path.dirname(os.path.abspath(__file__)); EXE = os.environ.get("EXACT", D + "/first_open"); LEAN = os.environ.get("AGREE", D + "/../lean/.lake/build/bin/agree"); M_, TP = "1100", "15252"

def sh(a): r = subprocess.run(a, capture_output=True, text=True); return r.stdout.strip().split("\n")
def both(lines, col, cells):
    with tempfile.TemporaryDirectory() as t:
        f = t + "/damaged.txt"; open(f, "w").write("\n".join(" ".join(map(str, l)) for l in lines) + "\n"); h = lines[0]
        o = sh([EXE, f] + [str(c) for c in col]); c = "REJECTED" if any(l.startswith("REJECTED") for l in o) else "ACCEPTED"; cl = o[-1]
        m = [l for l in o if ", so c = " in l]                       # the C program computes c from the mass; the claim here is c = 9
        if c == "ACCEPTED" and not m[0].endswith(", so c = 9"): c, cl = "REJECTED", "total mass"
        a = ["large", str(h[1]), "9", M_, TP, f] if h[0] == "COVER" else ["finite", str(h[1] ** 2 - 9), f]
        l = sh([LEAN] + a + cells)[-1]; return c, cl, l

def cover_tests(L):
    nm, q, sc = L[0][1:]; at = {(l[1], l[2]): i for i, l in enumerate(L) if l[0] == "B"}; T = []
    def new(name, f, col, cells): M = [list(l) for l in L]; f(M); T.append((name, M, col, cells))
    def low(a, b, col, cells, frac=100):
        d, u, v = max((L[at[a, b] + 1 + u][v], u, v) for u in range(12) for v in range(12))
        def f(M): M[at[a, b] + 1 + u][v] -= d // frac; (M[at[a, b] + 1 + v].__setitem__(u, M[at[a, b] + 1 + u][v]) if a == b and u != v else None)
        new("largest density of block (%d,%d) lowered by %g percent" % (a, b, 100 / frac), f, col, cells)
    low(1, 0, (0, 0), ["0,0", "1,0", "0,1", "1,1"]); low(3, 2, (2, 2), ["2,2", "3,2", "2,3", "3,3"]); low(7, 5, (6, 6), ["6,5", "7,5", "6,6", "7,6"]); low(12, 1, (11, 11), ["11,1", "12,1", "11,2", "12,2"])
    k = max(range(12), key=lambda k: L[at[1, 0] + 13][k]); new("largest density of the line x = 1 lowered by 1 percent", lambda M: M[at[1, 0] + 13].__setitem__(k, int(L[at[1, 0] + 13][k] * .99)), (0, 0), ["0,0", "1,0", "0,1", "1,1"])
    def swap(M): i, j = at[4, 1], at[5, 1]; M[i + 1:i + 13], M[j + 1:j + 13] = M[j + 1:j + 13], M[i + 1:i + 13]
    new("area tables of the blocks (4,1) and (5,1) exchanged", swap, (4, 4), ["4,0", "4,1", "5,1", "4,2", "5,2"])
    new("one density of block (2,1) raised by 0.5", lambda M: M[at[2, 1] + 4].__setitem__(3, M[at[2, 1] + 4][3] + sc // 2), (1, 1), ["1,1"])
    def strip(M): M[at[nm, 3] + 3][5] += 1; M[at[nm, 3] + 10][5] += 1
    new("two densities of the strip raised by 1 unit (row equality)", strip, (0, 0), ["0,0"])
    new("density of the middle raised by 1 unit in one cell pair", lambda M: (M[at[nm, nm] + 6].__setitem__(5, M[at[nm, nm] + 6][5] + 1), M[at[nm, nm] + 7].__setitem__(6, M[at[nm, nm] + 7][6] + 1)), (0, 0), ["0,0"])
    new("harmless: one density of block (2,1) raised by 1 unit", lambda M: M[at[2, 1] + 4].__setitem__(3, M[at[2, 1] + 4][3] + 1), (0, 0), ["0,0", "1,0"])
    return T

def finite_tests(L):
    K, q, sc = L[0][1:]; m = K * q // 2; T = []
    def new(name, f, col, cells): M = [list(l) for l in L]; f(M); T.append((name, M, col, cells))
    def sym(M, i, j, d): M[1 + i][j] += d; (M[1 + j].__setitem__(i, M[1 + j][i] + d) if i != j else None)
    def low(a, b, col, cells, frac=100):
        d, i, j = max((L[1 + i][j], i, j) for i in range(12 * a, min(m, 12 * a + 12)) for j in range(12 * b, min(m, 12 * b + 12)))
        new("largest density of block (%d,%d) lowered by %g percent" % (a, b, 100 / frac), lambda M: sym(M, i, j, -(d // frac)), col, cells)
    low(1, 0, (0, 0), ["0,0", "1,0", "0,1", "1,1"], 50 if K in (32, 33) else 100)          # 2 percent for K = 32 and 33: with 1 percent the C program needed 44 minutes for K = 32 (rejected) and gave no verdict within 75 minutes for K = 33
    low(4, 3, (3, 3), ["3,3", "4,3", "3,4", "4,4"]); low(K // 2 - 1, 0, (K // 2 - 2, K // 2 - 1), ["%d,0" % (K // 2 - 2), "%d,0" % (K // 2 - 1), "%d,1" % (K // 2 - 1), "%d,1" % (K // 2 - 2)])
    k = max(range(12), key=lambda k: L[1 + m][k]); new("largest density of the line x = 1 lowered by 1 percent", lambda M: M[1 + m].__setitem__(k, int(L[1 + m][k] * .99)), (0, 0), ["0,0", "1,0", "0,1", "1,1"])
    new("one density raised by 1 (total mass)", lambda M: sym(M, 30, 7, sc), (0, 0), ["0,0"])
    new("harmless: one density raised by 1 unit", lambda M: sym(M, 30, 7, 1), (0, 0), ["0,0", "1,0"])
    return T

n = agree = rej = 0
for name in sys.argv[1:]:
    L = [[(int(x) if x.lstrip("-").isdigit() else x) for x in l.split()] for l in open(name) if l.strip()]; print(os.path.basename(name), flush=True)
    for t, M, col, cells in (cover_tests(L) if L[0][0] == "COVER" else finite_tests(L)):
        t0 = time.time(); c, cl, l = both(M, col, cells); n += 1; same = c == l.split(":")[0]; agree += same; rej += c == "REJECTED"; print("  %-66s C: %-8s Lean: %-34s %s  (%s, %.0f s)" % (t, c, l, "same verdict" if same else "DIFFERENT", cl[:60], time.time() - t0), flush=True)
print("%d changed certificates, %d rejected by the C program, same verdict in %d cases" % (n, rej, agree)); sys.exit(agree != n)
