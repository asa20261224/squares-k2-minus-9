/* verify_packing.c -- exact checker for fractional packings of closed unit squares. Integer arithmetic only.
 *
 *   gcc -O3 -march=native -fopenmp -fsanitize=signed-integer-overflow,shift -fsanitize-undefined-trap-on-error verify_packing.c -o verify_packing
 *   ./verify_packing packing.txt
 *   ./verify_packing packing.txt first      (for tests: stops at the first open cell)
 *
 * The file:  "PACKING K c N", then N lines  "a X Y DX DY w".  Such a line stands for all closed unit squares with tilt theta, tan(theta/2) = a/2^20, whose
 * bounding box has its lower left corner (x0,y0) in [X, X+DX] x [Y, Y+DY] (unit 2^-40); the corner is uniformly distributed, and w is the weight of this
 * family (unit 2^-40).  The program proves
 *   (1) all these squares lie in the open square (0,K)^2;
 *   (2) after averaging over the 8 symmetries of the board, every point is covered with total weight at most 1;
 *   (3) the sum of all weights is at least K^2 - c.
 * Hence every measure with mu(Q) >= 1 for all closed unit squares Q in (0,K)^2 has total mass at least K^2 - c (see LIMIT.md).
 *
 * Method for (2).  For a family with square S (corner of the bounding box at the origin) and box B the point p is covered with probability
 * f(p) = |S n (p-B)|/|B|.  The sets S n (p-B) are the sections of a convex set, so sqrt(f) is concave where f > 0 (Brunn-Minkowski).  With g = grad f(m):
 *   f(p) <= f(m) + g.d + (g.d)^2/(4 f(m)),  d = p - m;     also  f(p) <= |S n (cell - B)|/|B|  for all p in the cell,  and  f(p) <= 1.
 * The board is divided into cells until the sum of these bounds is at most 1 in every cell.
 *
 * Units.  Lengths inside a family: 2^-60, relative to the corner of its box.  S is replaced by a quadrilateral S' with integer vertices that contains it.
 * Roundings of areas go up.  Values of f: 2^-60.  Weights: 2^-40/8 for each of the 8 images.                                                          */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif
#include <time.h>
typedef int64_t i64;
typedef __int128 i128;
enum { LQ = 40, WQ = 40, F = 60 };
#define ONE ((i64)1 << F)
#define UP ((i64)1 << (F - LQ))
static void die(const char *m) { printf("REJECTED: %s\n", m); exit(1); }
static inline i64 to64(i128 a) { if (a != (i128)(i64)a) __builtin_trap(); return (i64)a; }
static inline i128 fdiv(i128 a, i128 b) { i128 r = a / b; return (a % b != 0 && a < 0) ? r - 1 : r; } /* floor, b > 0 */
static inline i128 cdiv(i128 a, i128 b) { i128 r = a / b; return (a % b != 0 && a > 0) ? r + 1 : r; } /* ceil,  b > 0 */
static inline i64 min64(i64 a, i64 b) { return a < b ? a : b; }
static inline i64 max64(i64 a, i64 b) { return a > b ? a : b; }
static inline i128 abs128(i128 a) { return a < 0 ? -a : a; }

/* one image of a family.  V: vertices of S' in counter-clockwise order; lo, hi: their bounding box; box corner (x,y), unit 2^-40; box sides dx, dy, unit 2^-60 */
typedef struct { i64 V[4][2], lo[2], hi[2], x, y, dx, dy, w, den; int sh; } Fam; /* den = floor(dx dy / 2^sh) */

/* second coordinate of the point where the edge a-q meets the line (coordinate ax) = b, rounded up or down */
static inline i64 meet(const i64 *a, const i64 *q, int ax, i64 b, int up) {
  int ot = 1 - ax; i128 num = (i128)to64((i128)b - a[ax]) * to64((i128)q[ot] - a[ot]), dn = (i128)q[ax] - a[ax];
  if (dn < 0) { num = -num; dn = -dn; }
  return to64((i128)a[ot] + (up ? cdiv(num, dn) : fdiv(num, dn)));
}
/* area (unit 2^-120), rounded up, of the part of S' in [x0,x1] x [y0,y1].  Every clipping step moves the new vertices away from the polygon along the
 * clipping line, by less than one unit, so the area can only grow.  nr: number of these vertices. */
static i128 area(const Fam *f, i64 x0, i64 x1, i64 y0, i64 y1, int *nr) {
  i64 P[16][2], R[16][2]; int m = 4;
  memcpy(P, f->V, sizeof f->V); *nr = 0;
  for (int e = 0; e < 4; e++) {
    int k = 0, ax = e >> 1, below = e & 1; i64 b = e == 0 ? x0 : e == 1 ? x1 : e == 2 ? y0 : y1; /* below: keep the part with coordinate <= b */
    for (int i = 0; i < m; i++) {
      i64 *a = P[i], *q = P[(i + 1) % m];
      i128 da = below ? (i128)b - a[ax] : (i128)a[ax] - b, dq = below ? (i128)b - q[ax] : (i128)q[ax] - b;
      if (da >= 0) { R[k][0] = a[0]; R[k][1] = a[1]; k++; }
      if ((da > 0 && dq < 0) || (da < 0 && dq > 0)) {
        /* counter-clockwise order: edges to the right form the lower chain (round y down), edges upwards form the right chain (round x up) */
        int pos = q[ax] > a[ax], up = ax == 0 ? !pos : pos;
        R[k][ax] = b; R[k][1 - ax] = meet(a, q, ax, b, up); k++; (*nr)++;
      }
    }
    m = k; if (m < 3) return 0;
    memcpy(P, R, sizeof(i64) * 2 * (size_t)m);
  }
  i128 A = 0;
  for (int i = 0; i < m; i++) { i64 *a = P[i], *q = P[(i + 1) % m]; A += (i128)to64((i128)a[0] - x0) * to64((i128)q[1] - y0) - (i128)to64((i128)q[0] - x0) * to64((i128)a[1] - y0); }
  return A <= 0 ? 0 : (A + 1) / 2;
}
/* length of the part of the line (coordinate ax) = b that lies in S' and between lo and hi; the error is less than 2 units */
static i64 chord(const Fam *f, int ax, i64 b, i64 lo, i64 hi) {
  if (b <= f->lo[ax] || b >= f->hi[ax]) return 0;
  i64 u = INT64_MAX, v = INT64_MIN;
  for (int i = 0; i < 4; i++) { const i64 *a = f->V[i], *q = f->V[(i + 1) & 3];
    if ((a[ax] < b) != (q[ax] < b)) { u = min64(u, meet(a, q, ax, b, 0)); v = max64(v, meet(a, q, ax, b, 1)); } }
  u = max64(u, lo); v = min64(v, hi); return v > u ? to64((i128)v - u) : 0;
}
static inline i64 ratio_up(const Fam *f, i128 A) { i128 a = (A >> f->sh) + 1; if (a >= f->den) return ONE; i128 r = cdiv(a << F, f->den); return r > ONE ? ONE : (i64)r; }
static inline i64 ratio_down(const Fam *f, i128 A) { if (A <= 0) return 0; i128 r = ((A >> f->sh) << F) / ((i128)f->den + 1); return r > ONE ? ONE : (i64)r; }

typedef struct { i64 cells, acc, open, X, Y; } Stat;
static const Fam *FA;
static i128 LIMIT; /* 8 * 2^40 * 2^60 stands for the bound 1 */
/* cell [x-h, x+h] x [y-k, y+k], units 2^-40; id: the images that can meet it; base: weight of the images that cover it completely */
static void rec(const int *id, int n, i128 base, i64 x, i64 y, i64 h, i64 k, Stat *st) {
  int *sub = malloc(sizeof(int) * (size_t)(n + 1)), m = 0; i128 S = 0, Gx = 0, Gy = 0, R = 0, U = 0, full = base; double wx = 0, wy = 0; /* wx, wy only choose the cut */
  const i64 hh = h * UP, kk = k * UP; st->cells++;
  for (int q = 0; q < n; q++) {
    const Fam *f = FA + id[q]; i128 bx = (i128)(x - f->x) * UP, by = (i128)(y - f->y) * UP;
    if (bx - f->dx - hh >= f->hi[0] || bx + hh <= f->lo[0] || by - f->dy - kk >= f->hi[1] || by + kk <= f->lo[1]) continue;
    const i64 a1 = to64(bx), b1 = to64(by), a0 = to64(bx - f->dx), b0 = to64(by - f->dy); int nr, smooth = 0;
    const i64 X[2] = {to64((i128)a0 - hh), to64((i128)a1 + hh)}, Y[2] = {to64((i128)b0 - kk), to64((i128)b1 + kk)};
    const i64 u = ratio_up(f, area(f, X[0], X[1], Y[0], Y[1], &nr)); if (u <= 0) continue;
    if (u >= ONE) { /* the whole rectangle cell - B lies in S': smaller cells do not help */
      int in = 1; for (int i = 0; i < 4 && in; i++) for (int e = 0; e < 4 && in; e++) { const i64 *a = f->V[e], *b = f->V[(e + 1) & 3]; if ((i128)(b[0] - a[0]) * to64((i128)Y[i >> 1] - a[1]) - (i128)(b[1] - a[1]) * to64((i128)X[i & 1] - a[0]) < 0) in = 0; }
      if (in) { full += (i128)f->w * ONE; continue; }
    }
    sub[m++] = id[q]; const i128 Am = area(f, a0, a1, b0, b1, &nr);
    /* lower bound for the exact area: each rounded vertex changes the area inside the box by less than dx + dy */
    const i64 fu = ratio_up(f, Am), fl = ratio_down(f, Am - 1 - (i128)(nr + 1) * ((i128)f->dx + f->dy));
    if (fl > ((i64)1 << 40)) {
      const i64 dl = to64((i128)chord(f, 0, a1, b0, b1) - chord(f, 0, a0, b0, b1)), dm = to64((i128)chord(f, 1, b1, a0, a1) - chord(f, 1, b0, a0, a1));
      const i128 gx = ((i128)dl * hh) >> f->sh, gy = ((i128)dm * kk) >> f->sh, ex = (((i128)8 * hh + (i128)8 * kk) >> f->sh) + 3, big = (i128)1 << 66;
      if (abs128(gx) < big && abs128(gy) < big && ex < big) { /* qx, qy: g_x h and g_y k in units 2^-60; er bounds the sum of all their errors */
        const i128 qx = gx * ONE / f->den, qy = gy * ONE / f->den, er = (ex << F) / f->den + 4 + ((abs128(qx) + abs128(qy)) >> 55), dd = abs128(qx) + abs128(qy) + er;
        if (dd < (i128)4 * ONE) { const i128 r = cdiv(dd * dd, (i128)4 * fl);
          if ((i128)fu + r + dd * 3 / 5 + er < u) { const i128 w = f->w; smooth = 1; S += w * (fu + er); Gx += w * qx; Gy += w * qy; R += w * r; const double z = (double)w * (double)r / ((double)dd + 1); wx += z * (double)abs128(qx); wy += z * (double)abs128(qy); } } } }
    if (!smooth) { U += (i128)f->w * u; const double z = (double)f->w * (double)u; wx += z * ((double)hh / ((double)f->dx + 2.0 * (double)hh)); wy += z * ((double)kk / ((double)f->dy + 2.0 * (double)kk)); }
  }
  const i128 bound = full + S + abs128(Gx) + abs128(Gy) + R + U; wx += (double)abs128(Gx); wy += (double)abs128(Gy);
  if (bound <= LIMIT) { st->acc++; free(sub); return; }
  if (full > LIMIT || (h < 8 && k < 8) || st->open > 20) { st->open++; st->X = x; st->Y = y; free(sub); return; }
  if (k < 8 || (h >= 8 && wx >= wy)) { i64 l = h / 2, r = h - l; rec(sub, m, full, x - h + l, y, l, k, st); rec(sub, m, full, x + h - r, y, r, k, st); }
  else { i64 l = k / 2, r = k - l; rec(sub, m, full, x, y - k + l, h, l, st); rec(sub, m, full, x, y + k - r, h, r, st); }
  free(sub);
}
int main(int argc, char **argv) {
  FILE *fp = argc > 1 ? fopen(argv[1], "r") : NULL; int K, c, N; char tag[16];
  if (!fp || fscanf(fp, "%15s %d %d %d", tag, &K, &c, &N) != 4 || strcmp(tag, "PACKING") || K < 2 || K > 60 || c < 0 || N < 1 || N > 4000000) die("cannot read the file");
  Fam *G = calloc((size_t)8 * N, sizeof(Fam)); i128 W = 0; const i64 KU = (i64)K << LQ; time_t t0 = time(NULL);
  for (int i = 0; i < N; i++) {
    long long a, X, Y, DX, DY, w; if (fscanf(fp, "%lld %lld %lld %lld %lld %lld", &a, &X, &Y, &DX, &DY, &w) != 6) die("line missing");
    if (a < 16 || a > 434335 || X <= 0 || Y <= 0 || X > KU || Y > KU || DX < 256 || DY < 256 || DX > ((i64)1 << LQ) || DY > ((i64)1 << LQ) || w < 0 || w > ((i64)1 << (WQ + 4))) die("entry out of range"); /* 434335/2^20 > tan(22.5 degrees) */
    /* c = (M - a^2)/(M + a^2), s = 2 a 2^20/(M + a^2), M = 2^40 */
    const i128 M = (i128)1 << 40, D = M + (i128)a * a, cn = M - (i128)a * a, sn = (i128)2 * a << 20, wu = cdiv((cn + sn) << LQ, D); const i64 wl = to64(fdiv((cn + sn) << LQ, D)); W += w;
    if ((i128)X + DX + wu >= KU || (i128)Y + DY + wu >= KU) die("a square is not inside the open board");
    /* vertices of S moved outwards by 32 units from both sides that meet there.  C, Sg are at most 1 unit too small, T at most 2; all errors of a vertex,
     * those of the reflections below included, are at most 8 units in each coordinate, so S' contains S. */
    const i64 C = to64(fdiv(cn << F, D)), Sg = to64(fdiv(sn << F, D)), T = to64((i128)C + Sg), p = to64(((i128)32 * T) >> F), r = to64(((i128)32 * (C - Sg)) >> F), rx = to64(cdiv((cn + sn) << F, D) - (i128)wl * UP);
    const i64 Q[4][2] = {{-p, C + r}, {Sg - r, -p}, {T + p, Sg - r}, {C + r, T + p}}; /* left, bottom, right, top */
    for (int g = 0; g < 8; g++) {
      Fam *f = G + 8 * i + g; i64 V[4][2], t; int mir = (g & 1) + (g >> 1 & 1) + (g >> 2 & 1); memcpy(V, Q, sizeof V);
      /* reflection x -> K - x: the corner of the bounding box moves to K - (s+c) - x0.  The box starts at K - floor(s+c) - X - DX, and the vertices take the rest rx of s + c */
      f->x = (g & 1) ? KU - wl - X - DX : X; f->y = (g & 2) ? KU - wl - Y - DY : Y; f->dx = DX * UP; f->dy = DY * UP;
      if (g & 1) for (int j = 0; j < 4; j++) V[j][0] = T - V[j][0] - rx;
      if (g & 2) for (int j = 0; j < 4; j++) V[j][1] = T - V[j][1] - rx;
      if (g & 4) { for (int j = 0; j < 4; j++) { t = V[j][0]; V[j][0] = V[j][1]; V[j][1] = t; } t = f->x; f->x = f->y; f->y = t; t = f->dx; f->dx = f->dy; f->dy = t; }
      for (int j = 0; j < 4; j++) { int s = mir & 1 ? 3 - j : j; f->V[j][0] = V[s][0]; f->V[j][1] = V[s][1]; } /* counter-clockwise again */
      for (int ax = 0; ax < 2; ax++) { f->lo[ax] = f->hi[ax] = f->V[0][ax]; for (int j = 1; j < 4; j++) { f->lo[ax] = min64(f->lo[ax], f->V[j][ax]); f->hi[ax] = max64(f->hi[ax], f->V[j][ax]); } }
      const i128 B = (i128)f->dx * f->dy; f->sh = 0; while ((B >> f->sh) >= ((i128)1 << 62)) f->sh++; f->den = (i64)(B >> f->sh); f->w = w;
    }
  }
  fclose(fp); FA = G; LIMIT = (i128)8 << (WQ + F); printf("K = %d, %d families, total weight %.9f (display only), needed %d\n", K, N, (double)W / (double)((i64)1 << WQ), K * K - c);
  if (W < (i128)(K * K - c) << WQ) die("total weight below K^2 - c");
  const int q = 8, n = (K * q + 1) / 2; i64 cells = 0, acc = 0, open = 0; /* start cells of side 1/8 that cover the triangle 0 <= y <= x <= K/2 */
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : cells, acc, open)
  for (int z = 0; z < n * n; z++) {
    int i = z / n, j = z % n, m = 0; if (j > i) continue; const i64 h = (i64)1 << (LQ - 4), x = (2 * i + 1) * h, y = (2 * j + 1) * h; int *id = malloc(sizeof(int) * 8 * (size_t)N);
    for (int f = 0; f < 8 * N; f++) { const Fam *g = G + f; if (g->w == 0) continue; const i128 bx = (i128)(x - g->x) * UP, by = (i128)(y - g->y) * UP; const i64 hh = h * UP; if (bx - g->dx - hh >= g->hi[0] || bx + hh <= g->lo[0] || by - g->dy - hh >= g->hi[1] || by + hh <= g->lo[1]) continue; id[m++] = f; }
    Stat s = {0, 0, 0, 0, 0}; rec(id, m, 0, x, y, h, h, &s); cells += s.cells; acc += s.acc; open += s.open; free(id);
    if (s.open) {
#pragma omp critical
      { printf("  open cell at x = %.9f, y = %.9f (display only)\n", (double)s.X / (double)((i64)1 << LQ), (double)s.Y / (double)((i64)1 << LQ)); if (argc > 2) { printf("REJECTED: open cell\n"); fflush(stdout); exit(1); } fflush(stdout); } }
  }
  printf("cells %lld, accepted %lld, open %lld, %ld s\n", (long long)cells, (long long)acc, (long long)open, (long)(time(NULL) - t0)); if (open) die("open cells");
  printf("PROVED: every measure on (0,%d)^2 that gives at least 1 to every closed unit square has total mass >= %d^2 - %d = %d\n", K, K, c, K * K - c); return 0;
}
