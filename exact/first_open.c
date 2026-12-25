/* first_open.c -- verify_exact.c for tests with damaged certificates: the same tables, bounds and search, but the run stops at the first open box.
 *   gcc -O3 -march=native -fopenmp -fsanitize=signed-integer-overflow,shift -fsanitize-undefined-trap-on-error first_open.c -o first_open
 *   ./first_open cert.txt [first_column last_column]
 * It never prints PROVED.  The last line begins with REJECTED or with ACCEPTED. */
#define NO_MAIN
#include "verify_exact.c"
int main(int argc, char **argv) {
  char tag[16]; long long sc; int qq, a; FILE *f = argc > 1 ? fopen(argv[1], "r") : NULL; if (!f || fscanf(f, "%15s %d %d %lld", tag, &a, &qq, &sc) != 4 || qq != q) die("cannot read the certificate");
  while (SH < 16 && sc != (long long)1 << (32 - SH)) SH++;
  if (sc != (long long)1 << (32 - SH)) die("scale");
  SC = (i64)1 << 32;
  if (!strcmp(tag, "COVER")) { nm = a; if (nm < 2 || nm > 40) die("number of rows"); N = nm + 4; n = N * q; load_cover(f); NJ = nm + 1; }
  else if (!strcmp(tag, "FINITE")) { finite = 1; N = KK = a; if (N < 6 || N > 45) die("K"); load_finite(f); NJ = (N + 1) / 2; }
  else die("format");
  fclose(f); tables(); UMAX = isqrt2(); int c0 = argc > 3 ? atoi(argv[2]) : 0, c1 = argc > 3 ? atoi(argv[3]) : NJ - 1, stop = 0; const int NU = 27;
  for (int i = c0; i <= c1; i++) {
#pragma omp parallel for schedule(dynamic, 8)
    for (int k = 0; k < NJ * 144 * NU; k++) {
      int j = k / (144 * NU), r = k % (144 * NU), cx = r / (12 * NU), cy = r / NU % 12, cu = r % NU, s0; if (!finite && i == nm && j == nm) continue;
#pragma omp atomic read
      s0 = stop;
      if (s0) continue;
      Box b = {to64(12 * i + cx) << F, to64(12 * i + cx + 1) << F, to64(12 * j + cy) << F, to64(12 * j + cy + 1) << F, (i64)cu << (M - 6), min64(UMAX, to64(cu + 1) << (M - 6))};
      Stat s = {0, 0, 0, 0, INT64_MAX, {0, 0, 0, 0, 0, 0}, 0}; search(b, &s);
      if (s.open) {
#pragma omp atomic write
        stop = 1;
      }
    }
    if (stop) die("open box");
  }
  printf("ACCEPTED: columns %d to %d of the start blocks (test program, no claim)\n", c0, c1); return 0;
}
