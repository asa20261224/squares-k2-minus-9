# Unit squares in a square: s(k² − 9) = k for every integer k ≥ 32

Let s(n) be the side of the smallest square that contains n unit squares with disjoint interiors, rotation allowed. This repository contains a proof in Lean 4, certificates, and a second checker in exact integer arithmetic for

**s(k² − 9) = k for every integer k ≥ 32.**

So for k ≥ 32 no packing of k² − 9 unit squares beats the k × k grid, and s(n) = k for k² − 9 ≤ n ≤ k². The first case is s(1015) = 32.

This continues the proof for k² − 8 and k ≥ 24 ([repository](https://github.com/asa20261224/squares-k2-minus-8)).

**Status, 26 December 2026.** Computer-assisted, not peer reviewed. The whole theorem is proved in Lean 4 (`lean/`):

```lean
theorem main (k : ℕ) (hk : 32 ≤ k) : IsLeast {L : ℝ | Packs (k ^ 2 - 9) L} k
```

There is no `sorry` and no axiom of our own. Lean's kernel checks the mathematics. The finite computations run as compiled programs (`native_decide`). Their 158 results enter the proof as axioms, so for them the Lean compiler is trusted as well. A separate C program (`exact/`) checks the same certificates with other inequalities, which are proved by hand in [PROOF.md](PROOF.md).

For large k the equality was reported before: Karakuş gives a direct argument for nine squares from k = 4030 on ([results page](https://github.com/Hakkush-07/square-packing/blob/main/results/square-packing.md)). See section 9 of [PROOF.md](PROOF.md).

**Limits of the method.** [LIMIT.md](LIMIT.md) shows, with exact certificates, that for (k, c) = (5,5), (7,6), (9,7), (10,7) no single covering measure, whatever its form, proves s(k² − c) = k. So the open cases n = 74, 93 need another idea.

## Files

| Path | Content |
|---|---|
| `lean/` | the proof in Lean 4; see [lean/README.md](lean/README.md) |
| `PROOF.md` | statement, certificates, hand proofs, bounds used by the C checker, runs, the Lean proof, limits |
| `certificates/cover_c9.txt` | one certificate for every k ≥ 38 (integers, to be divided by 2²⁰) |
| `certificates/cover_k32.txt` | certificate for k = 32 |
| `certificates/cover_k33.txt` | certificate for k = 33 |
| `certificates/cover_k34.txt` | certificate for k = 34 |
| `certificates/cover_k35.txt` | certificate for k = 35 |
| `certificates/cover_k36.txt` | certificate for k = 36 |
| `certificates/cover_k37.txt` | certificate for k = 37 |
| `exact/verify_exact.c` | the C checker for all certificates, integers only |
| `exact/test_exact.py`, `exact/test_exact.c` | tests of the bounds against exact rational values |
| `exact/first_open.c`, `exact/tamper.py` | damaged certificates that the checker must reject; `first_open.c` runs the search of `verify_exact.c` and stops at the first open box |
| `exact/agree.py`, `lean/Agree.lean` | the two checkers on the same damaged certificates |
| `exact/logs/` | output of the runs and tests |
| `LIMIT.md` | pairs (k, c) for which no single measure can prove s(k² − c) = k |
| `limits/` | the weighted packings for it, the checker `verify_packing.c`, its tests and the logs |

## Results

Lean (compiled code):

| Case | Searches | Time of the searches, added up |
|---|---|---|
| k = 32 | 17 | 6.1 h |
| k = 33 | 17 | 6.8 h |
| k = 34 | 18 | 7.3 h |
| k = 35 | 18 | 7.2 h |
| k = 36 | 19 | 8.1 h |
| k = 37 | 19 | 7.5 h |
| every k ≥ 38 | 20 | 9.1 h |
| all | 128 | 52.1 h |

The times are those that Lake printed. Up to six searches ran at the same time on four cores, so a single search on a free core is faster (about 20 minutes).

C program in exact integer arithmetic:

| Certificate | Bounds computed | Boxes accepted | Wall time | Result |
|---|---|---|---|---|
| k = 32 | 2,502,377,950 | 1,138,422,389 | 3,612 s | no open box |
| k = 33 | 2,314,260,669 | 1,051,084,939 | 5,366 s | no open box |
| k = 34 | 2,323,592,213 | 1,056,442,377 | 1,119 s | no open box |
| k = 35 | 2,441,679,478 | 1,110,971,737 | 4,090 s | no open box |
| k = 36 | 2,568,798,849 | 1,170,770,378 | 3,607 s | no open box |
| k = 37 | 2,725,853,014 | 1,242,994,244 | 6,364 s | no open box |
| every k ≥ 38 | 4,025,227,896 | 1,565,014,315 | 2,591 s | no open box |

The times are wall times. Other computations ran on the same machines, so they are only a rough guide.

## Run the checks again

**Lean.** With [elan](https://github.com/leanprover/elan) installed:

```
cd lean
lake exe cache get
lake build
lake env lean Axioms.lean
```

The searches took about 52 hours of computing time in total. They run in parallel on several cores. `Axioms.lean` prints the axioms behind the theorem and fails if there is an unexpected one.

**C.** You need gcc with OpenMP on a 64-bit machine. The option `-fsanitize-undefined-trap-on-error` stops the program at the first overflow, so do not leave it out.

```
cd exact
FLAGS="-O3 -march=native -fopenmp -fsanitize=signed-integer-overflow,shift -fsanitize-undefined-trap-on-error"
gcc $FLAGS verify_exact.c -o verify_exact
for f in ../certificates/cover_*.txt; do ./verify_exact $f; done
```

A run has succeeded if its last line begins with `PROVED`.

Tests against exact rational values (certificate, number of boxes, seed) and damaged certificates:

```
gcc -O2 -march=native -fopenmp -shared -fPIC test_exact.c -o test_exact.so
python3 test_exact.py ../certificates/cover_c9.txt 5000 1
gcc $FLAGS first_open.c -o first_open
python3 tamper.py ../certificates/cover_c9.txt ../certificates/cover_k32.txt
```

The C program and the Lean checker on the same damaged certificates:

```
(cd ../lean && lake build agree)
python3 agree.py ../certificates/cover_c9.txt ../certificates/cover_k32.txt
```

## Credit

- Credit name: asa.jp
- The idea of one measure that has period 1 away from the walls and therefore serves all large k at once is that of [T-443](https://squaremath.org/result/t-443.html) (Vachharajani, after Karakuş and chelokot), which settled k² − 7 for every k ≥ 22. The measures here are of the same kind. They were computed from scratch, by linear and quadratic programming.
- The Lean proof uses Mathlib. It uses no file of the earlier Lean proofs on square packing by other authors.
- The state of the problem was taken from [The Squares Project](https://squaremath.org/) and from the results page of Karakuş.

## Licence

MIT, see `LICENSE`.

## AI assistance

Claude (Anthropic, model Claude Opus 5.6) proposed the plan, found the measures, wrote the proofs, the programs and the text of this repository, and ran the checks. It worked autonomously at the request of the owner of this repository, who approved the plan. No human has checked the proofs or the programs line by line.

## SHA-256

The sums of all files are in `SHA256SUMS`. Check them with `sha256sum -c SHA256SUMS`.
