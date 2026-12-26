# Limits of the covering argument

The proof in [PROOF.md](PROOF.md) uses one measure on the container (Lemma 1 there), and so do many of the recent proofs of $`s(k^2-c)=k`$. This file shows for some $`k`$ and $`c`$ that no such measure exists, whatever its form. The result says nothing about $`s(k^2-c)`$ itself. It says that a proof needs another idea.

## 1. Statement

Write $`C_K=(0,K)^2`$. A measure $`\mu\ge0`$ on $`C_K`$ is called a *cover* if $`\mu(Q)\ge1`$ for every closed unit square $`Q\subset C_K`$, in every position and direction. Lemma 1 of PROOF.md: a cover with $`\mu(C_K)\lt N`$ gives $`s(N)\ge K`$. To get $`s(K^2-c)=K`$ in this way one needs a cover with total mass less than $`K^2-c`$.

**Theorem (computer-assisted).** For every pair $`(K,c)`$ in the table, every cover of $`C_K`$ has total mass at least $`K^2-c`$. So no cover proves $`s(K^2-c)=K`$.

| K | c | n = K² − c, a lower bound for the mass of every cover | families | cells checked | what is known about s(n) |
|---|---|---|---|---|---|
| 4 | 4 | 12 | 19,751 | 256,612 | conjectured s(12) = 4; the limit is due to Daniel (section 5) |
| 5 | 5 | 20 | 45,095 | 179,524 | s(20) = 5 was proved with two sets of 22 marks and a case analysis (de Winter) |
| 7 | 6 | 43 | 7,771 | 1,327,858 | s(43) = 7 was proved in Lean with 45 marks and a case analysis (Vachharajani) |
| 9 | 7 | 74 | 26,217 | 2,857,148 | open; the best lower bound is 8.9465 (Karakuş) |
| 10 | 7 | 93 | 53,382 | 4,598,496 | open; the best lower bound is 9.975 (Karakuş) |

A cover for $`K^2-c`$ would also be one for every larger $`n`$, so the table also excludes covers for $`s(K^2-c')=K`$ with $`c'\gt c`$. For $`n=74`$ and $`n=93`$ the value of $`s(n)`$ is open. If it is $`K`$, a proof has to use something that a single measure cannot express: a case analysis, several measures, or an argument that uses more than one square at a time.

The bound does not depend on the container being open. All squares that the proof uses keep a distance of at least $`9\cdot10^{-7}`$ from the walls. So the same bound holds for covers of a container of side $`K-10^{-6}`$, and a sequence of covers for sides $`L\to K`$ does not help either.

## 2. Proof from a weighted packing

A *family* is a direction $`\theta`$, a rectangle $`B\subset\mathbb R^2`$ with sides parallel to the axes, and a weight $`w\ge0`$. It stands for the closed unit squares $`Q_{\theta}(x_0,y_0)`$ with tilt $`\theta`$ whose bounding box has its lower left corner at $`(x_0,y_0)\in B`$, where $`(x_0,y_0)`$ is uniformly distributed on $`B`$. Let

```math
f(p)=\Pr\bigl(p\in Q_\theta(x_0,y_0)\bigr)
```

be the probability that a point $`p`$ is covered. Let $`G`$ be the group of the eight symmetries of $`C_K`$. For families $`1,\dots,N`$ put

```math
C(p)=\sum_{i=1}^{N}\frac{w_i}8\sum_{g\in G}f_i(gp).
```

**Lemma.** Suppose that all squares of all families lie in $`C_K`$ and that $`C(p)\le1`$ for every $`p\in C_K`$. Then every cover $`\mu`$ of $`C_K`$ satisfies $`\mu(C_K)\ge\sum w_i`$.

*Proof.* We may assume that $`\mu`$ is finite. By Tonelli's theorem

```math
\mu(C_K)\ge\int C\,d\mu=\sum_i\frac{w_i}8\sum_{g\in G}\mathbb E\,\mu\bigl(g^{-1}Q_{\theta_i}(x_0,y_0)\bigr)\ge\sum_iw_i ,
```

because every $`g^{-1}Q`$ is again a closed unit square in $`C_K`$ and has measure at least 1. ∎

So it is enough to give, for each pair, families with $`C\le1`$ on $`C_K`$ and $`\sum w_i\ge K^2-c`$. They are in `limits/`. This is the easy half of linear programming duality. Without the averaging over $`B`$ the families are fractional packings of single unit squares. The averaging makes $`C`$ continuous, which the exact check uses.

## 3. The exact check

`limits/verify_packing.c` proves the three conditions with integers only.

**Data.** Each line of a file gives $`a,X,Y,D_X,D_Y,w`$: the tilt has $`\tan(\theta/2)=a/2^{20}`$, so $`\sin\theta`$ and $`\cos\theta`$ are rational; $`B=[X,X+D_X]\times[Y,Y+D_Y]`$ in units of $`2^{-40}`$; the weight has the unit $`2^{-40}`$. The program checks that $`B`$ and the size $`\sin\theta+\cos\theta`$ of the bounding box leave all squares inside $`C_K`$, and that the weights add up to at least $`K^2-c`$.

**Bounds for one family.** Let $`S=Q_\theta(0,0)`$. Then $`f(p)=\lvert S\cap(p-B)\rvert/\lvert B\rvert`$. The sets $`S\cap(p-B)`$ are the sections of a convex set. By the Brunn–Minkowski inequality $`\sqrt f`$ is concave on the convex set where $`f\gt0`$. The tilt is positive, so $`f`$ is continuously differentiable. Its derivative in the direction $`x`$ is the difference of the lengths of the two vertical sides of $`p-B`$ inside $`S`$, divided by $`\lvert B\rvert`$. If $`f(m)\gt0`$ and $`g=\nabla f(m)`$, the tangent of $`\sqrt f`$ at $`m`$ gives

```math
f(p)\le f(m)+g\cdot(p-m)+\frac{\bigl(g\cdot(p-m)\bigr)^2}{4f(m)}\qquad\text{for all }p. \tag{1}
```

For a cell $`Z`$ (a rectangle) we also have $`f(p)\le\min\bigl(1,\lvert S\cap(Z-B)\rvert/\lvert B\rvert\bigr)`$ for all $`p\in Z`$, where $`Z-B`$ is again a rectangle.

**Branch and bound.** By symmetry it is enough to treat $`0\le y\le x\le K/2`$. This triangle is covered with cells of side $`1/8`$. For a cell with centre $`m`$ and half sides $`h,k`$ the program adds, over all $`8N`$ images that can meet the cell, either the bound (1) or the second bound. The linear terms of (1) are added before absolute values are taken. The sum is an upper bound for $`C`$ on the cell. If it is at most 1, the cell is accepted. Otherwise it is cut into two halves. The run succeeds if no cell remains open.

**Rounding.** Lengths inside a family have the unit $`2^{-60}`$. The square $`S`$ is replaced by a quadrilateral $`S'\supset S`$ with integer vertices: every vertex is moved outwards by 32 units along both sides, more than all errors of its coordinates (at most 8 units). When $`S'`$ is clipped to a rectangle, each new vertex is rounded away from the polygon along the clipping line, so areas only grow. For the lower bound of $`f(m)`$ in the denominator of (1) the program subtracts the largest possible growth, one unit times $`D_X+D_Y`$ for each rounded vertex. The derivatives are lengths of chords, each off by less than 2 units; their errors are added to the linear and the quadratic term. All other roundings go up. The program is compiled with options that stop it at the first overflow of a signed addition, multiplication or shift, and it checks every conversion from 128 to 64 bits.

**Runs.** The program accepted every file of the table and left no cell open. The logs are in `limits/`. `limits/test_packing.py` computes $`C`$ at random points with another formula in double precision; half of the points are close to integer lines and walls. For $`K=5,7,9,10`$ and at least 1,000 points each, the largest value was 0.9957. It also damages each of these files in 5 ways (a missing family, a square outside the container, a family without width, two weights that are too large). The program rejected all damaged files.

## 4. How the families were found

The families come from linear programs: maximize the total weight subject to $`C(p)\le1`$ at finitely many points $`p`$. New points are added where $`C`$ is too large and new families where the dual measure is too small, and the program is solved again. At the end all weights are divided by the largest value of $`C`$ that was found. None of this has to be trusted.

## 5. Relation to earlier results

- **The idea.** A fractional packing bounds every cover from below; this is linear programming duality. For unit squares in a square it was used before by Evan Daniel ([s(12) and friends](https://github.com/jlevy/squares/blob/main/packing/resources/web/evand-square-packing-2026-09-26/square-packing/s12/README.md), section "Limits of the method"). He shows in exact rational arithmetic that no weighted cover of $`[0,4]^2`$ has a mass below 12.2688. So covers alone cannot prove $`s(12)=4`$. The line for $`K=4`$ in our table is weaker than his result and serves as a test of the program. We found no published statement of this kind for $`K\ge5`$ (26 December 2026).
- **Moving squares.** The averaging over a small box is similar to the "dual averaging" of Karakuş, who bounds every measure that pierces all unit cubes in a cube of side three ([paper](https://github.com/Hakkush-07/square-packing/blob/main/papers/fractional-piercing-at-side-three.tex)).
- **What the known proofs use instead.** For the pairs in the table where $`s(n)=K`$ is known, the published proofs need more than one measure. The last column names them. The sources are the pages for single $`n`$ of [The Squares Project](https://github.com/jlevy/squares/tree/main/packing/frontier) and the issues [#1132](https://github.com/jlevy/squares/issues/1132), [#1227](https://github.com/jlevy/squares/issues/1227), [#1330](https://github.com/jlevy/squares/issues/1330), [#1333](https://github.com/jlevy/squares/issues/1333) and [#1444](https://github.com/jlevy/squares/issues/1444).
