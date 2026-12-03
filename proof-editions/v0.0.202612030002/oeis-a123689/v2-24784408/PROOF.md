# Minimum square-lattice disk counts for diameters 21 through 40

## Source and exact scope

[OEIS A123689](https://oeis.org/A123689). The disk is closed and its center may be any point of the real plane.

**Theorem.** For each integer diameter $n$ from 21 to 40, the minimum number of points of $\mathbb Z^2$ in a closed disk of diameter $n$ is the corresponding value in the table below.

## Proof

Integer translations preserve the count, so it suffices to take the center in $[0,1]^2$. Reflections across the lines of coordinate $1/2$ and interchange of the coordinates reduce to $0\le x\le y\le1/2$. For centers in the half-unit square, all covered lattice coordinates are between $-\lfloor n/2\rfloor$ and $\lfloor n/2\rfloor+1$. The points covered throughout that square supply a fixed base count. To discard impossible points, the closest distance of an integer $i$ to $[0,1/2]$, multiplied by two, is $d(i)=\max(-2i,2i-1)$. Thus only points $(i,j)$ with $d(i)^2+d(j)^2\le n^2$ can contribute to the remaining count.

### Certifying the lower bounds

Use rectangles whose coordinates are scaled by $D=2048$. The root rectangle is $[0,1024]^2$ in these coordinates. For a rectangle $[l,r]\times[b,t]$, define $M(i;l,r)=\max((Di-l)^2,(Di-r)^2)$. The point $(i,j)$ is covered throughout the rectangle if
$$
4\bigl(M(i;l,r)+M(j;b,t)\bigr)\le (Dn)^2.
$$
This suffices because the squared distance in each coordinate takes its maximum at an endpoint.

The certificate works separately on the sectors $y\le4x$ and $4x\le y$. A lattice point on the origin-centered circle with $i+4j\ge4$ is covered throughout the first sector if $i+j\ge1$, or throughout the second if $j\ge1$. Indeed the first inequalities imply $ix+jy\ge y$ by checking the boundary rays $y=x$ and $y=4x$ for the linear form $ix+jy-y$. For the second sector write $ix+jy=(i+4j)x+j(y-4x)$. Since $x^2+y^2\le2y^2\le y$, expanding the squared distance to $(i,j)$ proves the claimed coverage.

At each rectangle, either discard it if it misses the sector, accept it if the base count plus the number of remaining points certified by either of these tests meets the proposed minimum, or bisect both coordinates and test all four closed children. Each child is checked in its own sector, and the children cover their parent. Lean verifies that the two root certificates accept at depth at most ten for each diameter in the table. The acceptance conditions use only integer arithmetic. This proves the lower bounds for every center in the triangle and hence for all centers.

### Centers attaining the bounds

For each row, Lean also tests the disk at $(u/200,v/200)$ by squaring integer displacements and comparing $4((200i-u)^2+(200j-v)^2)$ with $(200n)^2$. The exact count equals the lower bound. Together these two computations give all twenty minima.

| Diameter $n$ | Minimum | $u$ | $v$ |
|---:|---:|---:|---:|
| 21 | 332 | 98 | 99 |
| 22 | 374 | 0 | 1 |
| 23 | 408 | 45 | 100 |
| 24 | 438 | 0 | 1 |
| 25 | 484 | 50 | 100 |
| 26 | 522 | 0 | 1 |
| 27 | 560 | 99 | 99 |
| 28 | 608 | 0 | 25 |
| 29 | 648 | 99 | 99 |
| 30 | 698 | 0 | 97 |
| 31 | 740 | 99 | 99 |
| 32 | 794 | 0 | 1 |
| 33 | 846 | 25 | 100 |
| 34 | 894 | 0 | 1 |
| 35 | 952 | 99 | 99 |
| 36 | 1006 | 0 | 1 |
| 37 | 1060 | 99 | 100 |
| 38 | 1124 | 0 | 17 |
| 39 | 1184 | 89 | 99 |
| 40 | 1248 | 0 | 73 |

## Lean statements

- `OMA.S_oeis_a123689.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/oeis-a123689/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/oeis-a123689/proof.lean).
