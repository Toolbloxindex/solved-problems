# One-edge closures of trees with consecutive failures of log-concavity

## Source and exact scope

[Levit and Kadrawi, Problem 6.6](https://arxiv.org/abs/2603.17114) (2026). Write $i_k(G)$ for the number of independent sets of size $k$ in a graph $G$. A failure at $k$ means $i_k(G)^2<i_{k-1}(G)i_{k+1}(G)$.

**Theorem.** The three trees specified below each have a one-edge enlargement with a unimodal independent-set sequence. The respective enlargements fail log-concavity at indices $34,36$, at $162,163$, and at $161,162,163$.

## Proof

| Tree | Parameters $(\ell,n,k,m)$ | Vertices | Unimodality split | Checked failures |
|---|---:|---:|---:|---:|
| Bautista–Ramos, TG$(2,5)$ | $(0,5,3,2)$ | 70 | 21 | $34,36$ |
| Bautista–Ramos, Guillén-Galván and Gómez-Salgado, Corollary 4.13 | $(3,4,2,16)$ | 312 | 95 | $162,163$ |
| Same authors, Corollary 4.14 | $(7,5,2,13)$ | 315 | 97 | $161,162,163$ |

Use a root with one exceptional neighbor carrying $\ell$ pendant two-edge arms. Attach $m$ other neighbors to the root. Each of those neighbors has $k$ children, and each child carries $n$ pendant two-edge arms. In one ordinary child’s set of arms, join the middle vertices of two distinct arms. They are nonadjacent in the tree and have the child as their common neighbor. The new edge makes a triangle, and the original tree supplies the unique path between the endpoints, so there is exactly one cycle. [Original TG construction](https://arxiv.org/html/2511.00334v1#S2) · [Pattern construction](https://arxiv.org/html/2603.14204v1#S4.SS4)

Write $E=1+2x$, $F=E^n$, and $S=F+x(1+x)^n$. These count independent sets in the arms of a child with the child excluded, and then with either choice of the child. Selecting the child forbids the middle vertices and leaves the leaf tips free. The edge insertion deletes exactly the independent sets selecting both marked middle vertices. Its local correction is $D=x^2E^{n-2}$, since this forbids their leaf tips and leaves the other $n-2$ arms free. The correction applies to $S$ and $F$ because selecting both middle vertices already excludes the child.

For an ordinary neighbor of the root, its excluded and included contributions are $H=S^k$ and $J=xF^k$. In the marked branch they become $H'=(S-D)S^{k-1}$ and $J'=x(F-D)F^{k-1}$. For the exceptional branch let $B=E^\ell$ and $A=B+x(1+x)^\ell$. Splitting on whether the central root is excluded or included gives
$$
I(x)=A(H+J)^{m-1}(H'+J')+xBH^{m-1}H'.
$$
The second term excludes all neighbors and includes the root itself.

For a graph with $v$ vertices, every coefficient is at most $2^v$. Lean evaluates the rooted counts in an integer base larger than this bound, so its base digits give the coefficients with no carries. For each graph the finite check verifies all adjacent inequalities through the vertex count, using the split in the table, and verifies the strict product inequality at each listed index. Coefficients beyond the vertex count are zero. For example, the last five coefficients of the 315-vertex graph, in ascending degree, are $1021011657404661$, $387842446878$, $149265080$, $136705$, and $129$. The differences $i_{k-1}i_{k+1}-i_k^2$ at $161,162,163$ are $1979623123125064590996$, $30739937593050590$, and $566938295$, respectively.

## Lean statements

- `UnicyclicClosure.problem_6_6` verifies the three explicit one-edge closures and their coefficient inequalities. [Lean file](https://github.com/Toolbloxindex/solved-problems/blob/v1.10.0/results/unicyclic-independence-breaks/ClosureProblem.lean).
