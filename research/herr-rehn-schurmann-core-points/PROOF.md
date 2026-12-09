# Core-point finiteness modulo all-ones translations characterizes 2-homogeneity for primitive affine permutation groups

## Result

An integral vector is a core point for a permutation group if the only integer points of its orbit hull are its orbit vectors. A primitive affine permutation group has finitely many core points up to translation by integer multiples of the all-ones vector exactly when it is transitive on unordered pairs of distinct points. When the linear part has more than one orbit on lines of the dual translation space, there is an explicit integral ray of core points of coordinate sum one whose orbit simplices have strictly increasing normalized lattice volumes.

## Source and scope

Katrin Herr, Thomas Rehn and Achill Schürmann posed this equivalence for all transitive permutation groups. The affine case includes every finite solvable primitive permutation group. The general nonaffine primitive case remains open. The incidence argument also gives rays for actions on subsets, Grassmannians and Cartesian powers, and for certain primitive graph actions. [Conjecture 21](https://arxiv.org/pdf/1401.3638v2#page=17)

## Proof

Let the group act transitively on a set of coordinates. Take an invariant family of subsets and form its binary incidence matrix $B$. Suppose that the columns are distinct and that the rank is positive and less than the number of columns. Write $W$ for the kernel. The sum of the incidence rows is a positive constant vector, so $W$ lies in the sum-zero space. A rational basis of $W$ shows that its orthogonal projector $P_W$ has rational entries. Choose a positive integer $c$ with $cP_W$ integral. For an integer $m\ge0$, the map $T=I+mcP_W$ commutes with the group and preserves coordinate sum.

The orbit of $Te_a$, for a coordinate vector $e_a$, consists of the $Te_x$. They form a simplex because $T$ is invertible. If an integral point of this simplex is a convex combination of the $Te_x$, its image under $B$ is an integral convex combination of the binary columns $Be_x$. Each row must equal zero or one. Therefore the positive-weight columns agree in every row, and distinctness forces the point to be a vertex. The determinant of $T$ on the sum-zero space is $(1+mc)^{\dim W}$, which gives the normalized volume. The coordinate sum stays one, so different ray points cannot differ by an integer multiple of the all-ones vector.

For the affine action, each line in the dual space gives a space of sum-zero functions constant on the fibers of a form in that line. Different lines give orthogonal spaces, and together they account for the entire rational sum-zero space. If the linear part has several orbits of dual lines, choose one orbit and take all its fibers as the incidence family. Its normals span the dual by irreducibility, so the columns distinguish every pair of points. The omitted lines give a nonzero kernel. If $V$ has size $n$ and the field has size $p$, the projector for the line of a form $\ell$ has entries $(p[\ell(x)=\ell(y)]-1)/n$. Thus the ray direction at $a$ is obtained by summing $p[\ell(x)=\ell(a)]-1$ over the omitted lines. Its growing volumes also give infinitely many normalizer classes.

With a single orbit of dual lines the rational sum-zero representation is irreducible. If the group has several orbits on unordered pairs, the adjacency matrix of a pair orbit gives a proper real eigenspace in the sum-zero space. Neither this eigenspace nor its orthogonal complement there contains a nonzero rational vector. The projection of the sum-zero lattice onto the eigenspace is dense by the Kronecker criterion, and projection is injective on the integer points of coordinate sum one. Minimizing the projected norm among integer points of coordinate sum one inside a fixed ball gives a core point by strict convexity. Arbitrarily small positive projected norms give infinitely many classes. For groups transitive on unordered pairs, finiteness follows from Corollary 10 of Herr, Rehn and Schürmann.

The paper gives the full proofs and the additional applications to subsets, Grassmannians, Cartesian powers and equitable partitions, including a ray for the McLaughlin graph.

## Verification

The result has a written proof with independent AI mathematical review and exact integer and rational cross-checks. The replays check selected examples and a separate enumeration of the nine-coordinate signed-swap simplices. Human specialist review and Lean kernel verification are pending.

## References

- Herr, Rehn and Schürmann, *On Lattice-Free Orbit Polytopes*, Conjecture 21, Corollary 10 and §5.3. [Original paper](https://arxiv.org/pdf/1401.3638v2#page=17)
- Rehn, *Exploring Core Points for Fun and Profit*, §5.4 and Proposition 5.37. [Thesis](https://rosdok.uni-rostock.de/file/rosdok_disshab_0000001151/rosdok_derivate_0000005285/Dissertation_Rehn_2014.pdf#page=81)
- Dixon, *Permutation Representations and Rational Irreducibility*, Theorem 12 and its proof. [Article](https://doi.org/10.1017/S0004972700038508)
- Ladisch and Schürmann, *Equivalence of Lattice Orbit Polytopes*, Conjecture 5.12. [Original paper](https://arxiv.org/pdf/1703.01152#page=20)

## Credits and license

OpenAI Codex (GPT-6, serving variant unspecified) developed, tested, independently reviewed and prepared the result across separate sessions on 9 December 2026. Tomás Correia takes responsibility for the content as published.

License for the text and PDF is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The replay code is [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
