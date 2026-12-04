# Two nonisomorphic pure, face-connected, simply connected three-dimensional simplicial complexes on eight vertices with identical unweighted Hodge–Laplacian spectra in every degree

## Source and exact scope

The 2025 MathOverflow problem asks for two nonisomorphic simply connected triangulations, built by gluing tetrahedra along triangles, whose full Hodge–Laplacian spectra agree. It rules out multiple connections between pairs of tetrahedra and also asks to avoid configurations such as shared vertices between distant tetrahedra. [MathOverflow problem](https://mathoverflow.net/questions/498158)

The formal statement comes from the upstream repository at commit `bae13e702bc14de9952c312ffa14ae91d061e711` (statement credited to @romechenko). The catalogue credits Kregnach for the source problem.

The construction gives two eight-vertex complexes in which every face lies in a tetrahedron, any two tetrahedra are joined by a chain across shared triangles, and each realization is simply connected. No relabelling of the vertices makes the complexes coincide, yet in each degree their unweighted Hodge–Laplacians have the same eigenvalues with the same multiplicities.

This is a supporting result for the problem. In each complex all tetrahedra contain the edge $\{6,7\}$. For example, the tetrahedra on $\{1,4,6,7\}$ and $\{2,3,6,7\}$ meet only in this edge. The existence question under the source’s informal restriction on shared vertices is left open by this construction.

Use the vertex set $V=\{0,1,\ldots,7\}$. A complex here is a family of subsets of $V$ closed under taking subsets. It is pure of dimension three if it has a four-vertex face and every face lies in a four-vertex face. It is face-connected if any two tetrahedra are linked by a chain of tetrahedra in which consecutive members share a triangle. The realization consists of the vectors in $\mathbb R^V$ with nonnegative coordinates summing to one whose support is a face. An isomorphism is a permutation of $V$ that carries the face family of one complex onto that of the other.

Write $ij$ for the edge $\{i,j\}$ and set

$$
E_A=\{02,03,04,05,14,15,23\},\qquad
E_B=\{02,04,05,12,14,15,23\}.
$$

For $e$ in either list put $T_e=e\cup\{6,7\}$. Let $A$ and $B$ be the families of all subsets of the $T_e$ for $e$ in $E_A$ and $E_B$, respectively. These are joins of the two graphs with the edge $\{6,7\}$.

For a complex $X$, orient each nonempty face by listing its vertices in increasing order. Let $D_k(X)$ be the integer boundary matrix with rows indexed by $k$-faces and columns by $(k+1)$-faces. For a column face $t=\{v_0<\cdots<v_{k+1}\}$, its entry at row $s$ is $(-1)^j$ if $s=t\setminus\{v_j\}$ and zero otherwise. The unweighted Hodge–Laplacian is

$$
L_0(X)=D_0(X)D_0(X)^{\mathsf T},\qquad
L_k(X)=D_{k-1}(X)^{\mathsf T}D_{k-1}(X)+D_k(X)D_k(X)^{\mathsf T}\quad(k\ge 1).
$$

The degree-zero formula uses the ordinary, unaugmented boundary convention. The full operator is the direct sum over degrees.

**Theorem.** The complexes $A$ and $B$ on the eight vertices of $V$ are both pure of dimension three and face-connected, and both realizations are simply connected. There is no permutation $\pi$ of $V$ such that $s\in A$ if and only if $\pi(s)\in B$ for every $s\subseteq V$. For every nonnegative integer $k$,

$$
\det(xI-L_k(A))=\det(xI-L_k(B))\qquad\text{in }\mathbb Z[x].
$$

In particular, their full Hodge–Laplacians have the same spectrum with multiplicities.

## Proof

### Purity, connectivity and simple connectivity

For each of the two edge lists, Lean machine-checked that $02$ belongs to the list and that every listed edge $e$ gives $|T_e|=4$. Thus $T_{02}$ is a tetrahedron in both complexes. Every face lies in some $T_e$ by construction, and a face of size four contained in $T_e$ must equal it. This proves purity and identifies every tetrahedron.

For distinct edges $e,f$ in one list, $T_e\cap T_f=\{6,7\}\cup(e\cap f)$. The tetrahedra therefore share a triangle exactly when the two graph edges have a common endpoint. The table gives paths from $T_{02}$ to all tetrahedra. Each path is written as the sequence of graph edges indexing its tetrahedra.

| Complex | Paths from the tetrahedron indexed by $02$ |
| --- | --- |
| $A$ | $02$ alone. One step to $03,04,05,23$. Two steps along $02,04,14$ and $02,05,15$. |
| $B$ | $02$ alone. One step to $04,05,12,23$. Two steps along $02,12,14$ and $02,12,15$. |

Lean machine-checked every consecutive pair in these paths for membership of both faces in the indicated complex, size four for each face, and intersection size three. Every test succeeded. Reversing the path from $T_{02}$ to the first tetrahedron and appending the path to the second gives the required chain.

Let $p$ have coordinate $1$ at vertex $6$ and zero elsewhere. It lies in both realizations since its support is contained in $T_{02}$. For any point $y$ in either realization, choose a tetrahedron $T_e$ containing its support. For $0\le u\le 1$, the point $(1-u)p+uy$ has nonnegative coordinates summing to one and vanishes outside $T_e$, since both $p$ and $y$ vanish there. So the realization is star-convex about $p$. The imported topological results say that a nonempty star-convex subset is contractible and that a contractible space is simply connected. Here the displayed segments give the continuous contraction to $p$, and $p$ supplies nonemptiness.

### Nonisomorphism

Any isomorphism of the complexes restricts to an isomorphism of their graphs of vertices and two-element faces. In particular, it sends the neighbor set of each vertex bijectively to the neighbor set of its image. In each graph the two-element faces are the listed graph edges, all pairs consisting of one vertex in $\{0,\ldots,5\}$ and one in $\{6,7\}$, and the pair $\{6,7\}$. Each vertex from $0$ to $5$ occurs in both edge lists, so all these pairs occur. In $A$, vertex $0$ has neighbors $2,3,4,5,6,7$. In $B$, the degrees at the vertices $0,1,\ldots,7$ are $5,5,5,3,4,4,7,7$. Lean machine-checked that vertex $0$ of $A$ has six neighbors and that, for every vertex of $B$, the count is different from six. The count in each test ranges over $w\in V$ with $w\ne v$ and $\{v,w\}$ a face, where $v$ is the tested vertex. Therefore there can be no isomorphism.

### Equality of the Hodge spectra

For each complex, list the faces in each degree in lexicographic order on increasing vertex lists. For degrees $0,1,2,3,4$, the numbers of entries are $8,20,20,7,0$. The checked lists are the explicit tables in `Hodge498158.faceList`. For each of the two complexes and every $k\in\{0,1,2,3,4\}$, Lean machine-checked that the list contains no duplicates and that its set of entries equals the union, over all seven listed edges $e$, of the subsets of $T_e$ of size $k+1$. Every test succeeded. Membership in this union is exactly the defining condition for a $k$-face, so list positions give a bijection with the faces in each of these degrees.

For $k\in\{0,1,2,3\}$ let $M_{A,k}$ and $M_{B,k}$ be the Laplacian matrices in those face orders. The indexed boundary entries use the same deletion signs as the original matrices. Replacing the intermediate face indices in a matrix product by their list positions leaves the sum defining each entry unchanged, because the face lists are bijective. This applies also to the upward term in degree three, where the list of degree-four faces is empty. Thus the Laplacians in the new indices are exactly the ones computed from the listed faces. A simultaneous reindexing of rows and columns preserves the characteristic polynomial, since it is conjugation by a permutation matrix. These are the matrix reindexing facts used in Lean.

The integer matrices $a_k,b_k,P_k,Q_k$ in the following tests are given by the literal row tables `a0` through `a3`, `b0` through `b3`, `p0` through `p3`, and `q0` through `q3` in the checked proof, respectively. Their sizes $n_k$ and the scalars $d_k$ are

| $k$ | $n_k$ | $d_k$ |
| --- | --- | --- |
| $0$ | $8$ | $4$ |
| $1$ | $20$ | $3600$ |
| $2$ | $20$ | $3600$ |
| $3$ | $7$ | $3600$ |

In each degree, Lean machine-checked the following four tests at every pair of row and column indices $0\le i,j<n_k$.

$$
\begin{aligned}
(M_{A,k})_{ij}&=(a_k)_{ij},\\
(M_{B,k})_{ij}&=(b_k)_{ij},\\
\sum_{r=0}^{n_k-1}(a_k)_{ir}(P_k)_{rj}
 &=\sum_{r=0}^{n_k-1}(P_k)_{ir}(b_k)_{rj},\\
\sum_{r=0}^{n_k-1}(P_k)_{ir}(Q_k)_{rj}
 &=d_k\delta_{ij}.
\end{aligned}
$$

Here $\delta_{ij}$ is one for equal indices and zero otherwise. The first two tests compute the Laplacian entries from the signed boundary matrices and their transposes. All four tests succeeded in each degree, and integer normalization also machine-checked that each $d_k$ is nonzero. Hence $a_kP_k=P_kb_k$ and $P_kQ_k=d_k I$.

Fix one of these degrees and write $a,b,P,Q,d,n$ for the corresponding data. By multiplicativity of determinant, $\det P\det Q=d^n\ne 0$, so $\det P\ne 0$. Regard the integer matrices as matrices over $\mathbb Z[x]$ via the inclusion of constants. The scalar matrix $xI$ commutes with $P$, so the intertwining identity gives

$$
(xI-a)P=P(xI-b).
$$

The determinant of $P$ in $\mathbb Z[x]$ is the constant polynomial with value $\det P$ because determinants commute with the inclusion of constants. Taking determinants in the last identity and cancelling this nonzero polynomial in the integral domain $\mathbb Z[x]$ gives $\det(xI-a)=\det(xI-b)$. Together with the reindexing, this proves the required equality in degrees $0$ through $3$.

If $k\ge 4$, a $k$-face would have at least five vertices and would have to lie in a four-vertex set. Both matrices then have empty index sets, and the determinant of an empty matrix is one. This proves the claimed equality for every degree. Over $\mathbb R$ the Laplacians are symmetric, and their characteristic polynomials record the eigenvalues with multiplicity. For the direct sum the characteristic polynomial is the product over the four nonempty degrees, so the full spectra agree as well.

## Lean statements

- `OMA.S_mo_498158.edgesA`, `OMA.S_mo_498158.edgesB`, and `OMA.S_mo_498158.joinEdge` specify the two edge lists and the complex obtained by adjoining vertices $6$ and $7$ to each edge and taking all subsets. `OMA.S_mo_498158.boundary` and `OMA.S_mo_498158.laplacian` specify the signed boundary matrices and the degreewise Laplacians.
- `Hodge498158.pure`, `Hodge498158.connected`, and `Hodge498158.simplyConnected` establish purity, face connectivity, and simple connectivity for either complex. `Hodge498158.not_iso` rules out an isomorphism between them.
- `Hodge498158.faceList_data` certifies the face lists through degree four. `Hodge498158.indexedLap` and `Hodge498158.lap_charpoly` identify the reindexed matrices and preserve their characteristic polynomials. `Hodge498158.charpoly_of_scaled_inverse` proves characteristic polynomial equality from the two certificate identities and the nonzero scalar.
- `Hodge498158.spectra0`, `Hodge498158.spectra1`, `Hodge498158.spectra2`, and `Hodge498158.spectra3` establish the four finite-degree equalities. `Hodge498158.lap_charpoly_empty` gives characteristic polynomial one in higher degrees, and `Hodge498158.spectra` gives equality in every degree.
- `OMA.S_mo_498158.main` states the combined result for $A$ and $B$. `OMA.solution` proves that statement.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
