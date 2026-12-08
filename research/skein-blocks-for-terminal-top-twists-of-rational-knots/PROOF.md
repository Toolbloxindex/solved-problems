# Both knot-side HOMFLYPT skein blocks for terminal top twists of upward rational tangles

A symmetric quiver can encode all one-row coloured HOMFLYPT polynomials of a knot. Stošić and Wedrich construct quivers for rational knots and links by adding top and right twists to a tangle. Chauhan, Kucharski, Nakamura, Noshchenko, Pichai, Singh and Stošić ask for a quiver that encodes a crossing change and its oriented smoothing simultaneously. In Conjecture 4.1 they prescribe the two diagonal blocks, including the genus, framing and variable shifts. Their §6.1 proves the decomposition for a parallel twist in two-strand torus skeins. Other examples in §6 include selected twist-knot skeins. The rational-tangle existence theorem gives separate quivers for the members of a skein triple. [Stošić and Wedrich, Theorems 4.1–4.2](https://arxiv.org/abs/1711.03333v2) [Chauhan et al., Conjecture 4.1 and §6](https://arxiv.org/abs/2611.07455v2)

**Theorem 1.** Let \(\tau\) be an upward-oriented rational tangle built by the positive top and right twist rules of Stošić and Wedrich, with reduced slope \(r/s\), where \(r\) is even and \(s\) is odd. Write \(T\) for the top twist and \(R\) for the right twist, acting from right to left in a word. The trivial upward tangle \(\tau_{0/1}\) is included. Let \(K_3=\operatorname{Cl}(T^3\tau)\), \(L_2=\operatorname{Cl}(T^2\tau)\), and \(K_1=\operatorname{Cl}(T\tau)\), where \(\operatorname{Cl}\) denotes the north-south closure. The terminal crossing of \(K_3\) and the corresponding changed crossing of \(K_1\) satisfy the two knot-side instances of Conjecture 4.1 in all symmetric colours and every genus \(g\ge0\). In the writhe convention of equations (42)–(45), their blocks and the blocks for their mirror diagrams have the following shifts.

| Ambient knot | Crossing sign | Crossing-change block \((f_1,a_1)\) | Smoothing block \((f_2,a_2)\) |
| --- | --- | --- | --- |
| \(K_3\) | Positive | \((-2,a^{-2})\) | \((-1,a^{-1})\) |
| \(K_1\), drawn as \(\operatorname{Cl}(T^{-1}T^2\tau)\) | Negative | \((2,a^2)\) | \((0,a)\) |
| Mirror of \(K_3\) | Negative | \((2,a^2)\) | \((0,a)\) |
| Mirror of \(K_1\) in the changed diagram | Positive | \((-2,a^{-2})\) | \((-1,a^{-1})\) |

Both smoothing blocks have genus \(g\), since the resolved crossing is a self-crossing in each ambient knot. The matrices have integral symmetric entries and the node variables are unsigned monomials of \(x\)-degree one. With \(n=r+3s\), each reduced genus-zero witness has \(3n\) vertices. The unreduced genus-\(g\) witness has \(3n\,2^{2g+1}\) vertices.

**Corollary 2.** For every \(m\ge2\), the marked top-crossing skein of the upward rational diagram \([2m,2,3]\), with the outermost continued-fraction term first, has the decompositions of Theorem 1. In twist-application order the diagram is \([3,2,2m]\). The ambient knot, smoothing link, and changed knot have slopes \((14m+3)/7\), \((14m-4)/7\), and \((14m-11)/7\), respectively.

The proof starts with the coloured tangle transfer and obtains a smoothing quiver by splitting the vertices of a quiver for \(K_3\). The two extreme selections in that split recover \(K_3\) and a uniformly framed \(K_1\). We then turn each of these blocks into a sequence of redundant pairs and read the other knot witness from the enlarged matrix. Finally, we transpose the colours and apply the normalization and genus factors.

## Quiver operations

Put \(Q=q^2\), write \((z)_v=(z;Q)_v\), \(D_v=(Q)_v\), and use Gaussian coefficients \({u\brack v}={u\brack v}_Q\). A degree-one quiver with matrix \(C\) and vertex monomials \(x\,a^{A_i}q^{t_i}\) has series

\[
 \sum_{\mathbf d\ge0}\frac{(-q)^{\mathbf d^{\mathsf T}C\mathbf d}
 a^{A\cdot\mathbf d}q^{t\cdot\mathbf d}x^{|\mathbf d|}}{\prod_i D_{d_i}}.
\]

Let \(\Phi_f\) act on colour \(j\) by \((-1)^{fj}q^{fj(j-1)}\). In the matrix this adds \(f\) to every entry and multiplies each node variable by \(q^{-f}\).

### Splitting

 Order a set of vertices whose total dimension is \(v\), and write \(d_i=u_i+b_i\) for those vertices. The Gaussian identity

\[
 {v\brack b}=
 \sum_{\sum_i b_i=b} Q^{\sum_{i<t}u_i b_t}\prod_i{d_i\brack b_i}
\]

counts the selected positions in ordered groups of lengths \(d_i\), weighting each configuration by the number of unselected positions before selected ones. It converts a Gaussian factor into a vertex split, since the factors \(D_{d_i}\) cancel. To absorb \((z)_v\), sum over \(b\) using

\[
 (z)_v=\sum_{b=0}^v(-1)^b Q^{\binom b2}{v\brack b}z^b.
\]

If \(z=a^e Q^{\ell(\mathbf d)}\) with \(\ell\) affine-linear and integer-valued, the combined extra exponent of \(q\) is \(2\sum_{i<t}u_i b_t+b(b-1)+2\ell(\mathbf d)b\). This gives an integral symmetric quadratic matrix. Each selected copy has a sign change and an odd change of the diagonal modulo two. Each unselected copy retains the original diagonal parity. Thus splitting an unsigned quiver this way leaves all node monomials unsigned. The substitution \(d_i=u_i+b_i\) preserves total colour. Keeping only unselected copies gives the original matrix. Keeping only selected copies gives the term of the Pochhammer expansion in which \(b=v\). [Stošić and Wedrich, Lemmas 2.3–2.5](https://arxiv.org/pdf/1711.03333v2#page=5)

### Cancelling an ordered block

 Given a block \(U\) with matrix \(C\), its uniformly framed copy \(V=\Phi_1 U\) has matrix \(C+\mathbf{1}\), where \(\mathbf{1}\) has every entry equal to one. Join vertex \(i\) of \(U\) to vertex \(t\) of \(V\) with entry \(C_{it}+\mathbf{1}_{i<t}\). Attach corresponding vertices of \(U,V\) identically to every external vertex. Either block may already be present. Delete the pairs in order of increasing \(i\). At step \(i\), the two vertices have loops \(C_{ii},C_{ii}+1\), mutual entry \(C_{ii}\), equal entries to all surviving vertices, and node variables in ratio \(q^{-1}\). These are the redundant pairs of equation (22). Directly, the pair's contribution at total dimension \(v\) contains \((1)_v\), which vanishes for \(v>0\). The total series is that of the external quiver. [Chauhan et al., equation (22)](https://arxiv.org/pdf/2611.07455v2#page=10)

## A quiver for the smoothing and its two blocks

We first work in the exterior-colour variables of Stošić and Wedrich. Use their rescaled web expansion in the \(UP[j,k]\) basis, multiplying the ordinary web coefficient by \({j\brack k}\). By their Proposition 4.4, \(\tau\) has a Fa-UP presentation, with \(r/2\) active vertices and \(s\) inactive vertices. If their dimensions are \(\mathbf d\), the colour is \(j=|\mathbf d|\) and the weight \(k\) is the sum on the active vertices. Write \(W(\mathbf d)=(-q)^{S\cdot\mathbf d}a^{A\cdot\mathbf d}q^{\mathbf d^{\mathsf T}C\mathbf d}\). Removing the factor \(D_j\), the rescaled coefficient of the weight-\(k\) term is \(W(\mathbf d)D_k/\prod_i D_{d_i}\). [Stošić and Wedrich, Definition 4.3 and Proposition 4.4](https://arxiv.org/pdf/1711.03333v2#page=16)

The ordinary top-twist transfer from weight \(k\) to \(h\) is \((-q)^{h-j}q^{k^2}{h\brack k}\). For two twists, combine the Gaussian coefficients at the intermediate weight \(k+b\), then sum over \(b\). After rescaling, the transfer is

\[
 (-q)^{k+h-2j}q^{2k^2}{j-k\brack h-k}\frac{D_h}{D_k}.
 \tag{1}
\]

Indeed, the sum after factoring out the displayed sign, power and Gaussian coefficient is \((Q^{k+1})_{h-k}=D_h/D_k\). The single-twist closure of a rescaled web of weight \(h\) gives

\[
 (-q)^{h-j}a^{-j}q^{2h^2+j^2}
 \frac{(a^2Q^{1-j-h})_h}{D_h}.
 \tag{2}
\]

The plain closure on the same rescaled web gives \(a^{-j}q^{j^2+h^2}(a^2Q^{1-j-h})_j/D_j\). These formulas are for the framed reduced exterior-coloured polynomials. Write them as \(p_i^\wedge(j)\) after closing \(T^i\tau\). [Stošić and Wedrich, §§2.3.2–2.3.3 and Lemma 4.8](https://arxiv.org/pdf/1711.03333v2#page=17)

For \(p_3^\wedge(j)/D_j\), combine (1) and (2) with the Fa-UP term. Up to \(W(\mathbf d)/\prod_i D_{d_i}\), its contribution at weight \(h\) is

\[
 M_{j,k,h}=(-q)^{k+2h-3j}a^{-j} q^{2k^2+2h^2+j^2}
 {j-k\brack h-k}(a^2Q^{1-j-h})_h.
 \tag{3}
\]

Split the original inactive vertices to absorb the Gaussian coefficient, giving the new active dimension \(h\). Then split the new active vertices to absorb the Pochhammer factor in (3). Call the resulting matrix and node data \(M\). This is the Stošić–Wedrich construction for the three-twist knot using the Fa-UP input. It has \(2(r/2+s)+s=n\) vertices.

For the smoothing, use (1) and the plain closure. The series with coefficient \((-1)^j q^{-j}p_2^\wedge(j)\) is obtained from the contribution (3) by multiplying it by

\[
 (Q^{-h})_h\,(a^2Q^{1-j})_{j-h}.
 \tag{4}
\]

To see this, split the length-\(j\) Pochhammer at length \(h\) and use \((Q^{-h})_h=(-1)^h q^{-h(h+1)}D_h\). The other factors in the ratio of the two closure coefficients are the prescribed \((-1)^j q^{-j}\) and the monomial from (2).

Absorb the first factor of (4) by splitting every active vertex of \(M\), and the second by splitting every inactive vertex. Call the resulting quiver \(B\). The all-unselected block is \(M\). Call the all-selected block \(N\). For this second block the extra weight in (4) is

\[
 (-1)^j a^{2(j-h)} q^{-j^2+j-2h}.
 \tag{5}
\]

We show that the contribution from (3) times (5), summed over \(h\), is \(\Phi_1\) of the corresponding one-twist contribution. Invert the order of the factors in the remaining Pochhammer using

\[
 (a^2 Q^{1-j-h})_h=(-1)^h a^{2h}q^{h-2jh-h^2}(a^{-2}Q^j)_h.
\]

Set \(n_0=j-k\) and \(Z=a^{-2}Q^{j+k}\). After taking out the length-\(k\) factor, the sum in \(h=k+b\) reduces to

\[
 \sum_{b=0}^{n_0}{n_0\brack b}(-1)^b Q^{\binom b2+(1-n_0)b}(Z)_b=Z^{n_0}.
 \tag{6}
\]

For a proof of (6), expand \((Z)_b\) and take the coefficient of \(Z^t\). It is \({n_0\brack t}Q^{t(t-n_0)}(Q^{1-(n_0-t)})_{n_0-t}\). When \(t<n_0\), the last factor vanishes. At \(t=n_0\) the coefficient is one. Multiplying the prefactors and reversing the length-\(k\) Pochhammer now gives

\[
 \sum_{h=k}^j M_{j,k,h}(-1)^j a^{2(j-h)}q^{-j^2+j-2h}
 =(-1)^j q^{j(j-1)}(-q)^{k-j} a^{-j}q^{2k^2+j^2}(a^2Q^{1-j-k})_k .
 \tag{7}
\]

The last four factors are exactly (2) at \(h=k\) after cancelling \(D_k\). Thus \(N\) has series \(\Phi_1(p_1^\wedge(j)/D_j)\) in colour \(j\). The argument is termwise on the original Fa-UP dimensions.

For completeness, the raw quiver \(M\) has unsigned monomials in equation (14) of Chauhan et al. In the Fa-UP presentation the parities \(S_i-C_{ii}\) are one on active vertices and zero on inactive vertices. To track them, start with the trivial upward tangle, whose sole vertex is inactive with parity zero. The six states in the order \(UP_l,UP_k,OP_k,RI_l,RI_k,OP_l\) of Stošić and Wedrich, Lemma 2.6, have respective pairs of active and inactive parities \((1,0),(0,1),(0,1),(0,1),(1,0),(1,0)\). Subtraction of the diagonal changes from the signed linear changes in the six rules of their Proposition 3.5 gives these updates. The contractions in Lemma 4.11 retain the parity of the surviving vertex, since the two inputs in each contraction have the same active or inactive status and the signed linear and loop changes agree modulo two. The other Fa-UP steps are splits with an even power of \(q\) in the Pochhammer start, which preserve the parity of each copy. In (1) the new active copies from inactive nodes gain a parity change of one and all other parities are preserved. In (2) the parity changes by one on the active vertices and by zero on the inactive vertices. Thus all parities are zero after (2). The further splits in (3) and (4) and all integer framing shifts preserve zero parity. [Stošić and Wedrich, Lemma 2.6, Proposition 3.5, Lemmas 4.5–4.7 and 4.11](https://arxiv.org/abs/1711.03333v2)

## Knot witnesses and the prescribed shifts

Place a copy of \(\Phi_{-1}N\) next to \(B\) and pair it with \(N\) by ordered cancellation. Removing those pairs leaves \(M\), the quiver for the three-twist knot. The two diagonal blocks before removal are \(B\) and \(\Phi_{-1}N\). Their series are the exterior-normalized smoothing and the one-twist knot. For the other direction, place \(\Phi_1 M\) next to \(B\) and pair it with \(M\). Removing those pairs leaves \(N\). Apply \(\Phi_{-1}\) to the entire quiver to give the one-twist knot as ambient, with diagonal blocks \(\Phi_{-1}B\) and \(M\).

We convert first to the symmetric conventions for the very same diagrams. The crossing \(T\) on upward strands is the crossing drawn as \(L_+\) in Figure 2 of Chauhan et al. In the Stošić–Wedrich fundamental calculus its two eigenvalues are \(q\) and \(-q^{-1}\), so \(T-T^{-1}=(q-q^{-1})I\). In this exterior convention a positive curl evaluates as \(-a^{-1}\), and the circle evaluates as \((a-a^{-1})/(q-q^{-1})\). Write \(E(D;a,q)\) for this fundamental evaluation. With \(w(D)\) the total writhe and \(l(D)\) the component count, the ordinary unsigned evaluation of Figure 2 is

\[
 \widetilde P(D;a,q)=(-1)^{l(D)+w(D)}E(D;a^{-1},q).
 \tag{8}
\]

The right side has the required circle and curl values and satisfies the same skein relation, since \(l+w\) has the same parity on all three diagrams of an oriented skein triple. Equivalently, on a closed \(b\)-strand braid the sign in (8) is \((-1)^b\), since the braid permutation has sign \((-1)^{b-l}=(-1)^w\). This identity of evaluations therefore applies to linear combinations of cabled braids with Hecke idempotents. For a \(j\)-cable the sign is \((-1)^{jb}\). The exterior idempotent of Stošić and Wedrich goes to the one-row idempotent in the convention of Chauhan et al. Indeed the two one-dimensional Hecke idempotents on \(j\) strands have positive full-twist factors \(q^{j(j-1)}\) and \(q^{-j(j-1)}\), since the generators act by \(q\) and \(-q^{-1}\), respectively. After the change of \(a\) and the sign in (8), the exterior curl factor \((-a^{-1})^j q^{j(j-1)}\) becomes \(a^j q^{j(j-1)}\), the one-row curl. This distinguishes the two for \(j\ge2\), and they coincide for \(j=1\). Restoring the sign of Chauhan et al., equation (7), multiplies by \((-1)^{jw}\), since the sum of blackboard self-writhes differs from total writhe by twice the sum of pairwise linking numbers. Dividing by one coloured unknot now gives

\[
 p^\vee_i(j;a,q)=(-1)^{(l_i-1)j}p^\wedge_i(j;a^{-1},q).
 \tag{9}
\]

In particular the link sign is \((-1)^j\). On the quivers the common operation is simply \(a\mapsto a^{-1}\). It gives the knot coefficients \(p_i^\vee(j)/D_j\), and sends \(B\) to the normalized smoothing with coefficient \(q^{-j}p_2^\vee(j)\). The block \(\Phi_{-1}B\) becomes the smoothing with \(\sigma=-1\). [Stošić and Wedrich, Figure 1, §§2.3.2 and 4.3](https://arxiv.org/abs/1711.03333v2) [Chauhan et al., Figure 2 and equations (7)–(8)](https://arxiv.org/abs/2611.07455v2) [Tubbenhauer, Vaz and Wedrich, §4.1](https://arxiv.org/abs/1504.05069v3)

For the mirror diagrams the framed symmetric polynomials are obtained by \((a,q)\mapsto(a^{-1},q^{-1})\). The framed skein relations and the one-row idempotent are preserved under simultaneous parameter inversion and reversal of the crossings. On every block apply the common transformation

\[
 F_j(a,q)\longmapsto (-1)^j q^{-j(j+1)}F_j(a^{-1},q^{-1}).
\]

On the quiver this sends \(C\) to \(-C+I-\mathbf{1}\) and inverts \(a,q\) in the node variables, since \((q^{-2};q^{-2})_d=(-1)^d q^{-d(d+1)}D_d\). It preserves the knot normalization and takes the smoothing coefficient \(\Phi_\sigma(q^{-j}p_2^\vee(j))\) to \(\Phi_{-1-\sigma}(q^{-j}p_{\overline{L_2}}^\vee(j))\). Thus the mirror of the negative crossing has \(\sigma=0\), and the mirror of the positive crossing has \(\sigma=-1\).

Flipping the marked crossing of \(K_3\) leaves the one-twist closure by cancellation of two opposite twists. Smoothing leaves the two-twist closure. The total writhe changes are \(-2,-1\), respectively. For the reverse crossing in the changed diagram they are \(+2,+1\). The slopes after \(i\) twists are \((r+is)/s\). The closure parity rule gives one component for \(i=1,3\) and two for \(i=2\). In the blackboard framing of equation (45), the crossing-change block has its native framing in both directions. The smoothing has \(\sigma=0\) from \(K_3\) and \(\sigma=-1\) from \(K_1\). Applying the total-writhe normalization of equations (43)–(44), and reversing the writhe changes on the mirror diagrams, gives the displayed shifts of Theorem 1. [Stošić and Wedrich, Lemma 2.6](https://arxiv.org/abs/1711.03333v2) [Chauhan et al., equations (42)–(45)](https://arxiv.org/abs/2611.07455v2)

For genus \(g\) in the unreduced convention, all three series acquire the same colour multiplier

\[
 a^{-j}q^{(1-2g)j}(a^2)_j D_j^{2g}.
\]

This follows from the one-unknot reduction factor and the genus factors in equations (11), (35) and (38). Absorb the finite products by repeatedly splitting the full vertex set, and assign both copies of each vertex to its original block. The splitting formula then restricts to the same multiplier on each block and commutes with each framing and node shift. The \(2g+1\) factors of length \(j\) give the claimed vertex count. For Corollary 2, the pre-tangle is \(T^{2m-3}R^2 T^3\tau_{0/1}\), of slope \((14m-18)/7\). It is upward, with even numerator and odd denominator. Adding the three final twists gives the required slopes. [Chauhan et al., equations (11), (35), (38) and §5.2](https://arxiv.org/abs/2611.07455v2)
