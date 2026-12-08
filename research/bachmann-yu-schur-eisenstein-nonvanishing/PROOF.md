# Schur Eisenstein transition coefficients are nonzero for skew differences of at most four boxes

## 1. Introduction
Henrik Bachmann and Jinbo Yu define an automorphism \(\theta\) of the ring of symmetric functions over \(\mathbb Q\) that relates Schur Eisenstein series to Schur MacMahon series. Write
\[
\theta(s_\lambda)=\sum_{\nu\subseteq\lambda} d_\lambda(\nu)s_\nu.
\]
Conjecture 2.19 asks whether every coefficient in this sum is nonzero in the free symmetric-function ring. Bachmann and Yu prove the diagonal, empty-inner-shape and one-box cases and verify all 25,302 pairs with \(|\lambda|\le 14\) in their 30 July 2026 preprint. [Bachmann and Yu (2026), Theorems 2.7 and 2.13, §2.6, Proposition 2.17](https://arxiv.org/pdf/2607.27702v1)

Let \(D_1,\ldots,D_m\) be the edge-connected components of \(\lambda/\nu\), where boxes are adjacent if they share an edge. Write \(r_j=|D_j|\), \(r=\sum_j r_j\), and let \(f^{D_j}\) count the standard Young tableaux of \(D_j\). Let \(s_2(n)\) be the number of ones in the binary expansion of \(n\), and set \(w=\sum_j s_2(r_j)\).

**Theorem 1.** For every \(\nu\subseteq\lambda\), the rational number \(2^{-w}16^r d_\lambda(\nu)\) has odd denominator in lowest terms, and
\[
2^{-w}16^r d_\lambda(\nu)\equiv\prod_{j=1}^m f^{D_j}\pmod 2.
\tag{1}
\]
In particular, if every \(f^{D_j}\) is odd, then \(d_\lambda(\nu)\ne0\) and \(v_2(d_\lambda(\nu))=w-4r\). This covers horizontal strips, vertical strips, and any mixture of components each of which is a single row or column.

**Theorem 2.** Suppose every component with an even tableau count is either a \(2\times2\) square or a connected three-box shape spanning two rows and two columns. If there are \(b\) square components and \(a\le 1\) such three-box components, then
\[
v_2(d_\lambda(\nu))=w+a+b-4r.
\tag{2}
\]
Consequently \(d_\lambda(\nu)\ne0\) for all \(\nu\subseteq\lambda\) with \(|\lambda|-|\nu|\le4\).

The transition and its factorization are due to Bachmann and Yu. We derive a general congruence and exact valuations for two families from the factorization into a specialization and a substitution. After scaling, every positive-degree contribution of the substitution has larger valuation than the power of two in (1). In the remaining skew Schur value, terms of lowest possible valuation correspond to sums without binary carries. Their parity is the tableau count. For (2) we retain the next term and use the contents of the addable boxes.

## 2. The specialization and its leading residue

Let \(\mathbb Z_{(2)}\) be the rationals with odd denominator. Put \(v_2(0)=+\infty\) and define
\[
C(t)=\sum_{n\ge0}\frac{4^n t^n}{(2n+1)!},\qquad
A(t)=C(t)^{-1},\qquad U(t)=tC(t)^2.
\]
Let \(\phi\) be the specialization determined by \(\phi(h_n)=[t^n]A(t)\) on the complete symmetric functions. For \(n\ge0\), counting multiples of powers of two in a factorial gives \(v_2(n!)=n-s_2(n)\). Hence
\[
v_2([t^n]C(t))=s_2(n),\qquad
v_2([t^{n+1}]U(t))=2n-1+s_2(n+1)\ge2n.
\tag{3}
\]
For the second identity use \(U(t)=(\cosh(4\sqrt t)-1)/8\). The inverse of \(U(t)/t\) has its coefficient of \(t^j\) in \(2^{2j}\mathbb Z_{(2)}\), since \(U(t)/t\) is a series over \(\mathbb Z_{(2)}\) in \(4t\) with constant term one. Since \(A=C(U/t)^{-1}\), a term with \(j>0\) in the product at degree \(n\) has valuation at least \(2j+s_2(n-j)\ge s_2(n)+1\). Here we use \(s_2(n)\le s_2(j)+s_2(n-j)\) and \(s_2(j)\le j\). It follows that
\[
\phi(h_n)\equiv2^{s_2(n)}\pmod {2^{s_2(n)+1}}.
\tag{4}
\]

**Lemma 3.** For any skew diagram \(D\) of size \(n\), one has \(\phi(s_D)\in2^{s_2(n)}\mathbb Z_{(2)}\) and \(2^{-s_2(n)}\phi(s_D)\equiv f^D\pmod 2\).

*Proof.* Write \(s_D\) as a skew Jacobi–Trudi determinant. Each nonzero term is a signed product \(\prod_i h_{k_i}\) with \(k_i\ge0\) and \(\sum_i k_i=n\). Each specialized term has valuation at least \(s_2(n)\). By (4) it contributes one to the normalized residue exactly when \(\sum_i s_2(k_i)=s_2(n)\). This equality says the nonzero binary digits of the \(k_i\) form a partition of the binary digits of \(n\), without repetition. [Macdonald (1995), I (5.4)](https://doi.org/10.1093/oso/9780198534891.001.0001)

Let \(\rho\) be the partition of \(n\) into its distinct binary powers and set \(z_\rho=\prod_{a\in\rho}a\). The identity \(H(t)=\exp(\sum_{j\ge1}p_j t^j/j)\), with \(H(t)=\sum_{n\ge0}h_n t^n\), gives \(h_k=\sum_{\gamma\vdash k}p_\gamma/z_\gamma\), where \(z_\gamma=\prod_j j^{m_j}m_j!\) and \(m_j\) is the multiplicity of \(j\). In \(\prod_i h_{k_i}\), a term contributing to \(p_\rho\) assigns the distinct parts of \(\rho\) to the factors with the prescribed sums \(k_i\). There is one such assignment if the addition has no carry, and none otherwise. Therefore the normalized residue is \(z_\rho[p_\rho]s_D=\langle s_D,p_\rho\rangle\) modulo two, with the Hall inner product. Since \(p_{2^j}\equiv p_1^{2^j}\pmod2\) by the Frobenius identity, \(p_\rho\equiv p_1^n\pmod2\) in the ring of integral symmetric functions. The Hall pairing is integral on this ring because the Schur basis is orthonormal. Finally \(\langle s_D,p_1^n\rangle=f^D\) by the one-box Pieri rule, which counts the chains of partitions from the inner shape to the outer shape. The empty diagram uses the empty product and has tableau count one. [Macdonald (1995), I (2.10), (4.7)–(4.8), (2.14), (5.1) and (5.16)](https://doi.org/10.1093/oso/9780198534891.001.0001) \(\square\)

## 3. Proof of Theorem 1

Let \(\theta_{16}\) be obtained from \(\theta\) by multiplying each homogeneous degree-drop-\(j\) component by \(16^j\). This is conjugation by the two inverse homogeneous dilations and preserves the algebra homomorphism property. In equation (2.32) of Bachmann and Yu, set \(T=4\sqrt t\) and replace each \(h_k\) on the right by \(16^{-k}h_k\). The factor \(v/T\) becomes \(C(t)\) and \(v^2/16\) becomes \(U(t)\), where \(v=2\sinh(T/2)\). This gives \(\theta_{16}(H(t))=A(t)H(U(t))\). Let \(V\) act on symmetric functions by the substitution \(x_i\mapsto U(x_i)\), into the graded completion. Taking the Hall adjoint of the homomorphism \(h_n\mapsto[t^n]H(U(t))\) gives \(V\). Indeed, taking logarithms of the generating series sends \(p_m\) to \(\sum_{j=1}^m(m/j)[t^m]U(t)^j p_j\). The adjoint sends \(p_j\) to \(\sum_i U(x_i)^j\). Because the map on power sums preserves primitiveness, its adjoint is multiplicative. Multiplication by \(A(t)\) in the complete-function series corresponds to the skew coproduct with specialization \(\phi\). Thus
\[
16^r d_\lambda(\nu)=\sum_{\nu\subseteq\eta\subseteq\lambda}
\phi(s_{\lambda/\eta})[s_\eta]V(s_\nu).
\tag{5}
\]
The subshape support for \(V\) is Bachmann and Yu's Lemma 2.14. Also, the term with \(\eta=\nu\) has \([s_\nu]V(s_\nu)=1\), since \(U(t)=t+O(t^2)\). [Bachmann and Yu (2026), (2.32), Lemma 2.14 and (2.38)–(2.40)](https://arxiv.org/pdf/2607.27702v1)

In \(V(s_\nu)\), the part of degree \(|\nu|+h\) has coefficients divisible by \(2^{2h}\) in the monomial basis. This follows from (3) by expanding each monomial of \(s_\nu\). It holds in finitely many variables of any size, and hence for the stable symmetric functions. The change to the Schur basis is integral, so \([s_\eta]V(s_\nu)\in2^{2h}\mathbb Z_{(2)}\) for \(h=|\eta|-|\nu|\). [Macdonald (1995), I (6.4)–(6.5)](https://doi.org/10.1093/oso/9780198534891.001.0001)

For each original component \(D_j\), let \(h_j\) count the boxes it contributes to \(\eta/\nu\). The remaining part of \(D_j\) is itself a possibly empty or disconnected skew diagram. Indeed, each row of \(\lambda/\nu\) is an interval, so a row containing \(D_j\) meets no other component. Restricting the two partitions \(\lambda,\eta\) to the consecutive rows of \(D_j\) gives the remaining diagram. Distinct original components share neither a row nor a column. The skew Schur function of \(\lambda/\eta\) thus factors over these groups by the tableau formula [Macdonald (1995), I (5.12)](https://doi.org/10.1093/oso/9780198534891.001.0001). Lemma 3 implies
\[
v_2\bigl(\phi(s_{\lambda/\eta})[s_\eta]V(s_\nu)\bigr)
\ge 2h+\sum_j s_2(r_j-h_j)\ge w+h.
\tag{6}
\]
The last step uses \(s_2(r_j)\le s_2(r_j-h_j)+h_j\) and \(h=\sum_j h_j\). Modulo \(2^{w+1}\), (5) therefore reduces to \(\phi(s_{\lambda/\nu})=\prod_j\phi(s_{D_j})\). Lemma 3 gives (1). \(\square\)

## 4. Proof of Theorem 2

Write \(A_i=[t^i]A(t)\). Expansion gives
\[
A_1=-2/3,\qquad A_2=14/45,\qquad A_3=-124/945.
\]
The specialized skew Schur value of either orientation of the three-box corner is \(A_1A_2-A_3=-8/105\), by its two-row determinant. It has valuation 3. The value on a square is \(A_2^2-A_1A_3\), of valuation 2. The term with \(\eta=\nu\) in (5) has valuation \(w+a+b\) by the component factorization and Lemma 3.

Allocate the bound \(2h\) in (6) to the components as \(2h_j\). For a changed component with odd tableau count, the same digit-sum estimate gives an increment of at least \(h_j>0\) over its valuation at \(\eta=\nu\). A square with \(h_j=1\) leaves a three-box corner, giving \(2+3>2\). A square with \(h_j\ge2\) gives at least \(4>2\). In a three-box corner with \(h_j\ge2\) the same bound gives at least \(4>3\). For a three-box corner with \(h_j=1\), the two remaining boxes have specialized valuation at least one, so the allocated bound is at least 3. Unchanged components retain their valuations.

Only the terms that add a single box in the three-box component can therefore tie \(w+a+b\). If the component is a translate of \((2,1)\), its unique addable box leaves two disconnected boxes. The two-box specialization is \(A_1^2\), of valuation 2, making the bound strict. For the other orientation, each of its two addable boxes leaves a domino. Every minimal cell of the skew diagram can be added to \(\nu\), since any required predecessor belongs to \(\lambda\) and would otherwise be an edge neighbor in the same component. A domino has specialized value congruent to \(2\pmod4\) by Lemma 3. If an added box has content \(c\), meaning column minus row, its coefficient in \(V(s_\nu)\) is \(c[t^2]U=4c/3\). Thus after factoring the unchanged components, the sum of the two terms is \(8(c_1+c_2)\pmod{16}\). Their contents differ by two, so this sum has valuation at least 4. Equation (2) follows. [Bachmann and Yu (2026), Lemma 2.14](https://arxiv.org/pdf/2607.27702v1)

For \(r\le4\), the only connected components with more than one row and column are a three-box corner, a four-box ribbon, or a square. A four-box ribbon has odd tableau count because its character at cycle type \((4)\) is \(\pm1\) by Murnaghan–Nakayama, and this character has tableau-count parity by the argument in Lemma 3. Components with at most two boxes have one tableau each. The size bound allows at most one three-box corner, so Theorem 2 applies. [Macdonald (1995), I §7, Example 5](https://doi.org/10.1093/oso/9780198534891.001.0001) \(\square\)

## Verification

Written symbolic proof with independent AI review and supplementary exact rational checks. Human specialist review and Lean kernel verification remain outstanding. Bachmann and Yu’s Conjecture 2.19 remains open for inclusions outside the proved families.

See [replay instructions](REPLAY.md) and [paper build instructions](REBUILD.md).

OpenAI Codex (GPT-6, 8 December 2026) developed and wrote the proofs and replay code. A separate OpenAI Codex (GPT-6) session reviewed the proof and wrote and ran an independent exact check. OpenAI Codex prepared the preprint and website summary. The author takes responsibility for the content as published.

