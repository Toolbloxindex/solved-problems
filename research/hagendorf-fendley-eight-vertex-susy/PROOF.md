# Proof of reflection spectral inclusion

The zero-field eight-vertex transfer matrix and the periodic XYZ Hamiltonian commute when their parameters are matched, as shown by Sutherland [2]. Hagendorf and Fendley [1, §2.4] found by diagonalizing chains through length eleven that, at zero momentum on the supersymmetric line, the reflection-odd spectrum lies inside the reflection-even spectrum for odd chain lengths. They stated this as Conjecture 2. Hagendorf's proof of their separate cohomology conjecture [3, §2.5] and the ground-state and transfer-matrix results of Hagendorf and Liénardy [4, Theorems 1.1 and 2.2] describe the supersymmetry singlets. The reflection conjecture concerns the entire zero-momentum spectrum.

Let \(N\geq 1\) be odd and set
\[
H_N(J)=\sum_{j=1}^N \big(J_x X_j X_{j+1}+J_y Y_jY_{j+1}+J_z Z_j Z_{j+1}\big),
\qquad (X_{N+1},Y_{N+1},Z_{N+1})=(X_1,Y_1,Z_1).
\]
Here \(X,Y,Z\) are the usual Pauli matrices. Let \(U\) move each spin one site forward cyclically, let \(P\) reverse the site order, and let \(S=\prod_j Z_j\). Write \(V_s^p\) for the joint sector \(U=1,\ S=s,\ P=p\), with \(s,p\in\{1,-1\}\). These sectors are defined over \(\mathbb Q\) in the spin-configuration basis. All of them are invariant under \(H_N(J)\).

**Theorem 1.** For every odd \(N\geq 1\) and each \(s\in\{1,-1\}\), the characteristic polynomial of \(H_N(J)|_{V_s^{-1}}\) divides the characteristic polynomial of \(H_N(J)|_{V_s^{+1}}\) in \(\mathbb Q[J_x,J_y,J_z][\lambda]\).

In particular, for \(J_xJ_y+J_xJ_z+J_yJ_z=0\) the odd-reflection spectrum at zero momentum is contained in the even-reflection spectrum with multiplicities. Taking the direct sum of the two spin-parity sectors gives the claim of [1, Conjecture 2]. The factor \(-1/2\) and scalar shift in the Hamiltonian of [1, Eq. (1)] preserve this inclusion.

We construct an intertwiner from the difference between the transfer matrix and its reflected image. We prove injectivity over the vertex-weight function field by factoring a free-fermion specialization into exterior powers. We then descend the characteristic-polynomial divisibility to the coupling ring. The transfer-matrix commutation is due to Sutherland [2]. Free-fermion transfer eigenvalue products were previously obtained by Pearce and Vittorini-Orgeas [5, §§3.2 and 3.3]. We derive the factorization in the spin basis to track the reflection signs. The new step is the injectivity argument and its use to compare the two reflection sectors uniformly.

## 2. The transfer-matrix intertwiner

Let \(a,b,c,d\) be indeterminates. In the ordered basis \(00,01,10,11\), set
\[
R(a,b,c,d)=
\begin{pmatrix}a&0&0&d\\0&b&c&0\\0&c&b&0\\d&0&0&a\end{pmatrix},
\quad
\Phi=\big(2(ab+cd),\,2(ab-cd),\,a^2+b^2-c^2-d^2\big).
\]
With auxiliary site \(0\) define
\[
T=\operatorname{tr}_0(R_{0N}\cdots R_{01}),\qquad A=T-PTP.
\]

Write \(h_{12}\) for the local term of \(H_N(\Phi)\). The following polynomial form of the transfer-matrix commutation gives a direct proof valid at singular weights. Define
\[
D=R\big(2a(b^2-a^2-c^2+d^2),\,2b(b^2-a^2+c^2-d^2),\,4c(b^2-a^2),\,0\big).
\]
Then
\[
[h_{12},R_{01}R_{02}]=R_{01}D_{02}-D_{01}R_{02}.
\tag{1}
\]
On even total spin parity in the basis \(000,011,101,110\) the matrices \(R_{01},R_{02},h_{12}\) are
\[
\begin{pmatrix}a&0&0&d\\0&b&c&0\\0&c&b&0\\d&0&0&a\end{pmatrix},
\quad
\begin{pmatrix}a&0&d&0\\0&b&0&c\\d&0&a&0\\0&c&0&b\end{pmatrix},
\quad
\begin{pmatrix}\delta&4cd&0&0\\4cd&\delta&0&0\\0&0&-\delta&4ab\\0&0&4ab&-\delta\end{pmatrix},
\quad \delta=a^2+b^2-c^2-d^2 .
\]
Substitution of the four entries defining \(D\) in the first two matrices and multiplication gives (1). Simultaneous spin flip commutes with each factor and identifies the odd total spin-parity block with this block.

For \(N\geq 3\), apply (1) with indices swapped to each adjacent ordered pair in \(T\). The commutator with \(h_{j,j+1}\) inserts \(D\) at site \(j\) minus an insertion at \(j+1\). The wraparound pair is adjacent after cycling the auxiliary trace. This cycling is valid since the operator-valued entries of factors on disjoint physical sites commute. Summing over the bonds cancels every insertion, so \([H_N(\Phi),T]=0\). The trace also makes \(T\) commute with \(U\), and \([R_{0j},Z_0 Z_j]=0\) gives \([T,S]=0\). As \(PUP=U^{-1}\) and \(P\) commutes with \(H_N\) and \(S\), the operator \(A\) commutes with \(H_N(\Phi)\), preserves \(U=1\) and \(S=s\), and satisfies \(PAP=-A\). Thus it intertwines the two restrictions of \(H_N(\Phi)\) in the theorem.

## 3. Injectivity from a free-fermion specialization

Work first at \(a=1,\ b=t,\ d=0,\ c^2=1+t^2\), with \(t\) an indeterminate. The matrices are considered over an extension of \(\mathbb C(t)\) containing \(c\). This specialization preserves the number \(m\) of down spins. Identify the \(m\)-spin sector with the \(m\)-th exterior power of the one-particle space by mapping the configuration with down spins at \(j_1<\cdots<j_m\) to \(e_{j_1}\wedge\cdots\wedge e_{j_m}\).

### The transfer eigenvalues

Let \(G^{[j]}\) be the identity on the one-particle space of sites \(0,\ldots,N\) except for the block
\(\left(\begin{smallmatrix}c&t\\t&c\end{smallmatrix}\right)\) on \(j-1,j\). The checked vertex, obtained from \(R\) by exchanging the two output sites, is the exterior action of this block. It has weight \(1\) on the configurations with zero or two particles because \(c^2-t^2=1\), and has the displayed block on the one-particle configurations.

In the product \(R_{0N}\cdots R_{01}\), move the exchanges to the left. The checked vertices act successively on \((0,1),\ldots,(N-1,N)\), and the ordinary right cycle on \(0,\ldots,N\) acts last. Indeed the product of the first \(j-1\) exchanges cycles \(0,\ldots,j-1\), so commuting the \(j\)-th checked vertex past that product carries it from \((0,j)\) to \((j-1,j)\).

Set \(\epsilon=(-1)^m\). Let \(C_\epsilon\) be the one-particle right cycle with the wrap \(e_N\mapsto \epsilon e_0\), and put \(B=C_\epsilon G^{[N]}\cdots G^{[1]}\). For a trace summand with auxiliary input and output equal to \(0\), the exterior action of \(C_\epsilon\) has no wrap sign. If the auxiliary input and output are both \(1\), the wrapping particle passes the \(m\) other particles and contributes the sign \((-1)^m\), cancelled by \(\epsilon\). Thus the ordinary auxiliary trace of the exterior actions of \(B\) gives the spin transfer matrix. In particular, if \(I,J\subseteq\{1,\ldots,N\}\) have size \(m\), then
\[
T_{J,I}=\det B_{J,I}+\det B_{\{0\}\cup J,\{0\}\cup I}.
\]
Write \(B=\left(\begin{smallmatrix}\alpha&r\\ u&E\end{smallmatrix}\right)\) in auxiliary and physical blocks. The sum of the two determinants is the second determinant with its top-left entry increased by \(1\). Taking its Schur complement shows
\[
T|_m=(1+\alpha)\bigwedge\nolimits^m K,\qquad K=E-\frac{ur}{1+\alpha}.
\tag{2}
\]
The following calculation also gives \(\alpha=\epsilon t^N\), so the division in (2) is valid.

To compute \(Kx\) on a physical input \(x=(x_j)_{j=1}^N\), feed the gates an auxiliary input \(v_0\) for which the auxiliary output equals \(-v_0\). At the \(j\)-th gate the physical output is \(y_j=c v_{j-1}+t x_j\), and the auxiliary amplitude passed to the next gate is \(v_j=t v_{j-1}+c x_j\). The auxiliary output is \(\epsilon v_N\), so \(v_0=-\epsilon v_N\). When \(x=0\), the coefficient from \(v_0\) to the auxiliary output is \(\alpha=\epsilon t^N\). The closure equation gives \(v_0=-rx/(1+\alpha)\), as in (2).

Put \(\theta=-\epsilon=(-1)^{m-1}\) and \(\Omega_m=\{z:z^N=\theta\}\). For \(z\in\Omega_m\), set \(x_j=z^{j-1}\) and \(v_{j-1}=c z^{j-1}/(z-t)\). These satisfy the recurrence and the closure. Hence the vector \(x(z)\) is a \(K\)-eigenvector of eigenvalue
\[
t+\frac{c^2}{z-t}=\frac{1+t z}{z-t}.
\]
The vectors \(x(z)\) form a basis by the Vandermonde determinant. Their wedges \(w_L=\bigwedge_{z\in L}x(z)\), with a fixed ordering for each \(m\)-element subset \(L\subseteq\Omega_m\), form a transfer eigenbasis with eigenvalues
\[
\tau_L(t)=(1+\epsilon t^N)\prod_{z\in L}\frac{1+t z}{z-t}.
\tag{3}
\]
The physical shift on the \(m\)-spin sector is the exterior power of the one-particle shift with wrap \(\theta\), since a wrapping occupied site passes \(m-1\) others. Its eigenvalue on \(w_L\) is \(\prod_{z\in L}z^{-1}\). The zero-momentum wedges therefore have \(\prod_{z\in L}z=1\).

### Reflection and rank

Reflection sends \(w_L\) to a nonzero multiple of \(w_{L^{-1}}\), where \(L^{-1}=\{z^{-1}:z\in L\}\). One-particle reversal sends \(x(z)\) to \(z^{N-1}x(z^{-1})\), and conversion from exterior reversal to ordinary spin reversal contributes \((-1)^{m(m-1)/2}\) from reversing the order of the occupied sites. On a zero-momentum wedge the product of the factors \(z^{N-1}\) is \(1\).

If \(L=L^{-1}\), inversion acts on \(L\) by \(\lfloor m/2\rfloor\) transpositions. For odd \(N\), the only possible fixed point of inversion in \(\Omega_m\) is \(\theta\). Thus a set of odd size contains the fixed point, and a set of even size has none. The spin-reflection sign is
\[
(-1)^{m(m-1)/2+\lfloor m/2\rfloor}=+1.
\tag{4}
\]
If \(L\ne L^{-1}\), reflection exchanges two wedge lines. The span has one even and one odd line, and \(A=T-PTP\) sends the odd line to the even line with factor \(\tau_L-\tau_{L^{-1}}\) in the bases \(w_L-Pw_L\) and \(w_L+Pw_L\).

For odd \(N\), \(\Omega_m\) is disjoint from \(-\Omega_m\). After removing the common factor \(1+\epsilon t^N\) in (3), the rational function has a simple pole precisely at each \(t=z\) for \(z\in L\). Its numerator can vanish only at \(-z^{-1}\in-\Omega_m\), so it cancels none of these poles. The pole set determines \(L\). Thus \(\tau_L-\tau_{L^{-1}}\ne 0\) on each two-line span. Together with (4), this proves that \(A\) is injective on the entire reflection-odd, zero-momentum subspace of each \(m\)-spin sector at the specialization. Grouping by \(m\bmod 2\) gives injectivity on \(V_s^{-1}\) for each \(s\).

## 4. Descent to all couplings

In fixed rational bases of \(V_s^{-1}\) and \(V_s^{+1}\), the entries of \(A\) are polynomials in the vertex weights. The injective specialization in Section 3 gives full column rank over \(\mathbb Q(a,b,c,d)\). If the domain is nonzero, a maximal column minor survives the specialization and hence is a nonzero polynomial. By Section 2, the image of \(A\) is invariant under \(H_N(\Phi)\) and its action is isomorphic to that on \(V_s^{-1}\). In a basis extending a basis of the image, the target matrix is block triangular. Its characteristic polynomial is divisible by the source characteristic polynomial over \(\mathbb Q(a,b,c,d)\).

Divide the two characteristic polynomials in \(\mathbb Q[J_x,J_y,J_z][\lambda]\), using the monic odd-sector polynomial as divisor. The remainder specializes by \(J=\Phi\) to zero. The substitution homomorphism is injective. For an arbitrary complex triple \(J\), prescribe \(ab=(J_x+J_y)/4\), \(cd=(J_x-J_y)/4\), \(a^2+b^2=J_z\), and \(c^2+d^2=0\). Each pair can be chosen over \(\mathbb C\), since the squares of its sum and difference are prescribed by its product and sum of squares. This realizes \(\Phi=J\). The remainder therefore vanishes identically in the coupling ring. Specialization now proves divisibility at every complex coupling. For \(N=1\), \(P\) is the identity and the odd sector is zero. This completes the proof.

## References

1. Christian Hagendorf and Paul Fendley, *The Eight-Vertex Model and Lattice Supersymmetry*, J. Stat. Phys. **146** (2012), 1122–1155. Conjecture 2 is on p. 1133. [Journal article](https://link.springer.com/article/10.1007/s10955-012-0430-0)
2. Bill Sutherland, *Two-Dimensional Hydrogen Bonded Crystals without the Ice Rule*, J. Math. Phys. **11** (1970), 3183–3186, §III. [Journal article](https://doi.org/10.1063/1.1665111)
3. Christian Hagendorf, *Spin Chains with Dynamical Lattice Supersymmetry*, J. Stat. Phys. **150** (2013), 609–657, §2.5. [Journal article](https://link.springer.com/article/10.1007/s10955-013-0709-9)
4. Christian Hagendorf and Jean Liénardy, *On the transfer matrix of the supersymmetric eight-vertex model. I. Periodic boundary conditions*, J. Stat. Mech. (2018), 033106. [Article and preprint record](https://arxiv.org/abs/1711.04397)
5. Paul A. Pearce and Alessandra Vittorini-Orgeas, *Yang-Baxter Solution of Dimers as a Free-Fermion Six-Vertex Model* (2017), §§3.2–3.3. [Preprint](https://arxiv.org/abs/1612.09477v2)
