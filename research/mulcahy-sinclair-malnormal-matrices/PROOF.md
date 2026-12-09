# Uniform malnormality of contractions from two independent Haar unitaries

Take two independent Haar-distributed unitary matrices of the same size and form the contraction equal to half the sum of the Hermitian real part of the first and the imaginary unit times the Hermitian imaginary part of the second. With probability tending to one as the size grows, the Hilbert–Schmidt norm of every traceless self-adjoint matrix is at most 50 times the Hilbert–Schmidt norm of its commutator with this contraction, proving Conjecture 1.2 of Mulcahy and Sinclair by coupling ordered eigenvalues and transferring a quantum-expander bound through a scalar Hölder estimate.

## Result

Let $U_n,V_n$ be independent Haar unitaries of size $n$ and set $J_n=(\operatorname{Re}U_n+i\operatorname{Im}V_n)/2$, with Hermitian real and imaginary parts. For each fixed $0<c<(1-\sqrt{3}/2)/(4\sqrt{2})$, with probability tending to one as $n\to\infty$, $\|[J_n,B]\|_2\ge c\|B\|_2$ simultaneously for every traceless self-adjoint $B\in M_n(\mathbb C)$. Here $\|\cdot\|_2$ is the Hilbert–Schmidt norm and $[J_n,B]=J_nB-BJ_n$. In particular $c=1/50$ works.

## Source and scope

Theorem 1 proves Conjecture 1.2 of Garrett Mulcahy and Thomas Sinclair. Conjecture 4.2 on the limiting mean and concentration for the orthogonal experiment remains open in this work. [Conjecture 1.2](https://arxiv.org/pdf/2009.11139v2#page=2) · [Conjecture 4.2](https://arxiv.org/pdf/2009.11139v2#page=12)

## Proof

Write $f(x)=e^{2i\arccos x}$ for $-1\le x\le 1$. For $\alpha=\arccos x$ and $\beta=\arccos y$, put $d=|\alpha-\beta|$. Since $(\alpha+\beta)/2\in[d/2,\pi-d/2]$, we have
$$
|x-y|=2\sin((\alpha+\beta)/2)\sin(d/2)\ge 2\sin^2(d/2),
\qquad
|f(x)-f(y)|^2=4\sin^2 d\le 8|x-y|.
$$
For any Hermitian contraction $H$, diagonalize $H$ and apply the estimate entrywise. Cauchy–Schwarz gives, for every matrix $B$,
$$
\|[f(H),B]\|_2^2
\le 8\sum_{j,k}|h_j-h_k||b_{jk}|^2
\le 8\|[H,B]\|_2\|B\|_2. \tag{1}
$$

We next give the coupling. The empirical eigenvalue measure of a Haar unitary tends weakly in probability to uniform circle measure: the expectation of the squared modulus of its normalized $k$th trace tends to zero for each fixed $k\ne 0$, and trigonometric polynomials are dense in the continuous functions. One may use the exact second moment $\mathbf E|\operatorname{Tr}U^k|^2=\min(|k|,n)$. Consequently the empirical eigenvalue measures of $A_n$ and $C_n$ both tend weakly in probability to the law of $\cos\Theta$ for $\Theta$ uniform on $[0,2\pi]$. Under this law $\arccos(\cos\Theta)$ is uniform on $[0,\pi]$. [Persi Diaconis and Steven N. Evans, *Linear Functionals of Eigenvalues of Random Matrices*, Theorem 2.1(b)](https://doi.org/10.1090/S0002-9947-01-02800-8).

Let $H$ denote either $A_n$ or $C_n$. Its law is invariant under unitary conjugation. We can sample $H=Q\operatorname{diag}(h_j)Q^*$ using the eigenvalues in order of increasing $t_j=2\arccos(h_j)$ and an independent Haar $Q$. Indeed, averaging any matrix-valued orbit over Haar conjugation gives the unique invariant probability on that orbit, even with repeated eigenvalues. Independently sample the ordered angles $s_j\in[0,2\pi)$ of another Haar unitary. Then $W=Q\operatorname{diag}(e^{is_j})Q^*$ is Haar by the same invariant-orbit argument.

Both angle empirical measures tend weakly in probability to uniform interval measure. For the $t_j$ this follows by continuity of $2\arccos$. For the $s_j$ the angle cut has zero mass in the limiting circle law. For either empirical distribution function $F_n$ on $[0,2\pi]$, convergence in probability at a fixed finite grid and monotonicity give $\sup_x|F_n(x)-x/(2\pi)|\to0$ in probability. If this supremum is $\delta$, the $j$th ordered angle lies between $2\pi(j/n-\delta)$ and $2\pi((j-1)/n+\delta)$, by the right and left limits of the empirical distribution function. In particular $\max_j|t_j-s_j|\to0$ in probability. It follows that $\|f(H)-W\|\to0$ in probability in operator norm. Applying this construction independently to the two parts gives independent Haar $W_1,W_2$ on the same space as $f(A_n),f(C_n)$, with the original joint law of $(A_n,C_n)$ preserved. An ordered-eigenvalue coupling also appears in a different setting in §6 of Collins and Male. [Benoît Collins and Camille Male, *The strong asymptotic freeness of Haar and deterministic matrices*, §3, Lemma 3.1 and proof of Theorem 1.4, and §6, Proposition 6.1](https://doi.org/10.24033/asens.2211).

For unitaries $D_1,D_2$, define a self-adjoint operator on Hilbert–Schmidt space by
$$
T_{D_1,D_2}=\tfrac14(\operatorname{Ad}D_1+\operatorname{Ad}D_1^*+\operatorname{Ad}D_2+\operatorname{Ad}D_2^*),
\qquad \operatorname{Ad}D(B)=DBD^*.
$$
For independent Haar $W_1,W_2$, Hastings's Hermitian random quantum-expander theorem with four Kraus operators says that the operator norm of $T_{W_1,W_2}$ on the orthogonal complement of the scalars is at most $\sqrt3/2+\varepsilon$ with probability tending to one for every $\varepsilon>0$. The input matrices are the two independent Haar draws and their adjoints, and the space in the theorem is the full complex Hilbert–Schmidt space. Bordenave and Collins's Theorem 2 also implies this bound, by taking one fundamental and one conjugate factor and the four-term self-adjoint average. [Matthew B. Hastings, *Random Unitaries Give Quantum Expanders*, Hermitian theorem, Eq. (3)](https://arxiv.org/pdf/0706.0556v1#page=2), [Charles Bordenave and Benoît Collins, *Strong asymptotic freeness for independent uniform variables on compact groups associated to non-trivial representations*, Theorem 2](https://arxiv.org/pdf/2012.08759v2).

For unitaries $D,W$, the map $\operatorname{Ad}D-\operatorname{Ad}W$ has Hilbert–Schmidt operator norm at most $2\|D-W\|$ by expanding $DBD^*-WBW^*$. Hence for each $\rho>\sqrt3/2$, with probability tending to one, $T_{f(A_n),f(C_n)}$ has norm at most $\rho$ on traceless matrices. For any traceless $B$ on this event, expanding the squared commutators gives
$$
4(1-\rho)\|B\|_2^2
\le 4\langle B,(I-T_{f(A_n),f(C_n)})B\rangle
=\|[f(A_n),B]\|_2^2+\|[f(C_n),B]\|_2^2. \tag{2}
$$
For $B=B^*$ the two commutators with $A_n,C_n$ are skew-adjoint, so their Hilbert–Schmidt inner product is real. Therefore
$$
\|[A_n,B]\|_2^2+\|[C_n,B]\|_2^2=4\|[J_n,B]\|_2^2.
$$
Using (1), the right-hand side of (2) is at most $16\sqrt2\,\|B\|_2\|[J_n,B]\|_2$. Choose $\rho>\sqrt3/2$ close enough that $(1-\rho)/(4\sqrt2)>c$. The inequalities hold simultaneously for every traceless self-adjoint $B$ on the same event. Finally $\sqrt3<7/4$ and $\sqrt2<3/2$ show that the displayed threshold is greater than $1/48$, so $1/50$ works. This gives $\gamma'=50$ in the conjecture. $\square$

## Verification

Written analytic proof with independent AI mathematical review. Human expert review and Lean formalization remain pending. The proof uses exact inequalities and the cited analytic results. The separate [numerical replay](REPLAY.md) checks the finite-matrix identities and sample calculations.

## References

- [Mulcahy and Sinclair, Malnormal matrices, Theorem 1.1 and Conjecture 1.2](https://arxiv.org/pdf/2009.11139v2#page=2)
- [Hastings, Random Unitaries Give Quantum Expanders, Hermitian theorem and equation (3)](https://arxiv.org/pdf/0706.0556v1#page=2)
- [Diaconis and Evans, Linear Functionals of Eigenvalues of Random Matrices, Theorem 2.1(b)](https://statistics.berkeley.edu/sites/default/files/tech-reports/577.pdf#page=3)
- [Collins and Male, Strong asymptotic freeness of Haar and deterministic matrices, Lemma 3.1 and Proposition 6.1](https://numdam.org/item/10.24033/asens.2211.pdf)
- [Bordenave and Collins, Strong asymptotic freeness on compact groups, Theorem 2](https://arxiv.org/pdf/2012.08759v2#page=6)
- [Kesten, Symmetric random walks on groups, Theorem 3](https://doi.org/10.1090/S0002-9947-1959-0109367-6)

## Credits and license

Garrett Mulcahy and Thomas Sinclair posed the conjecture. OpenAI Codex (GPT-6, session identification) developed and wrote the proof, implemented the numerical checks and prepared the release. Independent AI reviewers checked the proof and replayed selected computations, with additional checks using Google Gemini and Anthropic Claude Opus 5.5. The author takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
