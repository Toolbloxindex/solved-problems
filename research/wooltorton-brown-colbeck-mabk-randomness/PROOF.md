# Exact maximum joint Shannon entropy at every nonlocal even-party MABK score

## Result

At every nonlocal score of the Mermin–Ardehali–Belinskii–Klyshko Bell expression, the paper gives the largest possible joint Shannon entropy when an even number of parties all use their first setting. It also gives the greatest score compatible with uniform joint outcomes. The formula below describes both.

## Source and scope

This proves Conjectures 1 and 2 of Lewis Wooltorton, Peter Brown and Roger Colbeck for arbitrary local Hilbert-space dimensions and two binary settings per party. The same envelope is the best achievable device-independent rate over behaviors at the specified score, using the corresponding self-tests. [Wooltorton, Brown and Colbeck, Conjectures 1 and 2 and Lemma 9](https://arxiv.org/abs/2308.07030v3)

## Proof

Let $N\geq2$ be even, $S=2^{(N-1)/2}$ and $\beta=(N-1)\pi/4$. Each party has two binary observables $A^{(k)}_0,A^{(k)}_1$. With $A_x=\bigotimes_k A^{(k)}_{x_k}$ and $|x|=\sum_k x_k$, the normalized Bell operator is

$$
M_N=S^{-1}\sum_{x\in\{0,1\}^N}\cos(\beta-\pi|x|/2)A_x.
$$

Put $K=N+1$, $b=\pi/(4K)$, and take $\epsilon=1$ when $N\equiv2\pmod4$ and $\epsilon=-1$ otherwise. An explicit parametrization of the threshold and the high-score branch is

$$
s=S\bigl(\cos^K t+\epsilon\sin^K t\bigr),\qquad 0\leq t\leq b.
$$

The uniform-output threshold $m_N^*$ is the value at $t=b$. For each score $m_N^*<s\leq S$, the parameter $t$ is unique and the optimal entropy is $N-1+H_{\rm bin}((1+\sin(\pi/4-Kt))/2)$, where $H_{\rm bin}$ is binary Shannon entropy. Up to the threshold the maximum is $N$ bits. The two forms of the high-score formula agree by symmetry of binary entropy, since $N|\phi_s|=\pi/4-Kt$.

### A one-angle norm

For reflections, the operator $M_N-zA_{0^N}$ factors into the output parity reflection $A_{0^N}$ and a symmetric multiaffine polynomial evaluated at the commuting unitaries $A^{(k)}_0 A^{(k)}_1$. The joint spectral theorem bounds its norm by the maximum over unit-modulus arguments. Equatorial qubit reflections realize each tuple of phases. The Grace–Walsh–Szegő coincidence theorem on the closed unit disk, followed by the maximum-modulus principle, allows all phases to be equal. A common local reflection dilation extends the bound to binary positive operator-valued measures in arbitrary dimension.

The full-correlator norm formula is due to Werner and Wolf. Ambainis, Kravchenko, Nahimovs and Rivosh, and later Ambainis and Iraids, gave equal-angle reductions for symmetric XOR games. The new step evaluates the shifted maximum at the real centers that support the desired parity bound. [Werner and Wolf, Eqs. (20)–(23)](https://doi.org/10.1103/PhysRevA.64.032112) · [Ambainis, Kravchenko, Nahimovs and Rivosh, §3, Lemma 1 and Eq. (3)](https://doi.org/10.1007/978-3-642-13562-0_8) · [Ambainis and Iraids, Lemma 1](https://doi.org/10.4230/LIPIcs.TQC.2013.146) · [Borcea and Brändén, Theorem 11](https://doi.org/10.4007/annals.2009.170.465)

### Support and entropy

After normalizing by $S$ and, for two residues modulo eight, reflecting the real axis coordinate, the one-angle curve consists of

$$
f(u)=e^{i(\pi/4+Nu)}(\cos^N u+i\epsilon\sin^N u),
\qquad -\pi/4\leq u\leq\pi/4,
$$

and its complex conjugate. For $0\leq\psi\leq\pi$, the support in direction $\psi$ is $H((\psi-\pi/4)/K)$, where $H(u)=\cos^K u+\epsilon\sin^K u$. Differentiation gives all candidate maxima. Comparing their distances from zero and bounding the two endpoints singles out this branch.

Set $\psi_*=\pi/4+Kt$ and choose the real center
$a=\operatorname{Re} f(t)-\cot(\psi_*)\operatorname{Im} f(t)$.
The shifted support is $H((\psi-\pi/4)/K)-a\cos\psi$. The derivative has the sign of a strictly decreasing function on the part of the interval after $\pi/4$, up to multiplication by $\sin\psi$. It changes from positive to negative at $\psi_*$. The PDF gives the branch comparisons and derivative bounds for all even $N$.

The corresponding operator-norm bound is a supporting line in Bell score and expected output parity. At $t=b$ it bounds the score of any uniform output law. For $0<t<b$ it forces absolute parity expectation at least $\sin(\pi/4-Kt)$ at score $SH(t)$. The limit $t\to0$ gives the bound at the quantum maximum. Each parity class has $2^{N-1}$ strings, so joint entropy is bounded by the entropy of parity plus $N-1$. The strategies of Wooltorton, Brown and Colbeck attain equality by being uniform within each parity class. Their self-tests attain the same curve as an optimal achievable device-independent rate. [Wooltorton, Brown and Colbeck, Eq. (31), Propositions 4 and 8, and Lemma 9](https://arxiv.org/abs/2308.07030v3)

## Verification

The full analytic proof is given in the PDF. An independent Codex session reviewed the proof and repeated numerical checks. Gemini 4 Neon independently reviewed the mathematics and used clean-room exact rational intervals to recheck the elementary bounds. Human expert review and Lean 4 formalization are pending. See the replay archive for the supplied checkers.

## References

- Lewis Wooltorton, Peter Brown and Roger Colbeck, *Expanding bipartite Bell inequalities for maximum multi-partite randomness*, Conjectures 1 and 2, Eqs. (44)–(45) and Lemma 9. [Quantum](https://doi.org/10.22331/q-2025-12-05-1930)
- Lewis Wooltorton, Peter Brown and Roger Colbeck, *Tight analytic bound on the trade-off between device-independent randomness and nonlocality*, Proposition 3 and Appendix B. [Physical Review Letters](https://doi.org/10.1103/PhysRevLett.129.150403)
- Reinhard F. Werner and Michael M. Wolf, *All-multipartite Bell-correlation inequalities for two dichotomic observables per site*, Eqs. (20)–(23). [Physical Review A](https://doi.org/10.1103/PhysRevA.64.032112)
- Julius Borcea and Petter Brändén, *Pólya–Schur master theorems for circular domains and their boundaries*, Theorem 11. [Annals of Mathematics](https://doi.org/10.4007/annals.2009.170.465)
- Andris Ambainis, Dmitry Kravchenko, Nikolajs Nahimovs and Alexander Rivosh, *Nonlocal Quantum XOR Games for Large Number of Players*, §3, Lemma 1 and Eq. (3). [TAMC 2010](https://doi.org/10.1007/978-3-642-13562-0_8)
- Andris Ambainis and Jānis Iraids, *Provable Advantage for Quantum Strategies in Random Symmetric XOR Games*, Lemma 1. [TQC 2013](https://doi.org/10.4230/LIPIcs.TQC.2013.146)

## Credits and license

Wooltorton, Brown and Colbeck posed both conjectures and proved achievability. OpenAI Codex (GPT-6 family) derived and drafted the proof, produced the replay and prepared the publication. Independent reviews were performed by a separate Codex session and by Gemini 4 Neon. The author takes responsibility for the content as published.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Replay code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
