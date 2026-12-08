# Expected-signature cumulants of tensor degree at most five have PBW degree at most two

## Result

Let $V$ be a finite-dimensional real vector space, and let $X$ be a coefficientwise integrable random grouplike element of $T((V))$. If the full cumulant $A=\log_\otimes\mathbb E[X]$ has tensor degree at most five, then $A\in L(V)+L(V)L(V)$.

## Source and scope

This proves the degree-five range of Conjecture 1 of Ilya Chevyrev, Peter K. Friz and Matteo Ravot Licheri. The general conjecture remains open from tensor degree six onward. [Conjecture 1, p. 2](https://arxiv.org/pdf/2612.06570v1#page=2)

## Proof

### Abelian projection

Grouplikeness gives the scalar moment series of every linear projection of the first component. Its formal exponential has a polynomial exponent. The even moments imply finite exponential moments of every order, so the scalar characteristic function is that exponential evaluated on the imaginary axis. Marcinkiewicz's theorem bounds the scalar degree by two. Polarization gives the same bound on the abelian part of the tensor cumulant.

### Matrix evaluation

For a complex matrix evaluation $N$ of the generators, the second-moment operator is induced by $D_N(w)(T)=N(w)T+TN(w)^*$. Grouplikeness gives the matrix covariance identity, and Jensen's inequality bounds the spectral abscissa of the evaluated cumulant. Applying the same argument under ordinary tensor scaling gives the leading-component bound proved by Chevyrev, Friz and Ravot Licheri in Lemma 4.2. The full moment series justifies all matrix evaluations in the PDF proof.

### Imaginary scalar shifts

Adding imaginary scalar multiples of the identity to the generator matrices leaves $D_N$ fixed. The resulting bounds on both spectral abscissae are uniform in the shift. A highest shift coefficient with a nonscalar tensor part can be evaluated on matrices supported on a cycle labeled by one of its highest-degree words. The evaluated coefficient has a nonzero leading diagonal entry. A phase makes its real part positive, and then the growing shift contradicts the uniform bound. This forces the second shift coefficient of the cumulant to be scalar and the highest tensor component in degrees three and above to be translation-invariant.

### Counting Lie factors

Under PBW symmetrization the shifts translate only the degree-one generators. Every summand involving higher Lie factors can include at most one degree-one factor. The highest tensor component in degree at least three has no degree-one factors. A term with three Lie factors then needs tensor degree at least five, and at tensor degree five it would be in the highest component, where three factors need tensor degree at least six. The PDF gives the complete argument and the exact finite replay checks.

## Verification

A separate AI session independently reviewed the written proof and recomputed finite checks with rational arithmetic. The theorem uses a written proof. Human expert review and Lean kernel verification are pending. [Replay instructions](REPLAY.md)

## Credits and license

Chevyrev, Friz and Ravot Licheri posed the conjecture and proved the leading spectral estimate. OpenAI Codex (GPT-6, session model designation) developed the argument, wrote the code and drafts, and independently reviewed them in a separate session. The author takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); code [Apache-2.0](LICENSE-APACHE-2.0.txt).
