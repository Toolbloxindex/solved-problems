# The quotient curl norm on three-dimensional space is complete

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/386287) (2021).

**Theorem.** Let $V$ be the space of real locally square-integrable vector fields on $\mathbb R^3$ whose distributional curl is in $L^2$, modulo gradients of real $H^1_{\mathrm{loc}}$ potentials. With zero, addition and real scalar multiplication induced by the vector fields, the norm $\|[u]\|=\|\operatorname{curl}u\|_2$ makes $V$ a Banach space.

## Proof

The curl of a gradient is zero, and a locally square-integrable curl-free field on $\mathbb R^3$ is a gradient of an $H^1_{\mathrm{loc}}$ function. For the latter, mollify the field and use the smooth Poincaré lemma on each ball. Normalize the resulting potentials to have mean zero on that ball. The gradients converge in $L^2$ on the ball, so the potentials converge in $H^1$ by the Poincaré inequality. The limiting potentials on nested balls differ by a constant on the overlaps and can be adjusted to agree. Hence the quotient norm is well defined and definite.

Every distributional curl has zero distributional divergence. Conversely, let $F\in L^2(\mathbb R^3;\mathbb R^3)$ have zero distributional divergence. With Fourier convention $e^{-2\pi i x\cdot\xi}$, define

$$
\widehat u(\xi)=\frac{i\,\xi\times\widehat F(\xi)}{2\pi|\xi|^2}\qquad(\xi\ne0).
$$

On $|\xi|\le1$ this is integrable by Cauchy–Schwarz, since $|\xi|^{-1}$ is square-integrable on the three-dimensional unit ball. On $|\xi|>1$ it is square-integrable. The inverse transform therefore gives a locally square-integrable field, the sum of a bounded continuous field and an $L^2$ field. It is real by the conjugate symmetry of the multiplier and of $\widehat F$. The zero distributional divergence implies $\xi\cdot\widehat F(\xi)=0$ almost everywhere, since the product is locally square-integrable. The vector triple product therefore gives $2\pi i\xi\times\widehat u=\widehat F$. This proves $\operatorname{curl}u=F$ in distributions.

Thus curl identifies $V$ isometrically with the divergence-free subspace of $L^2$. The latter is closed because the weak equations against gradients of compactly supported smooth test functions are continuous linear constraints on $L^2$. It follows that $V$ is complete.

## Lean statements

- `OMA.S_mo_386287.main` states completeness for the quotient operations and the curl norm. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-386287/statement.lean).
- `OMA.solution` identifies the quotient with the closed divergence-free subspace. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-386287/proof.lean).
