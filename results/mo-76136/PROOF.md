# The unnormalized Fourier integral of $e^{-t^2}$ equals $\sqrt{\pi}\,e^{-\omega^2/4}$

## Source and exact scope

The source problem asks for usable conditions on a function $f$ that yield refined bounds on the decay of its Fourier transform at large frequencies, including decay faster than $e^{-a\omega^2}$ for some $a>0$. Its convention is $\widehat f(\omega)=\frac{1}{2\pi}\int_{\mathbb R}e^{i\omega t}f(t)\,dt$. The catalogue credits eoe for the source problem. [“proving fast decrease of Fourier transforms”](https://mathoverflow.net/questions/76136)

Statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6).

For the fixed Gaussian $t\mapsto e^{-t^2}$, the unnormalized Fourier integral peaks at $\sqrt{\pi}$ at frequency zero and decreases as a Gaussian in the magnitude of the frequency. The identity applies to every real frequency without additional hypotheses and gives a supporting result for the problem's search for decay criteria.

With the source normalization, this Gaussian has transform $\frac{1}{2\sqrt{\pi}}e^{-\omega^2/4}$. For every $0<a<1/4$, its ratio to $e^{-a\omega^2}$ is $\frac{1}{2\sqrt{\pi}}e^{-(1/4-a)\omega^2}$, which tends to zero as $|\omega|\to\infty$.

**Theorem.** For every $\omega\in\mathbb R$, the equality

$$
\int_{\mathbb R}e^{i\omega t}e^{-t^2}\,dt
=\sqrt{\pi}\,e^{-\omega^2/4}
$$

holds in $\mathbb C$.

## Proof

Mathlib's Gaussian Fourier integral formula `fourierIntegral_gaussian` holds for every complex parameter $b$ with $\operatorname{Re} b>0$ and every complex frequency $w$.

$$
\int_{\mathbb R}e^{iwt}e^{-bt^2}\,dt
=\left(\frac{\pi}{b}\right)^{1/2}
  \exp\!\left(-\frac{w^2}{4b}\right).
$$

Fix a real frequency $\omega$. The Lean proof applies the formula with $b=1$ and $w$ equal to $\omega$ viewed in $\mathbb C$. The tactic `norm_num` proves the closed inequality $0<\operatorname{Re}(1)$ over $\mathbb R$ by reducing it to $0<1$. Substituting these parameters gives the Lean identity. Its principal complex power $(\pi/1)^{1/2}$ is the positive real square root of $\pi$, and the exponent simplifies to $-\omega^2/4$.

## Lean statements

- `OMA.S_mo_76136.main` states the unnormalized Gaussian integral identity for every real frequency. [Lean statement](statement.lean)
- `OMA.solution` proves that identity by applying `fourierIntegral_gaussian`. [Lean proof](proof.lean)
