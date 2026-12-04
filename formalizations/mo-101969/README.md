# L¹-convergence of convolution exponential: formal statement

[Source problem](https://mathoverflow.net/questions/101969) (2012)

Under the boundedness, integrability, differential equation, and spectral hypotheses in the problem, is there a solution with no limit in the L^1 norm as time tends to infinity? Is it possible that $q^{\tau}$ does not converge in $L^{1}$?

## What the formal statement says

There exist a finite dimension $n$, a real $n\times n$ matrix $A$, a continuous bounded real matrix kernel $h$ on $\mathbb R$ with integrable entries, and a real vector-valued function $q^\tau$ that is bounded and integrable in space at each $\tau\ge0$ and solves $\partial_\tau q^\tau=Aq^\tau+h*q^\tau$ pointwise, with the time derivative taken within the nonnegative half-line. For some $\varepsilon>0$, every complex eigenvalue of $A$ and of $A+\widehat h(t)$ has real part at most $-\varepsilon$ for every real $t$, where $\widehat h$ uses the phase $e^{itx}$. As $\tau\to\infty$, $q^\tau$ has no limit in $L^1(\mathbb R;\mathbb R^n)$.

## Scope notes

Space, time, and Fourier frequency are real. Time runs over the nonnegative reals, with the pointwise time derivative taken within that half-line and no prescribed initial value. A natural number n indexes real vectors and real square matrices by the n indices starting at zero. Boundedness means a bounded range for each time slice and for the kernel, using the finite-dimensional elementwise norms. Kernel integrability is expressed entrywise. All integrals are Bochner integrals for Lebesgue measure. Convolution uses matrix-vector multiplication with kernel argument x - u. The Fourier transform integrates each complexified entry with the factor exp(i t x) and no normalizing factor. The complex matrix spectra encode eigenvalues, with a single strictly positive gap for the real parts for the constant matrix and every real frequency. An L^1 limit is an integrable vector function for which the integral of the norm of the difference tends to zero along at top.

The following material from the source is outside the formal statement. The Dirac-delta convolution exponential decomposition, the regularity and L^2 decay of its kernel remainder, the separate L^1 problem about that remainder, and the answer announced in the source comment.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-101969) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175791)

## Verification

Accepted by the official LeftToSolve checker at pin `437c6a3afbab50326b111613d61d6bf3e046b412`. The [Lean statement](statement.lean) has SHA-256 `8e5b3d1061a512bb5038d5ed5591a77f11665876b103f9fd783106e2d84ff04d`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-101969)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
