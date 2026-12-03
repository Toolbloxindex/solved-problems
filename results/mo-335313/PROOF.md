# Time integration preserves predictability under a uniform bound on the expected norm

Let $X$ be a predictable process taking values in a separable real Banach space on a finite interval $[0,T]$, with $\sup_{0\le t\le T}\mathbb{E}[\|X(t)\|]<\infty$. There is a predictable process $Y$ such that, for each fixed $t\in[0,T]$, the pathwise Bochner integral $\int_0^t X(s)\,ds$ exists almost surely and equals $Y(t)$ almost surely.

The official LeftToSolve checker accepted the [formal statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030005/results/mo-335313/statement.lean) and [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030005/results/mo-335313/proof.lean) at revision `a3cea8972f84085790ed73999643eb4d5a060e7a`. Found with AI assistance and verified in Lean 4.

[Source problem](https://mathoverflow.net/questions/335313).
