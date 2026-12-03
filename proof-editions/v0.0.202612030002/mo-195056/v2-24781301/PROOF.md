# A counterexample to division by a singular one-cochain

## Source and exact scope

Ali Taghavi asked whether, on a path-connected Hausdorff space, a real singular $n$-cochain $\beta$ satisfying $\alpha\smile\beta=0$ must be a left cup multiple of a given real singular one-cochain $\alpha$. The checked counterexample is to the formulation that quantifies over all cochains and all $n\ge1$. [MathOverflow 195056 (2015)](https://mathoverflow.net/questions/195056).

Write $C^d(X;\mathbb R)$ for real-valued functions on all continuous maps $\Delta^d\to X$, including degenerate simplices. With $\alpha\in C^1(X;\mathbb R)$ and $\eta\in C^d(X;\mathbb R)$, the cup product on a simplex $\sigma$ is
$$
(\alpha\smile\eta)(\sigma)
=\alpha(\sigma|_{[0,1]})\,\eta(\sigma|_{[1,\ldots,d+1]}).
$$

**Counterexample.** There exist a path-connected Hausdorff space $X$, an integer $n\ge1$, and cochains $\alpha\in C^1(X;\mathbb R)$ and $\beta\in C^n(X;\mathbb R)$ such that $\alpha\smile\beta=0$ and $\beta\ne\alpha\smile\gamma$ for every $\gamma\in C^{n-1}(X;\mathbb R)$.

## Proof

Take $X=\{*\}$, which is Hausdorff and path connected, and $n=1$. Set $\alpha(\sigma)=0$ and $\beta(\sigma)=1$ on every singular one-simplex. For each singular two-simplex $\tau$, the two factors in $(\alpha\smile\beta)(\tau)$ are $0$ and $1$, so $\alpha\smile\beta=0$.

For any zero-cochain $\gamma$, the constant map $\sigma:\Delta^1\to\{*\}$ is a singular one-simplex. Its value under $\beta$ is $1$. Its value under $\alpha\smile\gamma$ is $0\cdot\gamma(\sigma|_{[1]})=0$. Hence these cochains differ.

## Lean statements

`OMA.S_mo_195056.main` states the universal division claim with $n=k+1$. `OMA.disproof` negates it using the one-point space and the two cochains above. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-195056/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-195056/proof.lean).
