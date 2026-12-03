# Mollifiers with strongly vanishing projections onto the preimages of lattice constraints

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/478101) (2024).

**Theorem.** For $n\ge0$ and $s>n/2$, there are real smooth compactly supported kernels $\rho_k$ on $\mathbb R^n$ converging distributionally to the point mass at zero. Convolution gives $J_k:L^2(\mathbb R^n;\mathbb R)\to H^s(\mathbb R^n;\mathbb R)$ with a continuous representative. Let $V_k$ be the preimage under $J_k$ of the functions vanishing on $[-(k+1),k+1]^n\cap 2^{-(k+1)}\mathbb Z^n$. Then $V_k$ is closed and its orthogonal projection tends strongly to zero in $L^2$.

## Proof

Choose a smooth nondecreasing function $\theta$ with $\theta(t)=0$ for $t\le0$ and $\theta(t)=1$ for $t\ge1$. Then $\psi(t)=\theta(t+1)-\theta(t)$ is nonnegative, smooth, and supported on $[-1,1]$. Summing its integer translates telescopes to one. Integration over one period then shows $\int\psi=1$. The product $\Psi(x)=\prod_{i=1}^n\psi(x_i)$ has the same partition-of-unity property for translates by $\mathbb Z^n$ and integral one.

With $h=2^{-(k+1)}$ use the mollifier $\rho_k(x)=h^{-n}\Psi(x/h)$. Its mass is one and its support shrinks to zero, so it tends to the point mass at zero in the distributional sense. Convolution maps $L^2$ to $H^s$ for every $s$, since the Fourier transform of $\rho_k$ is Schwartz and its product with the Bessel weight is bounded. Convolution also has a continuous representative by translation continuity in $L^2$ for the kernel and Cauchy–Schwarz.

Write $W_k$ for the span in $L^2$ of the translates $y\mapsto\rho_k(x-y)$ with $x$ on the stated finite lattice. Evaluating $J_k f$ at such an $x$ is the inner product of $f$ with the corresponding translate. The preimage of the vanishing subspace is therefore precisely $W_k^\perp$, in particular closed.

Let $\varphi$ be continuous with compact support. The function

$$
A_k(y)=h^n\sum_{x\in[-(k+1),k+1]^n\cap h\mathbb Z^n}\varphi(x)\rho_k(x-y)
$$

lies in $W_k$. For $k$ large the finite lattice contains every mesh point at which $\varphi$ is nonzero. We may then use the full lattice in the sum. The weights $h^n\rho_k(x-y)$ sum to one and only points $x$ within a constant times $h$ of $y$ contribute. By uniform continuity, $A_k$ converges uniformly to $\varphi$. All $A_k$ for large $k$ are supported in one compact enlargement of the support of $\varphi$, so the convergence also holds in $L^2$.

Thus the distance of each continuous compactly supported function to $W_k$ tends to zero, and so does the distance of every $L^2$ function by density. This distance is exactly the norm of the projection onto $W_k^\perp$, which proves the desired strong convergence.

## Lean statements

- `OMA.S_mo_478101.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-478101/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-478101/proof.lean).
