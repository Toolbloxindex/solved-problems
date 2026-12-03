# Mollifiers whose lattice-vanishing preimage projections tend to zero

For $s>n/2$, there is a sequence of smooth compactly supported approximate identities on $\mathbb R^n$ whose convolution maps $J_k:L^2\to H^s$ have the following property. The orthogonal projections onto the preimages of the Sobolev functions vanishing on $[-k,k]^n\cap2^{-k}\mathbb Z^n$ tend strongly to zero.

## Proof

Choose a nonnegative smooth compactly supported function $\psi$ on the line whose integer translates sum to one. For example, start with a smooth bump positive on $[-1/2,1/2]$ and divide it by the positive periodic sum of its integer translates. Integration over one period then shows $\int\psi=1$. The product $\Psi(x)=\prod_{i=1}^n\psi(x_i)$ has the same partition-of-unity property for translates by $\mathbb Z^n$ and integral one.

With $h=2^{-k}$ use the mollifier $\rho_k(x)=h^{-n}\Psi(x/h)$. Its mass is one and its support shrinks to zero, so it tends to the point mass at zero in the distributional sense. Convolution maps $L^2$ to $H^s$ for every $s$, since the Fourier transform of $\rho_k$ is Schwartz and its product with the Bessel weight is bounded. Convolution also has a continuous representative by translation continuity in $L^2$ for the kernel and Cauchy–Schwarz.

Write $W_k$ for the span in $L^2$ of the translates $y\mapsto\rho_k(x-y)$ with $x$ on the stated finite lattice. Evaluating $J_k f$ at such an $x$ is the inner product of $f$ with the corresponding translate. The preimage of the vanishing subspace is therefore precisely $W_k^\perp$, in particular closed.

Let $\varphi$ be continuous with compact support. The function

$$
A_k(y)=h^n\sum_{x\in[-k,k]^n\cap h\mathbb Z^n}\varphi(x)\rho_k(x-y)
$$

lies in $W_k$. For $k$ large the finite lattice contains every mesh point at which $\varphi$ is nonzero. We may then use the full lattice in the sum. The weights $h^n\rho_k(x-y)$ sum to one and only points $x$ within a constant times $h$ of $y$ contribute. By uniform continuity, $A_k$ converges uniformly to $\varphi$. All $A_k$ for large $k$ are supported in one compact enlargement of the support of $\varphi$, so the convergence also holds in $L^2$.

Thus the distance of each continuous compactly supported function to $W_k$ tends to zero, and so does the distance of every $L^2$ function by density. This distance is exactly the norm of the projection onto $W_k^\perp$, which proves the desired strong convergence.

[Source problem on MathOverflow](https://mathoverflow.net/questions/478101)
