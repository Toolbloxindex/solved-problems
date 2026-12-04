# Invariant symmetric bilinear forms on the two-dimensional complex Lie algebra with $[x,y]=y$

## Source and exact scope

Thomas Schucker’s MathOverflow problem asks which finite-dimensional complex Lie algebras admit a nonzero invariant symmetric bilinear form that is unique up to nonzero scalar multiplication, allowing degenerate forms. The theorem settles the example given in the problem, the algebra with basis $x,y$ and bracket $[x,y]=y$. [MathOverflow problem](https://mathoverflow.net/questions/336187)

The theorem uses the statement submitted by @Genbox from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`.

Use the ordered basis $x=(1,0)$ and $y=(0,1)$, with coordinates indexed by $0,1$. For vectors $u,v$ the bracket is $[u,v]=(0,u_0v_1-u_1v_0)$. A complex matrix $M=(m_{ij})_{0\le i,j\le 1}$ represents the complex-bilinear form $B_M(u,v)=\sum_{i,j=0}^1 u_i m_{ij}v_j$, where $m_{ij}$ is the value on the corresponding ordered basis pair.

On this fixed algebra, an invariant symmetric bilinear form can take any value on $(x,x)$ and must vanish on the other three ordered basis pairs. This includes the zero form, and all the nonzero forms are proportional.

**Theorem.** For every $2\times 2$ complex matrix $M$, the following conditions on $B_M$ and the bracket above are equivalent.

- $B_M(u,v)=B_M(v,u)$ for all $u,v\in\mathbb C^2$, and $B_M([u,v],w)=B_M(u,[v,w])$ for all $u,v,w\in\mathbb C^2$.
- $m_{01}=m_{10}=m_{11}=0$.

## Proof

Assume $B_M$ is symmetric and invariant. The bracket formula gives $[x,x]=[y,y]=0$ and $[x,y]=y$. Apply invariance to $(u,v,w)=(x,x,y)$. This gives

$$
0=B_M([x,x],y)=B_M(x,[x,y])=B_M(x,y)=m_{01}.
$$

In Lean, `norm_num` simplifies the invariance equality at this fixed triple to $0=m_{01}$, with the complex entries of $M$ arbitrary.

Symmetry at $(y,x)$ now gives $m_{10}=B_M(y,x)=B_M(x,y)=0$. Applying invariance to $(x,y,y)$ gives

$$
m_{11}=B_M([x,y],y)=B_M(x,[y,y])=B_M(x,0)=0.
$$

Conversely, suppose $m_{01}=m_{10}=m_{11}=0$. Substituting these equalities into the formula gives $B_M(u,v)=u_0m_{00}v_0$. Multiplication in $\mathbb C$ is associative and commutative, so this is $v_0m_{00}u_0=B_M(v,u)$ for all $u,v$. Every bracket has first coordinate zero. Thus both $B_M([u,v],w)$ and $B_M(u,[v,w])$ vanish for arbitrary $u,v,w$, proving invariance.

Taking $m_{00}=1$ gives a nonzero form, and every such form is a scalar multiple of it. Every invariant symmetric form is degenerate because $y$ is a nonzero vector in its radical.

## Lean statements

- `OMA.S_mo_336187.main` states the equivalence for every complex matrix indexed by two coordinates, with the bilinear form and the bracket given by their coordinate formulas. [Lean statement](statement.lean)
- `OMA.solution` proves the same statement by evaluating symmetry and invariance on basis vectors in the forward direction and simplifying the coordinate formulas in the reverse direction. [Lean proof](proof.lean)
