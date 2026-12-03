# A scalar counterexample to the iteration being defined from every feasible start

## Source and exact scope

MathOverflow problem 368780 asks for the convergence rate of a method that alternates updates of $B$ and $A$ to minimize $\|I-A^TXB\|^2+\lambda\|B\|^2$ subject to $\|A\|^2\leq\rho$. The catalogue credits Shijie Pan for the problem. [MathOverflow problem 368780](https://mathoverflow.net/questions/368780)

The upstream Lean statement is from commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox). It uses real $1\times1$ matrices, so transposition leaves each entry unchanged, the identity is $1$, and the squared norms in the objective and constraint are ordinary squares.

In the fixed instance with data entry, regularization parameter and constraint bound all equal to one, zero is an allowed starting value for $A$. The first update returns zero for $B$, leaving the second update with a singular matrix to invert. The resulting pair has a higher objective value than the feasible pair with $A$ equal to one and $B$ equal to one half. This is a supporting result for the problem. Convergence rates for runs where the updates are defined remain outside its scope.

**Counterexample.** Fix $X=\lambda=\rho=1$ over the reals and set $\phi(A,B)=(1-AXB)^2+\lambda B^2$. The start $A=0$ satisfies $A^2\leq\rho$, and the first update $(XA^2X+\lambda)^{-1}XA$ gives $B=0$. At this value of $B$, the second update requires inverting the coefficient $XB^2X$, which equals zero. The comparison pair $(A,B)=(1,1/2)$ satisfies $A^2\leq\rho$ and has $\phi(1,1/2)<\phi(0,0)$.

## Proof

At $A=0$ the constraint holds because $0^2=0\leq 1$. The first update has denominator $1\cdot 0^2\cdot 1+1=1$ and numerator $1\cdot 0=0$, so it returns $B=0$. The coefficient in the second update is then $1\cdot 0^2\cdot 1=0$. A $1\times1$ matrix with entry zero is singular because its product with any scalar is zero. The ordinary inverse required by the second update is therefore undefined at this feasible start.

At $(A,B)=(1,1/2)$, the constraint holds because $1^2=1\leq 1$, and $B$ is unrestricted. Substitution gives

$$
\phi(1,1/2)=(1-1/2)^2+(1/2)^2=1/2,
\qquad
\phi(0,0)=(1-0)^2+0^2=1.
$$

Since $1/2<1$, the pair produced after the first update is strictly worse than the feasible comparison pair.

Lean's `norm_num` proves the five closed real arithmetic facts for this one choice of $X$, $\lambda$, $\rho$, starting value and comparison pair. The two feasibility tests reduce to $0\leq 1$ and $1\leq 1$, the first update and second coefficient both evaluate to zero, and the objective comparison reduces to $1/2<1$.

## Lean statements

- `OMA.S_mo_368780.main` states the conjunction of the five numerical facts for the counterexample. [Lean statement](statement.lean)
- `OMA.solution` proves that same conjunction by numerical normalization. [Lean proof](proof.lean)
