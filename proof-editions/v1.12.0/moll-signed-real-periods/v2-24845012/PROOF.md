# Least periods of Moll’s signed arctangent companion sequence

## Source and exact scope

[Source problem](https://www.math.tulane.edu/~vhm/papers_html/xn-final.pdf).

The sequence is the signed real companion from Victor Moll’s Theorem 2.4.

**Theorem.** For $n\ge0$ set

$$
P_n=\prod_{k=0}^{n}(1+ik),\qquad f_n=(-1)^{n+1}\mathop{\rm Re}(P_n).
$$

This is the signed sequence in Moll’s Theorem 2.4. The extra factor at $k=0$ is one. For a positive integer $m$, write

$$
L(m)=\mathop{\rm lcm}_{p^e\parallel m,\ p\equiv 3\bmod 4}
         p^e\,\mathop{\rm ord}_{\mathbb F_p^\times}(-2),
$$

where $p^e\parallel m$ denotes an exact prime power and the empty lcm is 1. The least positive $t$ for which there is a cutoff $N$ satisfying $f_{n+t}\equiv f_n\pmod m$ for every $n\ge N$ is $L(m)$. For a positive $t$, equality holds for every $n\ge0$ precisely when every prime divisor of $m$ is $3\bmod4$ and $L(m)\mid t$. In particular, modulo 186 the least eventual period is 930 and there is no positive period from index zero. [Moll, Theorem 2.4 and §6](https://www.math.tulane.edu/~vhm/papers_html/xn-final.pdf)

## Proof

Put $S_n=(-1)^nP_n$, so $f_n=-\mathop{\rm Re}S_n$ and $S_{n+1}=-(1+i(n+1))S_n$.

**Recovering the shift.** Work modulo an odd $m$ and suppose $t$ is a period from zero of the signed real coordinate. At offset zero we have $S_t=1+iu$. Offsets one and two give $(t+1)u=0$ and $t(t+3)+(2t+3)u=0$. The first equation simplifies the second to $u=-t(t+3)$. Thus $F(t)=0$ for $F(X)=X(X+1)(X+3)$. Every nonnegative multiple of a period is a period, so $(m-1)t$ gives $F(-t)=0$. Adding yields $8t^2=0$, and oddness gives $t^2=0$. Substitution yields $3t=0$ and $u=0$. At offset four the difference of the real coordinates is $t^4+10t^3+29t^2+20t$. It follows that $20t=0$, so $3t=20t=0$ forces $t=0$ in $\mathbb Z/m\mathbb Z$. The state has also returned to its initial value $S_0=1$.

**Odd prime powers with $p\equiv3\pmod4$.** In the Gaussian ring modulo $p^e$, the signed multiplier for a block of length $p^e$ is

$$
C_e=-\prod_{k=0}^{p^e-1}(1+ik)=(-2)^{p^{e-1}}\pmod{p^e}.
$$

For $e=1$, regard $i$ as a root of $i^2=-1$ in the quadratic extension of $\mathbb F_p$. Then $\prod_{k\in\mathbb F_p}(1+ik)=i^p((i^{-1})^p-i^{-1})=1-i^{p-1}=2$, since $p\equiv3\pmod4$. For $e>1$, group the factors by $k=j+a p^{e-1}$ with $0\le a<p$. The linear perturbation in each group vanishes modulo $p^e$ because $p$ divides $\sum_a a$, and all higher-order terms contain $p^{2(e-1)}$. This gives $C_e\equiv C_{e-1}^p\pmod{p^e}$, since both signs are minus and $p$ is odd. Substitution of an integral lift for $C_{e-1}$ is valid. Raising congruent values modulo $p^{e-1}$ to the $p$th power gives congruent values modulo $p^e$ by the binomial theorem. Induction therefore gives the displayed formula.

The order of $C_e$ equals $d=\mathop{\rm ord}_{\mathbb F_p^\times}(-2)$. Reduction modulo $p$ preserves that order because the exponent $p^{e-1}$ is coprime to $p-1$. Conversely, $(C_e)^d=1$ modulo $p^e$ follows by lifting $(-2)^d=1$ modulo $p$ using the binomial theorem. It follows that $p^e d$ is a period from zero. Any such period is a multiple of $p^e$ by the offset argument. For a shift $t=p^e k$, the same argument gives $1=S_t=C_e^k$, so $d\mid k$. Finally, a sequence periodic from zero has the same eventual and pure periods. An eventual comparison at any index can be shifted forward by a sufficiently large multiple of its known pure period.

**The other prime powers.** If $q$ is an odd prime congruent to $1\pmod4$, choose $r$ with $r^2=-1\pmod q$. A block of length $q$ contains both $r$ and $-r$. Their two factors multiply to $1+r^2$, so every such block supplies a factor $q$ to both Gaussian coordinates. The product is zero modulo $q^e$ after $e$ blocks. Modulo $2^e$, every odd $k$ supplies a factor $1+i$ because $1+ik=(1+i)+i(k-1)$ and $k-1$ is even. Then $2e$ such factors suffice, since $(1+i)^2=2i$. These local sequences are eventually zero and have no period from zero, since $f_0=-1$. The Chinese remainder theorem now gives both assertions, also when $m=1$.

For the explicit check at $31$, $(-2)^5=-32\equiv-1$ and $(-2)^2=4$ modulo $31$, so the order is $10$ and the period is $310$. The residue-class proposal gives $31\cdot30=930$. Modulo $186=2\cdot3\cdot31$, the least eventual period is $\operatorname{lcm}(3,310)=930$, and the factor $2$ prevents periodicity from zero.

## Lean statements

- `MollRigidity.least_eventual_period` identifies the least positive eventual period. [Lean file](https://github.com/Toolbloxindex/solved-problems/blob/v1.12.0/results/moll-signed-real-periods/MollEventual.lean).
- `MollRigidity.pure_period_iff` characterizes all positive periods from index zero. [Lean file](https://github.com/Toolbloxindex/solved-problems/blob/v1.12.0/results/moll-signed-real-periods/MollEventual.lean).
