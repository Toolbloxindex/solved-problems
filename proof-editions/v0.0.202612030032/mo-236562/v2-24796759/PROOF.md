# A set of fixed points equals its finite-time attractor

## Source and exact scope

The MathOverflow problem, credited to Blake in the catalogue, considers a flow on the graph $M$ of a smooth function. It defines $A(c)$ as the set of points whose trajectories reach a critical point $c$ at some real time. For a selected set $C$ of critical points and volume measure $\mu$ on $M$, it asks how to compute $\mu(\bigcup_{c\in C} A(c))/\mu(M)$ and whether the ratio can be bounded below by a constant. [MathOverflow problem](https://mathoverflow.net/questions/236562)

The statement submitted by @Genbox in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` gives a supporting result. If a flow is defined for all real times, a trajectory starting outside a set of fixed points can never pass through that set. A trajectory starting inside it stays at its starting point. The conclusion concerns exact arrival at a real time.

If the vector field in the problem generates a flow for all real times, each critical point is fixed because the field vanishes there and integral curves are unique. The theorem then identifies the attractor union $\bigcup_{c\in C}A(c)$ with $C$, the set whose volume appears in the numerator.

**Theorem.** Let $X$ be a type, let $F\colon\mathbb R\times X\to X$, and let $C\subseteq X$. Suppose $F$ satisfies all three identities below.

- $F(0,p)=p$ for every $p\in X$.
- $F(s+t,p)=F(s,F(t,p))$ for every $s,t\in\mathbb R$ and $p\in X$.
- $F(t,c)=c$ for every $c\in C$ and $t\in\mathbb R$.

Then for every $p\in X$,

$$
\bigl(\exists c\in C\;\exists t\in\mathbb R\; F(t,p)=c\bigr)
\quad\Longleftrightarrow\quad p\in C.
$$

## Proof

Fix $p\in X$. Suppose there are $c\in C$ and $t\in\mathbb R$ with $F(t,p)=c$. The composition law at the times $-t$ and $t$, followed by the identity at time zero, gives

$$
F(-t,F(t,p))=F((-t)+t,p)=F(0,p)=p.
$$

Since $F(t,p)=c$ and the flow fixes $c$ at time $-t$, the left-hand side is $F(-t,c)=c$. Thus $c=p$, so $p\in C$.

Conversely, if $p\in C$, take $c=p$ and $t=0$. The identity $F(0,p)=p$ provides the required arrival.

## Lean statements

- `OMA.S_mo_236562.main` states the equivalence between reaching $C$ at a real time and membership in $C$, under the identity, composition, and fixed-point hypotheses. [Lean statement](statement.lean)
- `OMA.solution` proves that statement by applying the flow at the opposite time to an arrival and using time zero for the converse. [Lean proof](proof.lean)
