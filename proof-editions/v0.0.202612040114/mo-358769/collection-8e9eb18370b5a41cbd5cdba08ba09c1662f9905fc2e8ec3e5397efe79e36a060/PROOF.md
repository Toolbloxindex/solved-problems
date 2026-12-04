# A counterexample to the flat-frame criterion for meromorphic extension on the punctured unit disc with exponent $1/2$ and holomorphic $2\pi i$-antiperiodic coefficient $\exp(w/2)$

## Source and exact scope

In the MathOverflow problem “What does it mean for a form to have a meromorphic extension?”, user2520938 asks what meromorphic extension means for a holomorphic top form twisted by a rank-one local system in the normal crossings setting of Esnault and Viehweg. The proposed local expression at a general point of a divisor component uses a holomorphic numerator, an integral power of a local defining coordinate in the denominator, and a multivalued section of the local system. [MathOverflow problem](https://mathoverflow.net/questions/358769)

The counterexample uses the statement from LeftToSolve's open-math-agents repository (commit 7fb542724604139307b4f3306ddd2ad5cde9de5c). The problem leaves the choice of multivalued section unspecified. The statement takes it to be a flat basis $e$, works in one variable, and suppresses the common factor $dx$. On the logarithmic cover $x=\exp w$ of the punctured unit disc, write $T=2\pi i$. When $h$ has multiplier $\exp(aT)$ under $w\mapsto w+T$, the flat basis $e$ has the inverse multiplier, so $\exp(aw)e$ is a single-valued logarithmic frame. Meromorphic extension in this model means that the coefficient in that frame is meromorphic at $x=0$.

At exponent $1/2$, the form with flat-basis coefficient $\exp(w/2)$ has constant coefficient in the logarithmic frame and therefore extends there. Its flat-basis coefficient changes sign between two lifts of the same point, which rules out the proposed formula in that basis. This is a supporting counterexample concerning the proposed local expression with these frame choices. The source asks about meromorphic extension in the general normal crossings setting.

**Counterexample.** Let $T=2\pi i$ and $H=\{w\in\mathbb C:\operatorname{Re}w<0\}$. For $a\in\mathbb C$ and $h:\mathbb C\to\mathbb C$ holomorphic on $H$, assume that $h(w+T)=\exp(aT)h(w)$ for every $w\in H$. The universal claim that the following two conditions are equivalent for every such pair $(a,h)$ is false.

1. There exist $g:\mathbb C\to\mathbb C$ and $r\in\mathbb R$ with $g$ meromorphic at $0$ and $0<r\le 1$ such that, for every $w\in\mathbb C$ with $|\exp w|<r$, one has $h(w)=\exp(aw)g(\exp w)$.
2. There exist $f:\mathbb C\to\mathbb C$, $m\in\mathbb Z$, and $r\in\mathbb R$ with $f$ analytic at $0$ and $0<r\le 1$ such that, for every $w\in\mathbb C$ with $|\exp w|<r$, one has $h(w)=f(\exp w)/(\exp w)^m$.

Specifically, $a=1/2$ and $h(w)=\exp(w/2)$ satisfy the hypotheses and condition 1, while condition 2 fails.

## Proof

Set $a=1/2$ and $h(w)=\exp(aw)$. Multiplication by $a$ and the complex exponential are holomorphic on all of $\mathbb C$, so their composition is holomorphic on $H$. The exponential addition law gives $h(w+T)=\exp(aT)h(w)$ for every complex $w$, in particular for $w\in H$. Since $aT=\pi i$, the identity $\exp(\pi i)=-1$ gives $h(w+T)=-h(w)$. The same identity and $T=\pi i+\pi i$ give $\exp T=(-1)(-1)=1$.

For condition 1, take $g(x)=1$ for every $x\in\mathbb C$ and $r=1$. The constant function is analytic at $0$, hence meromorphic there, and $0<r\le 1$. For every $w$ the required identity follows from $\exp(aw)g(\exp w)=\exp(aw)=h(w)$.

Suppose condition 2 holds with witnesses $f$, $m$, and $r$. Since $r>0$, set $w=\log(r/2)$, using the real logarithm and viewing its value as a complex number. The identity $|\exp z|=\exp(\operatorname{Re}z)$ for complex $z$ and the real exponential–logarithm identity at $r/2>0$ give $|\exp w|=r/2<r$. By the addition law and $\exp T=1$, we have $\exp(w+T)=\exp w$, so $w+T$ also satisfies the radius bound. Applying the assumed formula at both points gives

$$
h(w+T)=\frac{f(\exp(w+T))}{(\exp(w+T))^m}
=\frac{f(\exp w)}{(\exp w)^m}=h(w).
$$

Both expressions use the same nonzero base for the integer power, since the complex exponential never vanishes. Antiperiodicity now gives $-h(w)=h(w)$. Over $\mathbb C$ this forces $h(w)=0$, contradicting $h(w)=\exp(aw)\ne 0$. Thus the meromorphic extension condition can hold even though the flat-frame formula fails.

## Lean statements

- `OMA.S_mo_358769.main` states the universal equivalence between the logarithmic-frame extension condition and the flat-frame formula under the holomorphicity and multiplier hypotheses. [Lean statement](statement.lean)
- `OMA.disproof` proves the negation of the proposition stated by `OMA.S_mo_358769.main`, using exponent $1/2$ and coefficient $w\mapsto\exp(w/2)$. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/358769>) — user2520938  
Formal statement — from LeftToSolve's open-math-agents repository (commit 7fb542724604139307b4f3306ddd2ad5cde9de5c)
