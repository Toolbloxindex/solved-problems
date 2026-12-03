# A diagonal family of solutions to the three-equation system

## Source and exact scope

Paul's MathOverflow problem asks for closed-form expressions in the positive real parameters $v_1,v_2,v_3$ that simultaneously solve the three equations with $0<a_i<1$ for each $i$. All square roots are the nonnegative real square roots. [Source problem](https://mathoverflow.net/questions/234449)

The statement comes from upstream repository commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`, with credit “statement submitted by @Genbox”.

Every common value $t$ strictly between $0$ and $1$ solves all three equations for the positive parameter triple constructed below. In terms of the given parameters, the construction covers exactly the family

$$
v_1>\frac14,\qquad v_2=2\sqrt{v_1}-1,\qquad
v_3=\left(2-\frac{1}{\sqrt{v_1}}\right)^2.
$$

The formula $a_1=a_2=a_3=1/(2\sqrt{v_1})$ gives a closed-form solution for this special case of the source problem.

**Theorem.** For every real $t$ with $0<t<1$, define

$$
v_1=\left(\frac{1}{2t}\right)^2,\qquad
v_2=\left(\sqrt{\frac{1-t}{t}}\right)^2,\qquad
v_3=\bigl(2(1-t)\bigr)^2.
$$

Then the following three equalities hold.

$$
\begin{aligned}
t&=\frac{1+t-\sqrt{t t}\sqrt{v_1}}
 {1+\sqrt{t/t}\sqrt{v_1}},\\
t&=\frac{2-t-\sqrt{(1-t)t}\sqrt{v_2}}
 {1+\sqrt{(1-t)/t}\sqrt{v_2}},\\
t&=\frac{2-t-\sqrt{(1-t)(1-t)}\sqrt{v_3}}
 {1+\sqrt{(1-t)/(1-t)}\sqrt{v_3}}.
\end{aligned}
$$

## Proof

Fix $t$ with $0<t<1$. Set $u=1-t$, $r=u/t$, and $s=\sqrt r$. Since $u>0$ and $t>0$, we have $r>0$ and $tr=u$ by cancellation. The square-root identity $s^2=r$ applies because $r\ge 0$, and $s>0$ follows from $s\ge 0$ and $s^2>0$. Thus the three parameters are positive. Using $\sqrt{x^2}=x$ for $x\ge 0$ on $1/(2t)$, $s$, and $2u$, respectively, gives

$$
\sqrt{v_1}=\frac1{2t},\qquad \sqrt{v_2}=s,\qquad \sqrt{v_3}=2u.
$$

For the mixed product in the second equation, $ut=t^2r$ since $tr=u$. By the real square-root product rule with the nonnegative first factor $t^2$, and since $t>0$,

$$
\sqrt{ut}=\sqrt{t^2r}=\sqrt{t^2}\sqrt r=ts,
\qquad (ts)s=ts^2=tr=u.
$$

In the first equation, $\sqrt{tt}=t$ and $\sqrt{t/t}=1$ by positivity of $t$. The denominator becomes $1+1/(2t)>0$. Multiplying it by $t$ gives $t+1/2$, and the numerator is $1+t-t/(2t)=t+1/2$. Here $t\ne 0$ justifies the cancellation in both calculations.

In the second equation, the denominator is $1+s^2>0$. Multiplying it by $t$ gives $t+ts^2=t+u=1$. The numerator is $2-t-(ts)s=2-t-u=1$.

In the third equation, $\sqrt{uu}=u$ and $\sqrt{u/u}=1$ by positivity of $u$. The denominator is $1+2u>0$. Its product with $t$ equals the numerator, because

$$
t(1+2u)=t+2(1-u)u=t+2u-2u^2=2-t-2u^2.
$$

The last equality uses $u=1-t$. In each equation the positive denominator permits division, so the three numerator identities give the asserted equalities.

To express the family in terms of the given parameters, use $\sqrt{v_1}=1/(2t)$. The condition $0<t<1$ gives $v_1>1/4$. Substitution gives $v_2=s^2=(1-t)/t=2\sqrt{v_1}-1$ and $v_3=(2(1-t))^2=(2-1/\sqrt{v_1})^2$. Conversely, for a parameter triple satisfying the displayed conditions, $t=1/(2\sqrt{v_1})$ lies in $(0,1)$, and the theorem's definitions recover all three parameters.

## Lean statements

- `OMA.S_mo_234449.main` states the three equalities for every real $t$ with $0<t<1$, using the specified definitions of $v_1,v_2,v_3$. [Lean statement](statement.lean)
- `OMA.solution` proves that same proposition. [Lean proof](proof.lean)
