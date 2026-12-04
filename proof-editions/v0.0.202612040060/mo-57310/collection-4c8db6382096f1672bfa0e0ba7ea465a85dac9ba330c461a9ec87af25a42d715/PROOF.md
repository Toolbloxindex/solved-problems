# An infinite orbit for two lattice permutations satisfying the $(2,4,4)$ triangle group relations

## Source and exact scope

The MathOverflow problem, credited to dan in the catalogue, asks whether the infinite quotients of the $(2,4,4)$ triangle group have been classified. In the source convention, the $(p,q,r)$ triangle group has presentation $\langle a,b\mid a^p=b^q=(ab)^r=1\rangle$. [MathOverflow problem](https://mathoverflow.net/questions/57310)

The proof uses the statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6).

The two specified bijections of the integer lattice obey the triangle group's defining relations. Starting at the origin, repeat the operation of applying the second bijection twice and then the first once. Both coordinates of the resulting point equal the negative of the number of repetitions. The action gives one infinite quotient, a supporting result for the classification problem.

**Theorem.** On $L=\mathbb Z\times\mathbb Z$, define the permutations

$$
a(x,y)=(-x,-y),\qquad b(x,y)=(1-y,x).
$$

Write $fg=f\circ g$ and let $1$ denote the identity permutation of $L$. Then

$$
a^2=1,\qquad b^4=1,\qquad (ab)^4=1.
$$

For every natural number $n$, including zero, one also has

$$
\bigl((ab^2)^n\bigr)(0,0)=(-n,-n),
$$

where $n$ on the right is regarded as an integer.

## Proof

The map $a$ is its own inverse, since applying it twice negates each coordinate twice. This also proves $a^2=1$. The inverse of $b$ is $(x,y)\mapsto(y,1-x)$. Composing in either order gives $(x,y)$, since $1-(1-x)=x$ and $1-(1-y)=y$.

To check the remaining relations, evaluate the permutations at an arbitrary $(x,y)\in L$. Applying $b$ twice gives

$$
b^2(x,y)=b(1-y,x)=(1-x,1-y).
$$

Applying this formula twice gives $b^4(x,y)=(x,y)$. For the product we have

$$
(ab)(x,y)=(y-1,-x),\qquad
(ab)^2(x,y)=(-x-1,1-y).
$$

Applying the square a second time gives

$$
(ab)^4(x,y)=(-(-x-1)-1,\,1-(1-y))=(x,y).
$$

Permutations that agree at every lattice point are equal, so these pointwise identities give $b^4=1$ and $(ab)^4=1$.

Now put $t=ab^2$. The formula for $b^2$ gives

$$
t(x,y)=(-(1-x),-(1-y))=(x-1,y-1).
$$

For $n=0$, $t^0$ is the identity and the desired formula holds at the origin. If $t^n(0,0)=(-n,-n)$ for some $n\in\mathbb N$, then

$$
t^{n+1}(0,0)=t\bigl(t^n(0,0)\bigr)
=t(-n,-n)=(-n-1,-n-1)=(-(n+1),-(n+1)).
$$

The last equality uses the fact that the natural successor becomes integer addition by one. This proves the formula for all $n$ by induction.

By the defining property of a group presentation, assigning the two generators to these permutations gives a homomorphism to the group of lattice permutations, since all three relators hold. The images $(-n,-n)$ of the origin are pairwise distinct, so the powers of $t$ are pairwise distinct permutations. The homomorphism therefore has infinite image, and its image is an infinite quotient of the triangle group.

## Lean statements

- `OMA.S_mo_57310.a` and `OMA.S_mo_57310.b` define the two lattice permutations, including their inverse maps.
- `OMA.S_mo_57310.main` states the three permutation identities and the formula for the image of the origin for every natural exponent.
- The private lemma `mo57310_translation` gives the formula for $ab^2$ at an arbitrary lattice point.
- `OMA.solution` proves the proposition stated by `OMA.S_mo_57310.main`. It checks the three identities pointwise and proves the power formula by induction. After the coordinate expressions are expanded, Lean's integer arithmetic tactic verifies the resulting coordinate equalities.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
