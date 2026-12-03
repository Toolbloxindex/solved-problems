# Invertible group-like elements do not force an antipode

There is a coquasitriangular bialgebra over $\mathbb Q$ whose only nonzero group-like element is $1$ and which has no antipode. The official LeftToSolve checker verified the example in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/88119)

## The bialgebra and the form

Take the free associative algebra on four generators $x_{ij}$ for $i,j\in\{0,1\}$. Give the generator matrix its usual matrix coalgebra structure,

$$
\Delta(x_{ij})=\sum_t x_{it}\otimes x_{tj},\qquad \epsilon(x_{ij})=\delta_{ij},
$$

and extend both maps multiplicatively. A word of length $m$ can be written $x_{a,b}$ with row and column strings $a,b$ of length $m$. Its comultiplication is $\sum_i x_{a,i}\otimes x_{i,b}$ with $i$ running over strings of that length. For words $x_{a,b},x_{c,d}$ of lengths $m,n$, set $r(x_{a,b},x_{c,d})$ equal to $1$ if the concatenations $ca$ and $bd$ agree, and $0$ otherwise. Its convolution inverse $s$ is given by the test $ac=db$.

To check the axioms, identify the strings of length $m+n$ with the standard basis of the corresponding word space. The equalities defining $r$ and $s$ are matrix coefficients of the permutation taking the two consecutive blocks to the opposite block order and its inverse. Convolution over the intermediate strings contracts the permutation matrices, so $r*s=s*r=\epsilon\otimes\epsilon$. In $r*\mu*s$ the only surviving intermediate row and column strings are the concatenations $ca$ and $db$, giving $x_{c,d}x_{a,b}$. Here $\mu$ is multiplication and the scalar pairings act in the algebra through the unit. This is the quasi-commutativity identity. Moving two consecutive blocks past a third in one step is the same permutation as moving them past it one at a time. Coefficients of these two identities give $r(uv,w)=(r_{13}*r_{23})(u,v,w)$ and $r(u,vw)=(r_{13}*r_{12})(u,v,w)$. The empty word supplies the unit values. Thus the form is coquasitriangular.

## Group-like elements and the obstruction to an antipode

Let $g$ be group-like and write $g_{a,b}$ for its coefficient at $x_{a,b}$. For a fixed positive length, comparing the coefficient of $x_{a,i}\otimes x_{j,b}$ gives $g_{a,i}g_{j,b}=\delta_{ij}g_{a,b}$. If $g_{a,b}\ne0$, then for two distinct strings $i,j$ the two diagonal equalities make $g_{a,i}$ and $g_{j,b}$ nonzero, contradicting the off-diagonal equality. Thus $g$ has only an empty-word coefficient. That coefficient satisfies $\lambda^2=\lambda$, so a nonzero group-like element equals $1$.

If an antipode existed, one convolution identity on $x_{00}$ would give $\sum_t S(x_{0t})x_{t0}=1$. Apply the algebra map taking every generator to zero and the empty word to one. The left side becomes zero while the right side is one. Hence there is no antipode.
