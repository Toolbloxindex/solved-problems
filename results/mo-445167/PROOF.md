# An algorithm for choosing a unimodular column from each prescribed submodule

Given $d$ finite lists generating submodules $L_1,\ldots,L_d$ of $\mathbb Z^d$, there is one algorithm that decides whether vectors $v_i\in L_i$ can be chosen with determinant $1$ or $-1$. Compute the determinants obtained by picking one generator from each list. The answer is yes exactly when their greatest common divisor is one, with greatest common divisor zero for an all-zero or empty list.

## Proof of the criterion

By multilinearity, each common divisor of the generator determinants divides every determinant obtainable from the submodules. We prove that a nonzero integer-valued multilinear form $F$ actually attains a value dividing every value. Apply this to the determinant restricted to $L_1\times\cdots\times L_d$.

Choose $x$ with $F(x)=m\ne0$ of smallest positive absolute value. Replacing just one coordinate $x_i$ by $b$ gives a value divisible by $m$. Otherwise, subtracting a suitable integer multiple of $x_i$ from $b$ gives a nonzero remainder of smaller absolute value. The same argument works at every tuple attaining $m$.

We show by induction on the number of coordinates allowed to differ that $F(y)$ is divisible by $m$ for any $y$. For the induction step choose such a coordinate $i$ and write $F(x_1,\ldots,y_i,\ldots,x_d)=qm$. Put $u=y_i+(1-q)x_i$. The tuple obtained from $x$ by inserting $u$ still attains $m$. The induction hypothesis applies to the tuple obtained from $y$ by inserting $x_i$, compared with $x$, and to the tuple obtained from $y$ by inserting $u$, compared with the adjusted minimizing tuple. Each comparison leaves one fewer coordinate free. By multilinearity the second value is $F(y)$ plus $(1-q)$ times the first value. Both are divisible by $m$, so $F(y)$ is divisible by $m$. This proves the claim.

If all generator determinants vanish, multilinearity gives only zero. Otherwise the least nonzero absolute value divides the generator determinants, and every common divisor of those determinants divides that least value. So their greatest common divisor equals this attained least absolute value. Computing it is a finite calculation and decides the problem uniformly in $d$. In dimension zero the unique empty determinant is one, as required.

[Source problem on MathOverflow](https://mathoverflow.net/questions/445167)
