# An algorithm to decide whether integer submodules can supply basis columns

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/445167) (2023).

**Theorem.** Given $d$ finite lists generating submodules $L_1,\ldots,L_d$ of $\mathbb Z^d$, there is one total computable Boolean algorithm, uniform in $d$, that decides whether vectors $v_i\in L_i$ form the columns of a matrix of determinant $1$ or $-1$. Each input vector is encoded as its list of $d$ integer coordinates. Compute the determinants obtained by picking one generator from each list. The answer is yes exactly when their greatest common divisor is one, with greatest common divisor zero for an all-zero or empty list.

## Proof

### Proof of the criterion

By multilinearity, each common divisor of the generator determinants divides every determinant obtainable from the submodules. We prove that a nonzero integer-valued multilinear form $F$ actually attains a value dividing every value. Apply this to the determinant restricted to $L_1\times\cdots\times L_d$.

Choose $x$ with $F(x)=m\ne0$ of smallest positive absolute value. Replacing just one coordinate $x_i$ by $b$ gives a value divisible by $m$. Otherwise, subtracting a suitable integer multiple of $x_i$ from $b$ gives a nonzero remainder of smaller absolute value. The same argument works at every tuple attaining $m$.

We show by induction on the number of coordinates allowed to differ that $F(y)$ is divisible by $m$. The induction applies to every starting tuple with value $m$, including the minimizing tuple obtained in the induction step. For the induction step choose such a coordinate $i$ and write $F(x_1,\ldots,y_i,\ldots,x_d)=qm$. Put $u=y_i+(1-q)x_i$. The tuple obtained from $x$ by inserting $u$ still attains $m$. The induction hypothesis applies to the tuple obtained from $y$ by inserting $x_i$, compared with $x$, and to the tuple obtained from $y$ by inserting $u$, compared with the adjusted minimizing tuple. Each comparison leaves one fewer coordinate free. By multilinearity the second value is $F(y)$ plus $(1-q)$ times the first value. Both are divisible by $m$, so $F(y)$ is divisible by $m$. This proves the claim.

If all generator determinants vanish, multilinearity gives only zero. Otherwise the least nonzero absolute value divides the generator determinants, and every common divisor of those determinants divides that least value. So their greatest common divisor equals this attained least absolute value. For the total algorithm, enumerate all choices from the lists and compute their absolute determinants by finite cofactor expansion. Transposing the matrix allows the chosen vectors to be stored as rows. Let $s$ be the sum of these absolute values. The checked algorithm accepts if each integer from $2$ through $s+2$ fails to divide at least one absolute determinant, testing divisibility by remainders. The bound covers all possible common divisors when a value is nonzero. When the list is empty or all values are zero, the test at $2$ rejects. In dimension zero there is one empty choice with determinant one, so the algorithm accepts. The list operations, expansion by the matrix size, and bounded tests are primitive recursive, so the function terminates on all nested lists.

## Lean statements

- `OMA.S_mo_445167.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-445167/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030007/results/mo-445167/proof.lean).
