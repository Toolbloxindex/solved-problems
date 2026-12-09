Put $x=x_1$, $y=x_2$, $a=q_{12}$ and $b=q_{21}$. For a linear combination $f$ of words with one copy of $y$ and $j$ copies of $x$, the braided adjoint is $(\operatorname{ad}_c x)f=xf-(-1)^jafx$. Its second iterate is $x^2f-a^2fx^2$. Applying that identity twice to $y$ and its swapped form once to $x$ gives
$$
x_{221}=y^2x-b^2xy^2,\qquad
x_{11112}=x^4y-2a^2x^2yx^2+a^4yx^4.
$$
Both relators vanish in the monomial algebra $M=k\langle x,y\rangle/(y^2,x^4,x^2yx^2)$, so the first cover surjects onto $M$ by a graded algebra map. The words that avoid $yy$, $xxxx$ and $xxyxx$ form a basis, since the defining ideal is spanned by words containing one of these factors.

Take $u=xy$ and $v=xxyxy$. Every concatenation starts each block with $x$ and ends each block with $y$. Every run of $x$ has length at most two, and each run of length two is followed by $yxy$ inside a block $v$. These facts exclude the three forbidden factors. The second letter distinguishes the blocks, so every concatenation decodes uniquely and distinct block strings give distinct basis words. Thus $u$ and $v$ freely generate an associative subalgebra. Concatenations of $m$ blocks yield $2^m$ independent elements of length at most $5m$. Interchanging $x$ and $y$ treats the second cover.
