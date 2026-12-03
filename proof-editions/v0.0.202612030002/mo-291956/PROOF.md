# A line on a member of the determinant family

The projective determinant family in the source contains an instance with a subvariety that is not of general type. Take the exponent and row parameter both equal to two, take the projective dimension parameter to be six, and take the seven specialization parameters to be distinct rational numbers $b_i=i$ for $0\le i\le6$.

## Proof

In this instance the ambient projective coordinates are $x_0,\ldots,x_6$. The equations are the determinants with columns indexed by $0,1,2,i$ for $i>2$, whose first three rows consist of the corresponding entries of $(1)$, $(b_j)$ and $(b_j^2)$. The last row consists of $(x_j^2)$. These parameters satisfy the strict numerical threshold in the source, since $2\cdot2+1+6=11<12=2\cdot6$.

Consider the projective line parametrized by

$$
[u:v]\longmapsto[\,u+b_0v:\cdots:u+b_6v\,].
$$

The defining vector columns of the parameter map are independent because the $b_i$ are not all equal. On the line $x_j^2=u^2+2uvb_j+v^2b_j^2$, so the last row of every defining determinant is a linear combination of the first three. Hence the line is contained in the zero locus. Equivalently, on the chart $x_0=1$, the parametrization gives the coordinate quotient onto the polynomial ring in $v/u$ because $x_1=1+v/u$.

A projective line over the algebraic closure has no nonzero pluricanonical sections in positive degree, since its canonical bundle has degree $-2$. It is not of general type and is a subvariety of the specified instance. This refutes the assertion for every distinct specialization.

[Source problem on MathOverflow](https://mathoverflow.net/questions/291956)
