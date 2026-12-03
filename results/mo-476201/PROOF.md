# The two topologies on the infinite join can differ

Take the trivial group. Both models have the same points, namely finitely supported sequences $x=(x_i)_{i\geq 0}$ of nonnegative weights with sum one. Ordinary geometric realization gives this set the topology in which openness is tested on each finite simplex. Milnor’s strong topology in this case is the topology of coordinatewise convergence, since every group label is trivial.

Set $b_i=1/(i+1)$ for $i>0$ and let $U$ consist of the points satisfying $x_i<b_i$ for every $i>0$. On a finite simplex only finitely many of the inequalities impose a condition. Consequently $U$ is open for geometric realization, and it contains the vertex $e_0$.

For each $n\geq 0$ form the point
$$
p_n=(1-b_{n+1})e_0+b_{n+1}e_{n+1}.
$$
Its zeroth coordinate tends to one and each other fixed coordinate is eventually zero. Thus $p_n$ tends to $e_0$ in the strong topology. Yet $p_n$ is outside $U$ because its $(n+1)$st coordinate equals the corresponding upper bound. So $U$ fails to be open in the strong topology. This settles the comparison of the two topologies before compact generation. [Original MathOverflow problem](https://mathoverflow.net/questions/476201)
