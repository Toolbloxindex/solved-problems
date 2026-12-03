# Extending a prescribed Euclidean embedding in high codimension

Let $j:M^m\to N^n$ be a smooth embedding of compact smooth manifolds, possibly with boundary, with trivial normal bundle. For all sufficiently large $r$, any smooth embedding $i:M\to\mathbb R^{m+r}$ extends along $j$ to a smooth embedding $N\to\mathbb R^{n+r}$ after padding $i$ with zero coordinates. The threshold may depend on $M,N,j$. The official LeftToSolve checker verified this formulation in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/392011)

## Choosing coordinates for the prescribed embedding

Choose a smooth embedding $g:N\to\mathbb R^b$. Such an embedding into some finite-dimensional space can be built by taking a finite cover by coordinate charts and using bump functions to give globally defined chart coordinates, including the bump values themselves to separate points. The empty case for $M$ follows by padding $g$, so assume $M$ is nonempty and $m\le n$ by injectivity of $Dj$. Enlarge $r$ so that $k=n+r-b>2m$. Let $i_0$ denote $i$ padded into $\mathbb R^{n+r}$.

There is a surjective linear projection $\pi:\mathbb R^{n+r}\to\mathbb R^k$ for which $\pi i_0$ remains an embedding. To drop one dimension, choose a direction outside the normalized secant and tangent directions of $i_0(M)$. The secants are parameterized by distinct pairs in $M\times M$ and the tangent directions by the unit tangent bundle. These sets of directions have dimension at most $2m$ and $2m-1$, respectively, using countable smooth parameterizations. When the sphere of directions has larger dimension they cannot exhaust it. The projection preserves injectivity and immersion, and compactness makes it an embedding. Repeating while the target dimension exceeds $k$ gives the claim. Split the target coordinates so that $i_0=(f_0,h_0)$ with $f_0=\pi i_0$ and $h_0$ taking values in $\mathbb R^b$.

## Extend the coordinate functions and retain an embedding

Extend $f_0$ along $j$ to a smooth map $f:N\to\mathbb R^k$. Also extend the function $f_0(x)\mapsto h_0(x)-g(j(x))$ on the embedded copy $f_0(M)$ to a smooth map $h:\mathbb R^k\to\mathbb R^b$. The needed extension across a boundary can be done in Euclidean coordinates using the smooth half-space extension. In that construction the values on the opposite side are a rapidly convergent sum of dilated reflections with cutoffs. The coefficients have moments matching every normal derivative at the boundary, so the two sides have matching Taylor jets. For a smooth embedded chart, this gives a local extension after a coordinate change given by the inverse function theorem. Partitions of unity on the ambient manifolds combine the local extensions and a cutoff extends them away from the closed embedded set. For the extension along $j$, the same argument applies first to the embedded image of $g\circ j$ in Euclidean space and then restricts along $g$.

Now define

$$
E(y)=(f(y),g(y)+h(f(y))).
$$

At $y=j(x)$ this is precisely $(f_0(x),h_0(x))$. The smooth map $(u,v)\mapsto v-h(u)$ recovers $g$ from $E$. Hence $E$ is injective and its derivative is injective, since both properties hold for $g$. Compactness then makes $E$ a smooth embedding. Returning to the original linear coordinates gives the required extension.
