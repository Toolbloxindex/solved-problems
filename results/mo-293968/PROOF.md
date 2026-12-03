# A tensor product of étale direct images with nonzero support at a codimension-two point

Let $i:Z\hookrightarrow X$ be closed with open complement $j:U\hookrightarrow X$. The sheaf tensor $j_*A\otimes_{\mathbb Z}i_*B$ can be nonzero even when the local ring of $X$ along $Z$ has Krull dimension at least two.

## Proof

Take $X=\operatorname{Spec}\mathbb Q[[x,y]]$ and take $Z$ to be its closed point. The chain of prime ideals $(0)\subset(x)\subset(x,y)$ gives the required dimension bound at that point. The open complement is dense, since it contains the generic point of the integral scheme $X$.

On each of the small étale sites of $U$ and $Z$, take the sheaf assigning to an étale scheme $T$ the abelian group of all functions from its underlying set of points to $\mathbb Z$. These functions form a sheaf: a jointly surjective étale covering gives functions on all points, and compatibility on the fiber products says that their values on any two lifts of a common point agree. Such lifts are compared by a point of the fiber product, which exists because their residue fields are extensions of a common field and their tensor product is nonzero.

On $X$, take the tensor of the constant-one section of the direct image from $U$ with the constant-one section of the direct image from $Z$. Suppose this section becomes zero upon sheafifying the pointwise tensor. Then an étale cover of $X$ makes it vanish on every member of that cover. Choose a member $T$ with a point over $Z$. The pullback $T\times_X Z$ is nonempty. The image of $T$ in $X$ is nonempty and open because the map is étale, so it meets the dense open $U$. Thus $T\times_X U$ is nonempty as well.

Evaluation at one point of each of these pullbacks gives linear maps from the two section groups to $\mathbb Z$. On the restricted tensor they give $1\otimes1$, which maps to $1$ in $\mathbb Z\otimes_{\mathbb Z}\mathbb Z\cong\mathbb Z$. Therefore the tensor does not restrict to zero on $T$, a contradiction. The sheafified tensor has a nonzero section and is nonzero.

[Source problem on MathOverflow](https://mathoverflow.net/questions/293968)
