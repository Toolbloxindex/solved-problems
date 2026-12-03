# Local sections in affine general position on arbitrarily small disks

Let $E\to M$ be a real vector bundle of rank $n$ on a compact metrizable manifold. For every $\epsilon>0$ there is a family of closed coordinate disks, each lying in some metric ball of radius $\epsilon$, whose interiors cover $M$, with a continuous section over each disk. At any common point of at most $n+1$ distinct disks, their section values are affinely independent.

## Sections on finitely many layers of patches

Fix a number $k$ of layers. We first construct finitely many closed patches for each layer, with interiors covering $M$ in every layer. The assigned local sections will be affinely independent at any point shared by at most $n+1$ patches of distinct layers.

Suppose some layers are already constructed and take a point $x\in M$. Among the earlier patches containing $x$, take every family of at most $n$ patches with distinct layers. At $x$ its existing values are affinely independent, so their affine span is a proper affine subspace of the fiber. There are finitely many such spans. Choose a vector outside their union, which is possible over the infinite field $\mathbb R$. In a local trivialization this vector gives a local continuous section. Shrink the neighborhood to avoid all previous closed patches that do not contain $x$. For each of the remaining finitely many families, affine independence after adjoining the new vector persists on a neighborhood: it is detected by a nonzero minor of the matrix of values with an extra coordinate one. Choose a closed coordinate patch inside this neighborhood whose interior contains $x$. Compactness extracts finitely many such interiors covering $M$. Make this the next layer. No comparison among patches of the same layer is required, so all these choices can be made from the preceding layers alone.

## A colored refinement by disks

Take finitely many coordinate charts with smaller relatively compact open subsets still covering $M$. There is an integer $k$ depending only on the number of these charts and on the dimension, with the following property. Every open cover admits a closed disk refinement with interiors covering $M$ and with $k$ colors such that two distinct disks of the same color are disjoint. In each chart use a lattice of mesh $a$ and closed balls of radius $(\dim M+1)a$. Their interiors cover the smaller chart. Choose $a$ small enough that the balls needed there remain in the chart and refine the given open cover, by a Lebesgue number on the compact smaller region. Color lattice centers by their coordinates modulo an integer greater than $2(\dim M+1)$, and include the chart index in the color. Distinct centers of the same color are farther than twice the radius. The number of colors is independent of the mesh size.

Construct the $k$ layers above. Refine the cover consisting of intersections of one patch interior from each layer, further intersected with metric balls of radius $\epsilon$. For each disk assign the section of the patch of its color that contains the disk. Disks meeting at a point have distinct colors. Their section values are therefore values from distinct layers and have the required affine independence whenever at most $n+1$ are considered.

[Source problem on MathOverflow](https://mathoverflow.net/questions/445547)
