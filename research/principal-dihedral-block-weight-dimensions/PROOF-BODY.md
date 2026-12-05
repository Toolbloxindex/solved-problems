### The local principal component

For each conjugacy class of $2$-subgroups choose a representative $P$ in the Sylow subgroup $S$. Write $H=N_G(P)/P$, $K=PC_G(P)/P\cong C_G(P)/Z(P)$ and $L=H/K$. The local set consists of the projective simples in the component of $kH$ cut out by the image of the Brauer idempotent. Brauer's third main theorem identifies the idempotent in the centralizer as principal. It stays principal in $kK$ because quotienting by the central $2$-subgroup $Z(P)$ induces a block correspondence.

If $|K|$ is even, a projective simple in the cut-out would restrict to a semisimple projective $K$-module with constituents in the principal block. A projective simple of a group algebra forms its own block, whereas the principal block of an even-order group contains the nonprojective trivial module. Thus this case contributes no weights. If $|K|$ is odd, the projected idempotent is the average over $K$, and coset averages identify the cut-out with $kL$.

### Why there are exactly $3-c$ weights of dimension two

For $P=S$, the centralizer has Sylow subgroup $Z(S)$, so $|K|$ is odd. The quotient $L$ has odd order and embeds in the $2$-group $\operatorname{Out}(S)$. Therefore $L=1$, and the Sylow class supplies one weight of dimension one.

For proper $P$, odd $|K|$ makes $N_S(P)/P$ a nontrivial $2$-subgroup of $L$. If $P$ is cyclic or nonabelian dihedral, its outer automorphism group is a $2$-group, so $L$ has no projective simple. For a Klein four, the Sylow centralizer is $P$ itself in every containing Sylow, so $|K|$ is odd. Now $L$ is $C_2$ or $S_3$ inside the automorphism group of $P$. The second case contributes one simple of dimension two: the two nontrivial character idempotents of the normal $C_3$ are exchanged by an involution and give a matrix algebra. These $S_3$ cases are the essential classes in the dihedral fusion system. Craven–Glesser, Theorem 5.3 and its proof, give $3-c$ such classes.

### Matching global and local dimensions

The classical principal dihedral block count gives $4-c$ global simples. A one-dimensional character $\lambda$ in the principal block has $\lambda(b_0)=1$. Coefficient evaluation on the nontrivial $S$-conjugation orbits cancels in characteristic two, so $\lambda$ also evaluates to one on the Brauer image at $S$. On the Sylow normalizer quotient this image is the average of the whole quotient, which forces the descended character to be trivial. The Frattini argument extends triviality to $G$, since $S$ is a Sylow subgroup of $\ker\lambda$. Thus the trivial global module pairs with the Sylow weight, and the remaining global modules, all of dimension at least two, pair with the $3-c$ weights of dimension two.

For $\operatorname{PSL}_2(q)$ in the stated congruences, the decomposition rows in Koshitani–Lassueur, Corollary 8.1(c)–(d), give the two global degrees $(q-1)/2$. The group has one involution class, so the two Klein-four weights give local dimensions $(1,2,2)$. The PDF includes the separate projective-linear argument for the Klein-four class split.

### Sample calculations

The accompanying archive contains exact local checks for thirteen values of $q$ and an independent projective-line calculation for five small fields. A separate exact group-algebra computation tests all three values of $c$ using $D_8\times C_3$, $S_4$ and $\mathrm{GL}_3(2)$. Published Modular Atlas tables supply the sample global degrees. The uniform result follows from the written proof.
