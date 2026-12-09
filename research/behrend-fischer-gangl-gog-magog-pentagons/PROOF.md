## 1. Introduction

Zeilberger proved the equinumerosity of Gog and Magog trapezoids of arbitrary order and width. Ayyer, Behrend and Fischer showed that alternating sign triangles and alternating sign matrices have the same total count. In Fischer's 2019 paper, Roger E. Behrend proposed a joint refinement that includes cutoffs at both ends. Gangl identified the triangle side with Magog pentagons and stated the unweighted comparison with Gog pentagons as Conjecture 6.6. Gangl's Corollary 6.3 settles the comparison with the left cutoff absent. [Zeilberger, Lemma 1](https://doi.org/10.37236/1271) · [Ayyer, Behrend and Fischer, Theorem 1.2 and §5.5](https://arxiv.org/pdf/1611.03823v2) · [Fischer, §8](https://arxiv.org/pdf/1804.03630v1#page=21) · [Gangl, Theorem 2.8 and §6](https://arxiv.org/pdf/2309.15043v2)

**Theorem 1.** For integers $n\ge5$ and $k\ge2$ with $k=n-3$ or $k=n-4$, the $(n,k,3)$-Gog pentagons and the $(n,k,n+k-4)$-Magog pentagons have the same cardinality. These are the cases $l=2$, $r=2n-5$ or $r=2n-6$ of Conjecture 6.6. For $k=n-3$, the common cardinality is
$$
 A_n-2nA_{n-1}+(2n-1)A_{n-2},\qquad
 A_j=\prod_{i=0}^{j-1}\frac{(3i+1)!}{(j+i)!}.
$$

Proposition 2 also reduces the conjecture at left cutoff two, for every admissible width, to equality of first moments on arrays of one smaller order. The proof starts with the trapezoid comparison of Zeilberger and Gangl. Bettinelli gives a bijection for ordinary trapezoids of width two. [Bettinelli, §§3–4](https://arxiv.org/pdf/1512.03305v2)

The matrix and triangle counts each begin with the corresponding one-sided count. We subtract the arrays with a nonzero entry in either of the first two positions of the left cutoff. Deletion gives the contributions at the first position as ordinary one-sided counts. At the second position, the number of preimages becomes a linear function of boundary positions in smaller arrays. Reflection evaluates the sums for equal cuts. For the adjacent unequal cuts, we apply the deletions a second time and use generating functions for the top position of an alternating sign triangle and for the positions of two boundary entries of a matrix. The unrestricted matrix deletion is due to Behrend. The contribution here is to track the opposite cutoff in the matrix deletion and pair its weighted count with the triangle deletion. [Behrend, §2.1](https://arxiv.org/pdf/1203.3187v3) · [Ayyer, Behrend and Fischer, §5.5](https://arxiv.org/pdf/1611.03823v2)

## 2. Arrays and boundary positions

An alternating sign matrix (ASM) of order $m$ has entries in $\{0,1,-1\}$, with alternating nonzero entries and sum $1$ in each row and column. An alternating sign triangle (AST) of order $m$ has row $i$ in physical columns $i,\ldots,2m-i$, with entries in $\{0,1,-1\}$, alternating nonzero entries in rows and columns, row sums $1$, and first nonzero entry $1$ in each nonzero column. Each has a unique $1$ in the top row. An ASM also has a unique $1$ in the first column. Use one-based physical columns throughout.

Let $\mathcal A_{m,k}$ be the ASMs of order $m$ with $a_{i,j}=0$ whenever $j-i>k$. Let $\mathcal T_{m,k}$ be the ASTs of order $m$ with columns $j>m+k$ zero. For $B\in\mathcal A_{m,k}$, write $p(B)$ for its top-row position and $s(B)$ for the row of its first-column $1$. For $C\in\mathcal T_{m,k}$, write $q(C)$ for its top-row position. Write $A_m$ for the common unrestricted count, as evaluated by the ASM theorem and the AST enumeration theorem. [Zeilberger, Alternating Sign Matrix Theorem](https://doi.org/10.37236/1271) · [Ayyer, Behrend and Fischer, Theorem 1.2 and §5.5](https://arxiv.org/pdf/1611.03823v2)

An order-$n$ Gog trapezoid of width $k$ retains the first $k$ columns of a left-aligned triangular array whose row $i$ has length $n+1-i$. Its positive entries increase strictly along rows and weakly down columns and along diagonals from lower left to upper right. The rightmost retained column satisfies $a_{i,k}\le i+k-1$. A size-three Gog pentagon fixes every retained position with $i+j\le4$ to $a_{i,j}=j$. [Gangl, Definitions 6.1 and 6.5](https://arxiv.org/pdf/2309.15043v2)

Take $2\le k\le n-3$ and put $r=n+k-2$. The right cutoff on the supporting arrays is $n-1-k$. The $(n,k,3)$-Gog pentagons correspond to $\mathcal A_{n,k}$ with $a_{1,1}=a_{1,2}=a_{2,1}=0$. To see this, list the columns with suffix sum $1$ in rows $i,\ldots,n$, for each $i$, in increasing order. The lists interlace because the difference of the counts up to any column in two successive lists is a row prefix sum, hence $0$ or $1$. Conversely, these inequalities on the counts recover an ASM by taking successive differences of the column indicators. In row $i$, the matrix condition forces every column $c\ge i+k$ to have suffix sum $1$, so the entries beyond position $k$ are $i+j-1$ at position $j$. Conversely, these fixed entries in rows $i$ and $i+1$ give $a_{i,c}=0$ for $c>i+k$. They complete any width-$k$ Gog trapezoid uniquely: the cap on column $k$ ensures both the strict row inequality and the diagonal interlacing across the join. The three left zero entries fix the first two positions of row $2$ and the first position of row $3$ to their column indices. These entries and the automatic first row are exactly the size-three corner. [Gangl, Definitions 6.1 and 6.5 and the correspondence in §6](https://arxiv.org/pdf/2309.15043v2)

In a Magog triangle, the cell in row $i$ and column $c$ has index $1\le i\le n$, $i\le c\le n$. The entries are positive, weakly increasing to the right and weakly decreasing down columns, with top entries bounded by $a_{1,c}\le c$. An $(n,k,d)$-Magog pentagon keeps the top $k$ rows and the first $d$ northwest-to-southeast diagonals counted from top right. [Gangl, Definitions 2.5–2.6](https://arxiv.org/pdf/2309.15043v2)

The $(n,k,r-2)$-Magog pentagons are equinumerous with the members of $\mathcal T_{n,k}$ with their first two columns zero. Indeed, Gangl labels the noncentral AST columns starting at zero. The first two physical columns have labels $0,1$, and physical column $n+k$ has label $r$. The hypotheses of Theorem 2.8 hold since $2\le k\le n-3$. Summing that theorem over its statistic gives the stated equality of counts. The same comparison with no left cut identifies $\mathcal T_{n,k}$ with ordinary $(n,k)$-Magog trapezoids in cardinality. Zeilberger's Lemma 1 then gives $|\mathcal A_{n,k}|=|\mathcal T_{n,k}|$. It gives the same equality at order $n-1$ and width $k$. [Gangl, Definition 2.3, Theorem 2.8 and Corollaries 6.2–6.3](https://arxiv.org/pdf/2309.15043v2) · [Zeilberger, Lemma 1](https://doi.org/10.37236/1271)

## 3. Deletion at the left boundary

**Proposition 2.** For $2\le k\le n-3$, the number of arrays in $\mathcal A_{n,k}$ with $a_{1,1}=0$ and at least one of $a_{1,2},a_{2,1}$ nonzero is
$$
 \sum_{B\in\mathcal A_{n-1,k}}
     \bigl(s(B)+p(B)-1-\mathbf 1_{\{p(B)=k+1\}}\bigr).
 \tag{1}
$$
The number in $\mathcal T_{n,k}$ with the first column zero and the second nonzero is
$$
 \sum_{\substack{C\in\mathcal T_{n-1,k}\\q(C)>1}} q(C).
 \tag{2}
$$
Thus equality in Conjecture 6.6 at $l=2$ and width $k$ is equivalent to equality of (1) and (2).

**Proof.** We use the transpose of Behrend's matrix deletion in §2.1, recording the surviving right cutoff and the inverse multiplicity. Consider first an ASM with a $1$ at $(1,2)$. [Behrend, §2.1](https://arxiv.org/pdf/1203.3187v3) Delete the first row and add columns $1$ and $2$ into one column. The first two entries of each remaining row can have the forms $(0,0),(1,0),(0,1),(1,-1)$. Their sums give one $1$ in the merged column, and shortening each row preserves its alternating nonzero entries. The result is an ASM. All entries in columns $j\ge2$ of the smaller matrix came from $(i+1,j+1)$, so the upper-right condition is preserved. The restored first two columns and the new top-row $1$ also respect this condition for $k\ge2$.

For each smaller ASM $B$, the inverse has $s(B)$ choices. If the $1$ in the merged column is split into $(1,0)$, all other pairs are $(0,0)$. Otherwise it splits into $(0,1)$ and exactly one earlier row splits into $(1,-1)$, to keep the second column alternating after the restored first-row $1$. Each earlier row works because the inserted pair precedes the remaining nonzero entries of a row that starts with $1$. Equivalently, the unique $1$ of the restored first column can be in row $t+1$ for any $1\le t\le s(B)$.

For matrices with $a_{2,1}=1$ and $a_{1,2}=0$, use the transposed operation: delete column $1$ and add rows $1$ and $2$. Without the upper-right restriction the inverse chooses the first-row $1$ in column $t+1$, for $1\le t\le p(B)$. The restored second row has its first $1$ in column $1$. When $t=p(B)$ it has no other nonzero entries. When $t<p(B)$ it also has $-1$ in column $t+1$ and $1$ in column $p(B)+1$. In the latter case these entries are allowed because $p(B)\le k+1$, and the top-row position is allowed since $t\le k$. In the former case the top-row bound excludes $t=p(B)=k+1$. The condition $a_{1,2}=0$ excludes $t=1$, which is always allowed by the right cutoff. Every other entry shifts both indices by one. This proves (1).

In an AST with its first column zero, a nonzero second column has a single $1$ in the first or the second row: column $2$ has only these two cells, and the second-row cell is that row's leftmost. If the $1$ is in the first row, delete that row and discard the two outer physical columns. The resulting triangle has $q(C)>1$, since the second-row cell in the original column $2$ was zero. Inserting a first row with a $1$ at physical column $2$ gives the unique inverse for every such $C$.

If the $1$ is in the second row, merge the first two rows by adding them and omit the entry in physical column $2$. Retain physical columns $2,\ldots,2n-2$, with a zero in the first of them, and relabel by subtracting one. The old outermost columns were both zero. Before omitting the $1$ in column $2$, the sums of the first two rows have exactly two $1$'s: their entries are column prefix sums in $\{0,1\}$ and their total is $2$. The other $1$ is at column $q(C)+1$, where $q(C)>1$. Lower rows shift one row up and one column left. The result is an AST since the merged top row has one $1$, and column alternation follows from the same column prefix sums, with the old column $2$ now identically zero. The right bound becomes $(n-1)+k$. Conversely, choose the original top-row position $u$ anywhere in $3,\ldots,q(C)+1$. If $u=q(C)+1$, the second row has just its $1$ in column $2$. If $3\le u<q(C)+1$, it has entries $1,-1,1$ at $2,u,q(C)+1$. These are all possibilities by the second row's alternation, and each restores the column prefix sums and respects the right cutoff. This gives $q(C)-1$ preimages, for a total of $q(C)$ over the two types. This proves (2).

Finally, an ASM with $a_{1,1}=1$ gives a member of $\mathcal A_{n-1,k}$ by deletion of row and column $1$. An AST with a nonzero first column gives a member of $\mathcal T_{n-1,k}$ by deletion of its first row and the two outer columns. Both maps invert by inserting a $1$ at the old top-left position. Since the unrestricted-left counts agree in both orders by Section 2, the required equality is exactly (1) equal to (2). $\square$

## 4. Evaluation for equal cuts

Put $N=n-1$ and $k=n-3=N-2$. In (2), the summation is over ASTs of order $N$ with both outermost columns zero. Reflection sends $q$ to $2N-q$, so the sum is $N$ times the cardinality of this set. A $1$ in either outermost column uses the first row and leaves an unrestricted order-$(N-1)$ AST after deletion. The two events are disjoint. Thus (2) is
$$
 N(A_N-2A_{N-1}). \tag{3}
$$

In (1), the smaller matrices are all ASMs of order $N$ with zero at $(1,N)$. Over all unrestricted ASMs of order $N$, row and column reflections show that the sum of $s+p-1$ is $NA_N$. Removing those with a $1$ at $(1,N)$ subtracts $\tfrac32 N A_{N-1}$: delete the first row and last column to get any ASM of order $N-1$, whose first-column $1$ has mean row $N/2$. In the removed matrices $s+p-1$ is this smaller row index plus $N$.

The indicator in (1) contributes the number of ASMs with $p=N-1$. This is $\tfrac N2 A_{N-1}$: reflect horizontally to make $p=2$, and use the unrestricted first-row deletion in Proposition 2. The smaller first-column row index has mean $N/2$. All matrices with $p=N-1$ already have zero at $(1,N)$. Hence (1) is also (3).

For the common count before the left cut, $|\mathcal A_{n,n-3}|$ counts the ASMs with the first two upper-right diagonals zero. Horizontal reflection turns these into the same zero conditions at the left. From the unrestricted order-$n$ matrices, the loss from the upper-left entry is $A_N$. The loss from the next diagonal with $a_{1,1}=0$ is $NA_N$: the two unrestricted ASM reconstructions in Proposition 2 give $s+p-1$ preimages per smaller matrix, and reflection gives its mean $N$. Therefore $|\mathcal A_{n,n-3}|=A_n-nA_N$.

Imposing the left cut loses $A_N-A_{N-1}$ from the upper-left entry, since $\mathcal A_{N,N-2}$ excludes just the upper-right corner $1$, and (3) from the next diagonal. Subtracting gives
$$
 (A_n-nA_N)-(A_N-A_{N-1})-N(A_N-2A_{N-1})
 =A_n-2nA_{n-1}+(2n-1)A_{n-2}.
$$
This proves Theorem 1 when $k=n-3$.

## 5. Evaluation when the right cut has size three

Take $n\ge6$, set $N=n-1$, $m=N-1$, and put $k=n-4=N-3$. In this section let $F=A_m$ and $J=A_{m-1}$. Write $A(j,i)$ for the number of unrestricted ASMs of order $j$ with their top $1$ in column $i$, and put $H=A(N,3)$. In unrestricted ASMs of order $m$, let $p,s,h$ be the positions of the top, left and right $1$'s respectively, with $s,h$ measured by row. Set
$$
 U=\sum p^2,\qquad V=\sum ps,\qquad W=\sum sh .
$$
Each of $\sum p,\sum s,\sum h$ equals $NF/2$ by reflection. Also $\sum ph=N^2F/2-V$, by left-right reflection. Let $S=N(A_N-2F)$, the common value of (1) and (2) for width $N-2$.

### The matrix sum

In (1) at width $N-2$, first restore the subtracted indicator for $p=N-1$. This adds $NF/2$, by the first-row deletion used in Section 4. We then exclude the new right boundary events from the weight $s+p-1$ and subtract the new indicator for $p=N-2$.

To count the excluded weight, reflect the order-$N$ matrix horizontally. It now has zero at $(1,1)$ and either a $1$ at $(1,2)$, or a $1$ at $(2,1)$ with $(1,2)$ zero. The weight $s+p-1$ before reflection equals $N+h_D-p_D$ in the reflected matrix $D$, where $h_D$ is the right-column row and $p_D$ the top-row column.

In the first case, each order-$m$ matrix contributes $s$ preimages, each of weight $N+h-1$, since $p_D=2$ and $h_D=h+1$. In the second case, the inverse in Proposition 2 chooses $2\le t\le p$, where $p_D=t+1$. The right-column $1$ moves down by one row except when $t=p=m$, in which case it stays in row $1$. The summed weight for these preimages is
$$
 (p-1)(N+h)-\frac{p(p+1)}2+1-\mathbf 1_{\{p=m\}}.
$$
Thus the total excluded weight is
$$
 I=(3N-\tfrac52)\tfrac{NF}{2}+W-V-\tfrac12 U-(N-1)F-J.
$$
Here the final $J$ is $A(m,m)$, by deletion at the upper-right corner.

The new indicator for $p=N-2$ counts the matrices still allowed at width $N-3$. Upon reflection they have top position three. Of all $H$ matrices with that top position, the forbidden ones have a $1$ at $(2,1)$. Their inverse has $t=2$ and is available for each smaller matrix with $p\ge2$, giving $F-J$ excluded matrices. Therefore (1) at the new width is
$$
 S+\tfrac{NF}2-I-(H-F+J)
 =S+(\tfrac{11}4N-\tfrac32 N^2)F-W+V+\tfrac12 U-H. \tag{4}
$$

### The triangle sum

For (2), initially both outermost columns of the order-$N$ AST are zero. Reflect to make the new column to be excluded the second physical column at the left. The weight before reflection is $2N$ minus the top position after reflection. Apply the two triangle deletions of Proposition 2. They apply with only the rightmost column required zero, which removes one outer column under deletion and leaves no right cutoff on the smaller triangle. In the first case the top position after reflection is $2$, giving excluded weight $2m(F-J)$. In the second case, for an order-$m$ triangle with top position $q>1$, the reflected top position in the inverse runs from $3$ to $q+1$. The total excluded weight over that fiber is
$$
 \sum_{u=3}^{q+1}(2N-u)=(2N-\tfrac32)q-\tfrac12 q^2-2m.
$$
This polynomial also vanishes at $q=1$, so we may sum it over all order-$m$ triangles. Reflection gives $\sum q=mF$.

To evaluate $\sum q^2$, use the identity in Ayyer, Behrend and Fischer, §5.5, for the unrestricted generating functions $K_T(x)=\sum x^{q-1}$ and $K_A(x)=\sum x^{p+s-2}$:
$$
 (2-x)x^2K_T(x)=(x^2-x+1)K_A(x)+(1-x)(x^{2m}-1)J .
$$
At $x=1$, both generating functions have value $F$ and the two prefactors have derivative $1$. Their first derivatives therefore agree. The second derivatives differ by $K_T''(1)-K_A''(1)=4F-4mJ$. It follows that
$$
 \sum q^2=\sum(p+s-1)^2+4F-4mJ
          =2U+2V+(5-2N)F-4mJ .
$$
Subtracting the excluded weights from $S$ gives (2) at the new width:
$$
 S+2mJ-(2N-\tfrac32)mF+\tfrac12\sum q^2
   =S+(-2N^2+\tfrac52N+1)F+U+V. \tag{5}
$$
[Ayyer, Behrend and Fischer, §5.5](https://arxiv.org/pdf/1611.03823v2)

### The opposite-boundary identity

The difference of (4) and (5) is $(N^2/2+N/4-1)F-W-U/2-H$. We now evaluate $W+U/2+H$.

Let $f_j(x)$ be the normalized top-position generating polynomial of order-$j$ ASMs with exponent $p-1$. Write $a_j=[u]f_j(1+u)=(j-1)/2$ and $b_j=[u^2]f_j(1+u)$. Let $D_m(x,y)$ be the normalized opposite-boundary polynomial with exponents $s-1,m-h$ in order $m$. By transposing the matrices these are the top and bottom exponents in Behrend's notation. Equation (44) of Behrend's paper, which credits Stroganov, becomes
$$
 (x-y)D_m(x,y)=(x-1)y f_m(x)f_{m-1}(y)
                         -x(y-1)f_{m-1}(x)f_m(y).
$$
Since $D_m(x,1)=f_m(x)$, the coefficient of $u^2v$ at $x=1+u,\ y=1+v$ gives
$$
 [uv]D_m(1+u,1+v)=b_m+a_m(1+a_{m-1})-a_{m-1}-b_{m-1}.
$$
The left side is $F^{-1}\sum(s-1)(m-h)=(m^2+1)/2-W/F$. Also $U/F=2b_m+3a_m+1$ since $p^2=2\binom{p-1}{2}+3(p-1)+1$. Substitution cancels $b_m$ and gives
$$
 (W+U/2)/F=\frac{m^2+6m-3}{4}+b_{m-1}.
$$
[Behrend, equations (3), (9) and (44)](https://arxiv.org/pdf/1203.3187v3) · [Stroganov, §5, equation (34)](https://arxiv.org/pdf/math-ph/0204042v3#page=14)

The refined ASM theorem gives
$$
 b_j=\frac{\binom{j+1}{2}\binom{3j-2}{j-3}}{\binom{3j-2}{j-1}}
     =\frac{(j+1)(j-1)(j-2)}{4(2j+1)}.
$$
Indeed, for the first equality use the refined top-position probabilities
$\binom{j-1+i}{j-1}\binom{2j-2-i}{j-1}/\binom{3j-2}{j-1}$ for $p-1=i$. Multiplying by $\binom{i}{2}$ replaces the first binomial by $\binom{j+1}{2}\binom{j-1+i}{j+1}$. The sum is the binomial convolution. The same theorem, dividing the count in column three by the count $F$ in column one, gives
$$
 H/F=\frac{(m+2)(m+1)(m-1)}{4(2m-1)}
     =\frac{m^2-m+2}{4}-b_{m-1}.
$$
Thus $(W+U/2+H)/F=N^2/2+N/4-1$. Equations (4) and (5) agree, proving Theorem 1 at $k=n-4$. For $2<k<n-4$, the remaining $l=2$ assertion is the first-moment identity (1) equal to (2). [Zeilberger, Main Theorem](https://arxiv.org/pdf/math/9606224v1#page=1)
