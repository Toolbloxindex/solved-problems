# A computer-assisted construction of a five-letter rich word with critical exponent 35/17

## Introduction

A finite word is *rich* if it has exactly one more distinct palindromic factor than its length, counting the empty word. An infinite word is rich if every finite factor is rich. The critical exponent $E(z)$ of an infinite word is the supremum of $|w|/p(w)$ over its nonempty factors $w$, where $p(w)$ is the least period. The repetition threshold $\operatorname{RT}(\mathcal C_d)$ is the infimum of $E(z)$ over infinite rich words on $d$ letters.

For $m\ge 2$, let $u_m=\varphi_m^\omega(0)$, where $\varphi_m(i)=0(i+1)$ for $0\le i<m-1$ and $\varphi_m(m-1)=0(m-1)(m-1)$. Dvořáková and Pelantová, Conjecture 3, proposed that $\operatorname{RT}(\mathcal C_d)=E^*(u_{2d-1})$, where $E^*$ is the asymptotic critical exponent. Dvořáková, Mol and Pelantová restated this as Conjecture 1.1 and proved the four-letter case, following the binary and ternary threshold proofs of Currie, Mol and Rampersad and Currie, Mol and Peltomäki, respectively. Wu constructed a five-letter rich image of $u_9$ attaining $E^*(u_9)$. [Conjecture 3](https://arxiv.org/abs/2509.06104v1) [Conjecture 1.1 and Corollary 1.6](https://arxiv.org/abs/2611.13676v1) [Theorem 1](https://arxiv.org/abs/1908.03169v4) [Theorems 1.1 and 1.2](https://arxiv.org/abs/2409.12068v2) [Theorem 2 and Table 1](https://doi.org/10.5281/zenodo.24580785)

**Theorem 1.** Let $z=\pi(u_{10})$, where the images of $0,\ldots,9$, in order, are

```text
01
011
0
02
022
022322
02234322
02234322343443432234322
0223432234344343343443432234322
022343223434434334344343234344343343443432234322
```

Then $z$ is rich and uses all five letters. Its critical exponent is $35/17$. Consequently,
$$
\operatorname{RT}(\mathcal C_5)\le \frac{35}{17}<E^*(u_9).
$$
The exact value of $\operatorname{RT}(\mathcal C_5)$ remains open.

The marker $0$ determines the cuts between images. We follow Wu's method of lifting bispecial factors and their return words through those cuts. Our contributions are the projection of $u_{10}$ and an integer invariant that bounds all long returns in its image. We verify the remaining finite factors by enumerating pairs of substituted blocks. [Sections 2--4](https://doi.org/10.5281/zenodo.24580785)

## Bispecial factors and marker cuts

Put $u=u_{10}$ and $\varphi=\varphi_{10}$. The substitution is primitive. Every image contains $0$, and the iterates of $0$ eventually contain every letter. Thus $u$ and its nonerasing image $z$ are uniformly recurrent. Also $u$ is aperiodic by the finite asymptotic exponent in [Theorem 24](https://arxiv.org/abs/2409.06849v1). If $z$ were eventually periodic, its periodic tail would repeat the gaps between consecutive zeros and the blocks in these gaps. Each image starts with a unique zero, and the images are distinct. Decoding the tail would make $u$ eventually periodic. Hence $z$ is aperiodic.

Each $\varphi(i)$ consists of a zero followed by a palindrome. Consequently $\varphi(w)0$ is a palindrome whenever $w$ is. Starting at the empty word and repeatedly applying $w\mapsto\varphi(w)0$ gives arbitrarily long palindromic prefixes of $u$. This proves reversal closure of its language. The same calculation with $\pi$ shows that $\pi(w)0$ is a palindromic prefix of $z$ for each of those prefixes $w$. Thus the language of $z$ is closed under reversal as well.

For a factor $w$, let $B(w)=\{(a,b):awb\text{ occurs}\}$. Let $L(w),R(w)$ be its sets of left and right extensions. Uniform recurrence makes them the two coordinate projections of $B(w)$. A bispecial factor has at least two extensions on both sides. By [Theorem 4(3)](https://arxiv.org/abs/2509.06104v1), to prove richness it suffices to check that the bilateral order
$$
|B(w)|-|L(w)|-|R(w)|+1
$$
is zero for each nonpalindromic bispecial factor and equals $\#\{a:(a,a)\in B(w)\}-1$ for each palindromic bispecial factor. By [Theorem 3](https://arxiv.org/abs/2108.07503v2), the critical exponent of $z$ is $1+\sup_w |w|/p_w$, where $w$ ranges over its bispecial factors and $p_w$ is the shortest distance between consecutive occurrences of $w$. The empty word contributes zero to the ratio.

Let $\theta$ denote either $\varphi$ or $\pi$. Every factor in $\theta(u)$ containing a zero has a unique form
$$
x\,\theta(w)\,0\,y,
$$
where the first and last zeros in the factor enclose the complete images in $\theta(w)$. Here $x,y$ contain no zero. For each $(a,b)\in B_u(w)$, take a proper suffix $x$ of $\theta(a)$ and a prefix $y$ of the part after the first zero in $\theta(b)0$, short enough to leave the next symbol. The symbols just before $x$ and just after the prefix $0y$ contribute one pair to the extension set of the factor. These rules enumerate all pairs. Uniform recurrence lets us take occurrences away from the initial position. If the factor is bispecial, the parent $w$ must be bispecial because each fixed adjacent parent letter determines the same extension symbol. Its palindrome status is equivalent to $w=w^{\rm rev}$ and $x=y^{\rm rev}$, by uniqueness of the cuts and reversal of $\theta(w)0$.

When $|L_u(w)|=|R_u(w)|=2$, a bispecial lift must use both letters on each side. Its left affix is therefore the longest common suffix of the two left images. Its right affix is determined by the longest common prefix of the two right images with the next zero appended. This gives a unique lift, and every occurrence of $w$ away from the start lifts to an occurrence of that factor. Two consecutive lifted occurrences are separated by the length of the image of the corresponding source return word. In particular the lift keeps two extension letters on each side, since each pair of distinct letters is separated at its first differing symbol beyond the common affix.

The source bispecial factors without a zero are the empty word and $9$. All other letters have only the neighbor $0$ on either side, and $99$ has only the neighbor $0$ on either side as well. For source lifts containing a zero, decoding strictly decreases length. We therefore start from these two factors and apply the extension rule, stopping each branch at the first state with two extensions on both sides. The starting two-sided sets are the source bigrams for the empty word and $\{(0,0),(0,9),(9,0)\}$ for $9$. These follow by observing that all source images start with zero and their nonzero tails are the single letters $1,\ldots,9$ and $99$. All of the indicated factors occur, as verified in the substituted prefix used below. The traversal yields eight branching or starting cases outside the chains and eighteen chain seeds. The extension sets and palindrome status on each chain repeat with period nine. These finite checks use the rule just described.

Every bispecial of $z$ is now covered by one of three computations. For factors omitting zero, enumerate the interior factors of $\pi(i)0$ and record their adjacent symbols. For lifts of the eight source cases outside chains, apply the rule with $\theta=\pi$. Together these give 101 exceptional factors. For lifts from chains, check the bilateral order in each of the nine states of each chain. The finite computations verify the requisite bilateral orders for all three cases. Thus $z$ is rich.

## The critical exponent

For the 101 exceptional factors, we find the shortest return length by tabulating occurrences in finite words covering all factors up to a known length. We also use this coverage to enumerate the source returns for each of the eighteen seeds. Write $S=\{0i,i0:1\le i\le 9\}\cup\{99\}$ for the legal source bigrams. They all occur in $\varphi^{10}(0)$. For each $ab\in S$, use the block pair $\varphi^{12}(ab)$ and its projected image. If the shortest tile has length $L$, a factor of length at most $L+1$ lies in at most two consecutive tiles. These block pairs therefore cover every source factor through length 4,115 and every projected factor through length 10,806.

For an exceptional nonempty factor $w$, find the minimum distance $p$ between consecutive occurrences within the projected block pairs. The computation checks $|w|+p\le 10806$. Any shorter occurrence distance would give a complete return inside a block pair, so the minimum is global. For each seed $s$, compute the greatest length $A_s$ of a factor of a source block pair that avoids $s$, by inspecting the prefixes, suffixes and gaps around the overlapping occurrences of $s$. The computation checks $A_s+2\le4115$. An $s$-avoiding factor of length $A_s+1$ would be covered and contradict the maximum. Deleting the first and last symbols of a complete return produces an $s$-avoiding factor. Hence all complete returns to $s$, including overlapping ones, occur in the block pairs. Each seed has ten distinct source return words. The check of exceptional projected factors gives $17|w|\le18p_w$.

It remains to bound the chain ratios. Fix a seed and one source return word. Let $v_n$ and $r_n$ be the column vectors of letter counts of the source bispecial and the corresponding source return word after $n$ lifts. The incidence matrix $M$ of $\varphi$ has action
$$
M(t_0,\ldots,t_9)^t=\bigl(\sum_i t_i,t_0,\ldots,t_7,t_8+2t_9\bigr)^t.
$$
The unique source lift has the form $x\varphi(w)0y$, where $x,y$ are empty or $9$. Put $b_n=|x|+|y|$. Then
$$
v_{n+1}=Mv_n+e_0+b_ne_9,\qquad r_{n+1}=Mr_n.
$$
The projected length and return length are $hv_n+a_n$ and $hr_n$, where $h=(2,3,1,2,3,6,8,23,31,48)$ and $a_n$ counts the two projected affixes and the final marker. The finite state check gives $a_n\le49$ in every chain.

Define $D_n=18r_n-17v_n$. The needed inequality is $hD_n\ge17a_n$. The computation verifies this inequality up to a step at which $D_n\ge17\mathbf 1$ coordinatewise. Such a step occurs by step 49 for each of the 180 seed-return pairs. To propagate it, observe that
$$
M\mathbf1-\mathbf1=9e_0+2e_9\ge e_0+b_ne_9.
$$
Since $M$ is nonnegative, the recursion $D_{n+1}=MD_n-17(e_0+b_ne_9)$ preserves $D_n\ge17\mathbf1$. This supplies $hD_n\ge17\sum_i h_i\ge17a_n$ thereafter. The return formula now gives $E(z)\le35/17$.

The factor `20101101001011010201011010010110102` starts at zero-based offset 34 in $\pi(\varphi^5(0))$. It has length 35 and period 17. This gives $E(z)\ge35/17$ and proves equality.

Finally, [equation (7) and Theorem 24](https://arxiv.org/abs/2409.06849v1) give $E^*(u_9)=1+1/(3-\Lambda)$, where $\Lambda\in(2,3)$ solves $\Lambda^4(\Lambda-2)=1$. Since $37^4<18^5$, the increasing function $x^4(x-2)$ on $[2,3]$ gives $\Lambda>37/18$. Therefore $E^*(u_9)>1+18/17=35/17$, completing the proof of Theorem 1.

