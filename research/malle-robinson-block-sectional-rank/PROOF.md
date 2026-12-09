# Two unipotent 2-block families of E₈(q)

Let $q$ be an odd prime power and let $B$ be a unipotent 2-block of
$E_8(q)$ in row 3 or 8 of Enguehard's table. A defect group $D$ of $B$
is isomorphic to a Sylow 2-subgroup of $G_2(q)$, has centre of order two,
and has sectional rank four. Each block contains at most fourteen irreducible
Brauer characters and satisfies the strict Malle–Robinson bound.
The theorem concerns these two families. The general conjecture and the exact
character counts in these families remain open.

The full argument is in the preprint. The steps below summarize the proof.

Write $q\equiv\epsilon\pmod4$ with $\epsilon\in\{1,-1\}$, and let $m=(q-\epsilon)_2\ge4$ be the largest power of two dividing $q-\epsilon$.

### The defect group

The Levi Brauer pair gives a normal torus $A\cong C_m^2$ in the defect group, with quotient of order four. A cocharacter calculation gives generators acting on $A$ by inversion and interchange. Use the Chevalley representative $n$ of the longest Weyl element. Its square is central and hence trivial in the algebraic group of type $E_8$. It is rational for both Frobenius models of the Levi. An inversion lift in the defect group is $r=ln$, where $l$ lies in the rational Levi. Its square lies in $A$. The image of $l$ in the quotient of the Levi by its derived subgroup cancels the image of $nln^{-1}$, since $n$ induces inversion. That quotient map is injective on $A$, so $r^2=1$.

Write the torus $A$ additively. Adjust an interchange lift by a torus element to make its square trivial, using the norm map onto the diagonal. Its commutator with $r$ is antidiagonal, so a second torus adjustment to $r$ makes the lifts commute and preserves $r^2$. The resulting split group has the same presentation as a Sylow $2$-subgroup of $G_2(q)$. The centre consists of the common fixed points on $A$, the identity and the diagonal involution.

Let $A_{\mathrm{ev}}$ be the torus subgroup of even coordinate sum. Adjoin the two normalized lifts and quotient by $2A_{\mathrm{ev}}$. The two actions become trivial and the resulting section is elementary abelian of order $16$. Every subgroup of the defect group needs at most two generators from the torus and two lifts from the quotient, so the sectional rank is four.

### The Brauer character bound

Project the span from Hollenbach's Theorem 6.1 onto the Brauer character space of one block. The identity Lusztig series contributes six ordinary characters. The centralizer condition in Kessar and Malle rules out all other series in the spanning set except the involution series of type $E_7A_1$. Ruhstorfer counts four characters in that series for each cuspidal label. Allowing both labels bounds the dimension of the Brauer character space by $6+2\cdot4=14<16$.

The PDF gives the rational Levi calculation, the basis for the interchange action, and the block-by-block use of the spanning theorem. The companion archive gives the root-lattice and finite extension checks.

The proofs use [Enguehard, Théorème A and p. 358](https://doi.org/10.1006/jabr.2000.8318),
[Hollenbach, Theorems 6.1 and 6.2 in the 2019 preprint](https://arxiv.org/pdf/1907.10353v1#page=17),
[Kessar and Malle, Proposition 7.2 and Table 10](https://doi.org/10.1112/jlms.70076),
and [Ruhstorfer, §7 in the 2022 preprint](https://arxiv.org/html/2204.06373v1#S7).

OpenAI Codex (GPT-6) developed the proof, code and exposition, and independently reviewed the result
in a separate session. The exact Python checks are covered in [the replay notes](REPLAY.md).
Specialist review and Lean kernel verification are pending.
