# Every finite planar cover of $K_{1,2,2,2}$ has fold at least 30

**Theorem.** Every finite planar cover of $K_{1,2,2,2}$ has positive fold divisible by six and fold at least 30. In particular, folds 26 and 28 are impossible.

## Source and scope

Josse van Dobben de Bruyn announced six-divisibility on 23 June 2025 at GEMS for joint work with David E. Roberson, with credit to related work by Slofstra and Zhang. The archived witness is an independent reconstruction of the announced result. The original proof route was unavailable for comparison. With Version 6, the announcement already implies the bound of 30. [Dated announcement](https://www.savbb.sk/conf/gems25/abstracts.html)

Version 7 credits the 2025 announcement, which already excludes folds 14, 16, 20, 22, 26 and 28. Earlier editions retain their version DOIs, including the independent exclusions at folds 18 and 24.

## Proof

A planar cover here is a finite simple planar graph with a surjective graph homomorphism inducing a bijection on each vertex's neighborhood. The fold is the common fibre size over the connected base.

Label the base from 0 to 6, with apex 6 and opposite pairs $05,14,23$. Orient its 18 edges from smaller to larger labels. Take $E=\mathbb F_3^{12}$ and let $A$ be the additive group of polynomials on $E$ of total degree at most two. In the group with product $(f,a)(g,b)=(f+g(\cdot+a),a+b)$, the constant phase $J=(1,0)$ is central of order three.

The archived witness assigns an element to each oriented edge. Each edge element has cube one. Incident elements commute, and each signed vertex product, with entering edges positive, is $J$ at the apex and the identity elsewhere. Slofstra–Zhang's Lemma 3.10 applies to this connected simple base with total vertex weight one. For a planar cover of fold $n$ it gives $J^n=1$, hence $3\mid n$. The base has 18 edges and seven vertices, so it is nonplanar. Archdeacon–Richter parity gives $2\mid n$. These arguments apply to each connected component, whose folds add. Since Version 6 excludes positive folds below 26, the first remaining multiple of six is 30. [Incidence systems, Lemma 3.10](https://arxiv.org/html/2412.10305v2#S3) · [Parity](https://doi.org/10.1002/jgt.3190140208) · [Version 6](https://doi.org/10.5281/zenodo.24854580)

### Structural analysis

In the semi-cover reduction for a minimum-fold cover, let $L$ be the total length of long octahedral triangle lifts and $s_{\min}$ the minimum core score $h+t$ among the extractions. The extraction argument gives $6n+3\le L\le24(n-s_{\min})$. For even $n\ge10$ the tightened score cutoff is $\lfloor3n/4\rfloor-1$. For even $n\ge6$ some extraction has $h<n/2$. Every semi-cover from Annor–Nikolayevsky–Payne Lemma 4 has $t\ge h/2+1$. The accompanying structural analysis gives the proofs and reconciles the score cutoffs, strata, post-Hall counts and CPU receipts for folds 14 through 30. The historical complete post-Hall counts from folds 14 through 24 fit a factor of 5.13 per two folds. The counts at higher folds cover selected branches and a sample. [Semi-cover reduction](https://arxiv.org/html/2311.01672v2)

The first remaining general single-defect case has one positive triangle in a bounded zero face. At fold 30 the checks cover the $(h,t)=(12,7)$ stratum and the corrected two-uncovered-pair branch of $(12,8)$. The earlier port-allocation filter inverted exterior eligibility in two other branches. Those branches require corrected replays. Fold 30 and the existence of a finite planar cover remain open.

[Full structural analysis and growth table](https://github.com/Toolbloxindex/solved-problems/blob/main/research/negami-fold14/edition-v7/RESULT-v7.md)

## Credits and license

Seiya Negami posed the planar cover conjecture. Statement for this edition by Tomás Correia.

OpenAI Codex (GPT-6 family) reconstructed the witness, developed the structural reductions, wrote and ran checkers, prepared the exposition and independently red-teamed the result. Claude directed the campaign. OpenAI Codex prepared this edition. The author takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
