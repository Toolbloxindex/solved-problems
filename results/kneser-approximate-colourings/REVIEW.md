# Independent review of the Kneser edge-density bounds

## Exact claim

For every positive even k, any five-colouring of the k-subsets of a 4k-set leaves at least a 1/70 fraction of disjoint pairs monochromatic. Equality occurs at k=2. For every fixed positive number of colours there is a positive lower bound at all sufficiently large k. For five colours the proof gives 1/2100 for every k≥10. Taking epsilon equal to 1/140 already refutes the five-colour assertion on the even subsequence. The source’s weaker application involving a family of orientations on four-cliques remains open in this work. [Original question, 15 May 2024](https://mathoverflow.net/questions/471291)

## Closest prior work

The finite sharp example has a public antecedent. On 11 May 2019 Jane Cooper gave the upper-bound colouring for one fewer than the Kneser chromatic number and asked for equality for pairs. On 18 May Jake supplied the Schrijver-subgraph argument for the matching lower bound. At eight points these give the three-edge optimum used here. Kiselev and Kupavskii also described averaging permuted Schrijver subgraphs to lower-bound the number of monochromatic edges. [Cooper’s question and Jake’s answer](https://math.stackexchange.com/questions/3222356/minimal-number-of-monochromatic-edges-in-a-under-colored-kneser-graph/3230362#3230362) · [Kiselev and Kupavskii, Problem 4](https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/download/1306/737/)

Engström, Färnqvist, Jonsson and Thapper’s edge-transitive comparison already supplies the density inequality under homomorphisms. Lovász's chromatic-number theorem supplies the finite obstruction for any fixed number of colours. On 29 November 2026 CydeWeys submitted an earlier qualitative disproof of the exact five-colour assertion by the Friedgut–Regev and Kleitman route. Its pull request was open when reviewed. The contribution here is the short quantitative application to the source question, including the even-width fraction and the bound for every fixed palette. [Edge-transitive comparison, Theorem 2.1 and Lemma 2.6](https://dmtcs.episciences.org/articles/2118/download) · [Lovász](https://doi.org/10.1016/0097-3165(78)90022-5) · [Earlier disproof submission](https://github.com/lefttosolve2/open-math-agents/pull/94444)

## Weakest step

For a fixed ordered disjoint pair of images, exactly (k!)²(2k)! permutations send it to each specified ordered ambient edge. Thus every source edge contributes the same ambient monochromatic fraction in the average. Different edges can have the same image under the fixed-palette homomorphism, but summing their individual indicators with multiplicity is exactly the pullback count. The only ground-set requirement is room for disjoint blocks. For r=q−1 and k≥3r, the 3r blocks need at most 3k+3(r−1) points. In the five-colour refinement, splitting k by its residue modulo three gives room for ten blocks at every k≥10. The rounded construction can indeed fail below this range, as at k=7.

## Independent check

The coordinating AI reviewer checked the frozen star-count proof and independently recovered the base lower bound by completing the 2019 circular-order argument. From each of two candidate monochromatic edges select one endpoint, a pair of ground points. Two such pairs can always be made consecutive in one cyclic order. If they intersect, place the resulting three-vertex path consecutively. If they are disjoint, put the two adjacent pairs in separate blocks. A repeated pair needs only one adjacency. In that order the stable Schrijver graph avoids both selected vertices and consequently both candidate edges, yet its chromatic number is six. This excludes any five-colouring with at most two monochromatic edges. The four-star colouring leaves precisely the three perfect matchings of the remaining four points as monochromatic edges. [Schrijver's theorem](https://ir.cwi.nl/pub/6835)

An independent enumeration of all 2,520 circular orders found at least 384 surviving orders for each of the 21,945 choices of two deleted edges. Counting the ambient ordered edges reproduces the permutation multiplicity above. The finite source graphs have 210 and 2,100 unordered edges respectively. These computations check the normalizations. The written arguments establish the bounds for unbounded k.

## Verdict

Passed as a written proof of the fixed-palette colouring claims. The earlier finite obstruction, density machinery and competing qualitative disproof are credited. The source’s separate orientation problem and a full Lean formalization remain open here.
