# Equal-length ribbons in Armstrong’s sum-three slices

## In brief

Drew Armstrong asks whether certain slices of Young’s lattice can be split into chains of one prescribed length, with one box added at each step. In the sum-three slice, a diagram is specified by three column heights in increasing order. [Armstrong’s Conjecture 10.2](https://arxiv.org/html/2403.06318v4#S10)

For example, an inner partition with chains of thirteen diagrams grows to one with chains of seventeen by shifting the old chains and adding two diagrams at each end. The uncovered points form two boundary layers. The construction moves selected chains between the layers so that each one reaches its prescribed ending rank. A single change to the last starting point lets the construction repeat.

This proves the sum-three slice and its reflection for every parameter at least five that is coprime to six. The general conjecture across all cuts remains open.

## What this settles

Armstrong’s Conjecture 10.2 holds for the singleton cuts $3$ and $(a-1)^2-3$ for every integer $a\ge5$ coprime to six, and the conjecture across all cuts remains open.

## Why it matters

Substantial advance

The construction turns the earlier conditional one-layer extension into equal-length ribbon partitions for these two cuts at every eligible parameter.

## Proof and replay

The proof gives a uniform two-layer schedule from inner width 32 onwards and combines it with the one-layer extension. It uses explicit finite certificates for the starting sizes and the three smaller two-layer steps. Run `python3 -I verify.py` with `bases.json` in the same directory to check those certificates and replay the schedule on sample widths. AI assisted in developing the argument and the exact checker. [Proof](PROOF.md) · [Base certificates](bases.json) · [Checker](verify.py)

Armstrong proves the full conjecture for parameters three and four and reports a computation for parameter five. Lindström and the geometric and restriction-compatible constructions partition three-column boxes into symmetric chains. The previous one-layer result preserves prescribed endpoints across one of the two induction steps. Yonezu’s calculations, Prellberg’s preprint and Davis’s research note concern germ counts or polynomial positivity. [Armstrong](https://doi.org/10.1007/s00026-026-00819-9) · [Lindström](https://doi.org/10.1016/S0195-6698(80)80022-9) · [Geometric symmetric chains](https://arxiv.org/abs/1703.10954) · [Restriction-compatible symmetric chains](https://doi.org/10.37236/12950) · [Earlier one-layer extension](https://github.com/Toolbloxindex/solved-problems/tree/bf8c8966c9ea45d96dc846472e3b31fdf81b1c83/results/armstrong-one-layer-ribbons) · [Yonezu](https://doi.org/10.5281/zenodo.24223952) · [Prellberg](https://arxiv.org/abs/2610.26878) · [Davis](https://github.com/1337isnot1337/solved-conjectures/tree/ab7cdc967436af70be4bfb045d802662df1a6c1b/research/armstrong-johnson)
