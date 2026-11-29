# A maximal triple in Bacher's subtractive Euclid game

## In brief

Roland Bacher asks whether an infinite set of positive integers can make the second player win from every nonempty finite subset. Each move subtracts a smaller entry from a larger one, removing one entry when the two are equal. For example, from $\{1,1\}$ there is exactly one move, so the first player wins. We find that all seven nonempty subsets of $\{1,6,8\}$ are second-player wins, and every choice of a fourth number spoils that property. For a fixed seed, a finite collection of outcome tables eventually repeats, which makes the extension test exact. The existence of a suitable infinite set remains open. [Bacher's question](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm)

## What this settles

For every finite nonempty seed in Bacher's subtractive Euclid game, admissible additions are eventually periodic, and the seed $\{1,6,8\}$ satisfies the losing-subset condition with no admissible addition among all positive integers, while the existence of an infinite seed remains open.

## Why it matters

Focused contribution

Bacher’s examples tested particular sets of powers of two, while this triple shows that a set passing every test can still fail for every possible next number.

## Proof and verification

The proof gives a finite test for extending any specified seed. For {1,6,8}, the certificate computes the exact game outcomes and finds two identical eight-column windows 48 places apart. Run the bundled checker with `python3 -I verify.py`. A separate review reproduced the result with a labelled-position solver. [Proof](PROOF.md) · [Checker](verify.py) · [Review](REVIEW.md)
