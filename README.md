# A strict 0.40111 frequency bound for union-closed families

In every finite union-closed family of finite sets with nonempty union, some element belongs to strictly more than 40.111% of the members. The proof uses an entropy inequality for unions resampled with shared labels.

## Statement

The family `F` counts each distinct set once. Union closure means that whenever two sets belong to `F`, their union also belongs to `F`. The hypothesis `hne` allows the empty set as a member as long as some member is nonempty. The ambient type can be infinite.

```lean
theorem union_closed_frequency {α : Type*} [inst : DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, 100000 * (F.filter (fun A => x ∈ A)).card > 40111 * F.card
```

Since `F.card` is positive, dividing both sides by `100000 * F.card` gives the strict frequency bound `40111/100000 = 0.40111`. Frankl's conjecture asks for a frequency of at least one half. The paper's separate local optimality obstruction at 0.401112 is outside the scope of this theorem.

## Proof

For a singleton family, any element in its nonempty member works. For a larger family, [Family.lean](UnionClosed040111/Family.lean) encodes each member by its indicator on the union of the family. Take a uniformly random member. If every frequency were at most 0.40111, each coordinate would be absent with probability at least 0.59889.

The [labelled entropy inequality](UnionClosed040111/Main.lean) applies under this assumption. Start with two independent samples. Keep their union and a vector of labels fixed, then draw two conditionally independent pairs given that shared information. Choosing one set from each pair gives four possible unions. The proof bounds a weighted average of output entropies, with weight 3/7 on the original union and 4/7 on the average for the four resampled unions. This average is at least `1 + 1/10000000` times the positive input entropy.

Union closure keeps every output in the family. Its entropy therefore cannot exceed the logarithm of the family size, which the uniform input already attains. This contradicts the gain.

The [low-entropy estimates](UnionClosed040111/LowAverage.lean) and [arithmetic certificates](UnionClosed040111/Exact.lean) establish the numerical bounds used in the proof. Lean checks the integer witnesses in all 23 [certificate bands](UnionClosed040111/Cert) by kernel reduction. The theorem requires no numerical assumptions from the caller.

## Verification

[Challenge.lean](Challenge.lean) states the theorem using only Mathlib and contains the intentional proof placeholder. [Solution.lean](Solution.lean) proves the same statement from `UnionClosed040111.union_closed_frequency` and prints its axiom dependencies. The [Comparator configuration](comparator-union-closed-040111.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

With Lean 4.37.0-rc1 and the pinned Mathlib cache available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

## Source and authorship

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) is the author and maintainer. The formalized bound comes from [Breaking the 2/5 Barrier on Frankl's Union-Closed Sets Conjecture via Shared-Label Resampled Unions](https://doi.org/10.5281/zenodo.25113498) (Zenodo DOI `10.5281/zenodo.25113498`). This submission ports the [Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/315c64f46e844847ecb3a992ec7c24d125cc4108/research/union-closed-labelled-040111/verify/lean4) to the Lean module system.

AI tools assisted with the mathematical development, formalization, audit and port. The [project metadata](formalization.yaml) records the self-assessment and scope. The code is available under the [MIT license](LICENSE).
