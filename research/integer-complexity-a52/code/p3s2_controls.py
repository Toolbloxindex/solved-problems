"""Compare both matchers with exhaustive, small exact-power controls."""

from itertools import product
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
A = runpy.run_path(str(HERE / 'low_defect.py'))
B = runpy.run_path(str(HERE / 'p3s2_independent.py'))


def as_vertex(forest, tree):
    root, branches = tree
    return root, tuple(sorted(forest.edge(as_vertex(forest, t), c) for c, t in branches))


def run():
    exponents = (1, 2, 3, 4, 5, 6, 7)
    forest = B['Forest']()
    layers = {1: []}
    for level in range(2, 17):
        cover, layers[level], _, _ = A['build_layer'](level, layers)

    comparisons = 0
    positive = 0
    for tree, cost in sorted(cover.items()):
        vertex = as_vertex(forest, tree)
        poly, degree = A['coefficients'](tree)
        # Altman's bound exhausts the small controls. Also test the independent
        # expansion under variable relabeling using the resulting witnesses.
        cap = sum(B['length_base_three'](c) for c in poly.values()) - 1
        for a in exponents:
            core = 2**a
            limit = cap + B['length_base_three'](core) - 1
            best = None
            for powers in product(range(limit + 1), repeat=degree):
                if sum(powers) > limit:
                    continue
                n = A['evaluate'](tree, iter(3**k for k in powers))
                unit, t = B['three_free'](n)
                if unit == core:
                    adjusted = cost + 3*(sum(powers) - t)
                    best = adjusted if best is None else min(best, adjusted)
            allowances = (best-1, best) if best is not None else (2*a+5,)
            for allowance in allowances:
                expected = best is not None and best <= allowance
                result_a, _ = A['check_normalized']({tree: cost}, a, allowance)
                result_b = B['check_pair'](forest, vertex, cost, core, allowance, [0])
                if (result_a is not None) != expected or (result_b[0] == 'witness') != expected:
                    raise ValueError(f'matcher control failed for {tree}, a={a}, allowance={allowance}')
                comparisons += 1
                positive += expected
    if positive == 0:
        raise ValueError('control corpus had no witnesses')
    return {'level': 16, 'pairs': len(cover), 'comparisons_per_matcher': comparisons,
            'positive_comparisons_per_matcher': positive}


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True))
