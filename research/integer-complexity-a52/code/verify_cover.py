"""Check covering completeness over the dense table and exercise both matchers."""
import argparse
from itertools import product
from pathlib import Path
from random import Random
import runpy

# Executable via python3 -I without mutating the Python search path.
core = runpy.run_path(str(Path(__file__).with_name("low_defect.py")))


def covered_values(cover, table):
    """Enumerate all substitutions whose values fit in the table."""
    covered = set()
    for tree, cost in cover.items():
        degree = core["coefficients"](tree)[1]

        def visit(powers, extra_cost):
            padded = powers + (1,) * (degree - len(powers))
            value = core["evaluate"](tree, iter(padded))
            if value > len(table):
                return False
            if len(powers) == degree:
                if cost + extra_cost < table[value - 1]:
                    raise ValueError(f"cover produced invalid upper bound at {value}")
                if cost + extra_cost == table[value - 1]:
                    covered.add(value)
            else:
                power, cost_increment = 1, 0
                while visit(powers + (power,), extra_cost + cost_increment):
                    power *= 3
                    cost_increment += 3
            return True

        visit((), 0)
    return covered


def audit_cover(cover, table, level):
    covered = covered_values(cover, table)
    # Independent comparison directly as an integer cube inequality.
    left_right = [
        (2**(3 * level) * 3**c, 3**(2 * level))
        for c in range(max(table) + 1)
    ]
    expected = 0
    for n, cost in enumerate(table, 1):
        left, right = left_right[cost]
        if n**3 * right <= left:
            continue
        if n % 3 == 0 and cost >= table[n // 3 - 1] + 3:
            continue
        expected += 1
        if n not in covered:
            raise ValueError(f"missing leader {n} in level {level}")
    print(f"level={level} dense_range={len(table)} verified_leaders={expected}", flush=True)


def audit_matchers(cover):
    rng = Random(20261204)
    examples = rng.sample(sorted(cover.items()), min(250, len(cover)))
    hits = 0
    tests = 0
    for tree, cost in examples:
        terms, degree = core["coefficients"](tree)
        val_bound = sum(core["ternary_digits"](c) for c in terms.values()) - 1
        # The 3-adic bound and the leading monomial give a finite brute-force
        # budget, independent of the two matchers' search and cost pruning.
        for exponent in (1, 2, 4, 6):
            n = 2**exponent
            max_exp = core["ternary_digits"](n) - 1 + val_bound
            best = None
            for exps in product(range(max_exp + 1), repeat=degree):
                if sum(exps) > max_exp:
                    continue
                value = core["evaluate"](tree, iter(3**k for k in exps))
                unit, t = core["strip_three"](value)
                if unit == n:
                    normalized = cost + 3 * (sum(exps) - t)
                    best = normalized if best is None else min(best, normalized)
            budgets = (best - 1, best) if best is not None else (2 * exponent + 4,)
            hits += best is not None
            for budget in budgets:
                for matcher in ("check_layer", "check_normalized"):
                    witness, _ = core[matcher]({tree: cost}, exponent, budget)
                    if (witness is not None) != (best is not None and best <= budget):
                        raise ValueError(f"match disagrees with brute force for {tree}, {budget}")
                    if witness is not None:
                        _, _, exps, v = witness
                        if core["evaluate"](tree, iter(3**k for k in exps)) != n * 3**v:
                            raise ValueError("invalid exponent tuple")
                        if cost + 3 * (sum(exps) - v) > budget:
                            raise ValueError("over-budget witness")
                    tests += 1
    if not hits:
        raise ValueError("no positive controls")
    print(f"matcher_comparisons={tests} positive_tree_targets={hits}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    args = parser.parse_args()
    table = args.table.read_bytes()
    levels = (12, 13, 16, 24)
    if not table:
        raise ValueError("empty table")
    layers = {1: []}
    for level in range(2, max(levels) + 1):
        cover, layers[level], _, _ = core["build_layer"](level, layers)
        if level in levels:
            audit_cover(cover, table, level)
        if level == 20:
            audit_matchers(cover)


if __name__ == "__main__":
    main()
