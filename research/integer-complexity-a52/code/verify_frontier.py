"""Replay a frontier cover with a bounded 3-adic matcher and fixed-order DFS."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from resource import RUSAGE_SELF, getrusage
import runpy
from time import process_time

core = runpy.run_path(str(Path(__file__).with_name("low_defect.py")))


def bounded_search(terms, target, variables, remaining, visits):
    """Solve the normalized equation with an independent, finite sum bound."""
    visits[0] += 1
    gap = target - terms.get(0, 0)
    if gap <= 0 or sum(terms.values()) < target:
        return None

    bit, *suffix = variables
    if not suffix:
        quotient, rest = divmod(terms[bit], gap)
        if quotient and rest == 0:
            unit, k = core["strip_three"](quotient)
            if unit == 1 and k <= remaining:
                return (k,)
        return None

    # Collapse the selected bit. U/3^k + V is the maximum over the
    # other variables, obtained when every other exponent equals zero.
    independent = {mask: c for mask, c in terms.items() if not (mask & bit)}
    dependent = {mask ^ bit: c for mask, c in terms.items() if mask & bit}
    surplus = target - sum(independent.values())
    dependent_sum = sum(dependent.values())
    for k in range(remaining + 1):
        p = 3**k
        if surplus * p > dependent_sum:
            break
        reduced = {mask: c * p for mask, c in independent.items()}
        for mask, c in dependent.items():
            reduced[mask] = reduced.get(mask, 0) + c
        exps = bounded_search(reduced, target * p, suffix, remaining - k, visits)
        if exps is not None:
            return (k, *exps)
    return None


def verify_match(cover, a):
    """Altman Lemma 6.1 bounds v3(f), and hence the sum of exponents."""
    n = 2**a
    visits = [0]
    for tree, cost in sorted(cover.items()):
        root_core, root_valuation = core["strip_three"](tree[0])
        if n % root_core:
            continue
        if not tree[1]:
            if n == root_core and cost - 3 * root_valuation < 2 * a:
                return (tree, cost, (), root_valuation), visits[0]
            continue
        original, degree = core["coefficients"](tree)
        full = (1 << degree) - 1
        valuation_bound = sum(core["ternary_digits"](c) for c in original.values()) - 1
        # The leading term yields 3^sum <= f. This gives a finite lower
        # bound on shift=v3(f)-sum, independent of the normalized matcher.
        for shift in range(max(-core["ternary_digits"](n), (cost - (2 * a - 1) + 2) // 3),
                           valuation_bound + 1):
            numerator, denominator = n * 3 ** max(0, shift), 3 ** max(0, -shift)
            if numerator > sum(original.values()) * denominator:
                break
            if numerator <= original[full] * denominator:
                continue
            terms = {full ^ mask: denominator * c for mask, c in original.items()}
            exps = bounded_search(
                terms, numerator, [1 << i for i in range(degree)], valuation_bound - shift, visits
            )
            if exps is not None:
                t = sum(exps) + shift
                assert t >= 0
                assert core["evaluate"](tree, iter(3**k for k in exps)) == n * 3**t
                assert cost - 3 * shift < 2 * a
                return (tree, cost, exps, t), visits[0]
    return None, visits[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    args = parser.parse_args()
    if args.a < 10:
        parser.error("require a >= 10")
    start = process_time()
    cover, layers = {core["constant"](3): 3}, {1: []}
    for level in range(2, args.a - 8):
        cover, layers[level], _, _ = core["build_layer"](level, layers)
    payload = json.dumps(sorted(cover.items()), separators=(",", ":")).encode()
    build = process_time() - start
    witness, visits = verify_match(cover, args.a)
    print(json.dumps({
        "a": args.a, "witness": witness, "bounded_nodes": visits, "pairs": len(cover),
        "cover_sha256": sha256(payload).hexdigest(),
        "cover_cpu_s": round(build, 6), "match_cpu_s": round(process_time() - start - build, 6),
        "peak_rss_kib": getrusage(RUSAGE_SELF).ru_maxrss,
    }, sort_keys=True))
    return int(witness is not None)


if __name__ == "__main__":
    raise SystemExit(main())
