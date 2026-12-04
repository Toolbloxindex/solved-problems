"""Exact-arithmetic, fixed-upper-bound variant of Altman's Algorithms 1–8 and 10."""
import argparse
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from resource import RUSAGE_SELF, getrusage
from time import perf_counter, process_time

# A tree (m, branches) denotes m * product(child * x + addend).
# Each edge introduces its own variable. Branches are sorted canonically.


def constant(n):
    return n, ()


def multiply(left, right):
    return left[0] * right[0], tuple(sorted(left[1] + right[1]))


def extend(tree, addend):
    return 1, ((addend, tree),)


def below(cost, value, level, *, inclusive=False):
    """Compare cost - 3 log_3(value) against level * (2 - 3 log_3(2))."""
    diff = cost - 2 * level
    left = 2 ** (3 * level) * 3 ** max(0, diff)
    right = value**3 * 3 ** max(0, -diff)
    return left <= right if inclusive else left < right


def leading(tree):
    root, branches = tree
    for _, child in branches:
        root *= leading(child)
    return root


def evaluate(tree, powers):
    root, branches = tree
    for addend, child in branches:
        child_value = evaluate(child, powers)
        root *= child_value * next(powers) + addend
    return root


def evaluate_leaves(tree, leaf_power):
    root, branches = tree
    for addend, child in branches:
        if child[1]:
            root *= evaluate_leaves(child, leaf_power) + addend
        else:
            root *= child[0] * leaf_power + addend
    return root


def leaf_count(tree):
    return sum(leaf_count(child) if child[1] else 1 for _, child in tree[1])


def substitute_leaf(tree, power):
    """Yield the trees obtained by fixing one innermost variable."""
    root, branches = tree
    for i, (addend, child) in enumerate(branches):
        if i and branches[i - 1] == branches[i]:
            continue
        others = branches[:i] + branches[i + 1:]
        if not child[1]:
            yield root * (child[0] * power + addend), others
        else:
            for replacement in substitute_leaf(child, power):
                yield root, tuple(sorted(others + ((addend, replacement),)))


def truncate(tree, cost, level, results):
    # Alg. 4. Checking at all x=1 first avoids recursing on empty truncations.
    if not below(cost, evaluate_leaves(tree, 1), level):
        return
    if not tree[1] or below(cost, leading(tree), level, inclusive=True):
        results[tree] = min(results.get(tree, cost), cost)
        return
    leaves = leaf_count(tree)
    exp = 0
    power = 1
    while below(cost + 3 * exp * leaves, evaluate_leaves(tree, power), level):
        for replacement in substitute_leaf(tree, power):
            truncate(replacement, cost + 3 * exp, level, results)
        exp += 1
        power *= 3


def solid_addends(level):
    """Brute force over the small integers with complexity < level*alpha + 3log_3(2)."""
    cost_limit = 0
    while below(cost_limit + 1, 2, level):
        cost_limit += 1

    costs = [0, 1]
    addends = [1]
    n = 2
    while n**3 <= 3**cost_limit:
        sum_cost = min(costs[x] + costs[n - x] for x in range(1, n // 2 + 1))
        product_cost = min(
            (costs[x] + costs[n // x] for x in range(2, n // 2 + 1) if n % x == 0),
            default=sum_cost,
        )
        costs.append(min(sum_cost, product_cost))
        if costs[n] < sum_cost and costs[n] <= cost_limit:
            addends.append(n)
        n += 1
    return [(v, costs[v]) for v in addends]


def build_layer(level, layers):
    # S_1={(3,3)} at alpha=delta(2); Alg. 2 removes (1,1),(3,3) from
    # multiplicative factors, so the two- and three-factor cases at level 2
    # and all products with S_1' are empty.
    addends = solid_addends(level)
    candidates = {constant(1): 1, constant(2): 2, constant(3): 3}  # superset of T_alpha
    product_attempts = 0

    def add(tree, cost):
        candidates[tree] = min(candidates.get(tree, cost), cost)

    for i in range(2, (level + 1) // 2 + 1):
        j = level + 1 - i
        if i == j:
            pairs = combinations_with_replacement(layers[i], 2)
        else:
            pairs = product(layers[i], layers[j])
        for (left, first_cost), (right, second_cost) in pairs:
            product_attempts += 1
            add(multiply(left, right), first_cost + second_cost)
    addition_bases = layers[level - 1] + [(constant(3), 3)]
    if below(1, 1, level - 1):
        addition_bases.append((constant(1), 1))
    for tree, cost in addition_bases:
        for addend, addend_cost in addends:
            add(extend(tree, addend), cost + addend_cost)
    results = {}
    for tree, cost in candidates.items():
        truncate(tree, cost, level, results)
    nontrivial = sorted((t, c) for t, c in results.items() if t not in (constant(1), constant(3)))
    return results, nontrivial, len(candidates), product_attempts


def coefficients(tree):
    """Sparse coefficient map, with variable sets encoded as bit masks."""
    root, branches = tree
    terms, degree = {0: root}, 0
    for addend, child in branches:
        subterms, subdegree = coefficients(child)
        lifted = {0: addend}
        lifted.update(
            {(mask | (1 << subdegree)) << degree: coeff for mask, coeff in subterms.items()}
        )
        terms = {left | right: a * b for left, a in terms.items() for right, b in lifted.items()}
        degree += subdegree + 1
    return terms, degree


def strip_three(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return n, v


def ternary_digits(n):
    digits = 0
    while n:
        n //= 3
        digits += 1
    return digits


def prefixes(length, budget):
    if length == 0:
        yield (), 0
        return
    for first in range(budget + 1):
        for tail, used in prefixes(length - 1, budget - first):
            yield (first, *tail), first + used


def check_layer(results, exponent, allowance):
    """Return a cheaper witness, if any, plus the number of prefix tests."""
    n = 2**exponent
    tests = 0
    for tree, cost in sorted(results.items()):
        root_core, root_v3 = strip_three(tree[0])
        if n % root_core:
            continue
        if not tree[1]:
            if root_core == n and cost - 3 * root_v3 <= allowance:
                return (tree, cost, (), root_v3), tests
            continue
        terms, degree = coefficients(tree)
        valuation_bound = sum(ternary_digits(c) for c in terms.values()) - 1
        lead = terms[(1 << degree) - 1]
        last_bit = 1 << (degree - 1)
        for t in range(root_v3, valuation_bound + 1):
            target = n * 3**t
            max_sum = min(ternary_digits(target // lead) - 1, t + (allowance - cost) // 3)
            if max_sum < 0:
                continue
            for prefix, exp_sum in prefixes(degree - 1, max_sum):
                # The last variable is linear. Evaluate its slope and intercept
                # at the fixed prefix and solve for its unique possible value.
                tests += 1
                padded = (*prefix, 0)
                offset = evaluate(tree, iter(3**k for k in padded))
                if offset > target:
                    continue
                at_three = evaluate(tree, iter(3**k for k in (*prefix, 1)))
                slope = (at_three - offset) // 2
                extra, rem = divmod(target - offset, slope)
                if rem:
                    continue
                core, k = strip_three(1 + extra)
                if core == 1 and exp_sum + k <= max_sum:
                    return (tree, cost, (*prefix, k), t), tests
    return None, tests


def normalized_solution(terms, target, variables, exponents, counts):
    """Solve sum c[M]*3^(-sum(e[i] for i in M)) = target by monotonicity."""
    counts[0] += 1
    gap = target - terms.get(0, 0)
    if not variables:
        return exponents if gap == 0 else None
    if gap <= 0 or sum(terms.values()) < target:
        return None
    if len(variables) == 1:
        bit = variables[0]
        ratio, remainder = divmod(terms[bit], gap)
        if ratio and not remainder:
            core, power = strip_three(ratio)
            if core == 1:
                return {**exponents, bit: power}
        return None

    # If all remaining exponents are >= k, every nonconstant term
    # falls by at least 3^k. Strict inequality makes the exclusion exact.
    cap = 0
    nonconstant = sum(c for m, c in terms.items() if m)
    while nonconstant >= gap * 3**cap:
        cap += 1
    for bit in variables:
        others = tuple(b for b in variables if b != bit)
        for k in range(cap):
            factor = 3**k
            reduced = {}
            for mask, coeff in terms.items():
                new_mask = mask & ~bit
                scaled = coeff if mask & bit else coeff * factor
                reduced[new_mask] = reduced.get(new_mask, 0) + scaled
            solution = normalized_solution(
                reduced, target * factor, others, {**exponents, bit: k}, counts
            )
            if solution is not None:
                return solution
    return None


def check_normalized(results, exponent, allowance):
    """Independent matcher for Alg. 7, using the normalized polynomial."""
    n = 2**exponent
    counts = [0]
    for tree, cost in sorted(results.items()):
        root_core, root_v3 = strip_three(tree[0])
        if n % root_core:
            continue
        if not tree[1]:
            if root_core == n and cost - 3 * root_v3 <= allowance:
                return (tree, cost, (), root_v3), counts[0]
            continue
        poly, degree = coefficients(tree)
        full = (1 << degree) - 1
        high = sum(poly.values())
        low = poly[full]
        shift = (cost - allowance + 2) // 3
        while True:
            num = n * 3 ** max(0, shift)
            den = 3 ** max(0, -shift)
            if num > high * den:
                break
            if num > low * den:
                # Match f(3^e)/3^sum(e) to 2^a * 3^shift.
                terms = {full ^ mask: c * den for mask, c in poly.items()}
                bits = tuple(1 << i for i in range(degree))
                solution = normalized_solution(terms, num, bits, {}, counts)
                if solution is not None:
                    exps = tuple(solution[bit] for bit in bits)
                    t = shift + sum(exps)
                    assert t >= 0
                    assert evaluate(tree, iter(3**k for k in exps)) == n * 3**t
                    assert cost + 3 * sum(exps) - 3 * t <= allowance
                    return (tree, cost, exps, t), counts[0]
            shift += 1
    return None, counts[0]


def run(last, matcher, query_from):

    # Since 9*alpha < 1 < 10*alpha, level a-9 is the first strict covering
    # threshold above a*alpha-1 for a >= 10.
    assert below(17, 2**9, 0)
    assert not below(19, 2**10, 0)
    layers = {1: []}
    start_cpu = process_time()
    start_wall = perf_counter()
    for exponent in range(10, last + 1):
        level = exponent - 9
        build_start = process_time()
        if level == 1:
            results, layers[level], candidates, products = {constant(3): 3}, [], 1, 0
        else:
            results, layers[level], candidates, products = build_layer(level, layers)
        build_cpu = process_time() - build_start
        match_start = process_time()
        witness, tests = None, None
        if exponent >= query_from:
            check = check_normalized if matcher == "normalized" else check_layer
            witness, tests = check(results, exponent, 2 * exponent - 1)
        match_cpu = process_time() - match_start
        payload = json.dumps(sorted(results.items()), separators=(",", ":")).encode()
        record = {
            "a": exponent, "level": level, "pairs": len(results),
            "candidate_trees": candidates, "product_attempts": products,
            "matcher": matcher, "match_work": tests, "cover_sha256": sha256(payload).hexdigest(),
            "build_cpu_s": round(build_cpu, 6), "match_cpu_s": round(match_cpu, 6),
            "total_cpu_s": round(process_time() - start_cpu, 6),
            "total_wall_s": round(perf_counter() - start_wall, 6),
            "peak_rss_kib": getrusage(RUSAGE_SELF).ru_maxrss,
            "witness": witness,
        }
        print(json.dumps(record, sort_keys=True), flush=True)
        if witness is not None:
            return 1
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("last", type=int, help="last power of two to check, at least 10")
    parser.add_argument("--matcher", choices=("prefix", "normalized"), default="normalized")
    parser.add_argument("--query-from", type=int, default=10, help="first exponent to match")
    args = parser.parse_args()
    if not 10 <= args.query_from <= args.last:
        parser.error("require 10 <= query-from <= last")
    raise SystemExit(run(args.last, args.matcher, args.query_from))
