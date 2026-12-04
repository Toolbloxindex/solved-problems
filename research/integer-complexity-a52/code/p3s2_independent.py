"""Independent exact implementation of Altman, arXiv:1606.03635v2.

Sections 3.2 and 4 (Algorithms 1–3) construct covering layers. Section 5
(Algorithms 4–5) truncates them. Lemma 6.1 and Algorithms 7–8 and 10
reduce and solve the finite membership queries. This program is standalone.
"""

import argparse
from collections import Counter
from contextlib import nullcontext
from functools import cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
from time import process_time


def base_complexity_table(ceiling):
    """Use Selfridge to limit the exact recurrence for Algorithm 2 addends."""
    values = [0, 1]
    solid = [1]
    maximum_cube = 3**ceiling
    n = 2
    while n**3 <= maximum_cube:
        sum_cost = min(values[x] + values[n-x] for x in range(1, n//2 + 1))
        best = sum_cost
        divisor = 2
        while divisor*divisor <= n:
            if n % divisor == 0:
                best = min(best, values[divisor] + values[n//divisor])
            divisor += 1
        values.append(best)
        if best < sum_cost and best <= ceiling:
            solid.append(n)
        n += 1
    return values, solid


class Forest:
    """Intern edges (child vertex, additive label) as integer IDs (Altman §3.2).

    A vertex stores a multiplicative label and a sorted multiset of edge IDs.
    Repeated edges still denote distinct variables. The recursive ordering used
    on disk is applied only at export, after the cover is constructed.
    """

    def __init__(self):
        self.edges = []
        self.edge_ids = {}

    def edge(self, vertex, addend):
        branch = vertex, addend
        existing = self.edge_ids.get(branch)
        if existing is None:
            existing = len(self.edges)
            self.edge_ids[branch] = existing
            self.edges.append(branch)
        return existing

    @cache
    def edge_profile(self, edge_id):
        child, label = self.edges[edge_id]
        lead, at_one, minimum_variables = self.profile(child)
        return lead, at_one + label, minimum_variables or 1

    def profile(self, vertex):
        lead, edges = vertex
        value = lead
        minimum_variables = 0
        for edge_id in edges:
            edge_lead, edge_value, count = self.edge_profile(edge_id)
            lead *= edge_lead
            value *= edge_value
            minimum_variables += count
        return lead, value, minimum_variables

    def at_minimum_power(self, vertex, power):
        value, edges = vertex
        for edge_id in edges:
            child, label = self.edges[edge_id]
            coefficient, children = child
            at_power = self.at_minimum_power(child, power) if children else coefficient * power
            value *= at_power + label
        return value

    def plug_minimum(self, vertex, power):
        multiplier, edges = vertex
        for pos, edge_id in enumerate(edges):
            if pos and edges[pos-1] == edge_id:
                continue
            child, label = self.edges[edge_id]
            other_edges = edges[:pos] + edges[pos+1:]
            if child[1]:
                for reduced in self.plug_minimum(child, power):
                    new_edge = self.edge(reduced, label)
                    yield multiplier, tuple(sorted((*other_edges, new_edge)))
            else:
                yield multiplier * (child[0]*power + label), other_edges

    @cache
    def disk_edge(self, edge_id):
        child, label = self.edges[edge_id]
        return label, self.disk_vertex(child)

    def disk_vertex(self, vertex):
        coefficient, edges = vertex
        return coefficient, tuple(sorted(self.disk_edge(i) for i in edges))

    def disk_assignment(self, vertex, exponents):
        """Reorder a witness's variable assignment to the serialized tree order."""
        branches = []
        for edge_id in vertex[1]:
            child, _ = self.edges[edge_id]
            assignment = (*self.disk_assignment(child, exponents), next(exponents))
            branches.append((self.disk_edge(edge_id), assignment))
        return tuple(e for _, assignment in sorted(branches, key=lambda branch: branch[0])
                     for e in assignment)

    @cache
    def expand_edge(self, edge_id):
        child, label = self.edges[edge_id]
        terms = self.expand(child)
        return (label,) + (0,) * (len(terms)-1) + terms

    def expand(self, vertex):
        """Dense coefficient vector indexed by subsets of the variables."""
        coefficient, edges = vertex
        terms = (coefficient,)
        for edge_id in edges:
            terms = tuple(a*b for b in self.expand_edge(edge_id) for a in terms)
        return terms


class Level:
    def __init__(self, forest, index):
        self.forest = forest
        self.index = index
        self.thresholds = {}

    def thresholds_for(self, cost):
        # For a cube to be strictly above a rational number it must exceed
        # its floor. For the weak comparison it may equal its ceiling.
        if cost not in self.thresholds:
            floor, remainder = divmod(3**cost * 8**self.index, 9**self.index)
            self.thresholds[cost] = floor, floor + bool(remainder)
        return self.thresholds[cost]

    def truncate(self, vertex, cost, result):
        lead, at_one, innermost = self.forest.profile(vertex)
        floor, ceiling = self.thresholds_for(cost)
        if at_one**3 <= floor:
            return
        if innermost == 0 or lead**3 >= ceiling:
            store_min(result, vertex, cost)
            return

        # Corollary 4.7 and Theorem 4.8 of arXiv:1603.06122v1.
        # If every minimal exponent reaches the first failing diagonal,
        # monotonicity excludes the whole orthant above that diagonal.
        exponent = 0
        power = 1
        while True:
            diagonal_cost = cost + 3*exponent*innermost
            bound, _ = self.thresholds_for(diagonal_cost)
            if self.forest.at_minimum_power(vertex, power)**3 <= bound:
                break
            next_cost = cost + 3*exponent
            for specialized in self.forest.plug_minimum(vertex, power):
                self.truncate(specialized, next_cost, result)
            power *= 3
            exponent += 1


def store_min(table, vertex, cost):
    if cost < table.get(vertex, cost + 1):
        table[vertex] = cost


def build(forest, index, factors, previous):
    """Algorithm 2 with alpha=delta(2), then Algorithms 4 and 5."""
    if index == 1:
        # Theorem 4.2 and Algorithm 1. Strictness excludes 2 itself.
        return {(3, ()): 3}, 1, 0, []
    layer = Level(forest, index)
    cost_limit = 0
    while 2**3 > layer.thresholds_for(cost_limit + 1)[0]:
        cost_limit += 1
    values, solid = base_complexity_table(cost_limit)
    addends = [(n, values[n]) for n in solid]
    candidates = {(n, ()): n for n in (1, 2, 3)}
    products = 0
    for left_index in range(2, (index + 1)//2 + 1):
        right_index = index + 1 - left_index
        left = list(factors[left_index].items())
        right = left if left_index == right_index else list(factors[right_index].items())
        for pos, ((u, u_edges), u_cost) in enumerate(left):
            begin = pos if left_index == right_index else 0
            products += len(right) - begin
            for offset in range(begin, len(right)):
                (v, v_edges), v_cost = right[offset]
                vertex = u*v, tuple(sorted(u_edges + v_edges))
                store_min(candidates, vertex, u_cost + v_cost)

    for child, cost in previous.items():
        for addend, addend_cost in addends:
            vertex = 1, (forest.edge(child, addend),)
            store_min(candidates, vertex, cost + addend_cost)
    result = {}
    for vertex, cost in candidates.items():
        layer.truncate(vertex, cost, result)
    return result, len(candidates), products, addends


def three_free(value):
    exponent = 0
    while value % 3 == 0:
        value //= 3
        exponent += 1
    return value, exponent


def length_base_three(value):
    length = 0
    while value > 0:
        value //= 3
        length += 1
    return length


def exponents_for(terms, target, total_limit, visits):
    """Solve the reciprocal equation with a bounded total, in fixed order.

    Coefficients and target have a common cleared denominator. The sum of
    the coefficients is the value with all remaining exponents zero, so it
    bounds the value above at every permitted tuple.
    """
    visits[0] += 1
    if total_limit < 0 or target <= terms[0] or target > sum(terms):
        return None
    if len(terms) == 2:
        quotient, remainder = divmod(terms[1], target - terms[0])
        if quotient and remainder == 0:
            free_part, exponent = three_free(quotient)
            if free_part == 1 and exponent <= total_limit:
                return (exponent,)
        return None

    # The current variable occurs exactly in the odd slots. Substituting
    # 3^-e and clearing the new denominator reduces the dense vector by half.
    rest = terms[::2]
    with_variable = terms[1::2]
    excess = target - sum(rest)
    potential = sum(with_variable)
    power = 1
    for exponent in range(total_limit + 1):
        if excess * power > potential:
            break
        reduced = tuple(a*power + b for a, b in zip(rest, with_variable, strict=True))
        tail = exponents_for(reduced, target*power, total_limit - exponent, visits)
        if tail is not None:
            return (exponent, *tail)
        power *= 3
    return None


def check_pair(forest, vertex, cost, target_core, allowance, visits):
    unit, v3 = three_free(vertex[0])
    if target_core % unit:
        return ['root']
    if not vertex[1]:
        if unit == target_core and cost <= allowance + 3*v3:
            return ['witness', v3, []]
        return ['constant']

    lead, at_one, _ = forest.profile(vertex)
    shift = -((allowance - cost)//3)
    numerator = target_core * 3**max(shift, 0)
    denominator = 3**max(-shift, 0)
    shifts = []
    polynomial = None
    while numerator <= denominator * at_one:
        if numerator > denominator * lead:
            shifts.append(shift)
            if polynomial is None:
                polynomial = forest.expand(vertex)
                assert polynomial[-1] == lead and sum(polynomial) == at_one
                # The coefficient of the empty subset is positive, as required
                # by Altman's Lemma 6.1. Zero slots contribute zero digits.
                assert polynomial[0] > 0
                max_v3 = sum(map(length_base_three, polynomial)) - 1
            reverse = tuple(c * denominator for c in reversed(polynomial))
            solution = exponents_for(reverse, numerator, max_v3 - shift, visits)
            if solution is not None:
                t = shift + sum(solution)
                multipliers = [1]
                for exponent in solution:
                    multipliers += [p * 3**exponent for p in multipliers]
                value = sum(c*p for c, p in zip(polynomial, multipliers, strict=True))
                assert t >= 0 and value == target_core * 3**t
                assert cost - 3*shift <= allowance
                return ['witness', t, list(solution)]
        shift += 1
        if denominator > 1:
            denominator //= 3
        else:
            numerator *= 3
    return ['searched', *shifts] if shifts else ['interval']


def run(first, last, output):
    # Compare against 9*alpha < 1 < 10*alpha without logarithms.
    assert 3**17 < 8**9 and 3**19 > 8**10
    if output is not None:
        output.mkdir(parents=True, exist_ok=True)
    forest = Forest()
    factors = {}
    cover = {}
    for a in range(10, last + 1):
        begin = process_time()
        index = a - 9
        cover, candidates, products, addends = build(forest, index, factors, cover)
        # The previous full cover supplies extensions. Products use S_i prime.
        factors[index] = {vertex: cost for vertex, cost in cover.items()
                          if vertex not in ((1, ()), (3, ()))}
        counts = Counter()
        visits = [0]
        cover_digest = sha256(b'[')
        case_digest = sha256()
        witness = None
        ordered = sorted((forest.disk_vertex(vertex), cost, vertex) for vertex, cost in cover.items())
        if a >= first and output is not None:
            destination = gzip.open(output / f'cases-{a}.jsonl.gz', 'wb', compresslevel=3)
        else:
            destination = nullcontext(None)
        with destination as archive:
            for pos, (tree, cost, vertex) in enumerate(ordered):
                pair = json.dumps([tree, cost], separators=(',', ':')).encode('ascii')
                if pos:
                    cover_digest.update(b',')
                cover_digest.update(pair)
                if a >= first:
                    reason = check_pair(forest, vertex, cost, 2**a, 2*a - 1, visits)
                    counts[reason[0]] += 1
                    if reason[0] == 'searched':
                        counts['shifts'] += len(reason) - 1
                    if reason[0] == 'witness':
                        reason[2] = list(forest.disk_assignment(vertex, iter(reason[2])))
                        if witness is None:
                            witness = [tree, cost, *reason[1:]]
                    fields = json.dumps(reason, separators=(',', ':')).encode('ascii')
                    record = pair[:-1] + b',' + fields + b']\n'
                    case_digest.update(record)
                    if archive is not None:
                        archive.write(record)
        cover_digest.update(b']')
        del ordered
        print(json.dumps({
            'a': a, 'level': index, 'saving_cost': 2*a - 1, 'solid_addends': addends,
            'pairs': len(cover), 'candidate_trees': candidates, 'product_attempts': products,
            'cover_sha256': cover_digest.hexdigest(), 'case_counts': dict(counts),
            'cases_sha256': case_digest.hexdigest() if a >= first else None,
            'witness': witness, 'search_nodes': visits[0],
            'cpu_s': round(process_time() - begin, 3),
        }, sort_keys=True), flush=True)
        if witness is not None:
            return 1
    return 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first', type=int)
    parser.add_argument('last', type=int)
    parser.add_argument('--output', type=Path, help='also materialize the per-case records')
    args = parser.parse_args()
    if not 10 <= args.first <= args.last <= 52:
        parser.error('require 10 <= first <= last <= 52')
    raise SystemExit(run(args.first, args.last, args.output))
