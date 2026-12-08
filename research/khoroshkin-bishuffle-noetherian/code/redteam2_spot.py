"""Independent exact finite checks of Stage 2 using exterior matrices."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

PRIME = 101


def sign(values):
    seen = 0
    parity = 0
    for value in values:
        parity ^= (seen >> (value + 1)).bit_count() & 1
        seen |= 1 << value
    return (-1) ** parity


def masks_by_size(n):
    return [tuple(sum(1 << i for i in indices) for indices in combinations(range(n), q))
            for q in range(n + 1)]


def placed_columns(n, terms):
    """Columns of (g)R(n) from the definition, without a polarized identity."""
    m = len(terms[0][1])
    placements = [(chosen, tuple(i for i in range(n) if i not in chosen))
                  for chosen in combinations(range(n), m)]
    generator_subsets = [s for layer in masks_by_size(m) for s in layer]
    complement_units = [unit for layer in masks_by_size(n - m)
                        for unit in product(layer, repeat=2)]
    for (chosen_out, rest_out), (chosen_in, rest_in) in product(placements, repeat=2):
        support = []
        for subset in generator_subsets:
            odd = [i for i in range(m) if subset & (1 << i)]
            for coefficient, perm in terms:
                output = tuple(chosen_out[perm[i]] for i in odd)
                input_ = tuple(chosen_in[i] for i in odd)
                support.append((coefficient, output, input_))
        for row, col in complement_units:
            tail_out = tuple(i for j, i in enumerate(rest_out) if row & (1 << j))
            tail_in = tuple(i for j, i in enumerate(rest_in) if col & (1 << j))
            column = defaultdict(int)
            for coefficient, out, inp in support:
                out = out + tail_out
                inp = inp + tail_in
                key = (sum(1 << i for i in out), sum(1 << j for j in inp))
                column[key] += coefficient * sign(out) * sign(inp)
            yield {key: value for key, value in column.items() if value}


def rank_mod(columns, target):
    pivots = {}
    for column in columns:
        column = {key: value % PRIME for key, value in column.items() if value % PRIME}
        while column:
            key = max(column)
            value = column[key]
            if key not in pivots:
                inv = pow(value, -1, PRIME)
                pivots[key] = {i: (a * inv) % PRIME for i, a in column.items()}
                break
            for i, a in pivots[key].items():
                reduced = (column.get(i, 0) - value * a) % PRIME
                if reduced:
                    column[i] = reduced
                else:
                    column.pop(i, None)
        if len(pivots) == target:
            return target
    return len(pivots)


def all_even_in_rational_span(columns):
    # (0, 0) is the smallest coordinate. A pivot there certifies a unit
    # vector with no other coordinates, by exact column operations over Q.
    pivots = {}
    for column in columns:
        column = {key: Fraction(value) for key, value in column.items()}
        while column:
            key = max(column)
            if key == (0, 0):
                return True
            value = column[key]
            if key not in pivots:
                pivots[key] = {i: a / value for i, a in column.items()}
                break
            for i, a in pivots[key].items():
                reduced = column.get(i, 0) - value * a
                if reduced:
                    column[i] = reduced
                else:
                    column.pop(i, None)
    return False


def check_ranks():
    identity = (0, 1)
    swap = (1, 0)
    fixtures = (
        ('singleton, at cutoff', 2, ((1, (0,)),), 0),
        ('identity, at permutation cutoff', 5, ((1, identity),), 0),
        ('transposition, at permutation cutoff', 5, ((1, swap),), 0),
        ('3 identity + 2 transposition, at general cutoff', 7, ((3, identity), (2, swap)), 0),
        ('identity + transposition, one augmentation zero', 5, ((1, identity), (1, swap)), 10),
        ('identity - transposition, one augmentation zero', 5, ((1, identity), (-1, swap)), 10),
    )
    for name, n, terms, codimension in fixtures:
        dimension = comb(2 * n, n)
        rank = rank_mod(placed_columns(n, terms), dimension)
        assert rank == dimension - codimension, (name, rank, dimension)
        if codimension:
            trivial = sum(coefficient for coefficient, _ in terms)
            signed = sum(coefficient * sign(perm) for coefficient, perm in terms)
            assert (trivial == 0) != (signed == 0)
        print(f'{name}: n={n}, rank mod {PRIME} = {rank}/{dimension}', flush=True)
    for name, n, terms in (
            ('transposition', 4, ((1, swap),)),
            ('3 identity + 2 transposition', 6, ((3, identity), (2, swap),))):
        assert all_even_in_rational_span(placed_columns(n, terms)), (name, n)
        print(f'{name}: all-even unit is in (g)R({n}) over Q.', flush=True)


def composition(left, right):
    left_columns = defaultdict(list)
    for (row, col), coefficient in left.items():
        left_columns[col].append((row, coefficient))
    result = defaultdict(int)
    for (middle, col), coefficient in right.items():
        for row, other in left_columns[middle]:
            result[row, col] += other * coefficient
    return {key: value for key, value in result.items() if value}


def supercommutator(operator, matrix, parity):
    result = defaultdict(int, composition(operator, matrix))
    for key, value in composition(matrix, operator).items():
        result[key] -= (-1) ** parity * value
    return {key: value for key, value in result.items() if value}


def check_transfer():
    count = 0
    for n in range(1, 5):
        raise_odd = {}
        lower_odd = {}
        for mask, i in product(range(1 << n), range(n)):
            if not mask & (1 << i):
                enlarged = mask | (1 << i)
                coefficient = (-1) ** ((mask & ((1 << i) - 1)).bit_count())
                raise_odd[enlarged, mask] = coefficient
                lower_odd[mask, enlarged] = coefficient
        all_even = {(0, 0): 1}
        from_all_even = supercommutator(
            raise_odd, supercommutator(lower_odd, all_even, 0), 1)
        assert from_all_even == ({(0, 0): -n} |
                                 {(1 << i, 1 << j): -1
                                  for i, j in product(range(n), repeat=2)})
        for perm in permutations(range(n)):
            matrix = {}
            for col in range(1 << n):
                odd = tuple(perm[i] for i in range(n) if col & (1 << i))
                matrix[sum(1 << i for i in odd), col] = sign(odd)
            restricted = {key: -value for key, value in matrix.items() if not key[1] & 1}
            assert supercommutator(raise_odd,
                                   supercommutator(lower_odd, restricted, 0), 1) == matrix
            count += 1
    print(f'Integral double-commutator lift: {count} permutations in arities 1 through 4.')


if __name__ == '__main__':
    check_transfer()
    check_ranks()
