"""Exact replay of the terminal UP skein construction. Python standard library only."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import prod
import sys
from pathlib import Path


@dataclass(frozen=True)
class Form:
    # Each row of grades is (a exponent, linear q exponent, sign parity).
    matrix: tuple
    grades: tuple
    active: tuple

    def restrict(self, indices):
        return Form(tuple(tuple(self.matrix[i][j] for j in indices) for i in indices),
                    tuple(self.grades[i] for i in indices), tuple(self.active[i] for i in indices))

    def exponent(self, d):
        support = [(i, u) for i, u in enumerate(d) if u]
        a = sum(self.grades[i][0] * u for i, u in support)
        q = sum(self.grades[i][1] * u for i, u in support)
        q += sum(self.matrix[i][j] * u * v for i, u in support for j, v in support)
        sign = sum(self.grades[i][2] * u for i, u in support)
        return a, q, sign

    def frame(self, f, a_shift=0):
        return Form(tuple(tuple(c + f for c in row) for row in self.matrix),
                    tuple((a + a_shift, q - f, (s + f) % 2) for a, q, s in self.grades), self.active)

    def symmetrize(self):
        return Form(tuple(tuple(-c - (i != j) for j, c in enumerate(row))
                          for i, row in enumerate(self.matrix)),
                    tuple((a, -q, s) for a, q, s in self.grades), self.active)


def assemble_exponents(active, exponent):
    n = len(active)
    unit = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    first = [exponent(e) for e in unit]
    matrix = [[0] * n for _ in range(n)]
    for i, e in enumerate(unit):
        squared = exponent(tuple(2 * x for x in e))[1] - 2 * first[i][1]
        assert squared % 2 == 0
        matrix[i][i] = squared // 2
        for k in range(i):
            mixed = exponent(tuple(x + y for x, y in zip(e, unit[k])))[1] - first[i][1] - first[k][1]
            assert mixed % 2 == 0
            matrix[i][k] = matrix[k][i] = mixed // 2
    grades = tuple((a, q - matrix[i][i], sign % 2) for i, (a, q, sign) in enumerate(first))
    return Form(tuple(map(tuple, matrix)), grades, tuple(active))


def split(form, indices, active, phase):
    """Split with the Gaussian exponent sum of earlier unselected times later selected."""
    n = len(form.active)

    def exponent(d):
        unselected, selected = d[:n], d[n:]
        parent = list(unselected)
        correction, earlier = 0, 0
        for i, count in zip(indices, selected):
            correction += 2 * earlier * count
            earlier += unselected[i]
            parent[i] += count
        a, q, sign = form.exponent(parent)
        da, dq, ds = phase(parent, sum(selected))
        return a + da, q + dq + correction, sign + ds

    return assemble_exponents(active, exponent)


def active_total(form, d):
    return sum(u for u, active in zip(d, form.active) if active)


def pochhammer_split(form, indices, a_power, start):
    indices = tuple(indices)
    active = form.active + tuple(form.active[i] for i in indices)
    return split(form, indices, active,
                 lambda d, s: (a_power * s, 2 * start(d) * s + s * (s - 1), s))


def double_twist(form):
    indices = tuple(i for i, a in enumerate(form.active) if not a)

    def phase(d, s):
        j, k = sum(d), active_total(form, d)
        sign = 2 * k + s - 2 * j
        return 0, 2 * k * k + sign, sign

    return split(form, indices, form.active + (True,) * len(indices), phase)


def close_after_twist(form):
    def exponent(d):
        a, q, sign = form.exponent(d)
        j, h = sum(d), active_total(form, d)
        return a - j, q + 2 * h * h + j * j + h - j, sign + h - j

    closed = assemble_exponents(form.active, exponent)
    return pochhammer_split(closed, (i for i, a in enumerate(closed.active) if a), 2,
                            lambda d: 1 - sum(d) - active_total(closed, d))


def smoothing_form(large):
    n = len(large.active)
    smoother = pochhammer_split(large, (i for i, a in enumerate(large.active) if a), 0,
                               lambda d: -active_total(large, d))
    smoother = pochhammer_split(smoother, (i for i in range(n) if not large.active[i]), 2,
                               lambda d: 1 - sum(d))
    return smoother


def add_cancelling_copies(form, indices, existing_selected):
    selected = form.restrict(indices)
    base = selected.frame(-1) if existing_selected else selected
    copy = base if existing_selected else base.frame(1)
    n = len(form.active)
    out = [list(row) + [0] * len(indices) for row in form.matrix]
    out += [[0] * n + list(row) for row in copy.matrix]
    positions = {i: p for p, i in enumerate(indices)}
    for j, old in enumerate(indices):
        for i in range(n):
            entry = form.matrix[i][old]
            if i in positions:
                p = positions[i]
                entry = base.matrix[p][j] + (j < p if existing_selected else p < j)
            out[i][n + j] = out[n + j][i] = entry
    return Form(tuple(map(tuple, out)), form.grades + copy.grades, form.active + copy.active)


def check_pair_deletions(form, indices, existing_selected):
    n = len(form.active) - len(indices)
    remaining = set(range(len(form.active)))
    for j, old in enumerate(indices):
        copy = n + j
        base, selected = (copy, old) if existing_selected else (old, copy)
        a, q, s = form.grades[base]
        assert form.grades[selected] == (a, q - 1, (s + 1) % 2)
        assert form.matrix[base][selected] == form.matrix[base][base]
        assert form.matrix[selected][selected] == form.matrix[base][base] + 1
        remaining.difference_update((base, selected))
        assert all(form.matrix[base][i] == form.matrix[selected][i] for i in remaining)


def compositions(total, size):
    if size == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, size - 1):
            yield (first,) + tail


class Field:
    def __init__(self, a, q, prime=None):
        self.a, self.q, self.prime = a, q, prime

    @cache
    def power(self, value, n):
        return pow(value, n, self.prime) if self.prime else Fraction(value) ** n

    def reduce(self, value):
        return value % self.prime if self.prime else value

    def divide(self, x, y):
        return self.reduce(x * self.power(y, -1))

    def poch(self, start, n):
        return self.reduce(prod(1 - start * self.power(self.q, 2 * i) for i in range(n)))

    @cache
    def fac(self, n):
        return self.poch(self.power(self.q, 2), n)

    @cache
    def gauss(self, n, k):
        return self.divide(self.fac(n), self.fac(k) * self.fac(n - k))

    def monomial(self, a, q, s):
        return self.reduce((-1 if s % 2 else 1) * self.power(self.a, a) * self.power(self.q, q))

    def coefficient(self, form, j):
        return self.reduce(sum(self.divide(self.monomial(*form.exponent(d)), prod(self.fac(u) for u in d))
                               for d in compositions(j, len(form.grades))))

    def twist(self, j, input_webs, op, orientation):
        output = [0] * (j + 1)
        for k, coefficient in enumerate(input_webs):
            for h in (range(k, j + 1) if op == 'T' else range(k + 1)):
                if op == 'T' and orientation == 'UP':
                    a, q, sign = 0, k * k + h - j, h - j
                elif op == 'R' and orientation == 'UP':
                    a, q, sign = h - j, -2 * k * h + k * k + j * j + h - j, h - j
                elif op == 'R' and orientation == 'OP':
                    a, q, sign = k - j, 2 * h * (j - k) + (k - j) ** 2 + h - j, h - j
                else:
                    raise ValueError((op, orientation))
                b = self.gauss(h, k) if op == 'T' else self.gauss(j - h, k - h)
                output[h] += coefficient * b * self.monomial(a, q, sign)
        return tuple(self.reduce(x) for x in output)

    def close(self, j, webs):
        return self.reduce(sum(
            self.divide(c * self.gauss(j, h) * self.monomial(-j, j * j + h * h, 0)
                        * self.poch(self.monomial(2, 2 - 2 * j - 2 * h, 0), j), self.fac(j))
            for h, c in enumerate(webs)))

    def rescaled_formula(self, j, k, which):
        a, q = self.a, self.q
        if which == 'old':
            return self.reduce(self.monomial(-j, k - j + 2 * k * k + j * j, k - j)
                               * self.poch(self.monomial(2, 2 - 2 * j - 2 * k, 0), k))
        out = 0
        for h in range(k, j + 1):
            moved = self.gauss(j - k, h - k)
            p = self.poch(self.monomial(2, 2 - 2 * j - 2 * h, 0), h)
            base = self.monomial(-j, k + 2 * h - 3 * j + 2 * k * k + 2 * h * h + j * j, k - j)
            if which == 'smoothing':
                base *= self.poch(self.power(q, -2 * h), h)
                base *= self.poch(self.monomial(2, 2 - 2 * j, 0), j - h)
            elif which == 'complement':
                base *= self.monomial(2 * (j - h), -j * j + j - 2 * h, j)
            elif which != 'large':
                raise ValueError(which)
            out += moved * p * base
        return self.reduce(out)


def check_channels(field):
    checked = 0
    for j in range(9):
        for k in range(j + 1):
            current = tuple(int(h == k) for h in range(j + 1))
            pre = field.divide(field.fac(k), field.gauss(j, k))
            for step, which in enumerate(('old', 'smoothing', 'large'), start=1):
                current = field.twist(j, current, 'T', 'UP')
                raw = field.close(j, current)
                if step != 2:
                    raw = field.divide(raw, field.fac(j))
                else:
                    raw *= field.monomial(0, -j, j)
                assert field.reduce(pre * raw) == field.divide(field.rescaled_formula(j, k, which), field.fac(j))
            assert field.rescaled_formula(j, k, 'complement') == field.reduce(
                field.monomial(0, j * (j - 1), j) * field.rescaled_formula(j, k, 'old'))
            checked += 1
    return checked


def check_family(field):
    checked = 0
    for m in (2, 3, 5):
        for j in range(7):
            tau = (1,) + (0,) * j
            for _ in range(3):
                tau = field.twist(j, tau, 'T', 'UP')
            tau = field.twist(j, tau, 'R', 'UP')
            tau = field.twist(j, tau, 'R', 'OP')
            for _ in range(2 * m - 3):
                tau = field.twist(j, tau, 'T', 'UP')
            current = tau
            for step, which in enumerate(('old', 'smoothing', 'large'), start=1):
                current = field.twist(j, current, 'T', 'UP')
                raw = field.close(j, current)
                normalized = raw * (field.monomial(0, -j, j) if step == 2 else field.power(field.fac(j), -1))
                transformed = sum(field.divide(tau[k] * field.gauss(j, k)
                                                  * field.rescaled_formula(j, k, which), field.fac(k))
                                  for k in range(j + 1))
                assert field.reduce(normalized) == field.divide(transformed, field.fac(j))
                checked += 1
    return checked


def template(form, blocks, upper):
    """Assemble the RT and TR updates in Stošić–Wedrich, Lemma 4.6."""
    groups = [tuple(i for i, flag in enumerate(form.active) if flag == block[0]) for block in blocks]
    offsets = [0]
    for group in groups:
        offsets.append(offsets[-1] + len(group))
    matrix = [[0] * offsets[-1] for _ in range(offsets[-1])]
    for (r, c), (shift, triangle) in upper.items():
        for i, old_i in enumerate(groups[r]):
            for k, old_k in enumerate(groups[c]):
                extra = (triangle == 'U' and i < k) or (triangle == 'L' and i > k)
                ni, nk = offsets[r] + i, offsets[c] + k
                matrix[ni][nk] = matrix[nk][ni] = form.matrix[old_i][old_k] + shift + extra
    grades, active = [], []
    for group, (_, status, a_shift, s_shift) in zip(groups, blocks):
        for old in group:
            a, q, sign = form.grades[old]
            grades.append((a + a_shift, q + s_shift, (sign + s_shift) % 2))
            active.append(status)
    return Form(tuple(map(tuple, matrix)), tuple(grades), tuple(active))


def rational_family_seed(m):
    """Fa-UP data prior to the three terminal T operations for [2m,2,3]."""
    zero = Form(((0,),), ((0, 0, 0),), (False,))
    t2 = double_twist(zero)
    rt = template(t2, ((True, True, 0, 0), (True, True, 0, 1), (False, True, 0, 0),
                       (True, False, -1, -1), (False, False, -1, -2)), {
        (0, 0): (1, ''), (0, 1): (1, 'U'), (0, 2): (0, ''), (0, 3): (2, 'L'), (0, 4): (1, ''),
        (1, 1): (2, ''), (1, 2): (0, ''), (1, 3): (3, 'L'), (1, 4): (1, ''),
        (2, 2): (0, ''), (2, 3): (2, ''), (2, 4): (1, 'L'),
        (3, 3): (3, ''), (3, 4): (1, ''), (4, 4): (1, ''),
    })
    tr = template(rt, ((True, True, 0, -1), (False, True, -1, -1), (True, False, 0, -2),
                       (False, False, -1, -2), (False, False, -1, -1)), {
        (0, 0): (0, ''), (0, 1): (0, ''), (0, 2): (0, 'L'), (0, 3): (0, ''), (0, 4): (1, ''),
        (1, 1): (1, ''), (1, 2): (1, ''), (1, 3): (1, 'L'), (1, 4): (2, 'L'),
        (2, 2): (0, ''), (2, 3): (0, ''), (2, 4): (0, ''),
        (3, 3): (1, ''), (3, 4): (1, 'U'), (4, 4): (2, ''),
    })
    for _ in range(m - 2):
        tr = double_twist(tr)
    return tr


def check_family_witness(field):
    count = 0
    for m in (2, 3):
        seed = rational_family_seed(m)
        assert len(seed.grades) == 7 * m - 2
        _, link, large_witness, small_witness = make_witnesses(seed)
        assert len(link.grades) == 2 * (14 * m + 3)
        for j in range(3):
            webs = (1,) + (0,) * j
            for _ in range(3):
                webs = field.twist(j, webs, 'T', 'UP')
            webs = field.twist(j, webs, 'R', 'UP')
            webs = field.twist(j, webs, 'R', 'OP')
            answers = []
            for i in range(2 * m):
                webs = field.twist(j, webs, 'T', 'UP')
                if i >= 2 * m - 3:
                    answers.append(field.close(j, webs))
            assert field.coefficient(small_witness, j) == field.divide(answers[0], field.fac(j))
            assert field.coefficient(link, j) == field.reduce(field.monomial(0, -j, j) * answers[1])
            assert field.coefficient(large_witness, j) == field.divide(answers[2], field.fac(j))
            count += 3
    return count


def make_witnesses(tangle):
    large = close_after_twist(double_twist(tangle))
    link = smoothing_form(large)
    n = len(large.grades)
    original, complement = tuple(range(n)), tuple(range(n, 2 * n))
    large_witness = add_cancelling_copies(link, complement, True)
    small_witness = add_cancelling_copies(link, original, False)
    check_pair_deletions(large_witness, complement, True)
    check_pair_deletions(small_witness, original, False)
    for form in (large, link, large_witness, small_witness):
        assert all(form.matrix[i][i] % 2 == row[2] for i, row in enumerate(form.grades))
    return large, link, large_witness, small_witness.frame(-1)


def check_witness(field):
    cases = (
        Form(((0,),), ((0, 0, 0),), (False,)),
        Form(((2, 1, -3), (1, -2, 2), (-3, 2, 0)), ((2, -3, 1), (0, 1, 0), (1, 0, 0)),
             (True, False, False)),
    )
    count = 0
    for tangle in cases:
        large, link, large_witness, small_witness = make_witnesses(tangle)
        old = close_after_twist(tangle)
        for j in range(4):
            raw_link = sum(field.divide(field.monomial(*tangle.exponent(d)) *
                                        field.rescaled_formula(j, active_total(tangle, d), 'smoothing'),
                                        prod(field.fac(u) for u in d))
                           for d in compositions(j, len(tangle.grades)))
            assert field.reduce(raw_link) == field.coefficient(link, j)
            large_value, small_value = (field.coefficient(g, j) for g in (large, old))
            assert field.coefficient(large_witness, j) == large_value
            assert field.coefficient(small_witness, j) == small_value
            n = len(link.grades)
            assert field.coefficient(large_witness.restrict(tuple(range(n, len(large_witness.grades)))), j) == small_value
            assert field.coefficient(small_witness.restrict(tuple(range(n, len(small_witness.grades)))), j) == large_value
            count += 5
    return count


def check_published_torus(field):
    sys.path.insert(0, str(Path(__file__).parent))
    from probe import even_torus, odd_torus

    def source(form):
        return Form(form.matrix, tuple((a, q, form.matrix[i][i] % 2)
                                        for i, (a, q, _) in enumerate(form.nodes)), (False,) * len(form.nodes))

    count = 0
    tangle = Form(((0,),), ((0, 0, 0),), (False,))
    for p in (1, 2, 3):
        large, smoothing, _, _ = make_witnesses(tangle)
        large = large.symmetrize().frame(2 * p + 1, 2 * p + 1)
        # Exterior B becomes Phi_{-1} of the symmetric blackboard link.
        smoothing = smoothing.symmetrize().frame(2 * p + 1, 2 * p)
        for j in range(4):
            assert field.coefficient(large, j) == field.coefficient(source(odd_torus(p)), j), ('knot', p, j)
            assert field.coefficient(smoothing, j) == field.coefficient(source(even_torus(p)), j), ('link', p, j)
            count += 2
        tangle = double_twist(tangle)
    return count


def main():
    fields = [Field(Fraction(3, 2), Fraction(-2, 3)), Field(Fraction(2), Fraction(2, 3))]
    modular = [Field(13, 7, 1000000007), Field(19, 11, 1000000009)]
    print('Exact rational matrix comparisons:', sum(check_witness(field) for field in fields))
    print('Exact rational channel comparisons:', sum(check_channels(field) for field in fields) * 4)
    print('Exact rational diagram comparisons:', sum(check_family(field) for field in fields))
    print('Family matrix comparisons modulo primes:', sum(check_family_witness(field) for field in modular))
    print('Published torus matrix comparisons:', sum(check_published_torus(field) for field in modular))


if __name__ == '__main__':
    main()
