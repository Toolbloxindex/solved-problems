#!/usr/bin/env python3
"""Direct graded quotient and Koszul checks over F2, using only the generators."""

from collections import Counter
from functools import cache
from itertools import product
import json
from math import comb


def bits(vector):
    while vector:
        bit = vector & -vector
        yield bit.bit_length() - 1
        vector ^= bit


@cache
def monomials(variables, degree):
    if degree < 0:
        return ()
    if variables == 1:
        return ((degree,),)
    return tuple((head, *tail) for head in range(degree + 1)
                 for tail in monomials(variables - 1, degree - head))


def exponent_sum(left, right):
    return tuple(a + b for a, b in zip(left, right, strict=True))


class Elimination:
    def __init__(self):
        self.rows = {}

    def reduce(self, vector, lift=0):
        for pivot in sorted(self.rows, reverse=True):
            if vector >> pivot & 1:
                row, preimage = self.rows[pivot]
                vector ^= row
                lift ^= preimage
        return vector, lift

    def insert(self, vector, lift=0):
        vector, lift = self.reduce(vector, lift)
        if vector:
            self.rows[vector.bit_length() - 1] = vector, lift
        return vector, lift


class Quotient:
    def __init__(self, names, generators):
        self.n = len(names)
        self.variables = tuple(tuple(int(i == j) for j in range(self.n))
                               for i in range(self.n))
        self.generators = []
        for polynomial in generators:
            terms = set()
            for word in polynomial.split('+'):
                term = tuple(word.count(name) for name in names)
                terms.symmetric_difference_update((term,))
            degrees = {sum(term) for term in terms}
            assert len(degrees) == 1
            self.generators.append((degrees.pop(), terms))

    @cache
    def piece(self, degree):
        terms = monomials(self.n, degree)
        index = {term: i for i, term in enumerate(terms)}
        relations = Elimination()
        for generator_degree, generator in self.generators:
            for multiplier in monomials(self.n, degree - generator_degree):
                row = sum(1 << index[exponent_sum(term, multiplier)]
                          for term in generator)
                relations.insert(row)
        basis = [term for i, term in enumerate(terms) if i not in relations.rows]
        to_basis = {index[term]: i for i, term in enumerate(basis)}
        return index, relations, basis, to_basis

    @cache
    def monomial_vector(self, term):
        index, relations, _, to_basis = self.piece(sum(term))
        row, _ = relations.reduce(1 << index[term])
        return sum(1 << to_basis[i] for i in bits(row))

    @cache
    def wedges(self, degree):
        if degree < 0 or degree > self.n:
            return (), {}
        wedges = tuple(mask for mask in range(1 << self.n) if mask.bit_count() == degree)
        return wedges, {mask: i for i, mask in enumerate(wedges)}

    @cache
    def differential(self, degree, weight):
        _, _, basis, _ = self.piece(weight - degree)
        _, _, target_basis, _ = self.piece(weight - degree + 1)
        wedges, _ = self.wedges(degree)
        _, target_wedge_index = self.wedges(degree - 1)
        image = Elimination()
        kernel = []
        columns = []
        for wedge in wedges:
            for term in basis:
                column = 0
                for variable in bits(wedge):
                    offset = len(target_basis) * target_wedge_index[wedge ^ (1 << variable)]
                    multiplied = exponent_sum(term, self.variables[variable])
                    column ^= self.monomial_vector(multiplied) << offset
                reduced, lift = image.insert(column, 1 << len(columns))
                if not reduced:
                    kernel.append(lift)
                columns.append(column)
        return image, kernel, columns

    def apply_d(self, degree, weight, vector):
        _, _, columns = self.differential(degree, weight)
        output = 0
        for i in bits(vector):
            output ^= columns[i]
        return output

    def homology(self, degree, weight):
        boundaries, _, _ = self.differential(degree + 1, weight)
        _, cycles, _ = self.differential(degree, weight)
        basis = Elimination()
        for row, _ in boundaries.rows.values():
            assert self.apply_d(degree, weight, row) == 0
            basis.insert(row)
        output = []
        for cycle in cycles:
            assert self.apply_d(degree, weight, cycle) == 0
            if basis.insert(cycle)[0]:
                output.append(cycle)
        return output

    def multiply(self, left, right):
        li, lj, lv = left
        ri, rj, rv = right
        if not (lv and rv) or li + ri > self.n:
            return 0
        lw, _ = self.wedges(li)
        rw, _ = self.wedges(ri)
        _, target_wedge_index = self.wedges(li + ri)
        _, _, lb, _ = self.piece(lj - li)
        _, _, rb, _ = self.piece(rj - ri)
        _, _, target_basis, _ = self.piece(lj + rj - li - ri)
        output = 0
        for lbit, rbit in product(bits(lv), bits(rv)):
            lmask, lterm = divmod(lbit, len(lb))
            rmask, rterm = divmod(rbit, len(rb))
            if lw[lmask] & rw[rmask]:
                continue
            offset = len(target_basis) * target_wedge_index[lw[lmask] | rw[rmask]]
            output ^= self.monomial_vector(exponent_sum(lb[lterm], rb[rterm])) << offset
        return output

    def primitive(self, degree, weight, cycle):
        assert self.apply_d(degree, weight, cycle) == 0
        boundaries, _, _ = self.differential(degree + 1, weight)
        remainder, lift = boundaries.reduce(cycle)
        assert self.apply_d(degree + 1, weight, lift) == cycle ^ remainder
        return remainder, (degree+1, weight, lift)


def check(name, variables, generators, cap, pd, want_binary_obstruction=False):
    ring = Quotient(variables, generators)
    classes = [(i, j, cycle) for i in range(1, ring.n + 1) for j in range(i + 1, cap + 1)
               for cycle in ring.homology(i, j)]
    counts = Counter((i, j) for i, j, _ in classes)
    assert max(i for i, _, _ in classes) == pd
    lifts = {}
    nonzero_pairs = pairs_with_target = pairs_with_nonzero_chain = 0
    for left, right in product(classes, repeat=2):
        degree, weight = left[0] + right[0], left[1] + right[1]
        if degree > ring.n or weight > cap:
            continue
        pairs_with_target += bool(counts[degree, weight])
        chain = ring.multiply(left, right)
        pairs_with_nonzero_chain += bool(chain)
        remainder, lifts[left, right] = ring.primitive(degree, weight, chain)
        nonzero_pairs += bool(remainder)
    assert bool(nonzero_pairs) == want_binary_obstruction
    triples = nonzero_triples = triples_with_nonzero_chain = 0
    if not nonzero_pairs:
        first = [h for h in classes if h[0] == 1]
        for left, middle, right in product(first, repeat=3):
            weight = left[1] + middle[1] + right[1]
            if not counts[4, weight]:
                continue
            triples += 1
            chain = ring.multiply(lifts[left, middle], right) ^ ring.multiply(left, lifts[middle, right])
            triples_with_nonzero_chain += bool(chain)
            remainder, _ = ring.primitive(4, weight, chain)
            nonzero_triples += bool(remainder)
        assert not nonzero_triples
    print(json.dumps({
        'fixture': name, 'max_internal_degree': cap,
        'betti': {f'{i},{j}': count for (i, j), count in sorted(counts.items()) if count},
        'pairs_with_target': pairs_with_target, 'pairs_with_nonzero_chain': pairs_with_nonzero_chain,
        'nonzero_pairs': nonzero_pairs, 'triples_with_target': triples,
        'triples_with_nonzero_chain': triples_with_nonzero_chain, 'nonzero_triples': nonzero_triples,
    }, sort_keys=True), flush=True)
    for cached_method in (ring.piece, ring.monomial_vector, ring.wedges, ring.differential):
        cached_method.cache_clear()


if __name__ == '__main__':
    cubes = ('xxx', 'xxy', 'xyy', 'yyy')
    fourth_powers = ('xxxx', 'xxxy', 'xxyy', 'xyyy', 'yyyy')
    for variables in range(1, 8):
        assert len(monomials(variables, 5)) == comb(variables + 4, 5)
    check('nonflat torsion-free quadratic module (u,v)', 'xyuv',
          (*cubes, 'xx+xy+yy', 'vxx+uxy'), 7, 3)
    check('embedded non-Golod fiber control', 'xyu', (*cubes, 'xx', 'yy', 'uxy'), 6, 3, True)
    check('Lemma 4.5, d=0 and coefficients with x,y parts', 'xyuvw',
          (*cubes, 'uxx+vxy', 'uxy+vyy', 'uux+uvy+wxy+yxy', 'uvx+vvy+wxx+yxx'), 7, 4)
    check('Lemma 4.14, one nonzero constant coefficient', 'xyuv',
          (*fourth_powers, 'uxx+vxy', 'uxy+vyy', 'uux+uvy+xxy', 'uvx+vvy+xxx'), 8, 3)
    check('Lemma 4.14, a=u^3, b=v^3, c=w^4, d=e=0', 'xyuvw',
          (*fourth_powers, 'uuuxx+vvvxy', 'uuuxy+vvvyy',
           'uuuuuux+uuuvvvy+wwwwxxy', 'uuuvvvx+vvvvvvy+wwwwxxx'), 13, 4)
