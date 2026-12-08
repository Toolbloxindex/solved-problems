"""Small exact homogeneous Gröbner basis routines for the Roos control."""
from collections import deque
from itertools import combinations
from functools import reduce

from koszul import Quotient


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b))


def lcm(a, b):
    return tuple(max(x, y) for x, y in zip(a, b))


def divides(a, b):
    return all(x <= y for x, y in zip(a, b))


def shifted(poly, shift):
    return {add(a, shift): c for a, c in poly.items()}


def remainder(field, poly, basis):
    todo, out = dict(poly), {}
    while todo:
        lead = max(todo)
        for key, g in basis:
            if divides(key, lead):
                field.add_scaled(todo, shifted(g, subtract(lead, key)), -todo[lead])
                break
        else:
            out[lead] = todo.pop(lead)
    return out


def s_polynomial(field, a, f, b, g):
    common = lcm(a, b)
    out = shifted(f, subtract(common, a))
    field.add_scaled(out, shifted(g, subtract(common, b)), -1)
    return out


def groebner_quotient(field, n, generators):
    basis, queue = [], deque()

    def insert(poly):
        if not poly:
            return
        lead = max(poly)
        normalized = {}
        field.add_scaled(normalized, poly, field.inverse(poly[lead]))
        item = lead, normalized
        queue.extend((old, item) for old in basis)
        basis.append(item)

    for g in generators:
        insert(remainder(field, g, basis))
    while queue:
        (a, f), (b, g) = queue.popleft()
        insert(remainder(field, s_polynomial(field, a, f, b, g), basis))
    for (a, f), (b, g) in combinations(basis, 2):
        assert not remainder(field, s_polynomial(field, a, f, b, g), basis)
    for g in generators:
        assert not remainder(field, g, basis)

    def image(a):
        return remainder(field, {a: 1}, basis)

    leading = sorted({lead for lead, _ in basis})
    minimal_leads = [a for a in leading if not any(b != a and divides(b, a) for b in leading)]
    degree_bound = sum(reduce(lcm, minimal_leads))
    return Quotient(field, n, image), minimal_leads, degree_bound
