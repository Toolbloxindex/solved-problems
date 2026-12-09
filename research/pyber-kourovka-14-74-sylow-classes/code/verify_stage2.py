"""Finite examples for the class-number bound, using exact permutations."""

from collections import Counter
from math import prod

from scan import closure, compose, cycles, inverse, orbit_sizes, prime_powers, sylow


def class_representatives(elements, generators):
    unseen = set(elements)
    conjugators = [(g, inverse(g)) for g in generators]
    for element in elements:
        if element not in unseen:
            continue
        yield element
        unseen.remove(element)
        orbit = [element]
        for member in orbit:
            for g, gi in conjugators:
                conjugate = compose(compose(g, member), gi)
                if conjugate in unseen:
                    orbit.append(conjugate)
                    unseen.remove(conjugate)


def generates(identity, elements):
    generators = []
    generated = {identity}
    for element in elements:
        if element not in generated:
            generators.append(element)
            generated = set(closure(identity, generators))
    assert len(generated) == len(elements)
    return generators


def commutes(x, y):
    return compose(x, y) == compose(y, x)


def moving_part(x, a):
    return compose(compose(compose(x, a), inverse(x)), inverse(a))


def element_order(x, identity):
    power, order = x, 1
    while power != identity:
        power = compose(power, x)
        order += 1
    return order


def check(name, p, kernel_gens, group_gens, expected):
    identity = tuple(range(len(group_gens[0])))
    group = closure(identity, group_gens)
    kernel = set(closure(identity, kernel_gens))
    assert all(commutes(a, b) for a in kernel_gens for b in kernel_gens)
    assert all(compose(compose(g, a), inverse(g)) in kernel
               for g in group_gens for a in kernel_gens)
    assert {g for g in group if all(commutes(g, a) for a in kernel_gens)} == kernel

    order, kernel_order, exact_total, exact_regular, exact_sylow = expected
    assert (len(group), len(kernel)) == (order, kernel_order)
    orders = {x: element_order(x, identity) for x in group}
    powers = dict(prime_powers(order))
    local_counts = {}
    for q, power in powers.items():
        qgens, subgroup = sylow(group, q, power)
        assert len(subgroup) == power
        local_counts[q] = len(orbit_sizes(subgroup, qgens))
    assert tuple(local_counts.values()) == exact_sylow

    global_total = len(orbit_sizes(group, group_gens))
    # Count the p-regular classes directly, then reconstruct all classes
    # from independently enumerated p-element classes of centralizers.
    p_regular = [x for x in group if orders[x] % p != 0]
    reconstructed = 0
    rows = Counter()
    for x in class_representatives(p_regular, group_gens):
        centralizer = [g for g in group if commutes(x, g)]
        centralizer_gens = generates(identity, centralizer)
        p_elements = [g for g in centralizer if powers[p] % orders[g] == 0]
        p_classes = len(list(class_representatives(p_elements, centralizer_gens)))
        r_order = dict(prime_powers(len(centralizer))).get(p, 1)
        r_gens, r = sylow(centralizer, p, r_order)
        r_classes = len(orbit_sizes(r, r_gens))

        d_gens = [moving_part(x, a) for a in kernel_gens]
        d = closure(identity, d_gens)
        relations = [moving_part(y, a) for y in r_gens for a in d_gens]
        coinvariants = len(d) // len(closure(identity, relations))
        assert set(d).intersection(r) == {identity}
        local_index, remainder = divmod(powers[p], len(d) * r_order)
        assert remainder == 0
        assert p_classes <= r_classes
        assert local_index <= coinvariants
        assert r_classes * coinvariants <= local_index * local_counts[p]
        rows[orders[x], r_order, p_classes, r_classes, local_index, coinvariants] += 1
        reconstructed += p_classes

    assert global_total == reconstructed == exact_total
    regular = sum(rows.values())
    assert regular == exact_regular
    assert global_total <= regular * local_counts[p] <= prod(local_counts.values())
    print(f"{name}: |G|={order} |A|={kernel_order} [P:A]={powers[p] // kernel_order}")
    print(f"  k(G)={global_total} k_p'(G)={regular} k(P_q)={local_counts}")
    print("  (|x|, |R|, k_p(C_G(x)), k(R), [P:AR], |D/[D,R]|): multiplicity")
    for row, multiplicity in sorted(rows.items()):
        print(f"  {row}: {multiplicity}")


def signed_monomial():
    degree = 12
    base = [1, 5, 9]
    translations = [
        translation for i in base for translation in (
            cycles(degree, (i, i + 1), (i + 2, i + 3)),
            cycles(degree, (i, i + 2), (i + 1, i + 3)),
        )
    ]
    multiplications = [cycles(degree, (i + 1, i + 2, i + 3)) for i in base]
    frobenius = cycles(degree, (3, 4), (7, 8))
    rotate = cycles(degree, *((i, i + 4, i + 8) for i in range(1, 5)))
    check("signed monomial, characteristic 2", 2, translations,
          translations + multiplications + [frobenius, rotate],
          (20736, 64, 32, 11, (64, 17)))


def nonsplit():
    degree = 21
    translations = [cycles(degree, (i, i + 1, i + 2)) for i in (1, 4, 7, 10)]
    involution = cycles(degree, *((i, i + 3) for i in (1, 2, 3, 7, 8, 9)))
    rotate = cycles(degree, *((i, i + 3, i + 6) for i in range(1, 4)), tuple(range(13, 22)))
    central = compose(compose(rotate, rotate), rotate)
    check("nonsplit extension of A4, characteristic 3", 3, translations + [central],
          translations + [involution, rotate], (2916, 243, 117, 2, (4, 153)))


if __name__ == "__main__":
    signed_monomial()
    nonsplit()
