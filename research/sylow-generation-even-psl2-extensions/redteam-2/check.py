"""Independent exact finite tests for the two exceptional A5 extension routes."""

from itertools import permutations, product


def compose(g, h):
    return tuple(g[i] for i in h)


def permutation_inverse(g):
    return tuple(g.index(i) for i in range(len(g)))


def act(g, v):
    out = [0] * len(v)
    for i, j in enumerate(g):
        out[j] = v[i]
    return tuple(out)


def closure(generators, mul, identity):
    elements = [identity]
    seen = {identity}
    for x in elements:
        for g in generators:
            y = mul(x, g)
            if y not in seen:
                seen.add(y)
                elements.append(y)
    return seen


def commutator(a, b, mul, inverse):
    return mul(mul(inverse[a], inverse[b]), mul(a, b))


def generated_by(candidates, mul, identity):
    generators = []
    subgroup = {identity}
    for candidate in sorted(candidates):
        if candidate not in subgroup:
            generators.append(candidate)
            subgroup = closure(generators, mul, identity)
    return subgroup


def check_images(label, mul, inv, group, identity, sylows):
    inverse = {x: inv(x) for x in group}
    assert all(mul(x, inverse[x]) == identity for x in group)
    classes = {}
    representatives = []
    for x in group:
        if x not in classes:
            representatives.append(x)
            orbit = {mul(mul(inverse[g], x), g) for g in group}
            assert not classes.keys() & orbit
            classes.update(dict.fromkeys(orbit, x))

    def image(a_values, b_values):
        hits = {classes[commutator(a, b, mul, inverse)]
                for a in representatives if a in a_values for b in b_values}
        return {x for x in group if classes[x] in hits}

    bracket = image(group, group)
    assert image(bracket, bracket) == bracket
    # The mixed child-set pairs lie between the two identical endpoint images.
    # This proves the same image for every nonleaf multilinear word on this group.
    assert generated_by(bracket, mul, identity) == group
    sylow_sizes = []
    for p, sylow in sorted(sylows.items()):
        order, part = len(group), 1
        while order % p == 0:
            order //= p
            part *= p
        assert sylow <= group and len(sylow) == part
        assert generated_by(sylow & bracket, mul, identity) == sylow
        sylow_sizes.append((p, len(sylow), len(sylow & bracket)))
    print(label, 'order', len(group), 'classes', len(representatives),
          'nonleaf image', len(bracket), 'Sylows (p, order, values)', sylow_sizes)
    return bracket, inverse


def double_cover():
    # SL(2,5) acts on the six points of its projective line. Use its even-weight
    # binary permutation module to make the central quotient SL(2,5) nontrivial.
    def determinant(m):
        a, b, c, d = m
        return (a*d - b*c) % 5

    def matrices_mul(m, n):
        a, b, c, d = m
        e, f, g, h = n
        return ((a*e+b*g) % 5, (a*f+b*h) % 5, (c*e+d*g) % 5, (c*f+d*h) % 5)

    def projective(m, x):
        a, b, c, d = m
        u, v = (a, c) if x == 5 else ((a*x+b) % 5, (c*x+d) % 5)
        return u * pow(v, -1, 5) % 5 if v else 5

    matrices = [m for m in product(range(5), repeat=4) if determinant(m) == 1]
    indices = {m: k for k, m in enumerate(matrices)}
    table = [[indices[matrices_mul(m, n)] for n in matrices] for m in matrices]
    unit = indices[(1, 0, 0, 1)]
    sign = indices[(4, 0, 0, 4)]
    inverse = [row.index(unit) for row in table]
    actions = [tuple(projective(m, x) for x in range(6)) for m in matrices]
    table_action = [[sum((mask >> i & 1) << j for i, j in enumerate(g))
                     for mask in range(64)] for g in actions]
    vectors = [mask for mask in range(64) if mask.bit_count() % 2 == 0]

    def mul(g, h):
        v, m = g
        w, n = h
        return v ^ table_action[m][w], table[m][n]

    def inv(g):
        v, m = g
        i = inverse[m]
        return table_action[i][v], i

    identity = (0, unit)
    group = set(product(vectors, range(len(matrices))))
    quaternion = closure([(0, indices[(0, 1, 4, 0)]), (0, indices[(2, 0, 0, 3)])],
                         mul, identity)
    sylow2 = {(v, m) for v in vectors for _, m in quaternion}
    sylow3 = closure([(0, indices[(0, 4, 1, 4)])], mul, identity)
    sylow5 = closure([(0, indices[(1, 1, 0, 1)])], mul, identity)
    values, inverse_group = check_images('2^5:SL(2,5)', mul, inv, group, identity,
                                         {2: sylow2, 3: sylow3, 5: sylow5})
    assert all(mul((0, m), (0, m)) == (0, sign)
               for _, m in quaternion if m not in (unit, sign))
    inverter_counts = []
    for p, sylow in ((3, sylow3), (5, sylow5)):
        count = 0
        for x in sylow - {identity}:
            for b in sylow2:
                x_inverse = inverse_group[x]
                if mul(mul(inverse_group[b], x), b)[1] != x_inverse[1]:
                    continue
                z = commutator(x, b, mul, inverse_group)
                assert z in values
                assert len(closure([z], mul, identity)) == p
                assert commutator(mul(mul(b, b), x), b, mul, inverse_group) == z
                count += 1
        assert count > 0
        inverter_counts.append((p, count))
    print('double-cover inversion checks', inverter_counts)


def odd_nonsplit():
    # Lift the induced C3 phase cocycle on A5/A4 to augmentations modulo 9.
    identity_permutation = tuple(range(5))
    alternating = [g for g in permutations(range(5))
                   if sum(g[i] > g[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
    sections = [next(g for g in alternating if g[0] == i) for i in range(5)]
    klein = {g for g in alternating if g[0] == 0 and compose(g, g) == identity_permutation}
    three = (0, 2, 3, 1, 4)
    residue = {compose(phase, v): j
               for j, phase in enumerate((identity_permutation, three, compose(three, three)))
               for v in klein}
    assert len(residue) == 12
    cochain = {}
    for g in alternating:
        cochain[g] = tuple(residue[compose(compose(permutation_inverse(sections[j]), g),
                                           sections[g.index(j)])] for j in range(5))
        assert sum(cochain[g]) % 3 == 0

    def mul(x, y):
        g, v = x
        h, w = y
        return compose(g, h), tuple((a+b) % 9 for a, b in zip(v, act(g, w)))

    def inv(x):
        g, v = x
        h = permutation_inverse(g)
        return h, tuple(-a % 9 for a in act(h, v))

    identity = (identity_permutation, (0,) * 5)
    group = {(g, v) for g in alternating for lifts in product(range(3), repeat=4)
             for prefix in [tuple(cochain[g][i] + 3*lifts[i] for i in range(4))]
             for v in [prefix + (-sum(prefix) % 9,)] if v[-1] % 3 == cochain[g][-1]}
    assert len(group) == 4860
    lifts_three = {x for x in group if x[0] == three}
    assert len(lifts_three) == 81
    assert all(len(closure([x], mul, identity)) == 9 for x in lifts_three)
    sylow3 = {x for x in group if x[0] in (identity_permutation, three, compose(three, three))}
    sylow2 = {identity}
    for x in sorted(group):
        if x[0] in klein and mul(x, x) == identity:
            candidate = closure(list(sylow2) + [x], mul, identity)
            if len(candidate) == 4:
                sylow2 = candidate
                break
            if len(candidate) == 2:
                sylow2 = candidate
    five = (1, 2, 3, 4, 0)
    sylow5 = closure([next(x for x in group if x[0] == five and
                           len(closure([x], mul, identity)) == 5)], mul, identity)
    check_images('3^4.A5 (nonsplit)', mul, inv, group, identity,
                 {2: sylow2, 3: sylow3, 5: sylow5})
    print('nonsplitting witness: all 81 lifts of the selected 3-cycle have order 9')


if __name__ == '__main__':
    double_cover()
    odd_nonsplit()
